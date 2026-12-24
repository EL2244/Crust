import Mathlib
import AllFunctions
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Finset BigOperators
namespace RandomizedEncoding

section DegCubic
open MvPolynomial
variable {X σ ι Y : Type} [AddCommGroup X] [Fintype ι] [DecidableEq ι]
lemma Mon.up {g : X → F} {k k' : ℕ} (h : Mon k g) (l : k ≤ k') : Mon k' g := by
  induction l with
  | refl => exact h
  | step _ ih => exact ⟨_, _, .const 1, ih, by simp⟩
lemma poly_mon {p : MvPolynomial σ F} {k : ℕ} (h : p.totalDegree ≤ k) :
    ∃ g : (σ →₀ ℕ) → (σ → F) → F, (∀ s, Mon k (g s)) ∧ ∀ v, eval v p = ∑ s ∈ p.support, g s v := by
  classical
  refine ⟨fun s v => if s ∈ p.support then ∏ i ∈ s.support.sigma fun i => range (s i), v i.1 else 1,
    fun s => ?_, fun v => ?_⟩
  · by_cases c : s ∈ p.support
    · simp only [c, if_true]
      exact (Mon.prod _ (l := fun (i : Σ _ : σ, ℕ) (v : σ → F) => v i.1) fun i => .apply _).up
        (by simpa [Finsupp.sum] using (le_totalDegree c).trans h)
    · simp only [c, if_false]; exact Mon.up (k := 0) rfl k.zero_le
  · rw [eval_eq]
    refine sum_congr rfl fun s c => ?_
    simp [c, (F01 _).resolve_left (mem_support_iff.1 c), prod_sigma, -mem_support_iff]
lemma poly_quad {p : MvPolynomial σ F} (h : p.totalDegree ≤ 2) : Quad fun v => eval v p := by
  obtain ⟨g, hg, e⟩ := poly_mon h
  simp only [e]
  refine .sum _ fun s => ?_
  obtain ⟨l, _, a, ⟨l', _, a', rfl, rfl⟩, e⟩ := hg s
  simpa [e] using Quad.mul a a'
end DegCubic

section mpre
open MvPolynomial
variable {P ι ο X Y : Type} [Fintype P] [DecidableEq P] [Fintype ι] [DecidableEq ι] [Fintype ο]
  [DecidableEq ο] [AddCommGroup X]
/-- A fully private multiparty randomized encoding (MPRE) of degree 2. Party p has input x p and
random tape r p, and learns f x p. The encoding is public (b polynomials of total degree ≤ 2).
Privacy holds within ε for every coalition T and every fixed tape t of T. -/
def Deg2MPRE (f : (P → ι → F) → P → ο → F) (ε : ℝ) (ρ : Type) [Fintype ρ] [DecidableEq ρ] (b : ℕ) :=
  ∃ Q : Fin b → MvPolynomial (P × (ι ⊕ ρ)) F, (∀ j, (Q j).totalDegree ≤ 2) ∧
    let enc := fun (x : P → ι → F) (r : P → ρ → F) j =>
      eval (fun v => Sum.elim (x v.1) (r v.1) v.2) (Q j)
    (∀ p, ∃ dec : (ρ → F) → (Fin b → F) → ο → F, ∀ x r, dec (r p) (enc x r) = f x p) ∧
    ∀ T : Finset P, ∃ (S : Type) (_ : Fintype S) (_ : Nonempty S)
      (sim : (T → ι → F) → (T → ρ → F) → (T → ο → F) → S → Fin b → F), ∀ x (t : P → ρ → F),
      Close ε (fun r : P → ρ → F => enc x fun p => if p ∈ T then t p else r p)
        (sim (fun p => x p) (fun p => t p) fun p => f x p)
lemma Close.rerand {R T W : Type} [Fintype R] [Fintype T] [Nonempty T] [AddCommGroup R]
    (A : R → W) (σ : T → R) : Close 0 A fun p : R × T => A (p.1 + σ p.2) := fun D _ => by
  rw [exP, expect_comm]
  simp [fun t => Fintype.expect_equiv (Equiv.addRight (σ t)) (fun r => D (A (r + σ t)))
    (fun r => D (A r)) fun _ => rfl]
theorem mpre_of_RE {f : (P → ι → F) → P → ο → F} {ε : ℝ} {a b : ℕ} (he : 0 ≤ ε)
    (h : RE2 (fun v : P × (ι ⊕ ο) → F => f (fun p i => v (p, .inl i)) + fun p o => v (p, .inr o))
      ε a b) : Deg2MPRE f ε (Fin a ⊕ ο) b := by
  obtain ⟨G, hG, ⟨d, hd⟩, S, _, _, s, hs⟩ := h.poly
  let π : (P × (ι ⊕ Fin a ⊕ ο) → F) → (P × (ι ⊕ ο)) ⊕ Fin a → F := fun v =>
    Sum.elim (fun w => v (w.1, w.2.map id .inr)) fun i => ∑ p, v (p, .inr (.inl i))
  have hπ : Aff π := fun u v => funext fun i => by cases i <;> simp [π, sum_add_distrib]
  choose Q hQ hE using fun j => (((poly_quad (hG j)).comp hπ) (.id _)).toPoly
  simp only [AddMonoidHom.id_apply, π] at hE
  refine ⟨Q, hQ, fun p => ⟨fun r w o => d w p o - r (.inr o), fun x r => ?_⟩, fun T => ?_⟩
  · simp [hE, hd]
  by_cases hT : ∀ p, p ∈ T
  · exact ⟨P → Fin a ⊕ ο → F, inferInstance, inferInstance, fun x t _ _ j => eval
      (fun v => Sum.elim (x ⟨v.1, hT _⟩) (t ⟨v.1, hT _⟩) v.2) (Q j), fun x t =>
      (Close.bij id Function.bijective_id fun r => by simp [hT]).mono he⟩
  obtain ⟨h, hh⟩ := not_forall.1 hT
  refine ⟨(P → Fin a ⊕ ο → F) × S, inferInstance, inferInstance, fun _ t y c => s (fun p o =>
    if h : p ∈ T then y ⟨p, h⟩ o + t ⟨p, h⟩ (.inr o) else c.1 p (.inr o)) c.2, fun x t => ?_⟩
  let m := fun (r : P → Fin a ⊕ ο → F) p => if p ∈ T then t p else r p
  refine (((Close.rerand _ fun u : Fin a → F => Pi.single h (Sum.elim u 0)).trans
    (Close.cond' (B := fun c : _ × S => s (f x + fun p o => m c.1 p (.inr o)) c.2) fun r =>
      (Close.bij _ (Equiv.addLeft fun i => ∑ p, m r p (.inl i)).bijective fun u => ?_).trans
      (hs fun w => Sum.elim (x w.1) (m r w.1) (w.2.map id .inr)))).trans
    (Close.bij _ ((Equiv.addLeft fun p => Sum.elim (0 : Fin a → F) (f x p)).prodCongr
      (.refl S)).bijective fun c => ?_)).mono (by simp)
  · have e : ∀ p, (if p ∈ T then t p else (r + (Pi.single h (Sum.elim u 0) : P → Fin a ⊕ ο → F)) p)
        = m r p + if p = h then Sum.elim u 0 else 0 := fun p => by
      by_cases c : p = h
      · subst c; simp [m, hh]
      · simp [m, c]
    funext j
    simp only [hE, e]
    congr 2
    funext w
    rcases w with ⟨p, i | o⟩ | i <;> simp [ite_apply, sum_add_distrib]
  · congr 1
    funext p o
    by_cases q : p ∈ T <;> simp [m, q]
/-- Every finite multiparty functionality, with private outputs, has fully private degree-2 MPREs
with privacy error 2^-s and size O(s²). -/
theorem mpre_all (f : (P → ι → F) → P → ο → F) : ∃ C, ∀ s : ℕ, ∃ a b,
    Deg2MPRE f (1 / 2 ^ s) (Fin a ⊕ ο) b ∧ a + b ≤ C * (s + 1) ^ 2 :=
  (has_all _).size.imp fun _ h s => (h s).imp fun _ => Exists.imp fun _ k =>
    ⟨mpre_of_RE (by positivity) k.1, k.2⟩
end mpre

section neg
open MvPolynomial
variable {G R : Type} [AddCommGroup G] [AddCommGroup R] [Fintype R]
def chi (u : F) : ℤ := if u = 0 then 1 else -1
lemma chi_add : ∀ u v, chi (u + v) = chi u * chi v := by decide
lemma flip0 (g : R → F) (r0 : R) (h : ∀ r, g (r + r0) = g r + 1) : ∑ r, chi (g r) = 0 := by
  have := Fintype.sum_equiv (Equiv.addRight r0) (fun r => -chi (g r)) (fun r => chi (g r)) fun r => by
    simp [h, chi_add, show chi 1 = -1 from rfl]
  rw [sum_neg_distrib] at this; linarith
lemma QuadScalar.third_difference {q : G → F} (h : QuadScalar q) (x a b c : G) : q (x + a + b + c) + q (x + a) + q (x + b)
    + q (x + c) = q (x + a + b) + q (x + a + c) + q (x + b + c) + q x := by
  induction h with
  | mul u v => simp only [fun a b => eq_sub_of_add_eq (u a b), fun a b => eq_sub_of_add_eq (v a b)]; ring
  | add _ _ u v => linear_combination u + v
lemma shift {q : G × R → F} (h : QuadScalar q) (β : G → ℤ) (hb : ∀ x, ∑ r, chi (q (x, r)) = β x) (x d : G)
    (h0 : β (x + d) * β x ≠ 0) :
    ∃ u, ∀ z : G × R, chi (q (z + (d, u))) * β (z.1 + d) = chi (q z) * β z.1 := by
  have hb' : ∀ z : G × R, ∑ r, chi (q (z + (0, r))) = β z.1 := fun z => (Fintype.sum_equiv
    (Equiv.addLeft z.2) _ _ fun r => by congr 2; ext <;> simp).trans (hb z.1)
  suffices ∃ u, ∀ z r, q (z + (d, u)) + q (z + (d, u) + (0, r)) = q z + q (z + (0, r)) by
    obtain ⟨u, hu⟩ := this
    refine ⟨u, fun z => ?_⟩
    rw [← hb' z, ← (show _ = β (z.1 + d) from hb' (z + (d, u)))]
    simp only [mul_sum, ← chi_add, hu]
  by_contra c
  push Not at c
  apply h0
  rw [← hb x, mul_sum]
  have : ∀ r, β (x + d) * chi (q (x, r)) = ∑ u, chi (q (x + d, r + u) + q (x, r)) := fun r => by
    rw [← hb' (x + d, r), sum_mul]; simp [chi_add]
  rw [sum_congr rfl fun r _ => this r, sum_comm]
  refine sum_eq_zero fun u _ => ?_
  obtain ⟨z, r0, hz⟩ := c u
  refine flip0 _ r0 fun r => ?_
  have t := h.third_difference z ((x, r) - z) (d, u) (0, r0)
  simp only [add_sub_cancel, Prod.mk_add_mk, add_zero] at t
  rw [add_right_comm r r0]
  revert t hz
  generalize q (x + d, r + u + r0) = a1, q (x, r) = a2, q (z + (d, u)) = a3, q (z + (0, r0)) = a4,
    q (x + d, r + u) = a5, q (x, r + r0) = a6, q (z + (d, u) + (0, r0)) = a7, q z = a8
  revert a1 a2 a3 a4 a5 a6 a7 a8; decide +kernel
lemma bias {q : (Fin 4 → F) × R → F} (h : QuadScalar q) (β : F → ℤ)
    (hb : ∀ x, ∑ r, chi (q (x, r)) = β (cub x)) (m : F) (h0 : β m ≠ 0) : β (1 + m) = β m := by
  have H := fun d => shift h (fun x => β (cub x)) hb ![0, 0, 0, m] d
  obtain ⟨u, a⟩ := H ![1, 0, 0, 0] (by simpa [cub] using h0)
  obtain ⟨v, b⟩ := H ![0, 1, 0, 0] (by simpa [cub] using h0)
  obtain ⟨w, c⟩ := H ![0, 0, 1, 0] (by simpa [cub] using h0)
  have inj : ∀ u v, chi u = chi v ↔ u = v := by decide
  set z : (Fin 4 → F) × R := (![0, 0, 0, m], 0) with hz
  set A : (Fin 4 → F) × R := (![1, 0, 0, 0], u) with hA
  set B : (Fin 4 → F) × R := (![0, 1, 0, 0], v) with hB
  set C : (Fin 4 → F) × R := (![0, 0, 1, 0], w) with hC
  have k : ∀ {s t : F} {x y}, chi s * β x = chi t * β y → x = m → y = m → s = t := by
    rintro s t _ _ e rfl rfl; exact (inj _ _).1 (mul_right_cancel₀ h0 e)
  have t := h.third_difference z A B C
  have e := c (z + A + B)
  rw [k (c (z + A)) (by simp [cub, hz, hA]) (by simp [cub, hz, hA]),
    k (c (z + B)) (by simp [cub, hz, hB]) (by simp [cub, hz, hB]),
    k (c z) (by simp [cub, hz]) (by simp [cub, hz])] at t
  rw [show q (z + A + B + C) = q (z + A + B) by linear_combination t] at e
  simpa [cub, hz, hA, hB] using mul_left_cancel₀ ((by decide : ∀ u, chi u ≠ 0) _) e
/-- A positive privacy error is needed: xyz+m has no degree-2 encoding with ε = 0
(compare Ishai and Kushilevitz, 2000). -/
theorem no_perfect (a b : ℕ) :
    ¬ Deg2RE (fun v : Fin 4 → ZMod 2 => v 0 * v 1 * v 2 + v 3) 0 a b := by
  rintro ⟨P, hP, ⟨d, hd⟩, S, -, -, hs⟩
  set enc := fun (x : Fin 4 → F) (r : Fin a → F) j => eval (Sum.elim x r) (P j) with he
  have cnt : ∀ x w, #{r | enc x r = w} = #{r | enc ![0, 0, 0, cub x] r = w} := fun x w => by
    have : ∀ x, (#{r | enc x r = w} : ℝ) / 2 ^ a = S (cub x) w := fun x => sub_eq_zero.1 <|
      abs_nonpos_iff.1 ((single_le_sum (f := fun w => |(#{r | enc x r = w} : ℝ) / 2 ^ a - S (cub x) w|)
        (fun _ _ => abs_nonneg _) (mem_univ w)).trans (by have := hs x; simp only [cub]; linarith))
    have e := (this x).trans ((by simp [cub] : _ = S (cub ![0, 0, 0, cub x]) w).trans (this _).symm)
    exact_mod_cast (div_left_inj' (by positivity)).1 e
  let β := fun (l : Fin b → F) (o : F) => ∑ r, chi (l ⬝ᵥ enc ![0, 0, 0, o] r)
  have q : Quad fun p : (Fin 4 → F) × (Fin a → F) => enc p.1 p.2 := .pi fun j =>
    (poly_quad (hP j)).comp (.pi fun i => by cases i <;> simp <;> fun_prop)
  have e : ∀ l, β l 1 = β l 0 := fun l => by
    have := bias (q (AddMonoidHom.mk' (l ⬝ᵥ ·) (dotProduct_add l))) (β l) fun x => by
      simp only [β, AddMonoidHom.mk'_apply]
      rw [← sum_fiberwise' univ (enc x) fun w => chi (l ⬝ᵥ w),
        ← sum_fiberwise' univ (enc _) fun w => chi (l ⬝ᵥ w)]
      simp only [sum_const, cnt x]
    by_cases h0 : β l 0 = 0
    · by_contra h1; exact h1 (this 1 (h0 ▸ h1)).symm
    · exact this 0 h0
  have z : ∑ l, β l 1 * β l 0 = 0 := by
    simp only [β, sum_mul_sum, ← chi_add, ← dotProduct_add]
    rw [sum_comm]; refine sum_eq_zero fun r _ => ?_
    rw [sum_comm]; refine sum_eq_zero fun r' _ => ?_
    have : enc ![0, 0, 0, 1] r ≠ enc ![0, 0, 0, 0] r' := fun c => by
      simpa [he, hd] using congrArg d c
    obtain ⟨i, hi⟩ := Function.ne_iff.1 this
    refine flip0 _ (Pi.single i 1) fun l => ?_
    simp [(by decide : ∀ u v : F, u ≠ v → u + v = 1) _ _ hi, -dotProduct_add]
  simp only [e] at z
  simpa [β, chi] using (sum_eq_zero_iff_of_nonneg fun l _ => mul_self_nonneg _).1 z 0 (mem_univ _)
/-- The multiparty definition fails at ε = 0 too: one party holds four bits, and the other learns xyz+m. -/
theorem no_perfect_mpre (a b : ℕ) : ¬ Deg2MPRE (P := Bool) (ι := Fin 4) (ο := Unit)
    (fun x p _ => if p then 0 else cub (x true)) 0 (Fin a) b := by
  rintro ⟨Q, hQ, hd, hs⟩
  obtain ⟨d, hd⟩ := hd false
  obtain ⟨S, i, j, s, hs⟩ := hs {false}
  let π : (Fin 4 → F) × (Bool → Fin a → F) → Bool × (Fin 4 ⊕ Fin a) → F := fun p w =>
    Sum.elim (if w.1 then p.1 else 0) (if w.1 then p.2 w.1 else 0) w.2
  have hπ : Aff π := fun u v => funext <| by rintro ⟨_ | _, i | i⟩ <;> simp [π]
  let e := fun v r j => eval (π (v, r)) (Q j)
  have q : Quad fun p : (Fin 4 → F) × (Bool → Fin a → F) => e p.1 p.2 := .pi fun j => (poly_quad (hQ j)).comp hπ
  have c : ∀ v r, d 0 (e v r) () = cub v := fun v r =>
    congrFun (hd (fun p => if p then v else 0) fun p => if p then r p else 0) ()
  have p : ∀ v, Close 0 (e v) (s 0 0 fun _ _ => cub v) := fun v => by
    have := hs (fun p => if p then v else 0) 0
    have k : ∀ p : ({false} : Finset Bool), p.1 = false := fun p => mem_singleton.1 p.2
    have m : ∀ p : Bool, p ∈ ({false} : Finset Bool) ↔ ¬ p = true := by decide
    simp only [k, m, ite_not] at this
    exact this
  have r : IsRE cub e 0 := ⟨⟨fun w => d 0 w (), c⟩, S, i, j, fun y => s 0 0 fun _ _ => y, p⟩
  clear_value e
  have r : RE2 cub 0 (2 * a) b := ⟨Bool → Fin a → F, Fin b → F, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, e, q, r, by simp [← pow_mul, mul_comm], by simp⟩
  exact no_perfect _ _ r.final
end neg

section joint
open MvPolynomial
variable {P ι ο ρ : Type} [Fintype P] [DecidableEq P] [Fintype ρ] [DecidableEq ρ]
/-- As in Applebaum, Ishai, Karni and Patra (ePrint 2022/813):
Sim(T,x[T],y[T]) is ε-close to (x[T], r[T], ŷ), for all T -/
theorem Deg2MPRE.joint {f : (P → ι → F) → P → ο → F} {ε : ℝ} {b : ℕ} (h : Deg2MPRE f ε ρ b) :
    ∃ Q : Fin b → MvPolynomial (P × (ι ⊕ ρ)) F, (∀ j, (Q j).totalDegree ≤ 2) ∧
    let enc := fun (x : P → ι → F) (r : P → ρ → F) j =>
      eval (fun v => Sum.elim (x v.1) (r v.1) v.2) (Q j)
    (∀ p, ∃ dec : (ρ → F) → (Fin b → F) → ο → F, ∀ x r, dec (r p) (enc x r) = f x p) ∧
    ∀ T : Finset P, ∃ (S : Type) (_ : Fintype S) (_ : Nonempty S)
      (sim : (T → ι → F) → (T → ο → F) → S → (T → ι → F) × (T → ρ → F) × (Fin b → F)), ∀ x,
      Close ε (fun r : P → ρ → F => (fun p : T => x p, fun p : T => r p, enc x r))
        (sim (fun p => x p) fun p => f x p) := by
  obtain ⟨Q, hQ, hd, hs⟩ := h
  refine ⟨Q, hQ, hd, fun T => ?_⟩
  obtain ⟨S, _, _, s, hs⟩ := hs T
  refine ⟨(P → ρ → F) × S, inferInstance, inferInstance,
    fun x y c => (x, fun p => c.1 p, s x (fun p => c.1 p) y c.2), fun x => ?_⟩
  let m := fun (t r : P → ρ → F) p => if p ∈ T then t p else r p
  generalize (fun (x : P → ι → F) (r : P → ρ → F) j =>
      eval (fun v => Sum.elim (x v.1) (r v.1) v.2) (Q j)) = enc at hs ⊢
  have s1 := Close.rerand (fun r : P → ρ → F => (fun p : T => x p, fun p : T => r p, enc x r))
    fun _ : P → ρ → F => 0
  have mm : ∀ a b, m (m a b) (m b a) = a := fun a b => by
    ext p : 1; by_cases q : p ∈ T <;> simp [m, q]
  have s2 := s1.trans (Close.bij (B := fun c : (P → ρ → F) × (P → ρ → F) =>
    (fun p : T => x p, fun p : T => c.1 p, enc x (m c.1 c.2))) (fun c => (m c.1 c.2, m c.2 c.1))
    (Function.Involutive.bijective fun c => by simp only [mm]) fun c => by
      simp only [mm]; simp [m])
  exact (s2.trans (Close.cond' fun t => (hs x t).map fun w =>
    (fun p : T => x p, fun p : T => t p, w))).mono (by simp)
end joint

section loc
open MvPolynomial
variable {σ ι Y : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
def chE {W : Type} [AddCommGroup W] {N : ℕ} (T : Fin N → W) (c : Fin N ⊕ Fin (N + 1) → W) :
    Fin N ⊕ Fin N ⊕ Unit → W := Sum.elim (fun k => T k - c (.inl k)) (Sum.elim
  (fun k => c (.inl k) + c (.inr k.castSucc) - c (.inr k.succ)) fun _ => c (.inr (.last N)) - c (.inr 0))
lemma chain {W : Type} [AddCommGroup W] [Fintype W] (N : ℕ) :
    IsRE (fun T : Fin N → W => ∑ k, T k) chE 0 := by
  unfold chE
  have tel : ∀ s : Fin (N + 1) → W, ∑ k : Fin N, s k.succ = ∑ k : Fin N, s k.castSucc + s (.last N)
      - s 0 := fun s => by rw [← Fin.sum_univ_castSucc, Fin.sum_univ_succ]; abel
  refine ⟨⟨fun w => ∑ k, w k, fun T c => ?_⟩, Fin N ⊕ Fin (N + 1) → W, inferInstance, inferInstance,
    fun o c => Sum.elim (fun k => c (.inl k)) (Sum.elim (fun k => c (.inr k.castSucc) - c (.inr k.succ))
      fun _ => o - ∑ k, c (.inl k) - ∑ k : Fin N, (c (.inr k.castSucc) - c (.inr k.succ))),
    fun T => Close.bij (fun c => Sum.elim (fun k => T k - c (.inl k)) fun k => c (.inr k) -
      Fin.partialSum (fun k => c (.inl k)) k) (Finite.injective_iff_bijective.1 fun c c' e => ?_)
      fun c => ?_⟩
  · simp [sum_add_distrib, tel fun k => c (.inr k)]; abel
  · have a : ∀ k, c (.inl k) = c' (.inl k) := fun k => by simpa using congrFun e (.inl k)
    funext k
    rcases k with k | k
    · exact a k
    · simpa [a] using congrFun e (.inr k)
  · funext k
    rcases k with k | k | k <;>
      simp [Fin.partialSum_succ, sum_add_distrib, tel fun k => c (.inr k)] <;> abel
lemma QuadScalar.coef {u : (σ → F) → F} (h : QuadScalar u) : ∃ c : Option σ × Option σ → F,
    ∀ v, u v = ∑ k, c k * k.1.elim 1 v * k.2.elim 1 v := by
  have A : ∀ u : (σ → F) → F, Aff u → ∃ c : Option σ → F, ∀ v, u v = ∑ k, c k * k.elim 1 v := by
    intro u h
    let l : (σ → F) →+ F := AddMonoidHom.mk' (fun v => u v - u 0) fun a b => by
      linear_combination h a b
    refine ⟨fun k => k.elim (u 0) fun i => l (Pi.single i 1), fun v => ?_⟩
    have : ∑ i, l (Pi.single i 1) * v i = l v := by
      conv_rhs => rw [← univ_sum_single v, map_sum]
      exact sum_congr rfl fun i _ => by rcases F01 (v i) with h | h <;> simp [h]
    simp only [Fintype.sum_option, Option.elim, this]; simp [l]
  induction h with
  | mul a b =>
    obtain ⟨c, e⟩ := A _ a
    obtain ⟨c', e'⟩ := A _ b
    refine ⟨fun k => c k.1 * c' k.2, fun v => ?_⟩
    simp only [e, e', sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  | add _ _ a b =>
    obtain ⟨c, e⟩ := a
    obtain ⟨c', e'⟩ := b
    exact ⟨c + c', fun v => by simp only [e, e', Pi.add_apply, add_mul, sum_add_distrib]⟩
def Sm (d l : ℕ) (p : MvPolynomial σ F) : Prop := p.totalDegree ≤ d ∧ #p.vars ≤ l
lemma Sm.X (d) (i : σ) : Sm (d + 1) 1 (X i) := by simp [Sm]
lemma Sm.add {d l l'} {p q : MvPolynomial σ F} (a : Sm d l p) (b : Sm d l' q) : Sm d (l + l') (p + q) :=
  ⟨(totalDegree_add _ _).trans (max_le a.1 b.1),
    (card_le_card (vars_add_subset _ _)).trans ((card_union_le _ _).trans (add_le_add a.2 b.2))⟩
lemma Sm.mul {d d' l l'} {p q : MvPolynomial σ F} (a : Sm d l p) (b : Sm d' l' q) :
    Sm (d + d') (l + l') (p * q) := ⟨(totalDegree_mul _ _).trans (add_le_add a.1 b.1),
    (card_le_card (vars_mul _ _)).trans ((card_union_le _ _).trans (add_le_add a.2 b.2))⟩
/-- Degree 2 and locality 3 together (as in ePrint 2017/385), at a polynomial cost in size. -/
theorem RE2.local3 {f : (ι → F) → Y} {ε a b} (h : RE2 f ε a b) (N : ℕ)
    (hN : N = (Fintype.card ι + a + 1) ^ 2) :
    ∃ P : (Fin N ⊕ Fin N ⊕ Unit) × Fin b → MvPolynomial (ι ⊕ Fin a ⊕ (Fin N ⊕ Fin (N + 1)) × Fin b) F,
      (∀ j, (P j).totalDegree ≤ 2 ∧ #(P j).vars ≤ 3) ∧
      IsRE f (fun x r j => eval (Sum.elim x r) (P j)) ε := by
  obtain ⟨G, hG, h⟩ := h.poly
  choose c hc using fun j => (poly_quad (hG j) (.id _)).coef
  let q : Fin N ≃ Option (ι ⊕ Fin a) × Option (ι ⊕ Fin a) :=
    (Fintype.equivFinOfCardEq (by simp [hN, sq])).symm
  let φ := fun (p : (ι → F) × (Fin a → F)) k j =>
    c j (q k) * (q k).1.elim 1 (Sum.elim p.1 p.2) * (q k).2.elim 1 (Sum.elim p.1 p.2)
  have hφ : ∀ p, ∑ k, φ p k = fun j => eval (Sum.elim p.1 p.2) (G j) := fun p => _root_.funext fun j =>
    (Finset.sum_apply ..).trans ((q.sum_comp fun k => c j k * k.1.elim 1 (Sum.elim p.1 p.2) *
      k.2.elim 1 (Sum.elim p.1 p.2)).trans (hc j _).symm)
  have ch := (chain N).subst φ
  simp only [hφ] at ch
  obtain ⟨⟨d, hd⟩, S, _, _, s, hs⟩ := h.comp ch
  let V := ι ⊕ Fin a ⊕ (Fin N ⊕ Fin (N + 1)) × Fin b
  let X' : Option (ι ⊕ Fin a) → MvPolynomial V F := fun k => k.elim 1 fun v => X (v.map id .inl)
  let Z : _ → _ → MvPolynomial V F := fun k j => X (.inr (.inr (k, j)))
  have hX : ∀ k, Sm 1 1 (X' k) := by rintro (_ | k) <;> simp [X', Sm]
  let e := (Equiv.sumArrowEquivProdArrow (Fin a) _ F).trans
    ((Equiv.refl _).prodCongr (Equiv.curry (Fin N ⊕ Fin (N + 1)) (Fin b) F))
  have eX : ∀ x r k, eval (Sum.elim x r) (X' k) = k.elim 1 (Sum.elim x (e r).1) := by
    rintro x r (_ | _ | _) <;> simp [X', e]
  let P : (Fin N ⊕ Fin N ⊕ Unit) × Fin b → MvPolynomial V F := fun o => o.1.elim
    (fun k => C (c o.2 (q k)) * X' (q k).1 * X' (q k).2 + Z (.inl k) o.2)
    (Sum.elim (fun k => Z (.inl k) o.2 + Z (.inr k.castSucc) o.2 + Z (.inr k.succ) o.2)
      fun _ => Z (.inr (.last N)) o.2 + Z (.inr 0) o.2)
  have E : ∀ x r, (fun o => eval (Sum.elim x r) (P o)) = (chE (φ (x, (e r).1)) (e r).2).uncurry := by
    intro x r
    have : ∀ k j, (e r).2 k j = r (.inr (k, j)) := fun _ _ => rfl
    funext ⟨k, j⟩
    rcases k with k | k | k <;> simp [P, eX, Z, chE, φ, this, CharTwo.sub_eq_add]
  have hC : ∀ u, Sm 0 0 (C u : MvPolynomial V F) := fun u => by simp [Sm]
  have hZ : ∀ k j, Sm 2 1 (Z k j) := fun k j => .X 1 _
  have hP : ∀ o, Sm 2 3 (P o) := by
    rintro ⟨k | k | k, j⟩ <;> simp only [P, Sum.elim_inl, Sum.elim_inr]
    · exact (((hC _).mul (hX _)).mul (hX _)).add (hZ _ _)
    · exact ((hZ _ _).add (hZ _ _)).add (hZ _ _)
    · exact ((hZ _ _).add (hZ _ _)).imp id Nat.le_succ_of_le
  clear_value P e
  refine ⟨P, hP, ⟨fun w => d w.curry, fun x r => ?_⟩, S, ‹_›, ‹_›, fun y t => (s y t).uncurry, fun x => ?_⟩
  · exact (congrArg (fun w => d (Function.curry w)) (E x r)).trans (hd x (e r))
  · have h1 := (hs x).map (Function.uncurry (α := Fin N ⊕ Fin N ⊕ Unit) (β := Fin b) (φ := F))
    have h2 := (Close.bij e e.bijective (E x)).trans h1
    rw [zero_add, add_zero] at h2
    exact h2
theorem all_local3 (f : (ι → F) → Y) (ε : ℝ) (h : 0 < ε) :
    ∃ (ρ ω : Type) (_ : Fintype ρ) (_ : DecidableEq ρ) (_ : Fintype ω)
      (P : ω → MvPolynomial (ι ⊕ ρ) F), (∀ j, (P j).totalDegree ≤ 2 ∧ #(P j).vars ≤ 3) ∧
      IsRE f (fun x (r : ρ → F) j => eval (Sum.elim x r) (P j)) ε := by
  obtain ⟨a, b, h⟩ := (has_all f).eps ε h
  exact ⟨_, _, inferInstance, inferInstance, inferInstance, h.local3 _ rfl⟩
end loc
end RandomizedEncoding
#print axioms RandomizedEncoding.mpre_of_RE
#print axioms RandomizedEncoding.mpre_all
#print axioms RandomizedEncoding.Deg2MPRE.joint
#print axioms RandomizedEncoding.no_perfect
#print axioms RandomizedEncoding.no_perfect_mpre
#print axioms RandomizedEncoding.RE2.local3
#print axioms RandomizedEncoding.all_local3

import Mathlib
import DegreeTwoEncoding
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Finset BigOperators
namespace RandomizedEncoding

section SharedLockSteps
/-- the matrix [[1,y],[t,b]], determinant ty+b -/
def M (t b y : F) (p : F × F) : F × F := (p.1 + y * p.2, t * p.1 + b * p.2)
def om (p q : F × F) : F := p.1 * q.2 + p.2 * q.1
lemma Minj : ∀ t b y : F, t * y + b = 1 → ∀ p q, M t b y p = M t b y q → p = q := by decide
def cub (v : Fin 4 → F) : F := v 0 * v 1 * v 2 + v 3
lemma Close.pi {R S W : Type} [Fintype R] [Fintype S] [Nonempty R] [Nonempty S] : ∀ (n : ℕ)
    (A : Fin n → R → W) (B : Fin n → S → W) (e : Fin n → ℝ), (∀ i, Close (e i) (A i) (B i)) →
    Close (∑ i, e i) (fun (r : Fin n → R) i => A i (r i)) fun (s : Fin n → S) i => B i (s i)
  | 0, _, _, _, _ => Close.bij _ (Equiv.ofUnique _ _).bijective fun _ => Subsingleton.elim _ _
  | n + 1, A, B, e, h => (((Close.bij _ (Fin.consEquiv fun _ => R).symm.bijective fun r =>
      (Fin.cons_self_tail _).symm).trans (((h 0).prod (Close.pi n _ _ _ fun i => h i.succ)).map
      fun p => (Fin.cons p.1 p.2 : Fin (n + 1) → W))).trans (Close.bij _ (Fin.consEquiv fun _ => S).bijective
      fun r => funext fun i => by cases i using Fin.cases <;> rfl)).mono (by simp [Fin.sum_univ_succ])
lemma Close.nz {T R W : Type} [Fintype T] [Zero T] [Fintype R] [Nonempty R] {A B : T × R → W}
    (h : ∀ a ≠ 0, Close 0 (fun r => A (a, r)) fun s => B (a, s)) :
    Close (1 / Fintype.card T) A B := by
  classical
  simpa [expect_eq_sum_div_card] using Close.cond (A := A) (B := B) (fun a => if a = 0 then 1 else 0)
    fun a => by split_ifs with h0; exacts [Close.one _ _, h a h0]
/-- one-bit lock. Coins: n matrices H_i with rows u_i, v_i, and ρ. Output
(d, t(y+b+1), P+Σ det H_i, M H_i, (0,k)+Mρ), M = [[1,y],[t,b]] -/
abbrev LockCoins (n : ℕ) := (Fin n → F × F) × (Fin n → F × F) × F × F
def mv {n : ℕ} (t b y k : F) (c : LockCoins n) : LockCoins n := (fun i => c.1 i + y • c.2.1 i,
  fun i => t • c.1 i + b • c.2.1 i, (0, k) + M t b y c.2.2)
def lk (n : ℕ) (t b y P k : F) (c : LockCoins n) : F × F × F × LockCoins n :=
  (t * y + b, t * (y + b + 1), P + ∑ i, om (c.1 i) (c.2.1 i), mv t b y k c)
def ld {n : ℕ} (w : F × F × F × LockCoins n) : F := w.1 * (w.2.2.1 + ∑ i, om (w.2.2.2.1 i) (w.2.2.2.2.1 i))
  + (w.1 + 1) * (w.2.2.2.2.2.2 + w.2.1 * w.2.2.2.2.2.1)
lemma omR : ∀ (t b y : F) (p q : F × F), om (p + y • q) (t • p + b • q) = (t * y + b) * om p q := by
  decide
lemma ld_lk (n t b y P k c) : ld (lk n t b y P k c) = (t * y + b) * P + (t * y + b + 1) * k := by
  simp only [ld, lk, mv, omR, ← mul_sum]
  generalize ∑ i, om (c.1 i) _ = s, c.2.2 = r
  revert t b y P k s r; decide +kernel
lemma mvbij {n : ℕ} (t b y k : F) (h : t * y + b = 1) : (mv (n := n) t b y k).Bijective :=
  Finite.injective_iff_bijective.1 fun c c' e => by
    have : ∀ p q p' q' : F × F, p + y • q = p' + y • q' → t • p + b • q = t • p' + b • q' →
      p = p' ∧ q = q' := by clear e; revert t b y; decide +kernel
    simp only [mv, Prod.mk.injEq, funext_iff, add_right_inj] at e
    exact Prod.ext (funext fun i => (this _ _ _ _ (e.1 i) (e.2.1 i)).1) (Prod.ext
      (funext fun i => (this _ _ _ _ (e.1 i) (e.2.1 i)).2) (Minj _ _ _ h _ _ e.2.2))
def lsim (n : ℕ) (o : F × F × F) := lk n o.2.1 o.1 0 (o.1 * o.2.2) ((o.1 + 1) * o.2.2)
lemma lk_priv (n : ℕ) (t b y P k : F) : Close (if t * y + b = 0 then 1 / 4 ^ n else 0) (lk n t b y P k)
    (lsim n (t * y + b, (t * y + b + 1) * t, (t * y + b) * P + (t * y + b + 1) * k)) := by
  have h11 : (1 + 1 : F) = 0 := by decide
  rcases F01 (t * y + b) with h | h
  · have e : ∀ p, M t b y p = M t 0 0 (M 0 1 y p) := by revert t b y; decide
    have e' : t * (y + b + 1) = t ∧ t * y = b := by revert t b y; decide
    have e2 : ∀ p q : F × F, om (p + y • q) q = om p q := by clear * -; revert y; decide
    have s1 : Close 0 (lk n t b y P k) (lk n t 0 0 P k) := Close.bij _ (mvbij 0 1 y 0 (by simp))
      fun c => by simp [lk, mv, h, e, e'.1, e2, smul_smul, show ((0, 0) : F × F) = 0 from rfl]; simp [e'.2]
    have s2 := Close.nz (A := lk n t 0 0 P k) (B := lk n t 0 0 0 k) fun a ha => by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
      obtain ⟨δ, hδ⟩ := (by decide : ∀ (P : F) (u : F × F), u ≠ 0 → ∃ δ, ∀ v, om u (v + δ) = om u v + P)
        P _ hi
      refine Close.bij _ (Equiv.addRight (Pi.single i δ, 0)).bijective fun c => ?_
      have : ∀ j, om (a j) (c.1 j + (Pi.single i δ : Fin n → F × F) j) =
          om (a j) (c.1 j) + if j = i then P else 0 := fun j => by
        by_cases q : j = i <;> simp [q, hδ]
      simp [lk, mv, this, sum_add_distrib, add_comm]
    simpa [lsim, h] using s1.trans s2
  · have e : ∀ p, M 0 1 0 p = p := by decide
    have e' : t * (y + b + 1) = 0 := by revert t b y; decide
    rw [if_neg (by simp [h])]
    refine Close.bij _ (mvbij t b y k h) fun c => ?_
    simp [lk, lsim, mv, omR, h, e, e', h11, show ((0, 0) : F × F) = 0 from rfl]
/-- additive sharing of w into T+1 shares -/
def shr {T : ℕ} (w : F) (s : Fin T → F) : Fin (T + 1) → F := Fin.cons (w - ∑ i, s i) s
lemma shr_sum {T : ℕ} (w) (s : Fin T → F) : ∑ i, shr w s i = w := by simp [shr, Fin.sum_univ_succ]
lemma shr_add {T : ℕ} (w) (s : Fin T → F) (u : Fin (T + 1) → F) :
    shr (w + ∑ i, u i) (s + Fin.tail u) = shr w s + u := funext fun i => by
  cases i using Fin.cases <;> simp [shr, Fin.tail, Fin.sum_univ_succ, sum_add_distrib]; ring
/-- outer coins: bits b_i, shares of x, shares of m -/
abbrev OuterCoins (T : ℕ) := (Fin (T + 1) → F) × (Fin T → F) × (Fin T → F)
abbrev Coins (T n : ℕ) := OuterCoins T × (Fin (T + 1) → LockCoins n)
abbrev Outs (T n : ℕ) := Fin (T + 1) → F × F × F × LockCoins n
/-- The first gadget of Part D: the encoder of v0 v1 v2 + v3, with τ = T+1 copies of the lock. -/
def encS (T n : ℕ) (v : Fin 4 → F) (c : Coins T n) : Outs T n := fun i =>
  lk n (shr (v 0) c.1.2.1 i) (c.1.1 i) (v 1) ((c.1.1 i + 1) * v 2 + shr (v 3) c.1.2.2 i)
    (c.1.1 i * v 2 + shr (v 3) c.1.2.2 i) (c.2 i)
def nf {T : ℕ} (x o : F) (c : OuterCoins T) (i : Fin (T + 1)) : F × F × F :=
  (c.1 i, (c.1 i + 1) * shr x c.2.1 i, shr o c.2.2 i)
lemma opn : ∀ t b y z m : F, (t * y + b) * ((b + 1) * z + m) + (t * y + b + 1) * (b * z + m)
    = m + t * y * z := by decide
/-- its decoder -/
def decS {T n : ℕ} (w : Outs T n) : F := ∑ i, ld (w i)
/-- its simulator: locks on uniform bits d_i, shares of the output o, and shares t_i of 0 -/
def simS (T n : ℕ) (o : F) (c : Coins T n) : Outs T n := fun i => lsim n (nf 0 o c.1 i) (c.2 i)
theorem encS_dec (T n : ℕ) (v c) : decS (encS T n v c) = cub v := by
  simp only [decS, encS, ld_lk, opn]
  simp only [sum_add_distrib, ← sum_mul, shr_sum, cub, add_comm]
theorem encS_priv (T n : ℕ) (v) :
    Close (1 / 2 ^ (T + 1) + (T + 1) / (2 * 4 ^ n)) (encS T n v) (simS T n (cub v)) := by
  let σ : OuterCoins T → OuterCoins T := fun c => (fun i => shr (v 0) c.2.1 i * v 1 + c.1 i, c.2.1,
    c.2.2 + Fin.tail fun i => shr (v 0) c.2.1 i * v 1 * v 2)
  have hσ : σ.Bijective := Finite.injective_iff_bijective.1 <| by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ e
    obtain rfl : b = b' := congrArg (·.2.1) e
    simpa [σ, funext_iff] using e
  have s1 := Close.cond (A := encS T n v) (B := fun (c : OuterCoins T × (Fin (T + 1) → LockCoins n)) i =>
      lsim n (nf (v 0) (cub v) (σ c.1) i) (c.2 i))
    (fun c => ∑ i, if shr (v 0) c.2.1 i * v 1 + c.1 i = 0 then (1:ℝ) / 4 ^ n else 0) fun c =>
    Close.pi _ (fun i => lk n (shr (v 0) c.2.1 i) (c.1 i) (v 1) ((c.1 i + 1) * v 2 + shr (v 3) c.2.2 i)
      (c.1 i * v 2 + shr (v 3) c.2.2 i)) (fun i => lsim n (nf (v 0) (cub v) (σ c) i)) _ fun i => by
      have := shr_add (v 3) c.2.2 fun i => shr (v 0) c.2.1 i * v 1 * v 2
      simp only [← sum_mul, shr_sum, add_comm (v 3)] at this
      simp only [nf, σ, cub, this, Pi.add_apply]
      rw [← opn _ (c.1 i)]
      exact lk_priv _ _ _ _ _ _
  have s2 := Close.nz (A := nf (T := T) (v 0) (cub v)) (B := nf 0 (cub v)) fun a ha => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
    refine Close.bij _ (Equiv.addRight ((Fin.tail (Pi.single i (-v 0) : Fin (T + 1) → F), 0) :
      (Fin T → F) × (Fin T → F))).bijective fun c => ?_
    have := shr_add (v 0) c.1 (Pi.single i (-v 0))
    funext j
    simp [CharTwo.add_self_eq_zero] at this
    by_cases q : j = i <;> simp [nf, this, q, (F01 _).resolve_left hi, show (1 + 1 : F) = 0 from rfl]
  have s3 : Close 0 (fun c => nf (v 0) (cub v) (σ c)) (nf (v 0) (cub v)) := .bij σ hσ fun _ => rfl
  refine (s1.trans ((s3.trans s2).rmap
    fun w (l : Fin (T + 1) → LockCoins n) i => lsim n (w i) (l i))).mono (le_of_eq ?_)
  have : ∀ i, (𝔼 c : OuterCoins T, if shr (v 0) c.2.1 i * v 1 + c.1 i = 0 then (1:ℝ) / 4 ^ n else 0)
      = 1 / (2 * 4 ^ n) := fun i => by
    have := Fintype.expect_equiv (Equiv.addRight ((1, 0) : OuterCoins T))
      (fun c => 1 / 4 ^ n - if shr (v 0) c.2.1 i * v 1 + c.1 i = 0 then (1:ℝ) / 4 ^ n else 0)
      (fun c => if shr (v 0) c.2.1 i * v 1 + c.1 i = 0 then (1:ℝ) / 4 ^ n else 0) fun c => by
        rcases F01 (shr (v 0) c.2.1 i * v 1 + c.1 i) with h | h <;>
          simp [← add_assoc, h, show (1 + 1 : F) = 0 from rfl]
    rw [expect_sub_distrib, Fintype.expect_const] at this
    rw [mul_comm, ← div_div]; linarith
  rw [expect_sum_comm]; simp only [this]; simp; ring

variable {X : Type} [AddCommGroup X]
lemma Quad.M {t b y : X → F} {p : X → F × F} (ht : Aff t) (hb : Aff b) (hy : Aff y) (hp : Aff p) :
    Quad fun x => M (t x) (b x) (y x) (p x) :=
  (hp.fst.quad.add (.mul hy hp.snd)).mk ((Quad.mul ht hp.fst).add (.mul hb hp.snd))
lemma Quad.smul {t : X → F} {p : X → F × F} (ht : Aff t) (hp : Aff p) : Quad fun x => t x • p x :=
  (Quad.mul ht hp.fst).mk (.mul ht hp.snd)
lemma shr_eq {T : ℕ} (w) (s : Fin T → F) (i) : shr w s i = (if i = 0 then w else 0) + shr 0 s i := by
  cases i using Fin.cases <;> simp [shr, sub_eq_add_neg]
lemma shr_aff {T : ℕ} (i) : Aff fun p : F × (Fin T → F) => shr p.1 p.2 i := fun a b => by
  cases i using Fin.cases <;> simp [shr, sum_add_distrib]; ring
theorem encS_quad (T n : ℕ) {v : X → Fin 4 → F} (hx : Aff (v · 0)) (hy : Aff (v · 1)) (hz : Aff (v · 2))
    (hm : Quad (v · 3)) : Quad fun p : X × Coins T n => encS T n (v p.1) p.2 := by
  refine .pi fun i => ?_
  have ht := (shr_aff i).comp (f := fun p : X × Coins T n => (v p.1 0, p.2.1.2.1))
    (.mk (hx.comp (by fun_prop)) (by fun_prop))
  have hM : Quad fun p : X × Coins T n => shr (v p.1 3) p.2.1.2.2 i := by
    rw [funext fun p => shr_eq _ _ i]
    refine .add ?_ ((shr_aff i).comp (f := fun p : X × Coins T n => (0, p.2.1.2.2)) (by fun_prop)).quad
    split_ifs; exacts [hm.comp (by fun_prop), (Aff.const 0).quad]
  have hy' : Aff fun p : X × Coins T n => v p.1 1 := hy.comp (by fun_prop)
  have hz' : Aff fun p : X × Coins T n => v p.1 2 := hz.comp (by fun_prop)
  refine .mk (.add (.mul ht hy') (Aff.quad ?_)) (.mk (.mul ht ((hy'.add ?_).add ?_)) (.mk (.add
    (.add (.mul ?_ hz') hM) (.sum _ fun j => .add (.mul ?_ ?_) (.mul ?_ ?_))) (.mk (.pi fun j =>
    .add (Aff.quad ?_) (.smul hy' ?_)) (.mk (.pi fun j => .add (.smul ht ?_) (.smul ?_ ?_))
    (.add (.mk (Aff.quad ?_) (.add (.mul ?_ hz') hM)) (.M ht ?_ hy' ?_)))))) <;> fun_prop
lemma card_coins (T n : ℕ) : Fintype.card (Coins T n) = 2 ^ ((T + 1) * (4 * n + 5) - 2) := by
  rw [show (T + 1) * (4 * n + 5) - 2 = T * (4 * n + 5) + 4 * n + 3 by rw [add_mul]; omega]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, mul_pow, ← pow_mul]
  ring
lemma card_outs (T n : ℕ) : Fintype.card (Outs T n) = 2 ^ ((T + 1) * (4 * n + 5)) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, mul_pow, ← pow_mul]
  ring
/-- Theorem D2 for the named encoder, decoder and simulator, with affine x, y, z and quadratic m -/
theorem first_gadget (T n : ℕ) {v : X → Fin 4 → F} (hx : Aff (v · 0)) (hy : Aff (v · 1)) (hz : Aff (v · 2))
    (hm : Quad (v · 3)) : (Quad fun p : X × Coins T n => encS T n (v p.1) p.2) ∧
      (∀ x c, decS (encS T n (v x) c) = cub (v x)) ∧
      (∀ x, Close (1 / 2 ^ (T + 1) + (T + 1) / (2 * 4 ^ n)) (encS T n (v x)) (simS T n (cub (v x)))) ∧
      Fintype.card (Coins T n) = 2 ^ ((T + 1) * (4 * n + 5) - 2) ∧
      Fintype.card (Outs T n) = 2 ^ ((T + 1) * (4 * n + 5)) :=
  ⟨encS_quad T n hx hy hz hm, fun _ => encS_dec T n _, fun _ => encS_priv T n _, card_coins T n, card_outs T n⟩
/-- Theorem D2, the degree-2 encoding of v0 v1 v2 + v3: τ(4n+5)-2 coins, τ(4n+5) outputs, error 2^-τ + τ/(2·4^n) -/
theorem deg2_encoding_shared (τ n : ℕ) (h : 1 ≤ τ) : Deg2RE (fun v : Fin 4 → ZMod 2 => v 0 * v 1 * v 2 + v 3)
    (1 / 2 ^ τ + τ / (2 * 4 ^ n)) (τ * (4 * n + 5) - 2) (τ * (4 * n + 5)) := by
  obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨q, d, p, c, o⟩ := first_gadget T n (v := id) (.apply 0) (.apply 1) (.apply 2) (Aff.apply 3).quad
  exact_mod_cast RE2.final (f := cub) ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, _, q, ⟨⟨_, d⟩, _, inferInstance, inferInstance, _, p⟩, c, o⟩
/-- The instance at privacy error 2^-128: τ = 129, n = 68. -/
theorem gadget_128 :
    Deg2RE (fun v : Fin 4 → ZMod 2 => v 0 * v 1 * v 2 + v 3) (1 / 2 ^ 128) 35731 35733 := by
  obtain ⟨P, a, b, S, c, d, e⟩ := deg2_encoding_shared 129 68 (by norm_num)
  exact ⟨P, a, b, S, c, d, fun x => (e x).trans (by norm_num)⟩
end SharedLockSteps
end RandomizedEncoding
#print axioms RandomizedEncoding.lk_priv
#print axioms RandomizedEncoding.first_gadget
#print axioms RandomizedEncoding.deg2_encoding_shared
#print axioms RandomizedEncoding.gadget_128

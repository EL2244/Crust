import RecursiveVerifier.PaddedRounds
/-! Lists near a table, one fold by MCA, query rounds, and the gadget for Y = s_mm as a sum over the fibre of Y. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
set_option linter.deprecated false
namespace RecursiveVerifier
open TowerProofs TowerProofs.IP TowerProofs.HiddenFolds SeededPinCounts
section Lam
variable {E : Type} [Field E] [CharP E 2]
theorem xw_two (x : E) (i) : xw x (2 * i) = xw (σ x) i ∧ xw x (2 * i + 1) = x * xw (σ x) i := by
  constructor <;> rw [xw, XP_eq] <;> simp [eval_comp, xw, σ, sq, Nat.add_mod, show (2 * i + 1) / 2 = i by omega]
theorem xw_pow : ∀ n (x : E), xw x (2 ^ n) = σ^[n] x
  | 0, x => by simp [xw, XP]
  | n + 1, x => by rw [pow_succ', (xw_two x _).1, xw_pow n]; rfl
theorem xw_split (x : E) {n b} (h : b < 2 ^ n) (a) : xw x (b + 2 ^ n * a) = xw x b * xw x (2 ^ n * a) := by
  have := XP_split (F := E) n a 0 (by positivity); rw [zero_add] at this
  rw [xw, XP_split n a b h, xw, xw, this, show (XP 0 : E[X]) = 1 by rw [XP]; rfl]; simp [mul_comm]
def uv : List E → E → E
  | [], _ => 1
  | r :: l, x => ((1 + r)⁻¹ + x) * uv l (σ x)
def up : List E → E → E
  | [], _ => 1
  | r :: l, x => (1 + (1 + r) * x) * up l (σ x)
theorem up_uv : ∀ (l : List E) x, (l.map (1 + ·)).prod ≠ 0 → (l.map (1 + ·)).prod * uv l x = up l x
  | [], _, _ => by simp [uv, up]
  | r :: l, x, h => by
    rw [List.map_cons, List.prod_cons] at *; have a := left_ne_zero_of_mul h
    rw [uv, up, ← up_uv l _ (right_ne_zero_of_mul h)]; field_simp
theorem uv_poly : ∀ l : List E, ∃ P : E[X], P.natDegree < 2 ^ l.length ∧ ∀ (L : Type) [Field L] (φ : E →+* L) x, (P.map φ).eval x = uv (l.map φ) x
  | [] => ⟨1, by simp, by simp [uv]⟩
  | r :: l => by
    obtain ⟨P, a, b⟩ := uv_poly l
    refine ⟨(C (1 + r)⁻¹ + X) * P.comp (X ^ 2 + X), natDegree_mul_le.trans_lt ?_, fun L _ φ x => by simp [uv, map_comp, eval_comp, ← b, σ, sq]⟩
    rw [natDegree_comp, show (X ^ 2 + X : E[X]).natDegree = 2 by compute_degree!, add_comm (C _), natDegree_X_add_C, List.length_cons, pow_succ]; omega
variable (ρ : E → E)
def Lam : ℕ → (E → E) → E → E
  | 0, f, z => f z
  | n + 1, f, z => Lam n (fun u => f (ρ u) + f (ρ u + 1)) z
variable {ρ} (h : ∀ u, σ (ρ u) = u)
include h
theorem σ1 (u) : σ (ρ u + 1) = u := by have := h u; simp only [σ] at this ⊢; linear_combination this + (ρ u + 1) * (CharTwo.two_eq_zero (R := E))
theorem Lam_mul (c z) : ∀ n (f g : E → E), (∀ x, σ^[n] x = z → f x = c * g x) → Lam ρ n f z = c * Lam ρ n g z
  | 0, _, _, e => e z rfl
  | n + 1, f, g, e => Lam_mul c z n _ _ fun x y => by rw [e _ (by rwa [Function.iterate_succ_apply, h]), e _ (by rwa [Function.iterate_succ_apply, σ1 h]), mul_add]
theorem Lam_up (m z) : ∀ (l : List E) (t : ℕ → E), Lam ρ l.length (fun x => up l x * ∑ c ∈ range (2 ^ l.length * m), t c * xw x c) z = ∑ a ∈ range m, folds l t a * xw z a
  | [], t => by simp [Lam, up]
  | r :: l, t => by
    rw [folds_cons, ← Lam_up m z l, List.length_cons, Lam]; congr 1; funext u
    simp only [pow_succ', mul_assoc 2, sum_two, xw_two, up, h, σ1 h, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [TowerProofs.fold]; generalize ρ u = x
    linear_combination up l u * xw u i * (t (2 * i) * (1 + r) * (x + 1) - t (2 * i) * (1 - 1) + t (2 * i + 1) * (1 + x + (1 + r) * (x * x + x))) * (CharTwo.two_eq_zero (R := E))
omit h in
theorem ones (t : ℕ → E) : ∀ n (x : E) a, up (List.replicate n 1) x = 1 ∧ folds (List.replicate n 1) t a = t (2 ^ n * a + 2 ^ n - 1) := by
  intro n; induction n generalizing t with
  | zero => simp [up]
  | succ n i =>
    refine fun x a => ⟨by simp [List.replicate_succ, up, (i t _ 0).1, CharTwo.add_self_eq_zero], ?_⟩
    rw [List.replicate_succ, folds_cons, (i _ x a).2, fold_one]; congr 1
    have := Nat.two_pow_pos n; rw [pow_succ', mul_assoc]; omega
end Lam
variable {K Msg Cell S Q α : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Q] (pt : ℕ → K) (n k a : ℕ)
noncomputable def ag (N : ℕ) (u : Orc K) (f : ℕ → ℕ → K) : Finset (Fin n) := {x | ∃ s, u x = some s ∧ ∀ ρ < N, (cmb XP k (f ρ)).eval (pt x) = s ρ}
/-- the list near a table of N rows -/
def Cand (N : ℕ) (u : Orc K) (f : ℕ → ℕ → K) : Prop := (∀ ρ i, N ≤ ρ ∨ k ≤ i → f ρ i = 0) ∧ a ≤ #(ag pt n k N u f)
variable {pt n k a} (hp : Function.Injective fun x : Fin n => pt x)
include hp
theorem same {f g : ℕ → K} {I : Finset (Fin n)} (l : k ≤ #I) (e : ∀ x ∈ I, (cmb XP k f).eval (pt x) = (cmb XP k g).eval (pt x)) : ∀ i < k, f i = g i :=
  cmb_eq (rts hp (cmb_deg XP_mon _ _) (cmb_deg XP_mon _ _) l e)
theorem list {L : ℕ} (j : (n : ℤ) * (a - (k - 1 : ℕ)) < (L + 1) * (a ^ 2 - n * (k - 1 : ℕ))) (N u) : ∃ P : Finset (ℕ → ℕ → K), #P ≤ L ∧ ∀ f, f ∈ P ↔ Cand pt n k a N u f := by
  have key : ∀ P : Finset (ℕ → ℕ → K), (∀ f ∈ P, Cand pt n k a N u f) → #P ≠ L + 1 := by
    intro P hP e
    have : Nonempty P := by rw [nonempty_coe_sort, ← card_pos]; omega
    have := LeafProofGame.johnson (Λ := P) (fun f => ag pt n k N u f) a (k - 1) (fun f => (hP _ f.2).2) fun f g c => Nat.le_sub_one_of_lt (not_le.1 fun l => c (Subtype.ext (funext₂ fun ρ i => by
      by_cases c : N ≤ ρ ∨ k ≤ i; rw [(hP _ f.2).1 _ i c, (hP _ g.2).1 _ i c]
      refine same hp l (fun x m => ?_) i (by omega)
      simp only [ag, mem_inter, mem_filter, mem_univ, true_and] at m
      obtain ⟨⟨s, e, a⟩, s', e', a'⟩ := m; cases e.symm.trans e'; rw [a ρ (by omega), a' ρ (by omega)])))
    rw [Fintype.card_coe, e, Fintype.card_fin] at this; push_cast at this j; linarith
  have fin : {f | Cand pt n k a N u f}.Finite := by
    by_contra x; obtain ⟨P, s, e⟩ := Set.Infinite.exists_subset_card_eq x (L + 1); exact key P (fun f m => s m) e
  refine ⟨fin.toFinset, ?_, by simp⟩
  by_contra x; obtain ⟨P, s, e⟩ := exists_subset_card_eq (not_le.mp x); exact key P (fun f m => by simpa using s m) e
/-- one fold: off B coins every member of the folded list has a parent -/
theorem par {B N N' : ℕ} (m : MCA pt n k a B) (ka : k ≤ a) (e e' : ℕ → ℕ) (κ : K) (lt : ∀ ρ < N, e ρ < N' ∧ e' ρ < N') (cov : ∀ i < N', ∃ ρ < N, e ρ = i ∨ e' ρ = i) (u : Orc K) :
    (pr fun r => ∃ g, Cand pt n k a N (fun x => (u x).map fun s ρ => s (e ρ) + r * (s (e' ρ) - κ * s (e ρ))) g ∧
      ¬ ∃ f, Cand pt n k a N' u f ∧ ag pt n k N (fun x => (u x).map fun s ρ => s (e ρ) + r * (s (e' ρ) - κ * s (e ρ))) g ⊆ ag pt n k N' u f ∧ ∀ ρ < N, ∀ i, g ρ i = f (e ρ) i + r * (f (e' ρ) i - κ * f (e ρ) i)) ≤ B / Fintype.card K := by
  refine le_trans (pr_mono fun r ⟨g, ⟨s, l⟩, z⟩ => ?_) (pr_card (Nat.cast_le.2 (m N (fun x ρ => (u x).getD 0 (e ρ)) fun x ρ => (u x).getD 0 (e' ρ) - κ * (u x).getD 0 (e ρ))))
  have on : ∀ x ∈ ag pt n k N (fun x => (u x).map fun s ρ => s (e ρ) + r * (s (e' ρ) - κ * s (e ρ))) g, ∃ s, u x = some s ∧ ∀ ρ < N, (cmb XP k (g ρ)).eval (pt x) = s (e ρ) + r * (s (e' ρ) - κ * s (e ρ)) := fun x m => by
    obtain ⟨_, a, b⟩ := (mem_filter.1 m).2; obtain ⟨s, a', rfl⟩ := Option.map_eq_some_iff.1 a; exact ⟨s, a', b⟩
  generalize ag pt n k N _ g = I at l on z
  refine ⟨I, l, fun ρ t => ⟨_, cmb_deg XP_mon _ (g ρ), fun x m => by obtain ⟨s, a, b⟩ := on x m; rw [a, b ρ t]; rfl⟩, fun y => z ?_⟩
  have : ∀ i < N', ∃ t : ℕ → K, ∀ x ∈ I, (cmb XP k t).eval (pt x) = (u x).getD 0 i := fun i v => by
    obtain ⟨ρ, t, c⟩ := cov i v; obtain ⟨p, q, dp, dq, w⟩ := y ρ t
    rcases c with rfl | rfl
    · refine (cmb_ex XP_mon _ _ dp).imp fun _ a x m => ?_
      rw [← a, (w x m).1]
    · refine (cmb_ex XP_mon _ (q + C κ * p) ((degree_add_le _ _).trans_lt (max_lt dq (deg_mul_lt (natDegree_C _).le dp le_rfl)))).imp fun _ a x m => ?_
      rw [← a, eval_add, eval_C_mul, (w x m).1, (w x m).2]; ring
  choose! t ht using this
  have ev : ∀ i < N', cmb XP k (fun j => if i < N' ∧ j < k then t i j else 0) = cmb XP k (t i) := fun i v => sum_congr rfl fun j m => by simp [v, mem_range.1 m]
  have sb : I ⊆ ag pt n k N' u fun i j => if i < N' ∧ j < k then t i j else 0 := fun x m => mem_filter.2 ⟨mem_univ _, (on x m).imp fun s a => ⟨a.1, fun i v => by rw [ev i v, ht i v x m, a.1]; rfl⟩⟩
  refine ⟨_, ⟨fun _ _ c => if_neg (by omega), l.trans (card_le_card sb)⟩, sb, fun ρ v i => ?_⟩
  by_cases c : i < k; swap; simp [c, s ρ i (.inr (not_lt.1 c))]
  simp only [lt ρ v, c, and_self, if_true]
  refine same hp (g := fun i => t (e ρ) i + r * (t (e' ρ) i - κ * t (e ρ) i)) (ka.trans l) (fun x m => ?_) i c
  obtain ⟨s, a, b⟩ := on x m
  have p := ht _ (lt ρ v).1 x m; have q := ht _ (lt ρ v).2 x m; rw [a, Option.getD_some, cmb_ev] at p q
  rw [b ρ v, ← p, ← q, cmb_ev]; simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
omit hp
variable {t : ℕ} (qc : Cell → Option (Q × K)) (ps : Q → Fin t → Fin n)
def ask (l : ℕ) (k : Q × K → (Fin t → S) → IOP Msg Cell S α) : IOP Msg Cell S α := (chal qc .ret).andThen fun w => readF l t (fun j => ps w.1 j) (k w)
variable [Fintype Cell] {ε : ℝ}
def QOk (ε : ℝ) (a : ℕ) : Prop := ∃ μ, 0 ≤ μ ∧ (∀ I : Finset (Fin n), #I < a → (pr fun w => ∀ j, ps w j ∈ I) ≤ μ) ∧ Draw ε (μ + t / Fintype.card K) qc
variable {qc ps}
theorem ask_true (e0 : 0 ≤ ε) {T l Φ} {k : _ → _ → IOP Msg Cell S α} (h : ∀ w cs, (k w cs).Safe ε Φ T) : (ask qc ps l k).Safe ε Φ T :=
  (safe_andThen _ _).2 (safe_chal0 e0 fun w => readF_safe _ _ _ fun cs _ => h w cs)
/-- the old claim is false, or few points pass -/
theorem ask_safe (q : QOk qc ps ε a) {T l Φ} {u : Tab S} (hu : T[l]? = some u) {k : _ → _ → IOP Msg Cell S α} (d : K) (E : Fin n → S → K) (b : d ≠ 0 ∨ #{x : Fin n | ∃ c, u x = some c ∧ E x c = 0} < a)
    (h : ∀ w cs, d + ∑ j : Fin t, w.2 ^ (j.1 + 1) * E (ps w.1 j) (cs j) ≠ 0 → (k w cs).Safe ε Φ T) : (ask qc ps l k).Safe ε Φ T := by
  obtain ⟨μ, μ0, hq, hd⟩ := q
  refine (safe_andThen _ _).2 (safe_chal hd (fun w => ∃ cs : Fin t → S, (∀ j, u (ps w.1 j) = some (cs j)) ∧ d + ∑ j : Fin t, w.2 ^ (j.1 + 1) * E (ps w.1 j) (cs j) = 0)
    ((pr_prod2 (b := fun w => d = 0 ∧ ∀ j, ∃ c, u (ps w j) = some c ∧ E (ps w j) c = 0) (by positivity) fun w x => ?_).trans (add_le_add ?_ le_rfl)) fun w x => readF_safe _ _ _ fun cs z => h w cs fun s => x ⟨cs, by simpa [hu] using z, s⟩)
  · by_cases z : ∃ cs : Fin t → S, ∀ j, u (ps w j) = some (cs j); swap
    · rw [pr_false fun _ s => z (s.imp fun _ a => a.1)]; positivity
    obtain ⟨cs, z⟩ := z
    refine le_trans (pr_mono fun γ y => ?_) (pow_pr t (fun i => if i = 0 then d else if h : i - 1 < t then E (ps w ⟨_, h⟩) (cs ⟨_, h⟩) else 0) ?_)
    · obtain ⟨cs', s, e⟩ := y
      obtain rfl : cs' = cs := funext fun j => Option.some.inj ((s j).symm.trans (z j))
      rw [sum_range_succ', sum_range, ← e]; simp [add_comm]
    · by_contra s; push Not at s
      exact x ⟨by simpa using s 0, fun j => ⟨_, z j, by simpa using s (j + 1) j.2⟩⟩
  · rcases b with b | b
    · rwa [pr_false fun _ s => b s.1]
    · exact le_trans (pr_mono fun w s j => by simpa using s.2 j) (hq _ b)
end RecursiveVerifier

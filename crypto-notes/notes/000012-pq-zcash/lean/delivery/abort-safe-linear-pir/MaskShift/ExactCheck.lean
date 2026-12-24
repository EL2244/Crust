import MaskShift.Families
import MaskShift.SessionBound
import Mathlib.Data.Fintype.CardEmbedding
/-! The row lemma at the true root (Rows.exact), as an exact check in the sense of Exact. -/
set_option linter.unusedSectionVars false
open Finset
noncomputable section
namespace MaskShift
open Law Polynomial
section
variable {α β γ : Type} [Fintype α] [Fintype γ] (μ : Law α)
theorem Law.Pr_cup {p q r : α → Prop} (h : ∀ a, p a → q a ∨ r a) : μ.Pr p ≤ μ.Pr q + μ.Pr r := by
  rw [Pr, Pr, Pr, ← E_add]; refine μ.E_mono fun a => ?_
  have := ind_nn (q a); have := ind_nn (r a)
  by_cases k : p a
  · rw [ind_pos k]; rcases h a k with g | g <;> rw [ind_pos g] <;> linarith
  · rw [ind_neg k]; linarith
/-- the coin c has law L, independent of x -/
def Fresh (x : α → β) (c : α → γ) (L : Law γ) : Prop := ∀ h : β → γ → ℝ, μ.E (fun a => h (x a) (c a)) = μ.E fun a => L.E (h (x a))
theorem Fresh.le {μ : Law α} {x : α → β} {c : α → γ} {L} (f : Fresh μ x c L) {p : β → γ → Prop} {ν} (h : ∀ b, L.Pr (p b) ≤ ν) : μ.Pr (fun a => p (x a) (c a)) ≤ ν :=
  (f fun b g => ind (p b g)).trans_le (E_le _ fun _ => h _)
theorem Pr_imp {L : Law γ} {q : Prop} {p : γ → Prop} {ν} (n : 0 ≤ ν) (h : q → L.Pr p ≤ ν) : L.Pr (fun c => q ∧ p c) ≤ ν := by
  by_cases k : q
  · simp only [eq_true k, true_and]; exact h k
  · exact E_le _ fun _ => (ind_neg fun a => k a.1).trans_le n
end
variable {F : Type} [Field F]
section
variable {G G' M Y Y' Mg S C St A Vw Tr O : Type} [AddCommGroup G] [Module F G] [AddCommGroup M] [Module F M] [AddCommGroup Y] [Module F Y]
  [Fintype G] [Fintype G'] [Fintype M] [Fintype Y] [DecidableEq Y] [Fintype Y'] [Fintype Mg] [Fintype S] [Fintype St] [Fintype A] (P : Sess F G G' M Y Y' Mg S C St A Vw Tr O)
/-- a coin that is fresh in the phase of a2 is independent of secret, mask and state too -/
theorem fresh_run {β γ δ} [Fintype γ] {L : Law γ} {x : Y × Y' × A → β} {e : Y × Y' × A → γ} (f : ∀ σ v, Fresh (P.a2 σ v) x e L) (c) (g : _ → _ → _ → β → δ) :
    Fresh (P.run c) (fun ω => g ω.1 ω.2.1 ω.2.2.1 (x ω.2.2.2)) (fun ω => e ω.2.2.2) L := fun h => by
  simp only [Sess.run, E_bind, E_map]; congr 1; funext a; congr 1; funext σ; congr 1; funext v; exact f σ v.1 fun b => h (g a σ v b)
end
variable {Ξ N Y : Type} [Fintype Ξ] [Nonempty Ξ] [Fintype N] [DecidableEq N] [AddCommGroup Y] [Module F Y]
/-- the code y -> (Γ ξ y) over ξ has distance at least d -/
def Dist (Γ : Ξ → Module.Dual F Y) (d : ℕ) : Prop := ∀ y ≠ 0, ∃ s : Finset Ξ, d ≤ s.card ∧ ∀ ξ ∈ s, Γ ξ y ≠ 0
/-- places drawn from L miss a set of at least d places no more often than independent uniform places do -/
def Spread (L : Law (N → Ξ)) : Prop :=
  ∀ d ≤ Fintype.card Ξ, ∀ s : Set Ξ, L.Pr (fun ξ => d ≤ s.ncard ∧ ∀ k, ξ k ∉ s) ≤ (1 - d / Fintype.card Ξ) ^ Fintype.card N
/-- independent uniform places, which may repeat -/
theorem miss : Spread (unif (N → Ξ)) := fun d dl s => by
  classical
  refine Pr_imp (pow_nonneg (sub_nonneg.2 (div_le_one_of_le₀ (by exact_mod_cast dl) (by positivity))) _) fun a => (Pr_pi (· ∉ s)).trans_le
    (pow_le_pow_left₀ (Pr_nn ..) ((E_mono _ (g := fun ξ => 1 - if ξ ∈ s.toFinset then 1 else 0) fun ξ => by by_cases m : ξ ∈ s <;> simp [ind, m]).trans ?_) _)
  rw [E_sub, E_const, E_unif, sum_ite_mem, univ_inter]; gcongr; simpa [Set.ncard_eq_toFinset_card'] using a
open Classical in
variable (N Ξ) in
/-- a uniform list of distinct places -/
def distinct [Nonempty (N ↪ Ξ)] : Law (N → Ξ) := (unif (N ↪ Ξ)).map (↑)
theorem desc_le {m n : ℕ} (h : m ≤ n) : ∀ c, m.descFactorial c * n ^ c ≤ m ^ c * n.descFactorial c
  | 0 => by simp
  | c + 1 => by
    have k : (m - c) * n ≤ m * (n - c) := by
      rw [Nat.sub_mul, Nat.mul_sub, mul_comm m c]; exact Nat.sub_le_sub_left (Nat.mul_le_mul_left c h) _
    calc _ = (m - c) * n * (m.descFactorial c * n ^ c) := by rw [Nat.descFactorial_succ]; ring
      _ ≤ m * (n - c) * (m ^ c * n.descFactorial c) := Nat.mul_le_mul k (desc_le h c)
      _ = _ := by rw [Nat.descFactorial_succ]; ring
theorem miss_distinct [Nonempty (N ↪ Ξ)] : Spread (distinct Ξ N) := fun d dl s => by
  classical
  have n0 : (0 : ℝ) < Fintype.card Ξ := by exact_mod_cast Fintype.card_pos
  refine Pr_imp (pow_nonneg (sub_nonneg.2 (div_le_one_of_le₀ (by exact_mod_cast dl) n0.le)) _) fun a => ?_
  have c1 : ∑ e : N ↪ Ξ, ind (∀ k, e k ∉ s) = (sᶜ.ncard.descFactorial (Fintype.card N) : ℕ) := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← Fintype.card_embedding_eq, ← Fintype.card_congr (Equiv.codRestrict N sᶜ), Fintype.card_subtype, card_filter]
    push_cast; exact sum_congr rfl fun e _ => by simp [ind]
  have c2 : s.ncard + sᶜ.ncard = Fintype.card Ξ := by rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
  have c3 : (0 : ℝ) < Fintype.card (N ↪ Ξ) := by exact_mod_cast Fintype.card_pos
  have c4 : (sᶜ.ncard : ℝ) / Fintype.card Ξ ≤ 1 - d / Fintype.card Ξ := by
    rw [le_sub_iff_add_le, ← add_div, div_le_one n0]; exact_mod_cast (by omega : sᶜ.ncard + d ≤ Fintype.card Ξ)
  rw [Pr, distinct, E_map, E_unif]
  refine (div_le_div_of_nonneg_right (le_of_eq (by convert c1)) (by positivity)).trans (le_trans ?_ (pow_le_pow_left₀ (by positivity) c4 _))
  rw [div_pow, div_le_div_iff₀ (by convert c3) (by positivity)]
  have := desc_le (show sᶜ.ncard ≤ Fintype.card Ξ by omega) (Fintype.card N)
  rw [← Fintype.card_embedding_eq (α := N) (β := Ξ)] at this
  convert (Nat.cast_le (α := ℝ)).2 this <;> simp
/-- a place fixed in advance is not spread -/
theorem not_spread : ¬ Spread (pure fun _ : Unit => true) := fun h => by
  have := h 1 (by simp) {false}
  norm_num [Pr, ind] at this
theorem Dist.rows {Γ : Ξ → Module.Dual F Y} {d} (h : Dist Γ d) {L : Law (N → Ξ)} (sp : Spread L) {y y'} (n : y ≠ y') :
    L.Pr (fun ξ => ∀ k, Γ (ξ k) y = Γ (ξ k) y') ≤ (1 - d / Fintype.card Ξ) ^ Fintype.card N := by
  obtain ⟨s, a, b⟩ := h _ (sub_ne_zero.2 n)
  exact (Pr_mono _ fun ξ e => ⟨by simpa using a, fun k m => b _ m (by rw [map_sub, e k, sub_self])⟩).trans (sp d (a.trans s.card_le_univ) s)
/-- Reed-Solomon: card Ξ points, degrees below k, d = card Ξ + 1 - max k 1 -/
theorem dist_rs (x : Ξ ↪ F) (k : ℕ) : Dist (fun ξ => (leval (x ξ)).comp (degreeLT F k).subtype) (Fintype.card Ξ + 1 - max k 1) := fun y n => by
  classical
  have y0 : y.1 ≠ 0 := by simpa using n
  have lt : y.1.natDegree < k := (natDegree_lt_iff_degree_lt y0).2 (mem_degreeLT.1 y.2)
  have := card_le_degree_of_subset_roots (p := y.1) (Z := (univ.filter fun ξ => y.1.eval (x ξ) = 0).map x) fun a m => by
    obtain ⟨ξ, m', rfl⟩ := mem_map.1 m; exact (mem_roots y0).2 (mem_filter.1 m').2
  have e := card_filter_add_card_filter_not (s := univ) fun ξ => y.1.eval (x ξ) = 0
  rw [card_map] at this; rw [card_univ] at e
  exact ⟨univ.filter fun ξ => ¬ y.1.eval (x ξ) = 0, by omega, fun ξ m => by simpa using m⟩
variable [Fintype F] {I J V Mg S C St A Vw Pf O : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [AddCommGroup V] [Module F V] [Fintype V] [Fintype Y] [DecidableEq Y]
  [Fintype Mg] [Fintype S] [Fintype St] [Fintype A] (P : Sess F (I → V) (J → V) (I → J → F) (I → Y) (J → Y) Mg S C St A Vw (N → Ξ × Module.Dual F V × Pf) O)
/-- the family mixA with code rows; the transcript lists (place, row, path); tau: the table under the true root; ver: the path test; L: the law of the places -/
structure Rows (L : Law (N → Ξ)) (τ : St → V →ₗ[F] Y) (Γ : Ξ → Module.Dual F Y) (ver : Vw → Ξ × Module.Dual F V × Pf → Prop) : Prop where
  fam : P.Lm = mixA F I ∧ ∀ μ R, P.Λ μ R = mixA F I R μ
  tab : ∀ σ, P.has σ ∧ P.tab σ = (τ σ).compLeft I ∧ P.tab' σ = (τ σ).compLeft J
  acc : ∀ w t a b, P.acc w t a b = true ↔ ∀ k, ver w (t k) ∧ (∀ i, Γ (t k).1 (a.2 i) = (t k).2.1 (a.1 i)) ∧ ∀ j, Γ (t k).1 (b.2 j) = (t k).2.1 (b.1 j)
  pred : ∀ σ v z, P.pred σ v z = true ↔ z.2.1 = P.tab' σ v.1 ∧ ∀ k, ver (P.vw σ) (P.tr z.2.2 k)
  coin : ∀ σ v, Fresh (P.a2 σ v) (fun z => (z.1, z.2.1)) (fun z k => (P.tr z.2.2 k).1) L
  out : ∀ σ, ∀ f ∈ (P.need σ).G0, P.out σ (P.tab σ ((P.need σ).f0 + f)) = P.want σ
/-- True root: nu = (1 - d/card Ξ)^(card N) plus κ, the chance that a false row passes its path -/
theorem Rows.exact {L τ Γ ver d κ} (h : Rows P L τ Γ ver) (sp : Spread L) (D : Dist Γ d) (dl : d ≤ Fintype.card Ξ) (col : ∀ c, (P.run c).Pr (fun ω => ∃ k, ver (P.vw ω.2.1) (P.tr ω.2.2.2.2.2 k) ∧
    (P.tr ω.2.2.2.2.2 k).2.1 ≠ (Γ (P.tr ω.2.2.2.2.2 k).1).comp (τ ω.2.1)) ≤ κ) : P.Exact ((1 - d / Fintype.card Ξ) ^ Fintype.card N + κ) := by
  refine ⟨fun c => ?_, fun σ v z p => ⟨(h.tab σ).1, ((h.pred ..).1 p).1⟩, fun σ _ r μ => by rw [(h.tab σ).2.1, (h.tab σ).2.2, h.fam.1, h.fam.2, commA], fun σ _ => h.out σ⟩
  have a := (fresh_run P h.coin c fun x σ v b => (Sum.elim (b.1 + P.dec x.2.1 (P.y σ)) b.2, fun i => τ σ (Sum.elim (x.2.2 + v.1.2) v.1.1 i))).le
    (p := fun b ξ => b.1 ≠ b.2 ∧ ∀ k i, Γ (ξ k) (b.1 i) = Γ (ξ k) (b.2 i)) fun b => Pr_imp (pow_nonneg (sub_nonneg.2 (div_le_one_of_le₀ (by exact_mod_cast dl) (by positivity))) _) fun n =>
      let ⟨i, n⟩ := Function.ne_iff.1 n; (Pr_mono _ fun _ g k => g k i).trans (D.rows sp n)
  refine (Pr_cup _ fun ω e => ?_).trans (add_le_add a (col c))
  refine (Classical.em _).symm.imp_left fun g => ?_
  push Not at g
  simp only [Sess.pass, Sess.good, h.acc, h.pred, (h.tab _).2.1, (h.tab _).2.2, funext_iff, LinearMap.compLeft_apply, Function.comp] at e
  simp only [ne_eq, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  by_cases v : ∀ k, ver (P.vw ω.2.1) (P.tr ω.2.2.2.2.2 k)
  · simp only [v, fun k => g k (v k), true_and, implies_true, and_true, LinearMap.comp_apply] at e
    by_contra u; exact e ⟨fun w => by_contra fun n => u ⟨n, w⟩, fun w k => ⟨fun i => congrArg _ (w.1 i), fun i => congrArg _ (w.2 i)⟩⟩
  · exact (e ⟨fun w => (v fun k => (w k).1).elim, fun w => (v w.2.2).elim⟩).elim
end MaskShift
#print axioms MaskShift.Rows.exact
#print axioms MaskShift.miss_distinct
#print axioms MaskShift.dist_rs

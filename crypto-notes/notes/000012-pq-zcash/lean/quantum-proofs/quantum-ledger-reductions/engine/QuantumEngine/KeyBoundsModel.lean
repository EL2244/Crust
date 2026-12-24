import QuantumEngine.KeyedBlocks
import QuantumEngine.ModelKeyMean
/-! The key bounds in the model. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical
variable {σ : Sig}
/-- Sound labels, keys of a label, valid keys, and the key held by a witness. -/
structure KeyD (M : Data σ) (Ky : Type) where
  sound : M.U → Prop
  key : M.U → Ky → Prop
  valid : M.U → Ky → Prop
  vk : ∀ u k, valid u k → key u k
  ky : M.Wit → Ky
namespace Inst
variable (I : Inst σ) {Ky : Type} [Fintype Ky] (D : KeyD I.M Ky) (Φ : FPar)
/-- The blocks, with one more event: a chain differs, or the decoder gives a witness. -/
def engK : Eng σ.Hs σ.Hs I.M.U σ.Bs I.M.Pl I.M.Vv I.M.Msg I.M.Dg σ.Bs :=
  { I.P.eng Φ I.φ with Co := fun u tb b => I.M.CoT u tb b ∨ I.M.Ex u tb b }
def keys : Keys I.M.U (Bx I.M.Pl I.M.Vv × σ.Bs) Ky where
  sound := D.sound
  key := D.key
  valid := D.valid
  vk := D.vk
  dir o := I.M.CoT o.1 o.2.1 o.2.2 ∨ I.M.CoB o.1 o.2.1 o.2.2
  ky o := D.ky (I.M.dec o.1.2.2 (fun p => I.M.col (o.2.1 p)) (I.M.msg o.1.1 o.2.2) (I.M.coin o.1.1 o.2.2))
/-- For sound labels that occur: a witness whose key is not valid gives a collision. -/
def WK : Prop := ∀ u, pj (I.M.occ u) I.φ ≠ 0 → D.sound u → ∀ b w, I.M.has u b → I.M.Rel u.2.2 u.2.1 w →
  ¬ D.valid u (D.ky w) → I.M.Coll I.M.hw (I.M.Brk u b w)
/-- Θ: sound labels with no valid key. -/
def ΘK (u : I.M.U) : Prop := D.sound u ∧ ∀ k, ¬ D.valid u k
variable {I Φ} {cm : ℕ → ℝ} {r n t lb : ℕ} (o : I.Ok cm Φ r n t lb 0)
include o
theorem Ok.engK : (I.engK Φ).Ok (fun _ => I.M.h) lb Φ.J Φ.ν Φ.ζ :=
  have e := o.ops.eng I.φ o.hyp o.fit
  ⟨e.fill, e.J, e.ζ, e.ν, e.mem, e.invH, e.invV, e.orth⟩
theorem Ok.coverK (u : I.M.U) : (I.engK Φ).Cover 0 u := fun tb e y hy => by
  refine (o.ops.cover0 o.hyp (o.sy u) e hy).trans (add_le_add (add_le_add le_rfl ?_)
    (mul_le_mul_of_nonneg_right o.η (sq_nonneg _)))
  rw [← Finset.sum_filter]
  exact pj_le_sumS _ (fun ω b => b = ω) y fun b k => ⟨b, mem_filter.2 ⟨mem_univ _, k⟩, rfl⟩
omit o in
theorem WK.co {D : KeyD I.M Ky} (w : I.WK D) (u tb b) (ne : (I.engK Φ).ψ u ≠ 0) (s : (I.keys D).sound u)
    (c : (I.engK Φ).Co u tb b) : (I.keys D).dir (u, tb, b) ∨ (I.keys D).valid u ((I.keys D).ky (u, tb, b)) := by
  rcases c with c | c
  · exact Or.inl (Or.inl c)
  · exact (Classical.em _).symm.imp_left fun v => Or.inr (w u ne s b _ c.1 c.2.1 v)
theorem Ok.enK (nv : ∀ u, I.M.valid u = ∅) : (I.engK Φ).en (fun _ => True) ≤ I.P.Gam I.φ :=
  (o.ops.en_le (Φ := Φ) _ _).trans_eq (by rw [o.ops.eT_zero _ fun u _ => nv u, add_zero])
end Inst

section keys
variable {Key Ky : Type} [Fintype Key] [Fintype Ky] [Nonempty Ky] (π : Key → ℝ) (I : Key → Inst σ)
  (D : ∀ k, KeyD (I k).M Ky) (Φ : FPar) (n lb j m m' : ℕ)
/-- Bounds on the mean advantages of the games of Fill and of the finder with Seek'. -/
structure AdvK (Cf X : ℝ) : Prop where
  fill : |∑ k, π k * (grid Φ.J lb (((I k).engK Φ).game (((I k).engK Φ).priorK ((I k).keys (D k)) n j m))).diff 1| ≤ Cf
  find : ∑ k, π k * (((I k).engK Φ).findK ((I k).keys (D k)) n j m m').pr (Eng.win ((I k).keys (D k))) 1 ≤ X
variable {π I D Φ n lb j m m'}
theorem mean_games (π : Key → ℝ) {J lb : ℕ} (g : Key → ℕ → ℕ → ℝ) {Cf : ℝ} (a : ∀ i < J, ∀ l < lb, |∑ k, π k * g k i l| ≤ Cf) :
    ∑ k, π k * ∑ i ∈ range J, ∑ l ∈ range lb, g k i l ≤ J * (lb * Cf) ∧ 0 ≤ J * (lb * Cf) := by
  have e : ∑ k, π k * ∑ i ∈ range J, ∑ l ∈ range lb, g k i l = ∑ i ∈ range J, ∑ l ∈ range lb, ∑ k, π k * g k i l := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have b1 : _ ≤ ∑ i ∈ range J, ∑ l ∈ range lb, Cf := e.le.trans (sum_le_sum fun j hj => sum_le_sum fun l hl =>
    (le_abs_self _).trans (a j (mem_range.1 hj) l (mem_range.1 hl)))
  have b2 : 0 ≤ ∑ i ∈ range J, ∑ l ∈ range lb, Cf := sum_nonneg fun j hj => sum_nonneg fun l hl =>
    (abs_nonneg _).trans (a j (mem_range.1 hj) l (mem_range.1 hl))
  simp only [sum_const, card_range, nsmul_eq_mul] at b1 b2
  exact ⟨b1, b2⟩
omit [Nonempty Ky] in
theorem AdvK.hash {Cf X : ℝ} (a : AdvK π I D Φ n lb j m m' Cf X) :
    ∑ k, π k * ((I k).engK Φ).hashK ((I k).keys (D k)) n j m m' lb Φ.J ≤ Φ.J / 2 * (lb * Cf) + 4 * X := by
  have b := mean_grid (J := Φ.J) (lb := lb) a.fill
  have c := a.find
  simp only [Eng.hashK, grid_diff, mul_add, sum_add_distrib, mul_left_comm (π _), ← mul_sum]
  linarith [b.1, b.2]
variable {cm : ℕ → ℝ} {r t : ℕ} (o : ∀ k, (I k).Ok cm Φ r n t lb 0) (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) (n0 : 0 < n)
  {B Cd Ch Cf X : ℝ} (f1 : ∀ k, (I k).P.F1 (I k).φ ≤ B) (a : AdvIn π I cm r n Cd Ch) (nv : ∀ k u, (I k).M.valid u = ∅)
  (w : ∀ k, (I k).WK (D k)) (hj : tq Ky j ^ 2 ≤ 1) (hm : 0 < m) (hm' : (Fintype.card Ky : ℝ) ≤ 2 * m' ^ 2)
  (c : AdvK π I D Φ n lb j m m' Cf X)
include o π0 π1 n0 f1 a nv w hj hm hm' c
theorem key_mean_signed {α : ℝ} (e : α = (4 * m ^ 2 - 1) / (3 * n)) (a1 : α ≤ 1 / 4) :
    (1 - Φ.ζ) * (1 - 1.1 * α) * ∑ k, π k * (I k).p ((I k).ΘK (D k))
      ≤ B + n * ∑ i ∈ range r, cm i * (Cd + i * Ch) + (Φ.J / 2 * (lb * Cf) + 4 * X) / α := by
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have a0 : 0 < α := e ▸ div_pos (by nlinarith) (by positivity)
  have k := sum_le_sum fun k (_ : k ∈ univ) => mul_le_mul_of_nonneg_left ((Eng.key_bound_signed (M := (I k).engK Φ) ((I k).keys (D k)) hj n1 (o k).wt hm
    (o k).engK hm' (fun u _ _ => (o k).coverK u) (w k).co (o k).fit.par.ζ1 (a := α) (p := (I k).p ((I k).ΘK (D k)))
    (by rw [e]; field_simp) a1 (((pj_proj _).le _).trans_eq (o k).unit) (Ops.p_le (P := (I k).P) (Φ := Φ) _ _)).trans
    (add_le_add (mul_le_mul_of_nonneg_left ((o k).enK (nv k)) a0.le) le_rfl)) (π0 k)
  simp only [mul_add, sum_add_distrib, mul_left_comm (π _), ← mul_sum] at k
  rw [← sub_le_iff_le_add', le_div_iff₀' a0]
  linarith [mul_le_mul_of_nonneg_left (gam_mean o π0 π1 n0 f1 a) a0.le, c.hash]
theorem key_mean_nokey [Unique Key] {ω0 : ℝ} (hω : n ≤ 2 * ω0 * m ^ 2) (c0 : 0 < 1 - Φ.ζ - 4 * (Φ.J / 2 * (lb * Cf) + 4 * X)) :
    (I default).b ((I default).ΘK (D default))
      ≤ max ω0 ((B + n * ∑ i ∈ range r, cm i * (Cd + i * Ch)) / (1 - Φ.ζ - 4 * (Φ.J / 2 * (lb * Cf) + 4 * X))) := by
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  have g := gam_mean o π0 π1 n0 f1 a
  have h := c.hash
  have f := c.find
  rw [Fintype.sum_unique] at π1 g h f
  rw [π1, one_mul] at g h f
  have X0 : 0 ≤ X := le_trans (Prog.ex_nonneg _ _ fun _ _ => by split_ifs <;> positivity) f
  exact (Eng.key_bound_nokey (M := (I default).engK Φ) ((I default).keys (D default)) hj n1 (o _).wt hm (o _).engK hm' (fun u _ _ => (o _).coverK u) (w _).co hω
    (by linarith [(mean_grid (J := Φ.J) (lb := lb) c.fill).2]) h c0).trans (max_le_max le_rfl
      (div_le_div_of_nonneg_right (((o _).enK (nv _)).trans g) c0.le))
end keys

end QueryEngine

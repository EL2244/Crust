import NistP.Models.P384Ifma128.Digits
import NistP.Models.Common.Regs
import NistP.Formulas.Shipped.JacScaleQuartic
import NistP.Formulas.Shipped.DblJacQuartic
import NistP.Formulas.Standard.AddJac12m4s
import NistP.Spec.ExecThm
import NistP.Spec.P384

/-!
# P-384, IFMA on 128-bit registers: what the two combs share
-/
namespace NistP.Models.P384Ifma128
open NistP.Formulas NistP.Sched

section Model
variable {F : Type*} [CommRing F]

/-- The entry `[x, ±y]` of table `m` for the signs of its teeth. -/
def look (tx ty : ℕ → ℕ → F) (u m : ℕ) (t : Sel) (l : List Sel) : List F :=
  let i := index u (t.eval u) l
  [tx m i, if t.eval u then ty m i else -ty m i]

/-- `A + 2 ^ c B` in Jacobian coordinates, from `[X, N, F]` of both. -/
def join (c : ℕ) (A B : List F) : List F :=
  add_jac_12m4s.prog.eval ((jac_scale_quartic.prog.eval A).take 3 ++
    (dbl_jac_quartic.prog.eval^[c] (jac_scale_quartic.prog.eval B)).take 3)

/-- The stored point in place of the result, for the two listed scalars. -/
def patch (l : List ℕ) (ex ey : ℕ → F) (k : ℕ) (r : List F) : List F :=
  if k = l.getD 0 0 then [ex 0, ey 0, 1] else if k = l.getD 1 0 then [ex 1, ey 1, 1] else r

end Model

theorem h₂ : (2 : P384.F) ≠ 0 := P384.two_ne_zero'

theorem h₃ : (3 : P384.F) ≠ 0 := fun e =>
  absurd ((ZMod.natCast_eq_zero_iff 3 _).1 (by exact_mod_cast e)) (by decide +kernel)

theorem patch_correct {a b k : ℕ} {ex ey : ℕ → P384.F} {r : List P384.F} {G : P384.Point}
    (hx : ∀ i < 2, IsAff ([a, b].getD i 0 • G) (ex i) (ey i))
    (h : k ∉ [a, b] → ∃ X Y Z, r = [X, Y, Z] ∧ Rep.jac (k • G) X Y Z) :
    ∃ X Y Z, patch [a, b] ex ey k r = [X, Y, Z] ∧ Rep.jac (k • G) X Y Z := by
  unfold patch
  split
  · rename_i e; exact ⟨_, _, _, rfl, _, _, e ▸ hx 0 (by decide), one_ne_zero, by ring, by ring⟩
  split
  · rename_i e; exact ⟨_, _, _, rfl, _, _, e ▸ hx 1 (by decide), one_ne_zero, by ring, by ring⟩
  · exact h (by simp_all)

theorem look_aff {T : ℕ → ℕ → P384.Point} {tx ty : ℕ → ℕ → P384.F} {u m : ℕ} {t : Sel} {l : List Sel}
    (h : ∀ i < 2 ^ l.length, IsAff (T m i) (tx m i) (ty m i)) :
    ∃ x y, look tx ty u m t l = [x, y] ∧ Rep.aff (Schedule.looked T u m t l) x y := by
  have := h _ (index_lt u (t.eval u) l)
  refine ⟨_, _, rfl, ?_⟩
  unfold Schedule.looked
  split
  · exact ⟨_, _, this, rfl, rfl⟩
  · exact ⟨_, _, this.neg, rfl, rfl⟩

theorem doublings {B : P384.Point} {X Y Z T : P384.F} (h : Rep.jac B X Y Z) (hT : T = Z ^ 4) (c : ℕ) :
    ∃ X' Y' Z' T', dbl_jac_quartic.prog.eval^[c] [X, Y, Z, T] = [X', Y', Z', T'] ∧
      Rep.jac (2 ^ c • B) X' Y' Z' ∧ T' = Z' ^ 4 := by
  induction c with
  | zero => exact ⟨_, _, _, _, rfl, by simpa using h, hT⟩
  | succ c ih =>
    obtain ⟨X', Y', Z', T', e, r, t⟩ := ih
    obtain ⟨_, _, _, _, e'⟩ := dbl_jac_quartic.shape X' Y' Z' T'
    have n0 : (2 : ℤ) • (2 ^ c • B) ≠ 0 := by
      obtain ⟨_, _, r, -⟩ := r
      rw [ne_eq, P384.zsmul_eq_zero_iff r.ne_zero]; decide +kernel
    have := dbl_jac_quartic.correct h₂ h₃ r t e' n0
    refine ⟨_, _, _, _, by rw [Function.iterate_succ_apply', e, e'], ?_, this.2⟩
    rw [pow_succ', mul_smul, ← natCast_zsmul]; exact this.1

theorem join_correct {A B : P384.Point} {xA NA FA xB NB FB : P384.F} (hA : Rep.jacN A xA NA FA)
    (hB : Rep.jacN B xB NB FB) (c : ℕ) (h : AddOk A (2 ^ c • B)) :
    ∃ X Y Z, join c [xA, NA, FA] [xB, NB, FB] = [X, Y, Z] ∧ Rep.jac (A + 2 ^ c • B) X Y Z := by
  obtain ⟨_, _, _, _, eA⟩ := jac_scale_quartic.shape xA NA FA
  obtain ⟨_, _, _, _, eB⟩ := jac_scale_quartic.shape xB NB FB
  have a := jac_scale_quartic.correct h₂ h₃ hA eA
  have b := jac_scale_quartic.correct h₂ h₃ hB eB
  obtain ⟨_, _, _, _, e, r, -⟩ := doublings b.1 b.2 c
  rw [join, eA, eB, e]
  exact (add_jac_12m4s.shape _ _ _ _ _ _).imp fun _ => Exists.imp fun _ => Exists.imp fun _ e' =>
    ⟨e', add_jac_12m4s.correct h₂ h₃ a.1 r e' h.ne h.ne_neg⟩

end NistP.Models.P384Ifma128

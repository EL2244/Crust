import GyreHelped.Engine.Statement.Shares
/-! # The points of helpers and lanes

Helper `j` stands at `j + 1` and lane `s` at `-s`. With fewer than `q` helpers and lanes together, these points are distinct,
so they form an instance of `Handoff.Points`. -/
noncomputable section
namespace GyreHelped.Engine
open Common Function

theorem natCast_inj_lt {a b : ℕ} (ha : a < q) (hb : b < q) (h : (a : Fq) = b) : a = b := by
  have := (ZMod.natCast_eq_natCast_iff' a b q).1 h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
theorem helperPt_injective {M : ℕ} (hM : M < q) : Injective (helperPt : Fin M → Fq) := fun a b h => by
  have := natCast_inj_lt (by omega) (by omega) h
  exact Fin.ext (by omega)
theorem lanePt_injective {κ : ℕ} (hκ : κ ≤ q) : Injective (lanePt : Fin κ → Fq) := fun a b h => by
  have h' : ((a.val : ℕ) : Fq) = (b.val : ℕ) := neg_inj.1 h
  exact Fin.ext (natCast_inj_lt (by omega) (by omega) h')
theorem helperPt_ne_lanePt {M κ : ℕ} (h : M + κ ≤ q) (a : Fin M) (s : Fin κ) : helperPt a ≠ lanePt s := by
  intro e
  have e' : (((a.val + 1 + s.val : ℕ)) : Fq) = 0 := by
    simp only [helperPt, lanePt] at e
    push_cast at e ⊢
    linear_combination e
  have := natCast_inj_lt (a := a.val + 1 + s.val) (b := 0) (by omega) (by unfold q; omega) (by simpa using e')
  omega
theorem Geometry.Ok.small {g : Geometry} (hg : g.Ok) : g.M + g.κ ≤ q := by
  obtain ⟨h1, h2, h3, h4⟩ := hg
  unfold Geometry.D₀ at h3
  unfold q; omega
/-- The points of a committee's helpers and lanes. -/
def Geometry.points (g : Geometry) (hg : g.Ok) : Handoff.Points g.M g.κ :=
  ⟨helperPt, lanePt, helperPt_injective (by have := hg.small; have := hg.1; omega), lanePt_injective (by have := hg.small; omega),
    helperPt_ne_lanePt hg.small⟩
end GyreHelped.Engine

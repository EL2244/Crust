import NistP.Cores.P384Ifma256.TargetSound
import NistP.Cert.Field.Cores384
import NistP.Cert.Shell.P384.EndsDefs
/-! # [k]G for P-384 with IFMA on 256 bits, with the ends that divisions take -/
namespace NistP.P384Ifma256
open Isa NistP.Arith NistP.Cores NistP.Models.P384Ifma256

/-- 1/16 and 1/4 modulo p. -/
def sixteenth : Int := (params384.p + 1) / 16
def quarter : Int := (params384.p + 1) / 4

/-- X ZZZ, Y ZZ and ZZ ZZZ over 16, from the results of `baseFlow`. -/
def homFlow (T : List (List (Int × Int))) : Flow :=
  let n := 193 + baseChain.width
  { baseFlow T with outs := [.smul sixteenth (.mul (.var n) (.var (n + 3))), .smul sixteenth (.mul (.var (n + 1)) (.var (n + 2))),
      .smul sixteenth (.mul (.var (n + 2)) (.var (n + 3)))] }

/-- X and ZZ over 4. -/
def xFlow (T : List (List (Int × Int))) : Flow :=
  let n := 193 + baseChain.width
  { baseFlow T with outs := [.smul quarter (.var n), .smul quarter (.var (n + 2))] }

theorem sixteenth_ne : ((sixteenth : Int) : P384.F) ≠ 0 := fun h => absurd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h) (by decide +kernel)
theorem quarter_ne : ((quarter : Int) : P384.F) ≠ 0 := fun h => absurd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h) (by decide +kernel)

theorem ends_eval {R : Type} [CommRing R] (val : R → ℕ) (T : List (List (Int × Int))) (x : List R) :
    ∃ X Y ZZ ZZZ : R, (baseFlow T).eval val x = [X, Y, ZZ, ZZZ] ∧
      (homFlow T).eval val x = [sixteenth * (X * ZZZ), sixteenth * (Y * ZZ), sixteenth * (ZZ * ZZZ)] ∧ (xFlow T).eval val x = [quarter * X, quarter * ZZ] :=
  ⟨_, _, _, _, rfl, rfl, rfl⟩

theorem homFlow_correct {k : ℕ} (h1 : 1 ≤ k) (hk : k < P384.n) :
    let b := (homFlow smallTables).eval ZMod.val ((baseDigits k).map (Nat.cast : ℕ → P384.F))
    Rep.hom (k • P384.G) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0) := by
  obtain ⟨X, Y, ZZ, ZZZ, e, e', -⟩ := ends_eval ZMod.val smallTables ((baseDigits k).map (Nat.cast : ℕ → P384.F))
  have h := baseFlow_correct h1 hk
  rw [e] at h; rw [e']
  obtain ⟨x, y, a, z, c, ex, ey⟩ : Rep.xyzz (k • P384.G) X Y ZZ ZZZ := h
  have z' : ZZZ ≠ 0 := fun h => z (pow_eq_zero_iff (n := 3) (by decide) |>.1 (c.trans (by rw [h]; ring)))
  show Rep.hom _ (sixteenth * (X * ZZZ)) (sixteenth * (Y * ZZ)) (sixteenth * (ZZ * ZZZ))
  exact ⟨x, y, a, mul_ne_zero sixteenth_ne (mul_ne_zero z z'), by rw [ex]; ring, by rw [ey]; ring⟩

theorem xFlow_correct {k : ℕ} (h1 : 1 ≤ k) (hk : k < P384.n) :
    let b := (xFlow smallTables).eval ZMod.val ((baseDigits k).map (Nat.cast : ℕ → P384.F))
    ∃ x y, IsAff (k • P384.G) x y ∧ b.getD 1 0 ≠ 0 ∧ b.getD 0 0 = x * b.getD 1 0 := by
  obtain ⟨X, Y, ZZ, ZZZ, e, -, e'⟩ := ends_eval ZMod.val smallTables ((baseDigits k).map (Nat.cast : ℕ → P384.F))
  have h := baseFlow_correct h1 hk
  rw [e] at h; rw [e']
  obtain ⟨x, y, a, z, -, ex, -⟩ : Rep.xyzz (k • P384.G) X Y ZZ ZZZ := h
  show ∃ x y, IsAff _ x y ∧ quarter * ZZ ≠ 0 ∧ quarter * X = x * (quarter * ZZ)
  exact ⟨x, y, a, mul_ne_zero quarter_ne z, by rw [ex]; ring⟩

end NistP.P384Ifma256

namespace NistP.Shell.P384
open Isa NistP.Arith NistP.Cores

theorem coreBaseHom {g : Fun} (h : Meets C.p (baseIn C.n fmt384) (looseOut 3 fmt384) g fun a b =>
    Rep.hom ((a.getD 0 0).val • C.G) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0)) : CoreBaseHom g := by
  intro x h1 h2
  obtain ⟨-, b⟩ := h x (baseIn_range h1 h2)
  rw [Side.res_runs [(64, 0, 6)] (by decide +kernel), Side.res_runs [(64, 0, 6), (64, 6, 6), (64, 12, 6)] (by decide +kernel)] at b
  refine ⟨loose _, loose _, loose _, ?_⟩
  rwa [List.map, List.getD_cons_zero, scalar_val C h1] at b

theorem coreX {g : Fun} (h : Meets C.p (baseIn C.n fmt384) (looseOut 2 fmt384) g fun a b =>
    ∃ x y, IsAff ((a.getD 0 0).val • C.G) x y ∧ b.getD 1 0 ≠ 0 ∧ b.getD 0 0 = x * b.getD 1 0) : CoreX g := by
  intro x h1 h2
  obtain ⟨-, b⟩ := h x (baseIn_range h1 h2)
  rw [Side.res_runs [(64, 0, 6)] (by decide +kernel), Side.res_runs [(64, 0, 6), (64, 6, 6)] (by decide +kernel)] at b
  refine ⟨loose _, loose _, ?_⟩
  rwa [List.map, List.getD_cons_zero, scalar_val C h1] at b

end NistP.Shell.P384

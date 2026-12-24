import Frm.AdWall
namespace Frm.Ad.Eng
open Skel Skel.Prog Lean.Grind
variable {K Pt L X O : Type} [CommRing K] [Mod K X] [Mod K O] {S : Sch K Pt X O} {B : BoxPar Pt X O} {φ : X → O} {μ : Dist X} {i0 : Pt}

noncomputable def zOf (φ : X → O) (x : X) (u : Hid Pt X) (l : List (Ent Pt L X O)) : Z Pt O L X O := ⟨c1 φ x, fun _ => [], u, l, fun _ => []⟩
def sh (S : Sch K Pt X O) (x : X) (u : Hid Pt X) (j : Pt) : X := u 0 j + S.ell [] j ⋆ (if 0 < S.m then x else 0)
omit [Mod K O] in
theorem share_z (x : X) (u) (l : List (Ent Pt L X O)) (j) : S.share (zOf φ x u l) 0 j = sh S x u j := by
  simp only [Sch.share, zOf, sh, Sch.cut, Cache.val, c1_0, Option.map_some, Option.getD_some]
theorem fix_z (x : X) (u : Hid Pt X) (l : List (Ent Pt L X O)) : (zOf φ x u l).fix [] (c1 φ x) = zOf φ x u l := by
  simp only [Z.fix, zOf]; congr 1; funext g; exact ite_self _
theorem re_info (x : X) (u) (G) : (realS (L := L) (keyed Pt φ μ) S B ([], (⟨fun _ => none, fun _ => [], u, [], fun _ => []⟩, x))
    (.inl (.inl (.info i0 0)))).E G = G (.inl (.inl (.pub (some (φ x)))), ([], (zOf φ x u [], x))) := by
  rw [realS_hon, engH, E_run_map]
  exact (E_read _ _ _ _).trans (by simp only [keep0, c1_0, Option.map_some, Z.fix, zOf, ite_self])

theorem ar (a b : Rat) (h1 : a ≤ 1) (h2 : b ≤ 1) : a + b + -1 ≤ a * b := by
  have := Rat.mul_nonneg (a := 1 - a) (b := 1 - b) (by grind) (by grind); grind

end Frm.Ad.Eng

import Frm.DlInst
namespace Frm.Dl
open Skel Skel.Dist
variable {Pt Pb X : Type}

/-- **The standard source** has records that are created by calls of the adversary: the key at the first give, a slot when it is drawn. -/
noncomputable def stdBorn (gen : Dist X) (pub : X → Pb) (D : X → Dist X) (mk : List Pt → Pb) (n : Nat) :
    Born (Std.stdSrc gen pub D mk n).init (Std.stdSrc gen pub D mk n).hon (Std.stdSrc gen pub D mk n).adv where
  entry (s : Std.SSt Pt X) g := match g with | 0 => some (pub s.k, s.k) | g + 1 => (s.slot g).map fun z => (mk z.1, z.2)
  val (s : Std.SSt Pt X) g := match g with | 0 => some s.k | g + 1 => (s.slot g).map (·.2)
  Live (s : Std.SSt Pt X) g := match g with | 0 => s.given ≠ [] | g + 1 => (s.slot g).isSome
  born a c := match a, c with | .give _, _ => some 0 | .new g _, .inr true => some (g + 1) | _, _ => none
  Ok _ := True
  ok0 _ _ := trivial
  okS _ _ _ _ _ := trivial
  start s g h := by obtain ⟨k, _, rfl⟩ := supp_map h; cases g <;> simp
  read s i g _ := ⟨_, rfl, fun z e => by
    cases g <;> dsimp only at e <;> split at e
    · exact ⟨e, List.ne_nil_of_mem ‹_›⟩
    · cases e
    · exact ⟨e, by obtain ⟨w, hw, _⟩ := Option.map_eq_some_iff.1 e; exact Option.isSome_iff_exists.2 ⟨w, hw⟩⟩
    · cases e⟩
  keep s a r g z h e := by
    cases a <;> dsimp only [Std.stdSrc] at h
    · rw [supp_pure h]; exact e
    · rw [supp_pure h]; exact e
    · split at h
      · obtain ⟨x, _, rfl⟩ := supp_map h; cases g; exact e; exact put_old (And.right ‹_›) _ _ e
      · rw [supp_pure h]; exact e
    · split at h <;> (rw [supp_pure h]; exact e)
  live s a r g h e := by
    cases a <;> dsimp only [Std.stdSrc] at h
    · rw [supp_pure h] at e; exact .inl e
    · rw [supp_pure h] at e ⊢; cases g; exact .inr rfl; exact .inl e
    · rename_i b W
      split at h
      · obtain ⟨x, _, rfl⟩ := supp_map h
        cases g with
        | zero => exact .inl e
        | succ g =>
          by_cases k : g = b
          · exact .inr (by rw [k])
          · exact .inl (by simpa only [put_ne _ _ k] using e)
      · rw [supp_pure h] at e; exact .inl e
    · split at h <;> (rw [supp_pure h] at e; exact .inl e)
  link s g z e := by cases g; cases e; rfl; obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 e; simp only [hw, Option.map_some]
  stay s a r g z h e := by
    cases a <;> dsimp only [Std.stdSrc] at h
    · rw [supp_pure h]; exact e
    · rw [supp_pure h]; exact e
    · split at h
      · obtain ⟨x, _, rfl⟩ := supp_map h; cases g; exact e; exact put_old (And.right ‹_›) _ _ e
      · rw [supp_pure h]; exact e
    · split at h <;> (rw [supp_pure h]; exact e)
  fixed s a r g h e := by
    cases a <;> dsimp only [Std.stdSrc] at h
    · cases e
    · cases e; rfl
    · split at h
      · obtain ⟨x, _, rfl⟩ := supp_map h; cases e; simp only [put_self, Option.map_some, Option.isSome_some]
      · rw [supp_pure h] at e; cases e
    · cases e

end Frm.Dl

import Frm.InvStd
import Frm.DlLayers
import Frm.DlInst
namespace Frm.Dl
open Skel Skel.Dist Comp Lean.Grind Frm.Lss Frm.Inv
variable {Pt Ky Pk In X O HX HY Ω Z : Type} {D : Cls Ky Pk Unit In X O HX HY} (B : Round D Ω Z) (n : Nat)

theorem box_step {s a r} (h : ((B.box (Pt := Pt) n).adv s a).Supp r) :
    r.2.2.2 = s.2.2 ∨ ∃ q t, ((D.src n).adv s.2.2 q).Supp t ∧ a = .src q ∧ r.1 = .src t.1 ∧ r.2.2.2 = t.2 := by
  change Supp (match B.own n s.2.1 s.1 a with | .inl r => _ | .inr q => _) r at h
  split at h
  · cases supp_pure h; exact .inl rfl
  · next q e =>
    obtain ⟨t, ht, rfl⟩ := supp_map h
    refine .inr ⟨q, t, ht, ?_, rfl, rfl⟩
    rcases a with (_ | _ | _ | _) | _ | _ <;> simp only [Round.own] at e <;> (try split at e) <;> cases e <;> rfl
/-- On the arithmetic black box, a record is shared at its first give or at its first hand that the box passes on. -/
noncomputable def boxBorn : Born (B.box (Pt := Pt) n).init (B.box (Pt := Pt) n).hon (B.box (Pt := Pt) n).adv where
  entry s := (clsBorn D n).entry s.2.2
  val s := (clsBorn D n).val s.2.2
  Live s := (clsBorn D n).Live s.2.2
  born a c := match a, c with | .src q, .src c => (clsBorn (Pt := Pt) D n).born q c | _, _ => none
  Ok _ := True
  ok0 _ _ := trivial
  okS _ _ _ _ _ := trivial
  start s g h := by
    obtain ⟨_, h', rfl⟩ := supp_map h; obtain ⟨k, _, h⟩ := supp_bind h'; obtain ⟨w, _, rfl⟩ := supp_map h
    cases g <;> simp [clsBorn]
  read s i g _ := ⟨_, rfl, fun z e => by
    cases g <;> dsimp only [ans] at e <;> split at e
    · exact ⟨e, List.ne_nil_of_mem ‹_›⟩
    · cases e
    · exact ⟨e, i, ‹_›⟩
    · cases e⟩
  keep s a r g z h e := by
    rcases box_step B n h with k | ⟨q, t, ht, -, -, k⟩ <;> rw [k]
    · exact e
    · exact (clsBorn D n).keep _ q t g z ht e
  live s a r g h e := by
    rcases box_step B n h with k | ⟨q, t, ht, rfl, c, k⟩ <;> rw [k] at e
    · exact .inl e
    · rw [c]; exact (clsBorn D n).live _ q t g ht e
  link s := (clsBorn D n).link s.2.2
  stay s a r g z h e := by
    rcases box_step B n h with k | ⟨q, t, ht, -, -, k⟩ <;> rw [k]
    · exact e
    · exact (clsBorn D n).stay _ q t g z ht e
  fixed s a r g _ _ := by cases g <;> rfl
/-- **Shamir shares of the key and of the outputs of the runs on the box realize the dealing on the standard source.** -/
theorem box_shared {K : Type} [CommRing K] [Mod K X] {key : X → Ky} (hk : ∀ k, key (D.kval k) = k) (hB : B.Couples) {f : Nat}
    {pt inv : Pt → K} {bad : List Pt} {cor : Pt → Bool} (h : Few f pt inv bad cor) {u : List X} (hn : u.Nodup) (hm : ∀ x, x ∈ u) (x0 : X) :
    Realizes 0 (ordinary f pt inv cor u (boxBorn B n))
      ((simO K f cor u (boxBorn B n).born).comp (((B.simu n).comp (toStd Pt Pk)).right _ _))
      ((deal (sham f pt inv bad) cor x0).on (D.stdSrc key n)) :=
  ((ordinary_realizes hn hm (boxBorn B n) h x0).trans ((box_std hk n hB).under _)).mono (le_of_eq' (Rat.add_zero 0))

end Frm.Dl

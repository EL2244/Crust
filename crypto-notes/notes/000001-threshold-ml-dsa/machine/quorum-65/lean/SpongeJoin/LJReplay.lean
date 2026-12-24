import Adaptive.JReplay
import SpongeJoin.LJBlind
/-! What depends on ML-KEM or on the pad in Adaptive/JReplay, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX Fields MM Spec Classical
variable [Kit]
variable {code : Entry → Lang.Proc} {E : Env} {pad : Tbl} {Ω : Pt → Big} {w w' : World Lang.Store} {x : Shade} {z : ZA K} {b : BK}
  {v : Nat}

/-- A command that passes the guard runs alike in both families. -/
theorem stepP_kept {O} (k : Kept code O w x) (c : Cmd XQ) (hc : ∀ p ∈ w.actor c, Honest x.W p) :
    stepP code x.W E pad w c = stepP code x.W0 E pad w c := by
  have i : World.input (σ := Lang.Store) x.W = World.input x.W0 := by rw [k.like]; rfl
  cases c with
  | make p =>
    have : (Honest x.W p ∧ w.ek p = none) = (Honest x.W0 p ∧ w.ek p = none) :=
      propext ⟨fun a => ⟨k.sub p a.1, a.2⟩, fun a => ⟨k.back p a.1 a.2, a.2⟩⟩
    simp only [stepP, this]
  | claim p ek =>
    have : (¬ Honest x.W p ∧ w.ek p = none ∧ ek.length = 1184) = (¬ Honest x.W0 p ∧ w.ek p = none ∧ ek.length = 1184) :=
      propext ⟨fun a => ⟨fun y => a.1 (k.back p y a.2.1), a.2⟩, fun a => ⟨fun y => a.1 (k.sub p y), a.2⟩⟩
    simp only [stepP, step, this]
  | start p e other a b inp coins => simp only [stepP, step, i, hc p rfl, k.sub p (hc p rfl)]
  | hear p inp => simp only [stepP, step, i]
  | _ => rfl
theorem _root_.Threshold.Moulin.Kept.stepK (k : Kept code (oracleOf Ω E pad) w x) {c : Cmd XQ} (_ : ∀ p ∈ w.actor c, Honest x.W p) {a} {s' : Shadow}
    (g : Gives Ω (stepP code x.W E pad w c) (a, w')) (e : x.s.w.procs = w.procs.map blankP) (e' : s'.w.procs = w'.procs.map blankP) :
    Kept code (oracleOf Ω E pad) w' { x with s := s', acts := (actOf x.s.w s'.w c).toList ++ x.acts } := by
  rw [actOf_shadow e e']
  clear e e'
  have own : ∀ {n : Nat} {P : Proc Lang.Store}, w.procs[n]? = some P → w.ek P.who ≠ none := fun h z => (k.bare _ z).2.2 _ (List.mem_of_getElem? h) rfl
  cases c with
  | make p =>
    rw [stepP] at g
    split at g
    · next c =>
      obtain ⟨ev, -, g⟩ := gives_map_inv g
      cases g
      refine k.next (fun q z => ⟨(upd_none z).2, if_neg (upd_none z).1⟩) (fun _ => .inl) (fun _ => .inl) fun q ⟨v, a1, a2, a3⟩ => ?_
      by_cases z : q = p
      · subst z
        rw [List.filter_eq_nil_iff.2 fun P m => by simpa using (k.bare q c.2).2.2 P m] at a3
        exact ⟨v, redo_none a1 (List.map_eq_nil_iff.1 a3), a2, a3.trans (by
          rw [List.filter_eq_nil_iff.2 fun P m => by simpa using (k.bare q c.2).2.2 P m])⟩
      · exact Again.congr ⟨v, a1, a2, a3⟩ (if_neg z) rfl rfl
    · cases g; exact k.idle _
  | xof p => cases gives_onto_inv (gives_askE Ω E pad) g; exact k.idle _
  | claim p ek =>
    cases gives_onto_inv (gives_askE Ω E pad) g
    split
    · exact k.next (fun q z => ⟨(upd_none z).2, rfl⟩) (fun _ => .inl) (fun _ => .inl) fun _ a => a
    · exact k.idle _
  | hear p inp =>
    replace g := gives_onto_inv (gives_askE Ω E pad) g
    rw [Moulin.step] at g
    split at g
    · obtain ⟨ev, -, g⟩ := gives_map_inv g
      cases g
      exact k.next (fun _ z => ⟨z, rfl⟩) (fun _ => .inl) (fun _ => .inl) fun _ a => a
    · cases g; exact k.idle _
  | copy n kg =>
    cases gives_onto_inv (gives_askE Ω E pad) g
    cases h : w.procs[n]? with
    | none => simpa [actOf, h] using k.idle s'
    | some P =>
      by_cases z : (decide (P.task.e = .keygen) == kg) = true
      · simp only [actOf, h, Option.toList_some, List.filter_cons, z, if_true, List.filter_nil, List.length_append, List.length_cons,
          List.length_nil, Nat.add_eq_left, Nat.succ_ne_zero, if_false, Option.map_some, List.cons_append, List.nil_append]
        refine k.next (fun _ z => ⟨z, rfl⟩) (fun _ => .inl) (fun Q m => (List.mem_append.1 m).imp id fun m => by rw [List.mem_singleton.1 m]; exact own h)
          fun q a => ?_
        rw [acts_cons]
        split
        · next y => subst y; exact a.copy h rfl
        · next y => exact a.congr rfl rfl (by simp [y])
      · simpa [actOf, h, z] using k.idle s'
  | call n en inp msg =>
    replace g := gives_onto_inv (gives_askE Ω E pad) g
    rw [Moulin.step] at g
    split at g
    · next P h =>
      split at g
      · next c =>
        obtain ⟨ev, g1, g⟩ := gives_map_inv g
        cases g
        simp only [actOf, if_pos c, h, Option.map_some, Option.toList_some, List.cons_append, List.nil_append]
        generalize hP : (if Call.Counts _ _ then _ else _ : Proc Lang.Store) = P'
        have sl : slim P' = (P.who, (stored ev).getD P.store) := by rw [← hP]; split <;> rfl
        have wh : P'.who = P.who := (Prod.mk.inj sl).1
        refine k.next (fun _ z => ⟨z, rfl⟩) (new_files (own h)) (fun Q m => (List.mem_or_eq_of_mem_set m).imp id fun m => by rw [m, wh]; exact own h)
          fun q a => ?_
        rw [acts_cons]
        by_cases y : P.who = q
        · rw [if_pos y]; subst y; exact a.call h rfl g1 rfl rfl rfl sl
        · rw [if_neg y]
          refine a.congr rfl ?_ ?_ <;> dsimp only
          · rw [own_files, if_neg y]; rfl
          · rw [rp_set _ _ _ h (by rw [wh]), if_neg (by simpa using y)]
      · next c => cases g; simpa only [actOf, if_neg c, Option.toList_none, List.nil_append] using k.idle s'
    · next h => cases g; simpa [actOf, h] using k.idle s'
  | start p en other i j inp coins =>
    replace g := gives_onto_inv (gives_askE Ω E pad) g
    rw [Moulin.step] at g
    split at g
    · next ek y h1 h2 =>
      split at g
      · have n : w.ek p ≠ none := by rw [h1]; nofun
        have st := fun a : Again (codeMachine code) (oracleOf Ω E pad) p w (actsOf x.acts p) => a.start (c := ⟨en, other, _, _, _⟩) h2 g
        obtain ⟨ev, -, g⟩ := gives_map_inv g
        cases g
        simp only [actOf, List.getElem?_concat_length, Option.map_some, Option.toList_some, List.cons_append, List.nil_append]
        refine k.next (fun _ z => ⟨z, rfl⟩) (new_files n) (fun Q m => (List.mem_append.1 m).imp id fun m => by rw [List.mem_singleton.1 m]; exact n)
          fun q a => ?_
        rw [acts_cons]
        by_cases z : p = q
        · rw [if_pos z]; subst z; exact st a
        · rw [if_neg z]
          refine a.congr rfl ?_ ?_ <;> dsimp only
          · exact (own_files (P := ⟨p, ⟨en, other, [], [], []⟩, [], [], ([], [])⟩) ev w.files).trans (by rw [if_neg z]; rfl)
          · simp [z]
      · cases g; simpa [actOf] using k.idle s'
    · cases g; simpa [actOf] using k.idle s'
end Threshold.Moulin.Ora

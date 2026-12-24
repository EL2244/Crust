import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyHead
import Refine.MoulinMajorityFull.Proof.BatchSpreadFrame
import Refine.MoulinMajorityFull.Proof.LocalArcsGood
import Refine.MoulinMajorityFull.Proof.ReshareSeam
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof Common
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def SidKept (H : Here G) : Prop := H.l.sid.length = 64 ∧ H.past ≠ [] ∧ H.l.sid = List.ofFn (H.reply 1).sid

omit X in
theorem learns_keyed {X : Tables} (K : Kem) (H : Here G) (x : Cut G) (l : Line) :
    Learns X (fun H1 => H1.l = H.l ∧ H1.past = H.past) (H.keyed K x) l := by
  unfold Here.keyed
  dsimp only
  repeat' first
    | exact learns_pure ⟨rfl, rfl⟩
    | refine (learns_of (P := fun _ => True) fun _ => trivial).bind fun _ _ _ => ?_
    | split

omit X in
theorem learns_tail_frame {X : Tables} (K : Kem) (y : Landing G) (H : Here G) (l : Line) :
    Learns X (fun w => w.2.l.sid = H.l.sid ∧ w.2.past = y.r :: H.past ∧ w.2.l.n = H.l.n) ((Here.takeTail K y).run H) l := by
  rw [takeTail_rest]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, lift, StateT.run_lift]
  refine Learns.bind (Q := fun a => a.1.l = H.l ∧ a.1.past = H.past ∧ a.2 = H) ?_ fun a l' hq => ?_
  · split
    · refine (learns_keyed K H y.x l).bind fun H1 _ a => learns_pure ⟨a.1, a.2, rfl⟩
    · exact learns_pure ⟨rfl, rfl, rfl⟩
  · obtain ⟨H1, S⟩ := a
    obtain ⟨e1, e2, e3⟩ := hq
    simp only at e1 e2 e3
    subst e3
    unfold tailRest
    simp only [StateT.run_bind, lift, StateT.run_lift, StateT.run_set, StateT.run_pure, pure_bind]
    refine (learns_of (P := fun _ => True) fun _ => trivial).bind fun _ _ _ => ?_
    refine (learns_of (P := fun _ => True) fun _ => trivial).bind fun _ _ _ => ?_
    refine (learns_of (P := fun _ => True) fun _ => trivial).bind fun _ _ _ => ?_
    exact learns_pure ⟨by simp [e1], by simp [e2], by simp [e1]⟩

omit X in
theorem reply1_cons (H : Here G) (r : Broadcast G) (hp : H.past ≠ []) :
    ({ H with past := r :: H.past } : Here G).reply 1 = H.reply 1 := by
  unfold Here.reply
  simp only [List.reverse_cons]
  have : 0 < H.past.reverse.length := by simpa [List.length_pos_iff] using hp
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left this]

theorem learns_sid_send (K : Kem) {H : Here G} (hn : H.l.n ≠ 0) (hR : SidKept H) (b : Message G) (echo lists spread step)
    (l : Line) :
    Learns X.toTables (fun v => ∀ r, v.1 = .done r → SidKept v.2 ∧ v.2.l.n = H.l.n + 1)
      (((partyRole K).oneRound b echo lists spread step).run H) l := by
  unfold Role.oneRound
  simp only [StateT.run_bind]
  refine Learns.bind (Q := fun v => ∀ y, v.1 = .done y → Kept H v.2 ∧ v.2.l.n = H.l.n + 1 ∧ v.2.past = H.past) ?_ ?_
  · intro _ v l' he y e
    obtain ⟨w, H'⟩ := v
    simp only at e
    subst e
    obtain ⟨hk, hn', -⟩ := sendHead_kept X.toTables b echo lists spread step H H' y l l' hn he
    exact ⟨hk, hn', (sendHead_keeps X.toTables b echo lists spread step H H' y l l' he).2.2.2⟩
  · rintro ⟨y | m, H'⟩ l' a
    · obtain ⟨hk, hn', hp⟩ := a y rfl
      simp only [partyRole, map_eq_pure_bind]
      refine (learns_tail_frame K y H' l').bind fun w _ ⟨e1, e2, e3⟩ => learns_pure fun r _ => ?_
      refine ⟨⟨by rw [e1, hk.sid]; exact hR.1, by rw [e2]; exact List.cons_ne_nil _ _, ?_⟩, by rw [e3, hn']⟩
      have er : w.2.reply 1 = H.reply 1 := by
        unfold Here.reply; rw [e2, ← hp]
        exact reply1_cons H' y.r (by rw [hp]; exact hR.2.1)
      rw [er, e1, hk.sid]; exact hR.2.2
    · exact learns_pure nofun

omit X in
theorem learns_halt {X : Tables} {α : Type} {P : α → Prop} (e : Halt) (l : Line) : Learns X P (halt e) l := by
  intro _ v l' he
  simp [halt] at he
  rw [exec_pure] at he
  simp at he

omit X in
theorem learns_takeHead_frame {X : Tables} (common private' : Bytes) (S : Here G) (l : Line) :
    Learns X (fun v => v.1.r.sid = (fun k => v.2.l.sid.getD k 0) ∧ v.2.past = S.past)
      ((Here.takeHead common private').run S) l := by
  unfold Here.takeHead
  simp only [StateT.run_bind, StateT.run_get, pure_bind, lift, StateT.run_lift]
  repeat' first
    | exact learns_pure ⟨rfl, rfl⟩
    | exact learns_halt _ _
    | refine (learns_of (P := fun _ => True) fun _ => trivial).bind fun _ _ _ => ?_
    | split

omit X in
omit X in
theorem learns_lift_state {X : Tables} {α : Type} (p : Prg α) (S : Here G) (l : Line) :
    Learns X (fun a => a.2 = S) ((lift p : Run G α).run S) l := by
  simp only [lift, StateT.run_lift]
  exact (learns_of (P := fun _ => True) fun _ => trivial).bind fun _ _ _ => learns_pure rfl

omit X in
theorem learns_ended {X : Tables} {α : Type} {P : α × Here G → Prop} (lock : Bool) (S : Here G) (l : Line) :
    Learns X P ((Here.ended lock : Run G α).run S) l := by
  unfold Here.ended
  simp only [StateT.run_bind, StateT.run_get, pure_bind, lift, StateT.run_lift]
  split_ifs
  · exact (learns_of (P := fun _ => True) fun _ => trivial).bind fun _ _ _ => by
      simp only [StateT.run_lift]; exact (learns_halt (P := fun _ => False) _ _).bind fun _ _ h => h.elim
  · exact (learns_halt (P := fun _ => False) _ _).bind fun _ _ h => h.elim

omit X in
theorem learns_sendHead_frame {X : Tables} (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step)
    (H : Here G) (l : Line) :
    Learns X (fun v => ∀ y, v.1 = .done y → y.r.sid = (fun k => v.2.l.sid.getD k 0) ∧ v.2.past = H.past)
      ((Here.sendHead b echo lists spread step).run H) l := by
  unfold Here.sendHead
  simp only [StateT.run_bind, StateT.run_get, pure_bind, lift, StateT.run_lift, StateT.run_set]
  refine (learns_of (P := fun _ => True) fun _ => trivial).bind fun _ _ _ => ?_
  split
  · exact learns_pure fun y h => nomatch h
  · simp only [StateT.run_bind, StateT.run_lift, lift]
    refine (learns_lift_state _ _ _).bind fun got _ hg => ?_
    split
    · exact learns_ended _ _ _
    · rw [StateT.run_map, map_eq_pure_bind]
      refine (learns_takeHead_frame _ _ _ _).bind fun w _ hw => learns_pure fun y hy => ?_
      simp only [Prod.map] at hy
      cases hy
      exact ⟨hw.1, by rw [hw.2, hg]; rfl⟩

theorem sidKept_of {H : Here G} (hlen : H.l.sid.length = 64) (hp : H.past ≠ [])
    (hr : (H.reply 1).sid = fun k : Fin 64 => H.l.sid.getD k.val 0) : SidKept H := by
  refine ⟨hlen, hp, ?_⟩
  rw [hr]
  apply List.ext_getElem
  · simp [hlen]
  · intro k h1 h2
    rw [List.getElem_ofFn]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]

theorem learns_sid_first (K : Kem) (d : Duty G) {H : Here G} (h0 : H.l.n = 0) (hp : H.past = []) (b : Message G)
    (echo lists spread step) (l : Line) :
    Learns X.toTables (fun v => ∀ r, v.1 = .done r → v.2.past ≠ [] ∧ (v.2.reply 1).sid = (fun k => v.2.l.sid.getD k 0) ∧
      v.2.l.n = 1) ((setup K d *> Here.send K b echo lists spread step).run H) l := by
  rw [seqRight_eq_bind, StateT.run_bind, setup_normal]
  simp only [LawfulMonad.bind_assoc, pure_bind]
  refine (learns_of (P := fun _ => True) fun _ => trivial).bind fun v l1 _ => ?_
  have hs0 : (setupState d H v).l.n = 0 := h0
  have hsp : (setupState d H v).past = [] := hp
  simp only [Here.send, Role.oneRound, partyRole, StateT.run_bind]
  refine Learns.bind (Q := fun w => ∀ y, w.1 = .done y → y.r.sid = (fun k => w.2.l.sid.getD k 0) ∧ w.2.past = [] ∧
    w.2.l.n = 1) ?_ ?_
  · intro hg w l' he y e
    refine ⟨((learns_sendHead_frame b echo lists spread step _ l1) hg w l' he y e).1,
      by rw [((learns_sendHead_frame b echo lists spread step _ l1) hg w l' he y e).2, hsp], ?_⟩
    obtain ⟨w1, H'⟩ := w
    simp only at e
    subst e
    rw [(sendHead_n X.toTables b echo lists spread step _ H' y l1 l' he).2, hs0]
  · rintro ⟨y | m, H'⟩ l' a
    · obtain ⟨hr, hp', hn⟩ := a y rfl
      simp only [map_eq_pure_bind]
      refine (learns_tail_frame K y H' l').bind fun w _ ⟨e1, e2, e3⟩ => learns_pure fun r _ => ?_
      refine ⟨by rw [e2]; exact List.cons_ne_nil _ _, ?_, by rw [e3, hn]⟩
      unfold Here.reply
      rw [e2, hp', e1]
      simpa using hr
    · exact learns_pure nofun

theorem learns_sid_early (K : Kem) {β : Type} (e : PreCommit G β) {H : Here G} (hn : H.l.n ≠ 0) (hR : SidKept H) (l : Line) :
    Learns X.toTables (fun v => ∀ b, v.1 = .done b → SidKept v.2 ∧ v.2.l.n ≠ 0) ((earlyP (partyRole K) e).run H) l := by
  induction e generalizing H l with
  | done b => exact learns_pure fun _ _ => ⟨hR, hn⟩
  | fail =>
    intro _ v l' he
    simp [earlyP, StateT.run_lift, halt] at he
    rw [exec_pure] at he
    simp at he
  | ask x _ _ => exact nomatch x
  | send s k ih =>
    simp only [earlyP, StateT.run_bind, StateT.run_get, pure_bind]
    refine (learns_sid_send K hn hR _ _ _ _ _ l).bind fun v l' a => ?_
    obtain ⟨w, H'⟩ := v
    rcases w with ⟨r, lst⟩ | m
    · obtain ⟨hR', hn'⟩ := a _ rfl
      simp only [partyRole, StateT.run_bind, StateT.run_pure, pure_bind]
      exact ih r lst (by omega) hR' l'
    · exact learns_pure fun _ h => nomatch h

end Refine.MoulinMajorityFull

import MoulinHelped.Adaptive.Proof.WrapPassDefs
import MoulinHelped.Adaptive.Static.Proof.Packed.UpAfter
/-! # A pass of the commit point: the entry -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}
variable {z : Stand G} {c : ℕ} {r : Broadcast G} {p : Private G} {a : PrepRun G} {κ : PrepResult G} {I : SessionId G}
  {w' : World G} {slots : List ℕ} {h : Held G}

theorem Passing.mem (P : Passing z c r p a κ I) : (marked z.w c (passed z.fallen a r p κ) I).runs[c]? = some (passed z.fallen a r p κ) :=
  List.getElem?_set_self (List.getElem?_eq_some_iff.1 P.run).1
theorem Passing.sid' (P : Passing z c r p a κ I) : (passed z.fallen a r p κ).transcript.sid = some I :=
  (@Transcript.rid_cons (Bad.of z.fallen) G r _ _ (List.ne_nil_of_length_pos (by have := P.long; omega))).trans P.sid
theorem task_of_sid {d : Transcript G} (e : d.sid = some I) : I.1 = d.task := by
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; rfl
/-- The transcript after the commit point, with another last reply. -/
theorem after_rehead {d d' : Transcript G} (ht : d'.task = d.task) (hl : d'.past.tail = d.past) (hn : d'.past ≠ [])
    (long : d.task.slots ≠ 0 → 7 ≤ d.past.length) :
    (⟨d'.afterCommit.task, r :: d'.afterCommit.past.tail⟩ : Transcript G) = (⟨d.task, r :: d.past⟩ : Transcript G).afterCommit := by
  let _ := Bad.of (G := G) ∅
  obtain ⟨t', _ | ⟨r', l⟩⟩ := d'
  · exact absurd rfl hn
  obtain ⟨t, l'⟩ := d
  obtain rfl : t' = t := ht
  obtain rfl : l = l' := hl
  rw [Transcript.after_cons (d := ⟨t', l⟩) long, Transcript.after_cons (d := ⟨t', l⟩) long]
  rfl
/-- An entry of the buffer from session I is that of the passing run but for its party, its points and its last reply. -/
theorem slot_match (fit : G.Fit) (P : Passing z c r p a κ I) (N : Near C z.fallen (marked z.w c (passed z.fallen a r p κ) I) w' slots)
    {i c' : ℕ} {b b' : PrepRun G} {κ' I'} (T : Slot C (marked z.w c (passed z.fallen a r p κ) I) w' h i c' b b' κ' I')
    (hb : b.transcript.sid = some I) : κ' = κ ∧ I' = I ∧ b'.party = b.party ∧ b'.transcript.task = a.transcript.task ∧
      (⟨b'.transcript.afterCommit.task, r :: b'.transcript.afterCommit.past.tail⟩ : Transcript G) = (passed z.fallen a r p κ).transcript.afterCommit := by
  let _ := Bad.of z.fallen
  have E := N.like T.run.1 T.run.2.1 T.run.2.2
  obtain rfl : I' = I := Option.some.inj (T.kept.2.symm.trans (E.2.2.1.trans hb))
  obtain ⟨m, hm, kept, sid, tail⟩ := T.mate
  have ok := P.after.toTidy.ok fit
  have ha := List.mem_of_getElem? P.mem
  obtain ⟨e1, -, e3⟩ := P.after.tidy.same_pass ok ha rfl hm kept (sid.trans P.sid'.symm)
  obtain ⟨n, -, f⟩ := Fallen.fine_of_mem P.after.tidy ha
  have long := (Fallen.kept_long ok f rfl).2.2
  have ht : b'.transcript.task = a.transcript.task := (task_of_sid T.kept.2).symm.trans (task_of_sid P.sid)
  refine ⟨e1, rfl, E.1, ht, after_rehead ht (tail.symm.trans e3) (Transcript.rid_isSome.1 (by rw [T.kept.2]; rfl)) fun hk => ?_⟩
  have : 18 ≤ a.transcript.past.length + 1 := long hk
  omega
theorem Passing.listed (P : Passing z c r p a κ I) : I ∈ (marked z.w c (passed z.fallen a r p κ) I).committed.map (·.1) :=
  ((@World.TidyF.passed G (Bad.of z.fallen) _ _ P.after.tidy).2 I).2 ⟨_, List.mem_of_getElem? P.mem, P.sid', rfl⟩
theorem Home.grow {L L' : List (Task G)} {no t j} (H : Home L no t j) : Home (L ++ L') no t j := by
  obtain ⟨t', e, u⟩ := H
  exact ⟨t', by rw [Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e, u⟩
theorem homes_marked {w : World G} {s : State G} (H : Homes (tasks w) s) : Homes (tasks (marked w c a I)) s := by
  intro b hb
  unfold tasks marked
  dsimp only
  split_ifs
  · exact H b hb
  · rw [List.map_append]; exact (H b hb).grow
theorem Passing.keeper (fit : G.Fit) (P : Passing z c r p a κ I) : a.party ∈ a.transcript.task.holders ∪ a.transcript.task.receivers :=
  @World.TidyF.keeper G (Bad.of z.fallen) _ _ (passed z.fallen a r p κ) κ (P.after.toTidy.ok fit) P.after.tidy (List.mem_of_getElem? P.mem) rfl
theorem Passing.home (fit : G.Fit) (P : Passing z c r p a κ I) : let w₃ := marked z.w c (passed z.fallen a r p κ) I
    Home (tasks w₃) ((w₃.committed.map (·.1)).idxOf I) (passed z.fallen a r p κ).transcript.afterCommit.task a.party := by
  intro w₃
  let _ := Bad.of z.fallen
  have e : (tasks w₃)[(w₃.committed.map (·.1)).idxOf I]? = some I.1 := by
    rw [show tasks w₃ = (w₃.committed.map (·.1)).map (·.1) from (List.map_map ..).symm, List.getElem?_map, List.getElem?_idxOf P.listed]; rfl
  refine ⟨I.1, e, by rw [Transcript.after_t, task_of_sid P.sid]; rfl, fun hn => ?_⟩
  rw [Transcript.after_t, Task.after_new] at hn
  rw [Transcript.after_t, Task.after_home]
  have k := P.keeper fit
  rw [show a.transcript.task.receivers = ∅ from hn, union_empty] at k
  exact (P.sane.tidy.runs c a P.run).task.1.1 (Task.holders_subset _ k)
theorem pass_enter (S : Set K g C) (s : z.fallen ⊆ C) (P : Passing z c r p a κ I) {t : τ} (inv : K.Inv t)
    (R : Ready C z.fallen (marked z.w c (passed z.fallen a r p κ) I) w' slots h c (passed z.fallen a r p κ))
    (far : Far K C z.s z.links z.opened h) (homes : Homes (tasks z.w) z.s) (lost : h.lost = false) {i : ℕ}
    (hi : i = if a.party ∉ C then slots.idxOf c else
      slots.findIdx fun n => (z.w.runs.set c (passed z.fallen a r p κ))[n]?.bind (·.transcript.sid) = some I) :
    let a₂ := passed z.fallen a r p κ; let w₃ := marked z.w c a₂ I
    Pair (fun l y => y.1.1 = l.1 ∧ Good K C ({ z with w := w₃, s := l.2.1 }, l.2.2) ⟨{ veil C z with w := veilW C w₃, s := y.1.2 }, slots⟩ y.2)
      ((K.live g C z.fallen).enter (@World.entryAt (Bad.of z.fallen) G w₃ I a₂ κ) (z.s, t))
      (lawWith (K.static g C) (enterB g C (veilS C z.s) (@World.entryAt (Bad.of z.fallen) G (veilW C w₃) I (veilP C a₂) κ) i r) (w', h, t)) := by
  intro a₂ w₃
  have hp : a₂.party = a.party := rfl
  have cm : w'.committed = w₃.committed := R.near.committed
  refine (enter_pair S (L := tasks w₃) (opened := z.opened) far (homes_marked homes) (P.home S.fit) inv ?_ (fun hC => ?_) (fun hC => ?_)
    (fun hC => ?_)).mono ?_
  · simp only [World.entryAt, veilP_party, veilP_transcript]; rfl
  · rw [veilP_in (a := a₂) hC]
    simp only [World.entryAt]
    rw [show @World.own (Bad.of z.fallen) G (veilW C w₃) a₂ = _ from own_veil (a := a₂) hC]; rfl
  · obtain ⟨m, free, own⟩ := R.mine hC
    rw [if_pos (show a.party ∉ C from hC)] at hi
    subst hi
    obtain ⟨b, b', κ', I', T⟩ := R.buffer.slot _ c (List.getElem?_idxOf m)
    obtain rfl : b = a₂ := Option.some.inj (T.run.1.symm.trans P.mem)
    obtain ⟨rfl, rfl, e1, e2, e3⟩ := slot_match S.fit P R.near T P.sid'
    refine ⟨free, _, T.entry, ?_⟩
    have o : @World.own (Bad.of C) G w' b' = @World.own (Bad.of z.fallen) G w₃ a₂ := own b' T.run.2.1
    simp only [Entry.rehead, World.entryAt, e3, o, cm, e1, e2]
    rfl
  · rw [if_neg (not_not.2 (show a.party ∈ C from hC))] at hi
    refine ⟨?_, ?_⟩
    · let _ := Bad.of z.fallen
      show a.party ∈ a₂.transcript.afterCommit.task.parties ∪ a₂.transcript.afterCommit.task.receivers
      rw [Transcript.after_t, Task.after_old, Task.after_new]; exact (P.keeper S.fit :)
    obtain ⟨n, hn, hI⟩ := R.buffer.cover I P.listed
    have lt : i < slots.length := hi ▸ List.findIdx_lt_length_of_exists ⟨n, hn, decide_eq_true hI⟩
    have hI' : w₃.runs[slots[i]]?.bind (·.transcript.sid) = some I := by
      subst hi; exact of_decide_eq_true (List.findIdx_getElem (w := lt))
    obtain ⟨b, b', κ', I', T⟩ := R.buffer.slot i _ (List.getElem?_eq_getElem lt)
    rw [T.run.1] at hI'
    obtain ⟨rfl, rfl, -, -, e3⟩ := slot_match S.fit P R.near T hI'
    refine ⟨_, T.entry, ?_⟩
    simp only [Entry.rehead, trim_transcript, trim_runNo, trim_keyNo, trim_revealed, World.entryAt, e3, cm]
    rfl
  · rintro l y ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
    obtain ⟨⟨ρ, s'⟩, w'', h', t'⟩ := y
    cases e1; cases e2
    dsimp only at e3 e5 e7 e8 e9
    refine ⟨rfl, rfl, ⟨e3, e4⟩, ⟨⟨⟨P.after.nodup, P.after.bears, P.after.tidy, P.after.idle⟩, P.after.seen⟩, s⟩, R.near, ⟨⟨?_, R.buffer.len.2.1, ?_⟩, ?_, R.buffer.cover⟩,
      e5, e6, e8.trans lost⟩
    · exact (congrArg List.length e7).trans R.buffer.len.1
    · intro n hn
      rw [e9] at hn
      split_ifs at hn with hC
      · exact R.buffer.len.2.2 n hn
      · rcases List.mem_cons.1 hn with rfl | hn
        · rw [hi, if_pos (show a.party ∉ C from hC)]; exact List.idxOf_lt_length_of_mem (R.mine hC).1
        · exact R.buffer.len.2.2 n hn
    · intro n c' hn
      obtain ⟨b, b', κ', I', T⟩ := R.buffer.slot n c' hn
      refine ⟨b, b', κ', I', T.run, T.kept, e7 ▸ T.entry, fun u => ?_, T.mate⟩
      rw [e9] at u
      split_ifs at u with hC
      · exact T.used u
      · rcases List.mem_cons.1 u with rfl | u
        · rw [hi, if_pos (show a.party ∉ C from hC), List.getElem?_idxOf (R.mine hC).1] at hn
          cases hn
          obtain rfl : b = a₂ := Option.some.inj (T.run.1.symm.trans P.mem)
          rfl
        · exact T.used u
end MoulinHelped.Adaptive.Wrap

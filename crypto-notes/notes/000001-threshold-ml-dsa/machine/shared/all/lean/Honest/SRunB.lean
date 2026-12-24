import Honest.SRunA
/-! The tests of a process on the reply of the coordinator. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section
variable {o : Ops} {U : Setup} {C : Crew}
theorem lookup_map {β : Type} (g : Place → β) {j : Place} : ∀ {l : List Place}, j ∈ l → (l.map fun a => (a, g a)).lookup j = some (g j)
  | a :: l, h => by
    by_cases e : j = a
    · subst e; simp
    · have : (j == a) = false := by simp [e]
      rw [List.map_cons, List.lookup_cons, this]
      exact lookup_map g ((List.mem_cons.1 h).resolve_left e)
variable (o U C) in
/-- The blocks on which reply r is taken. -/
def Crew.omAt (r : Nat) (j : Place) : Om := if (C.hd.kind = .batch ∨ (C.hd.kind = .keygen ∧ r = 21)) then C.blocks o U j else zeroOm
theorem omAt_s (g : C.Good o U) {j : Place} (hj : j ∈ (U.par C.hd).places) (r : Nat) :
    (view (alone (U.par C.hd) j).C (C.omAt o U r j) j (C.join o U j)).s = (vw (C.om o U) j).s := by
  unfold Crew.omAt
  split
  · rw [view_eq g hj]
  · exact view_s g hj rfl rfl
theorem send_eq (g : C.Good o U) {j : Place} (hj : j ∈ (U.par C.hd).places) (r : Nat) (key : Vec) (tr : List Reply) :
    (U.par C.hd).send (view (alone (U.par C.hd) j).C (C.omAt o U r j) j (C.join o U j)) key j tr = (U.par C.hd).send (vw (C.om o U) j) key j tr := by
  by_cases b : C.hd.kind = .batch
  · unfold Crew.omAt; rw [if_pos (.inl b), view_eq g hj]
  · exact send_blk g.sound.1.1 (omAt_s g hj r) key j (.inl b)
theorem ents_eq (r : Nat) (i : Place) : (C.comAt o U r).ents i =
    match (U.par C.hd).lst r with | some L => if i ∈ L.snd then (C.msg o U r i).ent else .nil | none => .nil := com_ents ..

variable (g : C.Good o U) {r : Nat} (hr : r < inner (U.par C.hd)) (f : Follows o U C r) {j : Place} (hj : Hears (U.par C.hd) (r + 2) j)
include hr f
theorem out_parts : let c := comOut o U C.hd C.salt (r + 1 + 1) (session o U C (r + 1)).rs (C.texts o U r)
    c.sum = (C.comAt o U r).sum ∧ c.ents = (C.comAt o U r).ents ∧
      c.word = if (U.par C.hd).pk ∧ r = 1 then .salt (C.salt 1) else (C.comAt o U r).word := by
  unfold comOut
  rw [comIn_eq hr f]
  by_cases h : (U.par C.hd).pk ∧ r = 1
  · rw [if_pos ⟨hr, h.1, h.2⟩, if_pos h]; exact ⟨rfl, rfl, rfl⟩
  · rw [if_neg (fun n => h ⟨n.2.1, n.2.2⟩), if_neg h]; exact ⟨rfl, rfl, rfl⟩
include g
/-- The Word as sent, and as kept. -/
theorem word_facts (P : SP) (hd : P.hd = C.hd) : let w := if (U.par C.hd).pk ∧ r = 1 then Word.salt (C.salt 1) else (C.comAt o U r).word
    Word.outer w = true ∧ innerWord o (U.par C.hd) P (C.rid o U) r w = (C.comAt o U r).word ∧
      (C.hd.kind = .batch → r = 0 → w = .salt (C.salt 0)) ∧ (C.hd.kind ≠ .batch → w = .none) := by
  have ok := g.sound.1.1
  intro w
  by_cases h : (U.par C.hd).pk ∧ r = 1
  · have e : w = .salt (C.salt 1) := if_pos h
    have b : P.hd.kind = .batch := by rw [hd]; exact h.1.1
    refine ⟨by rw [e]; rfl, ?_, fun _ z => by omega, fun n => absurd h.1.1 n⟩
    rw [e, comAt_wd h.1 (by omega)]
    obtain ⟨-, rfl⟩ := h
    simp only [Spec.innerWord, b, and_self, if_true]; rfl
  · have e : w = (C.comAt o U r).word := if_neg h
    have nb : C.hd.kind ≠ .batch → (C.comAt o U r).word = .none := fun n => com_word _ _ _ _ _ (fun p => n p.1) r
    have z : C.hd.kind = .batch → r = 0 → (C.comAt o U r).word = .salt (C.salt 0) := fun b z => by
      rw [comAt_wd (pk_of ok b) (by omega), z]; rfl
    refine ⟨?_, ?_, fun b y => e.trans (z b y), fun n => e.trans (nb n)⟩
    all_goals rw [e]
    all_goals rcases comAt_word (o := o) (U := U) (C := C) r with a | ⟨v, a⟩ | ⟨v, a⟩ | ⟨p, a⟩
    any_goals (rw [a]; rfl)
    all_goals have y : r = 0 := by have : r ≠ 1 := fun q => h ⟨p, q⟩; omega
    all_goals rw [z p.1 y]
    · rfl
    · simp only [Spec.innerWord, y, Nat.zero_ne_one, and_false, if_false]
include hj
/-- The tags of all senders pass. -/
theorem checks_eq : runChecks o (U.par C.hd) ((session o U C (r + 1)).P j) r (C.got o U (r + 1) (C.texts o U r) j).1 = okAt (U.par C.hd) r j := by
  have ok := g.sound.1.1
  have hi := hears_iff ok hr
  have sj := (f.step.partySlot j hj.1).1
  have ents : (C.got o U (r + 1) (C.texts o U r) j).1.x.com.ents = (C.comAt o U r).ents := (out_parts hr f).2.1
  have tags : ∀ i, (C.got o U (r + 1) (C.texts o U r) j).1.tags i = (C.texts o U r i).tag j := fun i => if_pos hj
  funext i
  unfold Spec.runChecks okAt
  cases e : (U.par C.hd).lst r with
  | none => rfl
  | some L =>
    obtain ⟨nm, snd, rcv, len⟩ := L
    cases nm with
    | none => rfl
    | some nm =>
      simp only [sj.me]
      by_cases a : j ∈ rcv
      · simp only [a, if_true, true_and, Spec.checks, sj.me]
        refine decide_eq_decide.2 ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
        have si : Sends (U.par C.hd) r i := snd_sends ok hr e h.1
        have st := (f.step.partySlot i ((hi i).1.2 si)).1
        have mem : j ∈ (runForm (U.par C.hd) r i).to := by
          simp only [runForm, e, h.1, if_true, List.mem_filter, a, true_and, decide_eq_true_eq]; exact fun q => h.2 q.symm
        rw [tags, ents, ents_eq, e]
        simp only [h.1, if_true, Text.tag, Crew.text, si, not_true_eq_false, if_false, e, Spec.mkTags, List.map_map, st.me]
        rw [show ((fun x : Tn × Place × Vec => (x.2.1, tag o ((session o U C (r + 1)).P i) ((session o U C (r + 1)).P i).th x.1 i x.2.1 x.2.1 x.2.2)) ∘
          fun k => (nm, k, (C.msg o U r i).ent)) = fun k => (k, tag o ((session o U C (r + 1)).P i) ((session o U C (r + 1)).P i).th nm i k k
          (C.msg o U r i).ent) from rfl, lookup_map _ mem, Option.getD_some, st.th, sj.th]
        exact tag_symm g si.1 ((hi j).2.1 hj).1 (fun q => h.2 q.symm) st sj _ _ _
      · simp only [a, if_false, false_and, decide_false]
omit hj in
theorem clean_ok : Clean ((((U.par C.hd).lst r).map (·.snd)).getD []) (C.comAt o U r) := fun i h => by
  rw [ents_eq]
  cases e : (U.par C.hd).lst r with
  | none => rfl
  | some L => rw [e] at h; exact if_neg h
omit g hr f in
theorem no_false (tags : List Tag) (J : Join) (tr : List Reply) (hl : tr.length = r) :
    (alone (U.par C.hd) j).falseTags tags J j tr (C.repAt o U r j) = [] := by
  have okk : (C.repAt o U r j).prv.ok = okAt (U.par C.hd) r j := by
    show okAt _ ((C.play o U (r + 1)).h.length - 1) j = _
    rw [play_hlen]; rfl
  unfold Par.falseTags
  rw [SR.alone_lst, hl]
  split
  · next nm snd rcv len e =>
    split
    · next a =>
      refine List.filter_eq_nil_iff.2 fun i hi => ?_
      simp only [decide_eq_true_eq, not_and, Classical.not_not]
      intro ne
      rw [SR.alone_valid _ _ _ _ _ ne, okk]
      simp only [okAt, e, a, hi, true_and, decide_eq_true_eq]; exact ne
    · rfl
  · rfl
end
end Threshold.Moulin.Hon

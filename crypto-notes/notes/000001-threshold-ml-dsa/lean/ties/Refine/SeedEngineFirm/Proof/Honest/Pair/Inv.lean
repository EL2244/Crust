import Refine.SeedEngineFirm.Proof.Honest.Pair.Ranks
/-! # What a party and the coordinator share, and that no step names the party -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Pair
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Codes
open Safe (Good now_eq)
open Refine.SeedEngineFirm.Desk (naming shownAt partAt)
open Refine.SeedEngineFirm.Proof.Desk (keptOf bodyOf after tailsOf labelOf firstOf)
variable {x : Member} {P : Plan} {D D' : Desk} {m : List Bytes} {r v : ℕ} {out : Bytes}

/-! ## The invariant -/
/-- The public vector of a note of the lock is not given, and belongs to this place alone. -/
def OwnNotes (P : Plan) : Prop := ∀ p ∈ locks P, ∀ u ∈ (step P p).public,
  (shown P u.val).given = false ∧ ∀ p' < P.steps.val.length, (step P p').public = some u → p' = p
theorem own_notes (h : FirmOk P) : OwnNotes P := fun p hp => by
  cases r : P.run
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have L := (h.batch r).locks.1
    exact h.fresh _ ((List.forall₂_iff_get.1 L).2 i hi (L.length_eq ▸ hi)).1.1
  · simp [(h.online r).unlinked.2.2.2.2.1] at hp
/-- The digests at the desk. Both stand before step r on the same digests. -/
def seen (D : Desk) : List Bytes := if D.views = [] then [D.g] else D.views
def Even (x : Member) (D : Desk) (r : ℕ) : Prop := (∀ n ∈ D.next, n = r) ∧ D.g = x.g ∧ seen D = x.views
/-- The desk holds the commit of the party to this entry. -/
def Bound (x : Member) (D : Desk) (label view : Bytes) (rings : List Batch.Ring) (entry : Bytes) : Prop :=
  D.commits.length = (ranks x.plan).length ∧ D.commits[rank x]! = commitOf label view x.me entry ∧ entryOf rings entry ≠ none
def lockAt (x : Member) : ℕ := (locks x.plan)[rank x]!
def note (x : Member) : Vec := bitsOf 512 (number (lockOf x.rid x.me (x.secret (2 ^ 16))))
/-- Both hold the same notes, and the desk has the note of the party after round 1. -/
def Notes (x : Member) (D : Desk) : Prop := x.plan.run = false →
  (∀ p ∈ locks x.plan, ∀ u ∈ (step x.plan p).public, x.mem.publics u.val = D.publics u.val) ∧
    (1 ≤ x.done → ∀ u ∈ (step x.plan (lockAt x)).public, D.publics u.val = note x)
def joinName (x : Member) : Bytes := tallyName x.g 0 joinNo
/-- No message is on its way. -/
structure Idle (x : Member) (D : Desk) : Prop where
  joining : x.now = .Joining → x.sent[0]! = [] ∧ Even x D 0 ∧ Notes x D ∧ ∃ entry, Bound x D (joinName x) x.g [.K] entry ∧
    x.tally = some ⟨joinName x, x.g, entry, some (rootOf (joinName x) x.g D.commits), false⟩
  working : x.now = .Working → Even x D (x.done + 1) ∧ Notes x D ∧ (x.plan.run = false → x.done = 0 → x.mem.handed (lockAt x) = note x) ∧
    ∀ c ∈ commitIn x.plan x.done, let label := labelAt x.plan x.rid c; let view := x.views[x.done - 1]!
      ∃ entry, Bound x D label view (ringsOf x.plan c) entry ∧ x.tally = some ⟨label, view, entry, some (rootOf label view D.commits), false⟩
  locked : x.now = .Locked → x.stage = .Ready → Even x D (x.done + 1) ∧ Notes x D ∧ x.done = rounds x.plan ∧ x.plan.run = false
/-- The message of a round is on its way. -/
structure InRound (x : Member) (D : Desk) (out : Bytes) : Prop where
  round : x.done < rounds x.plan
  even : Even x D (x.done + 1)
  notes : Notes x D
  phase : x.stage = .Sent ∧ if (revealIn x.plan (x.done + 1)).isSome ∧ IsAudit x.plan then x.phase = .Closed else x.phase = .Working
  length : out.length = sentFirm x.plan (x.done + 1) x.me
  reads : ∀ i < (loads x.plan (x.done + 1)).length, (loads x.plan (x.done + 1))[i]!.senders.testBit x.me →
    Reads x.plan (loads x.plan (x.done + 1))[i]! (cutAt x.plan (x.done + 1) x.me i out)
  lists : x.lists = ownIn x.plan (x.done + 1) x.me out
  lock : x.plan.run = false → x.done = 0 → ∀ i < (loads x.plan 1).length, (loads x.plan 1)[i]!.carry = .list (lockAt x) →
    (loads x.plan 1)[i]!.senders.testBit x.me → cutAt x.plan 1 x.me i out = encode (deg x.plan) .Bit (note x)
  commit : ∀ c ∈ commitIn x.plan (x.done + 1), let label := labelAt x.plan x.rid c
    ∃ entry, entryOf (ringsOf x.plan c) entry ≠ none ∧ tailOf x.plan (x.done + 1) x.me out = commitOf label x.g x.me entry ∧
      x.tally = some ⟨label, x.g, entry, none, false⟩
  reveal : ∀ c ∈ revealIn x.plan (x.done + 1), let label := labelAt x.plan x.rid c; let view := x.views[x.done - 1]!
    let entry := tailOf x.plan (x.done + 1) x.me out
    Bound x D label view (ringsOf x.plan c) entry ∧ (x.phase = .Working → x.tally = some ⟨label, view, entry, some (rootOf label view D.commits), true⟩)
/-- The message out is on its way. -/
inductive Posted (x : Member) (D : Desk) (out : Bytes) : Prop
  | commit entry : x.now = .Joining → x.sent[0]! = [] → Even x D 0 → Notes x D → D.commits = [] → entryOf [.K] entry ≠ none →
      x.tally = some ⟨joinName x, x.g, entry, none, false⟩ → out = commitOf (joinName x) x.g x.me entry → Posted x D out
  | reveal : x.now = .Joining → x.sent[0]! ≠ [] → Even x D 0 → Notes x D → Bound x D (joinName x) x.g [.K] out →
      x.tally = some ⟨joinName x, x.g, out, some (rootOf (joinName x) x.g D.commits), true⟩ → Posted x D out
  | round : InRound x D out → Posted x D out
  | lock : x.now = .Locked → x.stage = .Verdict → Even x D (x.done + 1) → Notes x D → x.done = rounds x.plan → x.plan.run = false →
      out = x.secret (2 ^ 16) → Posted x D out
/-- The digests of the party. -/
def Logs (x : Member) : Prop := x.views.length = x.done + 1 ∧ x.views[0]! = x.rid ∧ x.views[x.done]! = x.g
theorem Idle.publics {u} (h : Idle x D) (n : Notes x D → Notes x { D with publics := u }) : Idle x { D with publics := u } :=
  ⟨fun t => let ⟨a, b, c, d⟩ := h.joining t; ⟨a, b, n c, d⟩, fun t => let ⟨a, b, c⟩ := h.working t; ⟨a, n b, c⟩,
    fun t s => let ⟨a, b, c⟩ := h.locked t s; ⟨a, n b, c⟩⟩
theorem Posted.change {u b} (h : Posted x D out) (n : Notes x D → Notes x { D with publics := u, more := b }) :
    Posted x { D with publics := u, more := b } out := by
  cases h with
  | commit e a b c d f g i j => exact .commit e a b c (n d) f g i j
  | reveal a b c d f g => exact .reveal a b c (n d) f g
  | round h => exact .round ⟨h.round, h.even, n h.notes, h.phase, h.length, h.reads, h.lists, h.lock, h.commit, h.reveal⟩
  | lock a b c d f g i => exact .lock a b c (n d) f g i

/-! ## Notes of the lock -/
theorem lock_facts (h : FirmOk P) (b : P.run = false) (hv : v < (listed (preparers P)).length) : let p := (locks P)[v]!
    p ∈ locks P ∧ p < P.steps.val.length ∧ (step P p).round.val = 1 ∧ IsLock (step P p) ∧ (step P p).count.val = 512 ∧
      (step P p).senders.val = 2 ^ (listed (preparers P))[v] := by
  have L := (h.batch b).locks.1
  have li : v < (locks P).length := L.length_eq ▸ hv
  obtain ⟨⟨lt, k, ring, count⟩, ro⟩ := (List.forall₂_iff_get.1 L).2 v li hv
  simp only [List.get_eq_getElem] at lt k ring count ro
  rw [getElem!_pos (locks P) v li]
  have rule := (h.steps _ lt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp only [k] at rule
  exact ⟨List.getElem_mem li, lt, ro, ⟨ring, _, k⟩, count, by rw [rule.2.1, Safe.word_small (mem_listed.1 (List.getElem_mem _)).1]⟩
theorem note_bytes (hm : Degree (deg x.plan)) : encode (deg x.plan) .Bit (note x) = lockOf x.rid x.me (x.secret (2 ^ 16)) := by
  have l : (lockOf x.rid x.me (x.secret (2 ^ 16))).length = 64 := Desk.digest_length ..
  have := number_lt (lockOf x.rid x.me (x.secret (2 ^ 16)))
  rw [l, show 256 = 2 ^ 8 from rfl, ← pow_mul] at this
  rw [note, encode_bits hm this]
  exact SeedEngineFirm.Proof.le_number _ l
theorem rounds_pos (h : FirmOk P) (b : P.run = false) : 1 ≤ rounds P := by
  obtain ⟨c, -, -, -, e, -⟩ := (h.batch b).tally
  omega

/-! ## One step of the coordinator -/
def entered (D : Desk) : Desk := if D.views = [] then { D with views := [D.g], log := D.log ++ [[]], passed := none } else { D with passed := none }
theorem entered_eq (D : Desk) : ∃ l, entered D = { D with views := seen D, log := l, passed := none } := by
  unfold entered seen
  split <;> exact ⟨_, rfl⟩
def stepOf (P : Plan) (D : Desk) (m : List Bytes) (r : ℕ) : Desk.Move :=
  if r = 0 then (entered D).join P m else if r ≤ rounds P then (entered D).round P m r else (entered D).unlock P m
theorem step_cases (E : ∀ n ∈ D.next, n = r) : (coordinateFirm P D m).1 = .error .order ∨ m.length = (ranks P).length ∧ let a := stepOf P D m r
    coordinateFirm P D m = (a.1, { a.2 with next := if a.1.toBool ∧ a.2.passed ≠ some false then some (if r = 0 ∧ D.commits = [] then 0 else r + 1) else none }) := by
  unfold coordinateFirm
  split
  · exact .inl rfl
  rename_i n e
  obtain rfl := E n e
  by_cases c : m.length ≠ (ranks P).length ∨ rounds P + (if P.run then 0 else 1) < n
  · rw [if_pos c]; exact .inl rfl
  · rw [if_neg c]; exact .inr ⟨not_not.1 fun t => c (.inl t), rfl⟩
theorem answer_cases (b : Bytes) : (answer P D m b).1 = .error .order ∨ ∃ c, answer P D m b = coordinateFirm P { D with more := c } m := by
  unfold answer coordinateWith
  split
  · exact .inr ⟨D.more, rfl⟩
  split
  exacts [.inl rfl, .inr ⟨b, rfl⟩]
theorem tails_at (hv : v ∈ ranks P) : (tailsOf P r m)[v]! = tailOf P r (holder P v) m[v]! := by
  have : v < (ranks P).length := by simpa [ranks] using hv
  rw [tailsOf, getElem!_pos _ v (by simpa using this)]
  simp [ranks, tailOf]
theorem join_bytes {b} (h : entryOf [.K] b ≠ none) : b.length = 64 := entry_length h

/-- **No step names the party.** -/
theorem Posted.spares (C : Safe.Core x.toParty) (L : Logs x) (h : Posted x D out) (e : m[rank x]! = out) :
    Spares x.plan (rank x) (coordinateFirm x.plan D m) := by
  obtain ⟨hv, me⟩ := rank_mem C
  obtain ⟨l, el⟩ := entered_eq D
  have via {r} (E : Even x D r) (s : Spares x.plan (rank x) (stepOf x.plan D m r)) : Spares x.plan (rank x) (coordinateFirm x.plan D m) := by
    rcases step_cases (P := x.plan) (m := m) E.1 with c | ⟨-, c⟩ <;> intro U t <;> rw [c] at t
    exacts [(nomatch t), s U t]
  cases h with
  | commit entry a b E d f g i j =>
    refine via E (spares_naming hv (by rw [e, j]; exact not_not.2 (Desk.digest_length ..)) fun _ => ?_)
    rw [el, if_pos f]; nofun
  | reveal a b E d f g =>
    refine via E (spares_naming hv (by rw [e]; exact not_not.2 (join_bytes f.2.2)) fun _ => ?_)
    split
    · nofun
    refine spares_naming hv ?_ fun _ => nofun
    rw [el, e, me]
    exact not_or.2 ⟨not_not.2 (by rw [show D.commits[rank x]! = _ from f.2.1, show D.g = x.g from E.2.1]; rfl), f.2.2⟩
  | round h =>
    refine via h.even ?_
    rw [stepOf, if_neg (by omega), if_pos (Nat.succ_le_of_lt h.round), Desk.round_eq]
    split
    · nofun
    refine spares_naming hv (by rw [Desk.Missized, e, me]; exact not_not.2 h.length) fun _ => spares_naming hv ?_ fun _ => ?_
    · rintro ⟨i, hi, s, n⟩
      rw [partAt, e, me] at n
      exact (h.reads i hi (me ▸ (Desk.mem_sendersAt.1 s).2)).2 n
    unfold Desk.ending
    cases q : revealIn x.plan (x.done + 1) with
    | none => nofun
    | some c =>
      obtain ⟨⟨-, f, g⟩, -⟩ := h.reveal c q
      refine spares_naming hv ?_ fun _ => nofun
      simp only [tails_at hv, e, me, after, (Desk.revealIn_some C.1 q).2.2, Option.isSome_none, Bool.false_eq_true, if_false, el, labelOf,
        show seen D = x.views from h.even.2.2, L.2.1, f]
      exact not_or.2 ⟨not_not.2 rfl, g⟩
  | lock a b E N d run j =>
    refine via E ?_
    have := rounds_pos C.1 run
    rw [stepOf, if_neg (by omega), if_neg (by omega)]
    refine spares_naming hv (by rw [e, j]; exact not_not.2 (secret_length ..)) fun _ => spares_naming hv (not_not.2 ?_) fun _ => nofun
    obtain ⟨u, eu⟩ := Option.isSome_iff_exists.1 (Safe.has_public C.1 (lock_facts C.1 run (rank_lt C)).2.1)
    rw [eu, el, e, me, j, show seen D = x.views from E.2.2]
    exact (congrArg _ ((N run).2 (by omega) u eu)).trans (L.2.1 ▸ note_bytes C.1.toFramed.degree)

end Refine.SeedEngineFirm.Honest.Pair

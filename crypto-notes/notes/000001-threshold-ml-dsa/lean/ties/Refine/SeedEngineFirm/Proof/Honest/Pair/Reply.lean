import Refine.SeedEngineFirm.Proof.Honest.Pair.Inv
/-! # The reply to a round -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Pair
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Codes
open Safe (Good now_eq)
open Refine.SeedEngineFirm.Desk (naming shownAt partAt)
open Refine.SeedEngineFirm.Proof.Desk (keptOf bodyOf after tailsOf labelOf firstOf chainOf)
variable {x : Member} {P : Plan} {D D' : Desk} {m replies : List Bytes} {r v : ℕ} {out : Bytes} {aes : Cipher} {k : keys.Keys}

theorem step_ok (E : ∀ n ∈ D.next, n = r) (e : coordinateFirm P D m = (.ok replies, D')) : m.length = (ranks P).length ∧
    ∃ D0 n, stepOf P D m r = (.ok replies, D0) ∧ D' = { D0 with next := n } ∧ ∀ a ∈ n, a = if r = 0 ∧ D.commits = [] then 0 else r + 1 := by
  rcases step_cases (P := P) (m := m) E with c | ⟨l, c⟩
  · rw [e] at c; cases c
  obtain ⟨e1, e2⟩ := Prod.mk.inj (e.symm.trans c)
  refine ⟨l, _, _, Prod.ext e1.symm rfl, e2, fun a ha => ?_⟩
  split at ha <;> cases ha
  rfl
theorem idle_off (a : x.now ≠ .Joining) (b : x.now ≠ .Working) (c : x.now = .Locked → x.stage ≠ .Ready) : Idle x D :=
  ⟨fun t => absurd t a, fun t => absurd t b, fun t s => absurd s (c t)⟩
theorem idle_stop : Idle x.stop D := by refine idle_off ?_ ?_ ?_ <;> simp [show x.stop.now = .Stopped from if_pos rfl]
/-- The end of take, after its inner step. -/
def closing (x : Member) (a : Member.Move Unit) : Member.Move Unit := if a.2.phase = x.phase then Member.ends a else a
theorem closing_is (a : Member.Move Unit) : (closing x a).1 = a.1 ∧ ((closing x a).2 = a.2 ∨ (closing x a).2 = a.2.stop) := by
  obtain ⟨_ | _, y⟩ := a <;> unfold closing <;> split <;> simp [Member.ends]

/-- The state after the places of a reply, with the digest g. -/
def past (x : Member) (reply g more : Bytes) (link : Option Linked) : Member :=
  { x with mem := x.afterPlaces reply, g, done := x.done + 1, stage := .Ready, views := x.views ++ [g], more, link }
theorem taken_is {reply a} (s : x.stage = .Sent) (l : reply.length = repliedFirm x.plan (x.done + 1) x.me)
    (o : ∀ i < (places x.plan (x.done + 1)).length, x.openedAt reply i ≠ none) (e : x.taken reply = .ok a) : ∃ more link, let r := x.done + 1
      let t := (past x reply (digest "seed-engine/chain" (le 2 r ++ x.g ++ rebuilt x.plan r x.me reply x.lists ++
        piece reply (repliedTo x.plan r x.me) (appended x.plan r))) more link).takeTail r (reply.drop (repliedTo x.plan r x.me + appended x.plan r))
      (a.1 = t.1 ∨ t.1 = .ok () ∧ a.1 = .error .Test) ∧ ∃ w, a.2 = { t.2 with works := w } := by
  simp only [Member.taken] at e
  rw [if_neg (not_not.2 s), if_neg (not_not.2 l), if_neg fun ⟨i, hi, c⟩ => o i hi c] at e
  obtain ⟨link, -, e⟩ := halts_bind.1 e
  generalize (if 0 < appended _ _ then _ else _ : Bytes) = more at e
  refine ⟨more, link, ?_⟩
  split at e <;> rename_i c
  · obtain rfl := halts_pure.1 e
    exact ⟨.inl rfl, _, rfl⟩
  · obtain ⟨b, -, e⟩ := halts_bind.1 e
    obtain rfl := halts_pure.1 e
    refine ⟨?_, _, rfl⟩
    dsimp only
    split
    exacts [.inl (not_not.1 c).symm, .inr ⟨not_not.1 c, rfl⟩]

section
variable (C : Safe.Core x.toParty) (L : Logs x) (N : OwnNotes x.plan) (h : InRound x D out) (e : m[rank x]! = out)
  (g : Desk.Good x.plan (x.done + 1) m)
include C L N h e g
omit L in
/-- The desk keeps the note of the party. -/
theorem own_note (run : x.plan.run = false) : ∀ u ∈ (step x.plan (lockAt x)).public,
    keptOf x.plan (x.done + 1) m (places x.plan (x.done + 1)) D.publics u.val = note x := fun u hu => by
  obtain ⟨p1, lt, ro, lock, cnt, sd⟩ := lock_facts C.1 run (rank_lt C)
  obtain ⟨hv, me⟩ := rank_mem C
  have mem {p} := C.1.toFramed.mem_places (r := x.done + 1) (p := p) (by omega) h.round
  have one := fun p hp => (N _ p1 u hu).2 p (mem.1 hp).1
  by_cases d : x.done = 0
  swap
  · refine (kept_off fun p hp c => ?_).trans ((h.notes run).2 (by omega) u hu)
    obtain rfl := one p hp c
    have := (mem.1 hp).2
    omega
  have pl : lockAt x ∈ places x.plan (x.done + 1) := mem.2 ⟨lt, by rw [d]; exact ro⟩
  refine kept_at ((C.1.toFramed.places_sorted (by omega) h.round).imp Nat.ne_of_lt) pl hu one ?_
  obtain ⟨j, q⟩ := lock.2
  have un : lockAt x ∈ Message.unpacked x.plan (x.done + 1) := List.mem_filter.2 ⟨pl, decide_eq_true
    (Relay.unpacked_of_kind C.1.toFramed lt (fun c => nomatch q.symm.trans c) fun c => nomatch q.symm.trans c)⟩
  obtain ⟨l, hl, c⟩ := List.mem_flatMap.1 (Message.ones x.plan (x.done + 1) ▸ un)
  obtain ⟨-, w, ew⟩ := Message.of_one hl c
  obtain ⟨i, hi, ei⟩ := List.getElem_of_mem hl
  rw [← getElem!_pos (loads x.plan (x.done + 1)) i hi] at ei
  have cl : (loads x.plan (x.done + 1))[i]!.carry = .list (lockAt x) := by rw [ei, ew]; exact (Message.single_list ⟨j, .inr q⟩).1
  have s : (loads x.plan (x.done + 1))[i]!.senders.testBit x.me := by
    rw [ei, ew, Message.single_fields.2, show (step x.plan (lockAt x)).senders.val = _ from sd,
      show (listed (preparers x.plan))[rank x]'(rank_lt C) = x.me from List.getElem_idxOf _]
    simp
  have sa := Desk.mem_sendersAt.2 ⟨hv, me ▸ s⟩
  rw [(Desk.list_shown C.1.carried (by omega) h.round hi cl sa fun n => (g _ hv).2 ⟨i, hi, sa, n⟩).1, e, me]
  rw [d] at hi cl s ⊢
  rw [show piece out _ _ = _ from h.lock run d i hi cl s, show (step x.plan (lockAt x)).ring = .Bit from lock.1,
    show (step x.plan (lockAt x)).count.val = 512 from cnt]
  exact (told_bits _).reads C.1.toFramed.degree
omit L N in
/-- The party reads each place as the desk shows it. -/
theorem reads_shown (rest : Bytes) (i : ℕ) (hi : i < (places x.plan (x.done + 1)).length) : let p := (places x.plan (x.done + 1))[i]
    ∃ y, decode (step x.plan p).ring (step x.plan p).count.val (shownAt x.plan m (x.done + 1) p) = some y ∧
      x.openedAt (bodyOf x.plan (x.done + 1) m (places x.plan (x.done + 1)) (rank x) ++ rest) i = some (y, .none) := by
  obtain ⟨hv, me⟩ := rank_mem C
  have mem := List.getElem_mem hi
  have lt := ((C.1.toFramed.mem_places (by omega) h.round).1 mem).1
  obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 (shown_reads (m := m) C.1 (by omega) h.round mem)
  have own := Desk.own_eq C.1 (by omega) h.round g hv
  rw [e, me] at own
  refine ⟨y, ey, ?_⟩
  rw [Party.openedAt, entry_eq C.1 h.round me (h.lists.trans own) hi, getElem!_pos (places x.plan (x.done + 1)) i hi, Party.opened]
  split
  · exact (Desk.no_cut C.1.laid lt _ ‹_›).elim
  · rw [if_neg fun ⟨⟨t, c⟩, _⟩ => (Desk.place_rules C.1 lt).2 t c, ey]; rfl
end

/-- **The reply to a round.** -/
theorem InRound.reply (C : Safe.Core x.toParty) (L : Logs x) (N : OwnNotes x.plan) (h : InRound x D out) (e : m[rank x]! = out)
    (s : coordinateFirm x.plan D m = (.ok replies, D')) : replies[rank x]!.length = repliedFirm x.plan (x.done + 1) x.me ∧
      (x.On k → x.now = .Working → ∀ a, x.take aes k replies[rank x]! = .ok a → (a.1 = .ok () ∨ a.1 = .error .Test) ∧
        (a.2.views = D'.views ∧ a.2.g = D'.g ∧ ∀ u, x.mem.publics u = D.publics u → a.2.mem.publics u = D'.publics u) ∧
        (∀ c ∈ revealIn x.plan (x.done + 1), a.2.passed[c]? = D'.passed) ∧ Idle a.2 D') := by
  obtain ⟨hv, me⟩ := rank_mem C
  replace s := step_ok h.even.1 s
  obtain ⟨hm, D0, n, s, rfl, hn⟩ := s
  rw [stepOf, if_neg (by omega), if_pos (Nat.succ_le_of_lt h.round)] at s
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, if_false] at hn
  obtain ⟨lg, el⟩ := entered_eq D
  rw [h.even.2.2] at el
  generalize entered D = y at s el
  have yg : y.g = x.g := by rw [el]; exact h.even.2.1
  have yv : y.views = x.views := by rw [el]
  obtain ⟨len, chain⟩ := Desk.oneChain _ _ _ (x.done + 1) _ _ C.1 (by omega) h.round hm s _ hv
  rw [me] at len chain
  rw [e] at chain
  refine ⟨len, fun fit now a ea => ?_⟩
  obtain ⟨_, c⟩ | ⟨good, more, c⟩ := Desk.round_cases (P := x.plan) (x := y) (m := m) (r := x.done + 1) <;> rw [c] at s
  · cases s
  obtain ⟨-, ph⟩ := now_eq now nofun
  have na : ¬ ((revealIn x.plan (x.done + 1)).isSome ∧ IsAudit x.plan) := fun q => by have := h.phase.2; rw [if_pos q, ph] at this; cases this
  obtain ⟨b, rfl, er⟩ : ∃ b, D0 = { after x.plan (x.done + 1) m y with passed := b } ∧ replies[rank x]! = firstOf x.plan (x.done + 1) m y (rank x) ++
      if (revealIn x.plan (x.done + 1)).isSome then ((tailsOf x.plan (x.done + 1) m).eraseIdx (rank x)).flatten else [] := by
    obtain ⟨_, c⟩ | ⟨o, b, c, eo⟩ := Desk.ending_cases (P := x.plan) (x := y) (m := m) (r := x.done + 1) <;> rw [c] at s <;> cases s
    refine ⟨b, rfl, ?_⟩
    rw [eo, getElem!_pos _ _ (by simpa [ranks] using hv)]
    simp only [ranks, List.getElem_map, List.getElem_range]
    exact congrArg _ (if_congr (and_iff_left_of_imp fun q t => na ⟨q, t⟩) rfl rfl)
  have lb : (bodyOf x.plan (x.done + 1) m (places x.plan (x.done + 1)) (rank x)).length = repliedTo x.plan (x.done + 1) x.me :=
    (Desk.body_length C.1 (by omega) h.round (List.Subset.refl _) _).trans (by rw [me]; rfl)
  have rd := reads_shown C h e good
  rw [firstOf, List.append_assoc, List.append_assoc] at er
  rw [Member.take, if_pos ⟨fit, .inr now⟩, if_neg (by rw [now]; nofun)] at ea
  replace ea := halts_map.1 ea
  obtain ⟨a, ea, rfl⟩ := ea
  obtain ⟨mo, lk, res, w, st⟩ := taken_is h.phase.1 len (fun i hi => by obtain ⟨_, -, q⟩ := rd _ i hi; rw [er, q]; nofun) ea
  rw [h.lists, ← yg, show digest _ (_ ++ rebuilt _ _ _ _ (ownIn ..) ++ _) = chainOf x.plan (x.done + 1) m y from chain.symm, show replies[rank x]!.drop _ = _ by
    rw [er, ← List.drop_drop, List.drop_left' lb, List.drop_left' (List.length_take_of_le more)]] at res st
  have pub (u) (q : x.mem.publics u = D.publics u) : (x.afterPlaces replies[rank x]!).publics u =
      keptOf x.plan (x.done + 1) m (places x.plan (x.done + 1)) y.publics u := after_publics (q.trans (by rw [el])) (er ▸ rd _)
  generalize ez : past x replies[rank x]! (chainOf x.plan (x.done + 1) m y) mo lk = z at res st
  have v0 : (x.views ++ [chainOf x.plan (x.done + 1) m y])[0]! = x.views[0]! := by simp [L.1]
  have vd : (x.views ++ [chainOf x.plan (x.done + 1) m y])[x.done]! = x.g := by rw [← L.2.2]; simp [L.1]
  have base (t p f) : let Z : Member := { z with tally := t, passed := p, phase := f, works := w }
      let D' : Desk := { after x.plan (x.done + 1) m y with passed := b, next := n }
      Even Z D' (Z.done + 1) ∧ Notes Z D' ∧ Z.views = D'.views ∧ Z.g = D'.g ∧ ∀ u, x.mem.publics u = D.publics u → Z.mem.publics u = D'.publics u := by
    subst ez
    refine ⟨⟨hn, rfl, by simp [seen, after, past, yv]⟩, fun run => ⟨fun p hp u hu => pub _ ((h.notes run).1 p hp u hu), fun _ u hu => ?_⟩,
      by simp [after, past, yv], rfl, pub⟩
    refine Eq.trans ?_ ((own_note C N h e good run u hu).trans ?_)
    · rw [el]; rfl
    · simp only [note, Member.secret, past, v0]
  suffices key : ∃ t p f, (z.takeTail (x.done + 1) _).2 = { z with tally := t, passed := p, phase := f } ∧
      ((z.takeTail (x.done + 1) _).1 = .ok () ∨ (z.takeTail (x.done + 1) _).1 = .error .Test) ∧ (∀ c ∈ revealIn x.plan (x.done + 1), p[c]? = b) ∧
      Idle { z with tally := t, passed := p, phase := f, works := w } { after x.plan (x.done + 1) m y with passed := b, next := n } by
    obtain ⟨t, p, f, k1, k2, k3, k4⟩ := key
    obtain ⟨q1, q2⟩ := closing_is (x := x) a
    rw [k1] at st
    refine ⟨(show (closing x a).1 = _ ∨ (closing x a).1 = _ by rw [q1]; rcases res with r | r; exacts [r ▸ k2, .inr r.2]), ?_⟩
    show ((closing x a).2.views = _ ∧ (closing x a).2.g = _ ∧ ∀ u, _ → (closing x a).2.mem.publics u = _) ∧
      (∀ c ∈ _, (closing x a).2.passed[c]? = _) ∧ Idle (closing x a).2 _
    rcases q2 with q | q <;> rw [q, st]
    exacts [⟨(base t p f).2.2, k3, k4⟩, ⟨(base t p f).2.2, k3, idle_stop⟩]
  have zp : z.plan = x.plan ∧ z.phase = .Working ∧ z.tally = x.tally ∧ z.done = x.done + 1 := by subst ez; exact ⟨rfl, ph, rfl, rfl⟩
  have work (t p) (q : ∀ c ∈ commitIn x.plan (x.done + 1), let label := labelAt x.plan x.rid c
      ∃ entry, Bound x (after x.plan (x.done + 1) m y) label x.g (ringsOf x.plan c) entry ∧
        t = some ⟨label, x.g, entry, some (rootOf label x.g (after x.plan (x.done + 1) m y).commits), false⟩) :
      Idle { z with tally := t, passed := p, phase := .Working, works := w } { after x.plan (x.done + 1) m y with passed := b, next := n } := by
    refine ⟨fun t => ?_, fun _ => ⟨(base ..).1, (base ..).2.1, fun _ d => absurd (zp.2.2.2.symm.trans d) (by omega), ?_⟩, fun t => ?_⟩
    · exact nomatch (now_eq t nofun).2
    · subst ez; simp only [past, Nat.add_sub_cancel, vd]; exact q
    · exact nomatch (now_eq t nofun).2
  have lab (c) : labelOf x.plan y c = labelAt x.plan x.rid c := by rw [labelOf, yv, L.2.1]; rfl
  have lt : (tailsOf x.plan (x.done + 1) m).length = (ranks x.plan).length := List.length_map _
  have ta := tails_at (r := x.done + 1) (m := m) hv
  rw [me, e] at ta
  unfold Member.takeTail
  rw [zp.1]
  cases q : revealIn x.plan (x.done + 1) with
  | none =>
    cases q' : commitIn x.plan (x.done + 1) with
    | none => exact ⟨z.tally, z.passed, .Working, by simp [← zp.2.1], by simp, nofun, work _ _ (by simp [q'])⟩
    | some c =>
      obtain ⟨entry, e1, e2, e3⟩ := h.commit c q'
      have root : z.takeRoot (rootOf (labelOf x.plan y c) y.g (tailsOf x.plan (x.done + 1) m)) = (.ok (), { z with tally := some ⟨labelAt x.plan x.rid c,
          x.g, entry, some (rootOf (labelAt x.plan x.rid c) x.g (tailsOf x.plan (x.done + 1) m)), false⟩ }) := by
        simp [Member.takeRoot, zp.2.2.1, e3, rootOf, Desk.digest_length, lab, yg]
      refine ⟨some ⟨labelAt x.plan x.rid c, x.g, entry, some (rootOf (labelAt x.plan x.rid c) x.g (tailsOf x.plan (x.done + 1) m)), false⟩, z.passed,
        .Working, by simp [root, ← zp.2.1], by simp [root], nofun, work _ _ fun d hd => ?_⟩
      obtain rfl : c = d := Option.some.inj (q'.symm.trans hd)
      exact ⟨entry, by simp only [Bound, after, q', Option.isSome_some, if_true, ta]; exact ⟨lt, e2, e1⟩, by simp [after, q']⟩
  | some c =>
    have q' := (Desk.revealIn_some C.1 q).2.2
    obtain ⟨⟨b1, -, -⟩, b3⟩ := h.reveal c q
    simp only [Desk.ending, q, Option.elim_some] at s
    obtain ⟨ok, s⟩ := naming_ok s
    have eb : b = _ := congrArg (·.2.passed) s.symm
    simp only [after, q', Option.isSome_none, Bool.false_eq_true, if_false, lab, yv, show x.done + 1 - 2 = x.done - 1 from rfl,
      show y.commits = D.commits by rw [el]] at ok
    have zr : rank z = rank x := by subst ez; rfl
    have iff := passes_iff (x := z) (by subst ez; exact ⟨C.1, C.2.1, h.round, C.2.2.2⟩) (lt.trans (by rw [zp.1])) (b1.trans (by rw [zp.1]))
      (by rw [zp.2.2.1, zr, ta]; exact b3 ph) (by rw [zp.1]; exact ok)
    rw [zr] at iff
    simp only [q', Option.isSome_none, Bool.false_eq_true, if_false, ne_eq, not_true_eq_false, Option.elim_some, Option.elim_none,
      Option.isSome_some, if_true, List.nil_append, Member.tallied, zp.1, iff]
    refine ⟨_, _, _, rfl, by split <;> simp, fun d hd => ?_, ?_⟩
    · cases hd
      rw [List.getElem?_set_self (by simp; omega), eb]
    split
    · exact idle_off (fun t => nomatch (now_eq t nofun).2) (fun t => nomatch (now_eq t nofun).2) fun t => nomatch (now_eq t nofun).2
    split
    · rw [zp.2.1]; exact work _ _ (by simp [q'])
    · have run : x.plan.run = false := by simpa using ‹¬ x.plan.run = true›
      refine ⟨fun t => (nomatch (now_eq t nofun).2), fun t => (nomatch (now_eq t nofun).2), fun _ _ => ⟨(base ..).1, (base ..).2.1, ?_, zp.1 ▸ run⟩⟩
      obtain ⟨T, e1, -, -, e2, -⟩ := (C.1.batch run).tally
      obtain ⟨c1, c2⟩ := Desk.commitIn_some (show commitIn x.plan x.done = some c from q)
      rw [e1] at c1 c2
      obtain rfl : c = 0 := by simpa using c1
      show z.done = rounds z.plan
      rw [zp.2.2.2, zp.1, ← e2, ← c2]; rfl

end Refine.SeedEngineFirm.Honest.Pair

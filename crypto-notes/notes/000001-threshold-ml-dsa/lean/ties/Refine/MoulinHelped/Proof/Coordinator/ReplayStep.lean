import Refine.MoulinHelped.Proof.Coordinator.Chron
import Refine.MoulinHelped.Proof.Coordinator.ReplayForm
import Refine.MoulinHelped.Proof.Coordinator.Short
import MoulinHelped.Proof.Packed.CallFlow
open Common MoulinMajority MoulinHelped MoulinHelped.ByteBlame MoulinHelped.Packed
/-! # A replay takes each reply as the party took it -/
noncomputable section
namespace Refine.Helped.Coordinator
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {key : KeyInfo} {z : ℕ → Bytes} {t : MoulinHelped.Task G} {i j : Party G} {parts : List Bytes} {h : ByteBlame.RoundLog G} {n : ℕ}
  {e e' : Staged G} {l l' : Link G} {H H' : Here G} {nonce : Bytes} {seeds : List Bytes} {runs : Party G → Bytes}

theorem cut_congr (ht : l'.task = l.task) (hs : l'.party = l.party) (hf : l'.fields = l.fields) : l'.cut = l.cut := by
  funext c p; rw [cut_eq, cut_eq, ht, hs, hf]
theorem cut_cs (ht : l'.task = l.task) (hf : l'.fields = l.fields) {c p p' x x'} (a : l.cut c p = some x) (b : l'.cut c p' = some x') :
    x' = ⟨x.cs, x'.ps⟩ := by
  rw [cut_eq, Option.bind_eq_some_iff] at a b
  obtain ⟨u, a1, a⟩ := a; obtain ⟨u', b1, b⟩ := b
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 a; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 b
  rw [ht, hf, a1] at b1; cases b1
  rw [ht, hf]
theorem common_congr (ht : l'.task = l.task) (hn : l'.n = l.n) (hr : l'.sid = l.sid) (x s a c) : l'.common x s a c = l.common x s a c := by
  simp only [Link.common, ht, hn, hr]
theorem handed_congr (ht : l'.task = l.task) (hs : l'.party = l.party) (hl : l.task.slots = 0 → l'.last.entry l.party = l.last.entry l.party) (x) :
    l'.received x = l.received x := by
  funext b a; unfold Link.received; rw [ht, hs]
  split_ifs with c d
  exacts [rfl, d ▸ hl (not_not.1 c), rfl]
theorem Linked.fields (a : Linked t i parts l n) : l.fields = t.rounds.getD n [] := by rw [Link.fields, if_pos a.attempts, a.task, a.count]
theorem words (hb : Road.Batch t) (hn : n ≤ Road.lockAt t) : (∀ s s', Field.ciphertexts s s' ∉ t.rounds.getD n []) ∧ ∀ f ∈ t.rounds.getD n [], routeOf f = .Word →
    (n = 1 ∨ n = 2) ∧ f = .word 64 ∨ ¬ (n = 1 ∨ n = 2) ∧ (n = (if t.slots = 0 then 3 else 6) ∧ f = .image (1536 * t.attempts) ∨
      n ≠ (if t.slots = 0 then 3 else 6) ∧ f = .clear (t.slots * openedIn t 11)) := by
  obtain ⟨S, key, K, T, rfl⟩ | ⟨S, key, K, k, w, T, rfl⟩ := kinds hb
  · change n ≤ 16 at hn
    interval_cases n <;> simp [Task.rounds, checkRounds, routeOf, Task.slots, Task.attempts]
  · change n ≤ 17 at hn
    interval_cases n <;> simp [Task.rounds, routeOf, Task.slots, Task.attempts]
/-- What the replies of the rounds h hand party j. -/
def handOf (e : Staged G) (j : Party G) : Bool → Party G → Vals := let li := { e.1 with party := j }
  li.received ((li.cut e.2.2.1.common (e.2.2.1.own j)).getD ⟨[], []⟩)
def handedAt (t : MoulinHelped.Task G) (h : ByteBlame.RoundLog G) (j : Party G) : Bool → Party G → Vals := h.zipIdx.foldl (fun x y => t.receives y.2 x (handOf y.1 j)) 0
theorem handedAt_snoc (y : Staged G) : handedAt t (h ++ [y]) j = t.receives h.length (handedAt t h j) (handOf y j) := by
  simp [handedAt, List.zipIdx_append]
/-- Later replies leave the places that the first n replies filled. -/
theorem handed_take {b a x} (f : Road.Filled t j n b a x) : ∀ h : ByteBlame.RoundLog G, n ≤ h.length → handedAt t (h.take n) j b a x = handedAt t h j b a x := by
  intro h
  induction h using List.reverseRecOn with
  | nil => simp
  | append_singleton h y ih =>
    intro le
    rcases le.eq_or_lt with e | lt
    · rw [e, List.take_length]
    have le : n ≤ h.length := by simp at lt; omega
    rw [List.take_append_of_le_length le, ih le, handedAt_snoc, Task.receives]
    unfold Road.Filled at f
    split_ifs at f ⊢ with k0 one
    · omega
    · rfl
    · have := place_mono t b (show n + 1 ≤ h.length + 1 by omega)
      exact (if_neg (by omega)).symm
/-- The replay H of party j stands where the coordinator's link l stands, after the first n rounds of h. -/
structure Holds (t : MoulinHelped.Task G) (parts : List Bytes) (j : Party G) (nonce : Bytes) (seeds : List Bytes) (runs : Party G → Bytes) (h : ByteBlame.RoundLog G)
    (n : ℕ) (l : Link G) (H : Here G) : Prop where
  (task : H.l.task = t) (party : H.l.party = j) (parts : H.l.parts = parts) (nonce : H.l.nonce = nonce) (count : H.l.n = n) (attempts : H.l.attempts = 0)
  (rid : H.l.sid = l.sid) (nu : H.l.ditherSalt = l.ditherSalt) (audited : H.l.audited = l.audited) (seeds : H.seeds = seeds) (runs : H.runs = runs)
  (handed : H.handed = handedAt t (h.take n) j)
theorem Holds.sent (a : Holds t parts j nonce seeds runs h n l H) (s : Outgoing G (PartyState G)) : Holds t parts j nonce seeds runs h n l (H.sent' s) :=
  ⟨a.task, a.party, a.parts, a.nonce, a.count, a.attempts, a.rid, a.nu, a.audited, a.seeds, a.runs, a.handed⟩
theorem Holds.fields (a : Holds t parts j nonce seeds runs h n l H) : H.l.fields = t.rounds.getD n [] := by
  rw [Link.fields, if_pos a.attempts, a.task, a.count]
/-- What the lemmas on a replay take of the batch. -/
structure Told (X : Tables) (key : KeyInfo) (z : ℕ → Bytes) (t : MoulinHelped.Task G) (i : Party G) (parts : List Bytes) (h : ByteBlame.RoundLog G) : Prop where
  (sound : Sound t) (batch : Road.Batch t) (chron : Chron X key z t i parts h) (most : h.length ≤ Road.lockAt t)
  (strings : (z 1).length = 64 ∧ (z 2).length = 64)
variable (c : Told X key z t i parts h)
include c
theorem Told.ok (u : h[n]? = some e) : RoundOk e.1 := let F := c.chron.each n e u; roundOk_session (F.task ▸ c.sound) F.attempts (.inl (F.task ▸ batch_new c.batch))
/-- The reply of round n fits the forms at each party. -/
theorem Told.cuts (u : h[n]? = some e) (j : Party G) : (({ e.1 with party := j } : Link G).cut e.2.2.1.common (e.2.2.1.own j)).isSome ∧
    e.2.2.1.common.length < 2 ^ 32 ∧ (e.2.2.1.own j).length < 2 ^ 48 := by
  have F := c.chron.each n e u
  have le : n ≤ Road.lockAt t := (List.getElem?_eq_some_iff.1 u).1.le.trans c.most
  obtain ⟨r, v⟩ := F.view
  have fs := F.toLinked.fields
  rw [v, viewOn, ← formedAll_eq (fs ▸ (words c.batch le).1)]
  refine formed_cuts (c.ok u) (short_session (F.task ▸ c.sound) F.attempts (.inl (F.task ▸ batch_new c.batch))) (fun a ha => F.parted a (by rwa [F.task, batch_parties c.batch] at ha)) (fun f hf r x hx => ?_) _ j
  unfold wordAt
  dsimp only
  rw [F.count, F.task]
  obtain ⟨a, rfl⟩ | ⟨a, ⟨b, rfl⟩ | ⟨b, rfl⟩⟩ := (words c.batch le).2 f (fs ▸ hf) r <;> obtain rfl := List.mem_singleton.1 hx
  · rw [if_pos a]; exact ⟨0, _, rfl, by rcases a with rfl | rfl; exacts [c.strings.1, c.strings.2]⟩
  · rw [if_neg a, if_pos b]; exact fits_pack _ _
  · rw [if_neg a, if_neg b]; exact fits_pack _ _
theorem Told.attempts : t.attempts ≠ 0 := by
  obtain ⟨S, key, K, T, rfl⟩ | ⟨S, key, K, k, w, T, rfl⟩ := kinds c.batch <;> have := c.sound.task.2.2.2.1 <;> show K ≠ 0 <;> omega
/-- The replay cuts the reply of round n, reads the values that the coordinator read, and holds what the party held. -/
theorem Told.step (u : h[n]? = some e) (u' : h[n + 1]? = some e') (a : Holds t parts j nonce seeds runs h n e.1 H)
    (deal : t.slots = 0 → n = 1 → H.l.last.entry j = 0) : ∃ x, H.l.cut e.2.2.1.common (e.2.2.1.own j) = some x ∧
      (H.landingAt X x e.2.2.1.common).r = e.2.2.2 ∧ ¬ H.SpentAt X x ∧ ∀ H', Took X H x e.2.2.1.common H' → (n = 0 → H'.runs = H.runs) →
        Holds t parts j nonce seeds runs h (n + 1) e'.1 H' := by
  have F := c.chron.each n e u; have P := c.chron.next n e e' u u'
  have lt := (List.getElem?_eq_some_iff.1 u).1
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (c.cuts u j).1
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (c.cuts u i).1
  have fs : H.l.fields = e.1.fields := a.fields.trans F.toLinked.fields.symm
  have tt : H.l.task = e.1.task := a.task.trans F.task.symm
  have nn : H.l.n = e.1.n := a.count.trans F.count.symm
  have hy : e.1.cut e.2.2.1.common (e.2.2.1.own e.1.party) = some y := by rwa [← F.party] at hy
  have ex := cut_cs (l := e.1) (l' := { e.1 with party := j }) rfl rfl hy hx
  have ty : (tookAt X e.1 e.2.2.1).2.2 = y := by simp only [tookAt, hy, Option.getD_some]
  have sid : H.ridAt X x = (tookAt X e.1 e.2.2.1).1.sid := by
    simp only [Here.ridAt, tookAt, hy, Option.getD_some, nn, tt, a.rid, a.parts, F.parts, hashed]
    rw [show e.1.task.partyList ++ e.1.task.receiverList = e.1.task.partyList from F.task ▸ batch_parties c.batch, ex]; rfl
  have word : x.word = y.word := by rw [ex]; rfl
  have au : H.auditAt X x = if e.1.n + 1 = 3 then X.gOf "audit" [(tookAt X e.1 e.2.2.1).1.sid, y.word] else 0 := by
    rw [Here.auditAt, sid, word, nn, a.task]; exact if_congr ⟨fun p => by omega, fun p => ⟨by omega, c.attempts⟩⟩ rfl rfl
  have same (l₁ : Link G) (h1 : l₁.task = e.1.task) (h2 : l₁.n = e.1.n + 1) (h3 : l₁.sid = H.ridAt X x) :
      l₁.common x { pk := fun _ => [] } (H.auditAt X x) e.2.2.1.common = (tookAt X e.1 e.2.2.1).2.1 := by
    rw [au, ex]
    have d : (tookAt X e.1 e.2.2.1).2.1 = (tookAt X e.1 e.2.2.1).1.common y { pk := fun _ => [] }
        (if e.1.n + 1 = 3 then X.gOf "audit" [(tookAt X e.1 e.2.2.1).1.sid, y.word] else 0) e.2.2.1.common := by rw [← ty]; rfl
    exact (common_congr (l := (tookAt X e.1 e.2.2.1).1) h1 h2 (h3.trans sid) ..).trans d.symm
  refine ⟨x, by rw [cut_congr (l := { e.1 with party := j }) tt a.party fs, hx], F.heard ▸ same _ tt (congrArg (· + 1) nn) rfl, fun s => s.2.2 ?_,
    fun H' T rn => ?_⟩
  · have := P.served (a.count ▸ s.1)
    rwa [au, if_pos (by rw [← nn, s.1]), a.task, ← P.link, ← ty]
  · refine ⟨T.t.trans a.task, T.party.trans a.party, ?_, ?_, by rw [T.n, a.count], ?_, ?_, ?_, ?_, T.seeds.trans a.seeds, ?_, ?_⟩
    · rw [T.link]; exact a.parts
    · rw [T.link]; exact a.nonce
    · rw [T.link]; exact a.attempts
    · rw [T.link, P.link]; exact sid
    · rw [T.link, P.link]
      simp only [Here.linkAt, tookAt, hy, Option.getD_some, nn, word, a.nu, Nat.reduceEqDiff]
    · rw [T.link, P.link]
      show (if H.l.n = 2 then (H.landingAt X x e.2.2.1.common).r.audited else H.l.audited) =
        if e.1.n + 1 = 3 then (tookAt X e.1 e.2.2.1).2.1.audited else e.1.audited
      rw [← same (H.linkAt X x e.2.2.1.common) tt (congrArg (· + 1) nn) rfl, nn, a.audited]; exact if_congr (by omega) rfl rfl
    · by_cases z : n = 0
      · exact (rn z).trans a.runs
      · exact (T.kept (a.count ▸ z)).2.2.trans a.runs
    · rw [T.handed, List.take_succ_eq_append_getElem lt, (List.getElem?_eq_some_iff.1 u).2, handedAt_snoc, List.length_take_of_le lt.le, a.handed, a.task, a.count, handOf]
      dsimp only
      rw [hx, Option.getD_some]
      by_cases k0 : t.slots = 0 ∧ n ≠ 1
      · simp only [Task.receives, k0.1, k0.2, if_true, if_false]
      · rw [handed_congr (l := { e.1 with party := j }) (l' := H.linkAt X x _) tt a.party fun k => ?_]
        exact (deal (F.task ▸ k) (not_not.1 fun p => k0 ⟨F.task ▸ k, p⟩)).trans (by rw [show ({ e.1 with party := j } : Link G).last = {} from F.last]; rfl)
/-- The session, the string of the dithers and the audited candidates stay once they are fixed. -/
theorem Told.stays (u : h[n]? = some e) : ∀ (d : ℕ) {e'}, h[n + d]? = some e' →
    (1 ≤ n → e'.1.sid = e.1.sid) ∧ (2 ≤ n → e'.1.ditherSalt = e.1.ditherSalt)
  | 0, e', u' => by cases u.symm.trans u'; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | d + 1, e', u' => by
    obtain ⟨y, v⟩ : ∃ y, h[n + d]? = some y := ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.1 u').1; omega)⟩
    have p := (c.chron.next _ y e' v u').link; have k := (c.chron.each _ y v).count
    obtain ⟨a, b⟩ := Told.stays u d v
    exact ⟨fun o => by rw [p, ← a o]; simp [tookAt, show y.1.n ≠ 0 by omega], fun o => by rw [p, ← b o]; simp [tookAt, show y.1.n + 1 ≠ 2 by omega]⟩
/-- The steps of each party go on, with a plain step, while those of the least party do. -/
theorem Told.flies (u : h[n]? = some e) (j : Party G) : ∃ s k, stepsAfter t j (h.take n) = .send s k ∧ ¬ s.step matches .commit ∧
    (t.slots = 0 → n = 1 → ∀ o, (s.body o).entry = 0) := by
  have lt := (List.getElem?_eq_some_iff.1 u).1; have := c.most
  obtain ⟨s, k, f⟩ := (c.chron.each n e u).flies
  have F := Road.staged G t c.sound.setup c.batch
  obtain ⟨s', k', f'⟩ := F.same i j _ s k f
  obtain ⟨-, -, lk, one⟩ := F.fly j _ s' k' f'
  rw [List.length_map, List.length_take_of_le lt.le] at lk one
  exact ⟨s', k', f', fun a => by have := lk.1 a; omega, one⟩
end Refine.Helped.Coordinator

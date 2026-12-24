import Refine.Yedoma.Proof.Code.Reads
import Refine.SeedEngine.Proof.Relay
import Refine.SeedEngine.Proof.Relay.Unsealing
import Refine.SeedEngine.Proof.After
/-! # The coordinator's code meets its laws -/
noncomputable section
namespace Refine.Yedoma.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Classical Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open _root_.seed_engine.program (Plan Wire Public)
open Common (Bytes)
variable {P : Plan} {r : ℕ} {m : List Bytes}

/-! ## What a round stores -/
theorem put_keeps {u : Option Public} {v : Vec} (hv : v.There) {y : ℕ → Vec} {p : ℕ} (h : (y p).There) : (put u v y p).There := by
  cases u with
  | none => exact h
  | some u =>
    by_cases e : p = u.val
    · simpa [put, e] using hv
    · simpa [put, e] using h
theorem put_at {o : Option Public} {u : Public} (hu : u ∈ o) {v : Vec} (hv : v.There) (y : ℕ → Vec) : (put o v y u.val).There := by
  simpa [put, Option.mem_def.1 hu] using hv
/-- An answer loses no public vector, and stores the sum of a place with no mask. -/
theorem answer_keeps (h : Plain P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) {i : ℕ} (hi : i < (places P r).length) {a : Answer}
    (e : answer P r m i = some a) : (∀ y p, (y p).There → (a.keep y p).There) ∧
      ((step P (places P r)[i]!).mask = none → ∀ u ∈ (step P (places P r)[i]!).public, ∀ y, (a.keep y u.val).There) := by
  have hp := Relay.place_lt h h1 h2 hi
  unfold answer at e
  dsimp only at e
  split at e
  · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 e
    have q (l) : (residuesOf l).There := nofun
    have k (l) : (Vec.k l).There := nofun
    exact ⟨fun y p t => put_keeps (q _) (put_keeps (k _) t), fun _ u hu y => put_at hu (q _) _⟩
  obtain ⟨v, e', rfl⟩ := Option.map_eq_some_iff.1 e
  have tv : v.There := by
    split at e'
    · obtain ⟨k, c⟩ := Option.isSome_iff_exists.1 ‹_›
      cases e'
      exact (Relay.has_unpacked r m i (h.packed hp c).2.2.2).there
    · exact (Relay.has_sumOf (h.sized hp).ring e').there
  refine ⟨fun y p t => ?_, fun c u hu y => ?_⟩ <;> dsimp only
  · split
    exacts [put_keeps tv t, t]
  · rw [if_pos c]; exact put_at hu tv y
theorem fold_keeps {l : List Answer} (h : ∀ a ∈ l, ∀ y p, (y p).There → (a.keep y p).There) {p : ℕ} (y : ℕ → Vec)
    (t : (y p).There ∨ ∃ a ∈ l, ∀ y, (a.keep y p).There) : (l.foldl (fun y a => a.keep y) y p).There := by
  induction l generalizing y with
  | nil => simpa using t
  | cons a l ih =>
    refine ih (fun b hb => h b (by simp [hb])) _ ?_
    rcases t with t | ⟨b, hb, t⟩
    · exact .inl (h a (by simp) y p t)
    · rcases List.mem_cons.1 hb with rfl | hb
      exacts [.inl (t y), .inr ⟨b, hb, t⟩]

/-- The replies of the places with no mask before round k are there. -/
def Stored (P : Plan) (k : ℕ) (y : ℕ → Vec) : Prop := ∀ s ∈ P.steps.val, s.round.val < k → s.mask = none → ∀ u ∈ s.public, (y u.val).There
theorem stored_round (h : Plain P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (ok : Batch.Passes P r m) {y} (S : Stored P r y) :
    Stored P (r + 1) ((Batch.answers P r m).foldl (fun y a => a.keep y) y) := by
  obtain ⟨A, hA, e⟩ := Relay.answers_of_passes ok
  intro s hs lt ma u hu
  rw [e]
  refine fold_keeps (fun a ha => ?_) y ?_
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    exact (answer_keeps h h1 h2 (List.mem_range.1 hi) (hA i (List.mem_range.1 hi))).1
  by_cases c : s.round.val < r
  · exact .inl (S s hs c ma u hu)
  obtain ⟨p, hp, rfl⟩ := SafeRun.exists_step hs
  obtain ⟨i, hi, ei⟩ := List.getElem_of_mem ((h.mem_places h1 h2).2 ⟨hp, by omega⟩)
  have ei : (places P r)[i]! = p := (getElem!_pos _ i hi).trans ei
  exact .inr ⟨A i, List.mem_map_of_mem (List.mem_range.2 hi), (answer_keeps h h1 h2 hi (hA i hi)).2 (ei ▸ ma) u (ei ▸ hu)⟩
theorem exchange_short {rings : List Batch.Ring} (hr : ∀ x ∈ rings, RingOk x) (len : rings.length ≤ 6) {senders l}
    (e : exchange P rings senders m = some l) : ∀ b ∈ l, b.length < 2 ^ 60 := by
  unfold exchange at e
  split at e
  swap
  · cases e
  intro b hb
  have : some b ∈ (ranks P).map (toward P rings senders m) := Codes.mapM_some.1 e ▸ List.mem_map_of_mem hb
  obtain ⟨v, -, ev⟩ := List.mem_map.1 this
  have := eachBytes_le hr
  rw [Relay.toward_length hr ev]; omega
/-- A step that is answered gives short replies, and stores those of its round. -/
theorem answered (h : Plain P) {x : Coordinator} {k : ℕ} {l} (e : x.next = some k) (o : (coordinate P x m).1 = .ok l) :
    (∀ b ∈ l, b.length < 2 ^ 60) ∧ k ≤ rounds P + 1 ∧ (P.run → k ≤ rounds P) ∧ (coordinate P x m).2.next = some (k + 1) ∧
      (Stored P k x.publics → Stored P (k + 1) (coordinate P x m).2.publics) := by
  revert o
  simp only [coordinate, e]
  split
  · nofun
  rename_i turn
  have a : k ≤ rounds P + 1 := by omega
  have b (run : P.run) : k ≤ rounds P := by have : k ≠ rounds P + 1 := fun c => turn (.inr (.inr ⟨run, .inr c⟩)); omega
  split
  · rename_i c
    split
    swap
    · nofun
    rename_i ok
    rintro ⟨⟩
    refine ⟨fun b hb => ?_, a, b, rfl, stored_round h c.1 c.2 ok⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hb
    have := h.repliedTo_lt c.1 c.2 (holder P v)
    have := h.tail_le k
    have : (sumTo P k m v).length ≤ 32 := by
      unfold sumTo; split
      exacts [Relay.tagSum_length.le, Nat.zero_le _]
    rw [List.length_append, (oneChain_holds P h k _ c.1 c.2 ok v hv).1]; omega
  · rename_i c
    intro o
    generalize g : (if k = 0 then exchange P [.K] (ranks P) m else _) = out at o ⊢
    cases out <;> cases o
    refine ⟨?_, a, b, rfl, fun S s hs lt => S s hs ?_⟩
    · split at g
      · exact exchange_short (by simp [okK]) (by simp) g
      · exact exchange_short (fun _ hx => (h.rings_whole hx).ok) h.rings_le g
    · obtain ⟨p, hp, rfl⟩ := SafeRun.exists_step hs
      have := (h.steps p hp).2.2.2.1
      have := (h.steps p hp).2.2.2.2.1
      omega

/-! ## The laws -/
theorem passes (W : Words64) [seed_engine.Ext] (aes : Cipher) : Passes (sight aes) where
  new P n R g h := by
    obtain ⟨c, e, C⟩ := returned ((relays_holds W P h.plain).1 g)
    obtain ⟨c', e', C'⟩ := returned (After.relayGrows_holds W P |>.1 g)
    refine ⟨⟨c, e, P, _, h, C, rfl, fun _ _ => nofun⟩, c', e', P, _, h, C', rfl, fun s hs lt => ?_⟩
    obtain ⟨p, hp, rfl⟩ := SafeRun.exists_step hs
    have := (h.plain.steps p hp).2.2.2.1
    omega
  state c n R k := by
    rintro ⟨P, x, h, C, e, S⟩
    obtain ⟨-, ended, -, digest, tells⟩ := (relays_holds W P h.plain).2 c x C
    refine ⟨reads_of ended fun b hb => ⟨b, rfl, ?_⟩, reads_of digest fun b _ => ⟨b, rfl, trivial⟩,
      fun one => stand h.plan.1 C.publics (fun u hu => ⟨(tells u hu).2.1, (tells u hu).1⟩) fun s hs le => S s hs (by omega)⟩
    rw [e, ← h.plan.2.1] at hb
    exact Bool.eq_iff_iff.2 (hb.trans (Option.some_inj.trans decide_eq_true_iff.symm))
  round c n R k m := by
    rintro ⟨P, x, h, C, e, S⟩
    obtain ⟨o, c', run, ho, C'⟩ := answers_of (f := fun c => seed_engine.relay.Relay.round c m) (outcome (owned ·.val))
      (((relays_holds W P h.plain).2 c x C).1 m)
    have ok (l) (hl : l ∈ (outcome (owned ·.val) o).toOption) : (coordinate P x (owned m.val)).1 = .ok l := by
      obtain ⟨a, b, -, eb, rfl, rfl⟩ := matched ho hl
      exact eb
    refine ⟨_, c', run_bind.2 ⟨_, _, run, run_bind.2 ⟨_, _, run_need.2 ⟨fun l hl => (answered h.plain e (ok l hl)).1, rfl⟩, rfl⟩⟩, fun l hl => ?_⟩
    obtain ⟨-, a, b, next, keep⟩ := answered h.plain e (ok l hl)
    rw [← h.plan.2.1] at a b
    exact ⟨a, fun run => b (h.plan.1.fixed.2.2.trans run), P, _, h, C', next, keep S⟩
  grow c n R k P' n' R' := by
    rintro ⟨P, x, h, C, e, S⟩ h'
    obtain ⟨o, c', run, t⟩ := answers_of (f := fun c => seed_engine.relay.Relay.grow c P') (outcome id)
      ((After.relayGrows_holds W P).2 c x P' h.plain.lengths.2.2.2.2.2.1 C)
    refine ⟨_, c', run, fun ok => ?_⟩
    split at t
    swap
    · rw [t.1] at ok; cases ok
    obtain ⟨r, er, one, -, ext⟩ := ‹∃ r ∈ x.next, _›
    obtain rfl : r = k := Option.mem_unique er e
    refine ⟨P', _, h', t.2, e, fun s hs lt ma u hu => ?_⟩
    obtain ⟨more, em⟩ := ext.earlier.2.1
    rcases List.mem_append.1 (em ▸ hs) with old | new
    · obtain ⟨p, hp, rfl⟩ := SafeRun.exists_step old
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, pu, -⟩ := h.plain.steps p hp
      simpa only [if_pos (pu u hu).1.1] using S _ old lt ma u hu
    · have := ext.steps s (by rw [← em, List.drop_left]; exact new)
      omega

end Refine.Yedoma.Joined

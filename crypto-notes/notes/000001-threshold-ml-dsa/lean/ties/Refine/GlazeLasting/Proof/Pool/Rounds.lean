import Refine.GlazeLasting.Proof.Pool.Steps
import Refine.MoulinUnaided.Proof.Rounds
/-! # Project, the early test, Multiply and the program -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLasting.Pool
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Common (Bytes)
open Mldsa (read Gives)
open Glaze (F Four Runs Words64 Holds Canon Small cshake stream digest two eight four fourOf fp ip text strs)
open GlazeJoined (Key Words context cut keyWith zeros)
open MoulinUnaided.Wire (Awaits Came Chan Coin CoinsIs Field FieldsAre Fits Form Heard Holding Landed LandedIs Parties Round RoundIs Side Sized TossesIs Wide
  branch_err branch_ok calls coinOf commitments len nonces packMod plain plumb residual_err senders tossName vec_at)
attribute [local irreducible] Glaze.Runs
open Glaze (Runs.step Runs.bind Runs.map Runs.some)

theorem seed_ok {ρ ρ' : Run} {dg x} (e : ρ.seed dg x = .ok ρ') : ∃ t, ρ' = { ρ with toss := some t } := by
  unfold Run.seed at e
  cases o : ρ.opens (Strings.tossCommit cshake) ρ.list x <;> rw [o] at e <;> cases e
  exact ⟨_, rfl⟩
theorem early_ok {ρ ρ' : Run} {dg x} (e : ρ.earlySeed dg x = .ok ρ') : ∃ t, ρ' = { ρ with early := t } := by
  unfold Run.earlySeed at e
  cases o : ρ.opens (Tossed.earlyCommit cshake) ρ.roots x <;> rw [o] at e <;> cases e
  exact ⟨_, rfl⟩
theorem rel_some {α β} {R : α → β → Prop} {o b} (h : Option.Rel R o (some b)) : ∃ a, o = some a ∧ R a b := by
  cases h with | some p => exact ⟨_, rfl, p⟩
variable [Ext] (w : Words64) [Requests] [Strings.Laws] [Tossed.Laws] [Relation.Leaves] {R} [Relation.Proves R] [Relation.Fixes R] [Program.Laws] [Session.Base]
  {r : pool.Run} {ρ : Run} {L l} {S} [Session.Laws S] (h : RunIs r ρ) (hl : IsLoaded L l) (on : ρ.On l) (dg : Std.Array U8 64#usize) {Y y}
  (heard : Heard ρ.ch (ρ.ask.fields ρ.round) Y y) (open' : ρ.record = none)
include w h on heard open'
theorem project_runs (K : glaze_joined.keys.Key) (ν) (hk : Small 31 (ip K.tested.kappa)) (e : ρ.round = 2) :
    Runs (r.project K dg Y) (ρ.project R (keyWith K ν) S (bytes dg.val) y).run (Went ρ l) := by
  have big := usize_big
  obtain ⟨s, σ, -, eσ, -, sits⟩ := get_session h (by omega)
  have f := h.2; have seat := f.seat
  rw [e] at heard
  obtain ⟨u1, u2, u3, -⟩ := f.upload (by omega)
  have hd := f.heard (by omega); have lv := f.leaves; have ts := f.toss
  have none' : ρ.toss = none := by by_contra z; have := f.late z; split at this <;> omega
  unfold pool.Run.project Run.project
  refine go_except (total_spec w h.1 seat hd.1 1#u8 (.inl rfl) (m := 96) (by omega) heard) ?_ ?_
  swap
  · intro x a ha
    cases alike_err ha
    simp only [plumb, branch_err]
    exact went_err (residual_err _)
  rintro x ⟨coin, secrets⟩ - ha
  obtain ⟨⟨c, v⟩, rfl, rfl, rfl, ls⟩ := alike_ok ha
  simp only [plumb, branch_ok]
  refine go_except (first_seed_spec w h.1 hd.2 dg v (by simpa [text] using ls)) ?_ ?_
  swap
  · rintro ⟨x, r'⟩ a ha
    cases alike_err ha
    simp only [plumb, branch_err]
    exact went_err (residual_err _)
  rintro ⟨x, r'⟩ ρ' eρ ha
  obtain ⟨_, rfl, h'⟩ := alike_ok ha
  obtain ⟨early, toss, rfl, ht⟩ : ∃ early toss, ρ' = { ρ with early, toss } ∧ (toss = none ↔ ρ.ask.tossed) := by
    split at eρ <;> rename_i t
    · obtain ⟨z, rfl⟩ := early_ok eρ; exact ⟨z, _, rfl, by simp [none', t]⟩
    · obtain ⟨z, rfl⟩ := seed_ok eρ; exact ⟨_, _, rfl, by simp [t]⟩
  obtain ⟨s', es, hs⟩ := rel_some (eσ ▸ h'.session)
  dsimp only at h' es
  simp only [plumb, branch_ok, es, eσ, due, Option.elim, lift_ok]
  refine go_bind (Session.Laws.project c hs) ?_ ?_
  swap
  · rintro ⟨x, s'⟩ a ⟨ha, -⟩
    cases alike_err ha
    simp only [plumb, branch_err]
    exact went_err (residual_err _)
  rintro ⟨x, s''⟩ ⟨data, σ'⟩ ⟨ha, -⟩
  obtain ⟨d, rfl, sent, hs', th⟩ := alike_ok ha
  dsimp only at sent hs' th
  obtain ⟨sized, two⟩ := sized_sends seat.parties sent ⟨sits.1, sits.2.1, sits.2.2.1.trans seat.at'.symm⟩
  have ld : d.val.length ≤ 2 := by rw [← sent.1] at two; simpa [owned] using two
  have h2 : Reads { r' with session := some s'' } { ρ with early, toss, session := some σ' } := { h' with session := .some hs' }
  have fine (leaves caps halves data) (lc : caps.length = ρ.ask.L.blocks) (ll : leaves.length = ρ.ask.L.blocks ∧ (∀ x ∈ leaves, x.length = 48 * ρ.ask.L.per) ∧
      halves.length = if ρ.ask.tossed then 48 * ρ.ask.L.blocks else 0) :
      (Run.send { ρ with early, toss, session := some σ', leaves, caps, halves } data).2.Fine :=
    ⟨f.place, ⟨f.ch.1, f.ch.2.1, f.ch.2.2.1, fun _ => f.ch.2.2.2 (by omega)⟩, fun _ z => by cases z; exact ⟨rfl, open'⟩, f.blocks, nofun,
      fun _ => ⟨u1, u2, lc, σ', rfl, sits.then th⟩, by rw [if_pos (by simp only [Run.send, e]; split <;> omega)]; exact ll,
      fun _ => hd, fun z => by simp [Run.send, e] at z,
      by revert ht; simp only [Run.send, e]; cases ρ.ask.tossed <;> simp, fun z => by simp [Run.send, e] at z, fun z => absurd open' z⟩
  have keeps (leaves caps halves data) : ρ.Keeps (Run.send { ρ with early, toss, session := some σ', leaves, caps, halves } data).2 :=
    ⟨rfl, rfl, rfl, by simp [Run.send, eσ, th.2.2.2.1], fun t => absurd none' t⟩
  have on' : l.load = ρ.load ∧ (some σ' ≠ none → l.store.party = ρ.party) := ⟨on.1, fun _ => on.2 (by simp [eσ])⟩
  simp only [plumb, branch_ok]
  rw [show r'.request.tossed = ρ.ask.tossed from h'.request.tossed]
  split <;> rename_i t <;> simp only [LawfulMonad.bind_assoc, plumb] <;> simp only [e, t, if_true, Bool.false_eq_true, if_false] at lv hd
  · rw [if_neg (by omega)] at lv
    refine go_option (listing_runs w h2 K ν hk ⟨f.place, f.blocks.1, f.blocks.2, u2⟩ (fun _ => hd.2) ⟨lv.1, lv.2, by rw [if_pos t]; exact u3⟩) ?_
    rintro ⟨m, r3⟩ ⟨entry, ρ3⟩ - ⟨hm, le, h3, leaves, caps, halves, e3, q1, q2, q3, -, q4⟩
    dsimp only at hm le h3 e3
    subst e3
    simp only [plumb]
    refine go_pure (spec_bind (MoulinUnaided.Wire.entries_spec m d (by omega)) ?_)
    rintro ⟨all, _⟩ hall
    refine sends_went w h3 ⟨seat.1, seat.2, seat.3, seat.4⟩ (by simp [e]) (by rw [hall, sent.1, ← hm]; rfl) ?_ (fine _ _ _ _ q3 ⟨q1, q2, q4⟩) (keeps _ _ _ _) on'
    simp only [e, Ask.fields, show ρ.ask.tossed = true from t, if_true]
    exact .cons (sized_plain (.inl trivial) (by simpa using le)) sized
  · rw [if_pos (by omega)] at lv
    refine go_pure (spec_bind (MoulinUnaided.Wire.append_val _ d (by simp)) ?_)
    rintro ⟨all, _⟩ hall
    refine sends_went w h2 ⟨seat.1, seat.2, seat.3, seat.4⟩ (by simp [e]) (by rw [hall, ← sent.1]; rfl) ?_
      (fine _ _ _ _ u3 (by rw [if_neg t]; exact lv)) (keeps _ _ _ _) on'
    simpa only [e, Ask.fields, show ρ.ask.tossed = false by simpa using t, Bool.false_eq_true, if_false, List.nil_append] using sized
include hl in
theorem testing_runs (e : ρ.round = 4) : Runs (r.early L dg Y) (ρ.testing S l (bytes dg.val) y).run (Went ρ l) := by
  obtain ⟨s, σ, -, eσ, -, sits⟩ := get_session h (by omega)
  have f := h.2; have seat := f.seat
  rw [e] at heard
  obtain ⟨u1, u2, u3, -⟩ := f.upload (by omega)
  have hd := f.heard (by omega); have lv := f.leaves; have ts := f.toss; have ll := f.listed (by omega)
  unfold pool.Run.early Run.testing
  refine go_except (total_spec w h.1 seat hd.1 2#u8 (.inr rfl) (m := if ρ.ask.tossed then 96 else 64) (by split <;> omega) heard) ?_ ?_
  swap
  · intro x a ha
    cases alike_err ha
    simp only [plumb, branch_err]
    exact went_err (residual_err _)
  rintro x ⟨coin, secrets⟩ - ha
  obtain ⟨⟨c, v⟩, rfl, rfl, rfl, ls⟩ := alike_ok ha
  simp only [plumb, branch_ok]
  refine go_except (second_seed_spec w h.1 ll dg v fun t => by simpa [text, t] using ls) ?_ ?_
  swap
  · rintro ⟨x, r'⟩ a ha
    cases alike_err ha
    simp only [plumb, branch_err]
    exact went_err (residual_err _)
  rintro ⟨x, r'⟩ ρ' eρ ha
  obtain ⟨_, rfl, h'⟩ := alike_ok ha
  obtain ⟨toss, rfl, ht, same⟩ : ∃ toss, ρ' = { ρ with toss } ∧ toss ≠ none ∧ (ρ.toss ≠ none → toss = ρ.toss) := by
    split at eρ <;> rename_i t
    · obtain ⟨z, rfl⟩ := seed_ok eρ; exact ⟨_, rfl, nofun, fun n => by have := f.late n; simp [t, e] at this⟩
    · cases eρ; exact ⟨_, rfl, ts.2 (by simp [t, e]), fun _ => rfl⟩
  obtain ⟨s', es, hs⟩ := rel_some (eσ ▸ h'.session)
  dsimp only at h' es
  simp only [plumb, branch_ok, es, eσ, due, Option.elim, lift_ok]
  have run := Session.Laws.early c r'.channel.digest hs hl (sits.on eσ on)
  rw [show bytes r'.channel.digest.val = ρ.ch.dg from h'.channel.dg] at run
  refine go_bind run ?_ ?_
  swap
  · rintro ⟨x, s'⟩ a ⟨ha, -⟩
    cases alike_err ha
    simp only [plumb, branch_err]
    exact went_err (residual_err _)
  rintro ⟨x, s''⟩ ⟨data, σ'⟩ ⟨ha, -⟩
  obtain ⟨d, rfl, sent, hs', th⟩ := alike_ok ha
  dsimp only at sent hs' th
  obtain ⟨sized, -⟩ := sized_sends seat.parties sent ⟨sits.1, sits.2.1, sits.2.2.1.trans seat.at'.symm⟩
  simp only [plumb, branch_ok]
  refine go_pure (sends_went w (ρ' := { ρ with toss, session := some σ' }) ?_ ⟨seat.1, seat.2, seat.3, seat.4⟩ (by simp [e]) sent.1 (by dsimp only; rw [e]; exact sized)
    ⟨f.place, ⟨f.ch.1, f.ch.2.1, f.ch.2.2.1, fun _ => f.ch.2.2.2 (by omega)⟩, fun _ z => by cases z; exact ⟨rfl, open'⟩, f.blocks, nofun,
      fun _ => ⟨u1, u2, u3, σ', rfl, sits.then th⟩, by revert lv; simp only [Run.send, e]; cases ρ.ask.tossed <;> simp, fun _ => hd, fun _ => ll,
      ⟨fun _ => by simp only [Run.send, e]; split <;> omega, fun _ => ht⟩, fun z => by simp [Run.send, e] at z, fun z => absurd open' z⟩
    ⟨rfl, rfl, rfl, by simp [Run.send, eσ, th.2.2.2.1], fun z => by rw [same z]; rfl⟩ ⟨on.1, fun _ => on.2 (by simp [eσ])⟩)
  exact { h' with session := .some hs' }
omit h on heard open' in
/-- The state ρ' holds a ready session and the program p, after the reply to round p.round + 6. -/
theorem opening_went {ρ' p q σ} (h' : Reads r ρ') (er : r.program = some q) (hp : ProgramIs q p) (eL : p.L = ρ'.ask.L) (rd : p.round + 6 = ρ'.round)
    (seat : Seat ρ') (eσ : ρ'.session = some σ) (ready : σ.stage = 8) (on : ρ'.On l)
    (fine : ∀ round ch waiting program record, ρ'.round ≤ round → ch = ρ'.ch ∨ ch = ρ'.ch.sent → (∀ x ∈ waiting, x.fields = ρ'.ask.fields round ∧ record = none) →
      (record = none → ∃ p ∈ program, p.L = ρ'.ask.L ∧ p.round + 7 = round ∧ p.round ≤ p.L.rounds) → (record ≠ none → 7 ≤ round) →
      Run.Fine { ρ' with round, ch, waiting, program, record }) (wait : ρ'.waiting = none) (open' : ρ'.record = none)
    (keeps : ρ.Keeps ρ') : r.open ⦃ x => Went ρ l x (.ok (ρ'.opening p)) ⦄ := by
  have rounds := hp.fits.1.rounds_le; have := hp.fits.2
  unfold pool.Run.open Run.opening
  simp only [er]
  refine spec_bind (Program.Laws.next hp) ?_
  rintro ⟨o, q'⟩ ⟨rfl, ho⟩
  have none' := p.next_none
  generalize p.next = z at ho none'
  cases ho with
  | none =>
    simp only [plumb, core.option.Option.take, due_some, branch_ok]
    refine spec_bind (Program.Laws.record hp) fun x hx => spec.ret ?_
    have late := none'.1 rfl
    exact ⟨trivial, ⟨{ h' with program := .none, record := .some (eL ▸ hx) },
      fine _ _ _ _ _ le_rfl (.inl rfl) (by simp [wait]) nofun fun _ => by omega⟩, keeps, on, nofun, rfl, fun _ z => by cases eσ.symm.trans z; exact ready⟩
  | @some v x hx =>
    have le : p.round ≤ p.L.rounds := by by_contra c; exact absurd (none'.2 (by omega)) nofun
    have few := hp.fits.1.openings_le p.round
    simp only [plumb, alloc.vec.Vec.deref_mut]
    refine spec_bind (chan_pad (wide w) h'.channel (x := v.slice) hx.1 (by omega)) fun u hu => ?_
    have lu : (MoulinUnaided.Wire.Prep.pending calls ρ'.ch x).length = x.length := by simp [MoulinUnaided.Wire.Prep.pending, Chan.pad]
    have big := usize_big
    refine spec_bind (MoulinUnaided.Wire.write_values_p (by simpa using hu) (by omega)) fun m hm => ?_
    refine sends_went w (ρ' := { ρ' with program := some p }) ?_ ⟨seat.1, seat.2, seat.3, seat.4⟩ (by dsimp only; omega) ?_ ?_ (fine _ _ _ _ _ (Nat.le_succ _) (.inr rfl) (fun _ z => by cases z; exact ⟨rfl, open'⟩)
        (fun _ => ⟨p, rfl, eL, show p.round + 7 = ρ'.round + 1 by omega, le⟩) fun z => absurd open' z) keeps on
    · exact { h' with program := .some hp }
    · simp [one_val, owned, hm]
    dsimp only
    rw [show ρ'.round + 1 = p.round + 7 by omega]
    refine .cons (sized_plain (r := .summed) (.inr rfl) ?_) .nil
    rw [← eL, ← hx.2, ← lu]; simp [packMod, Form.len, Form.mod]
omit h on heard open' w in
theorem Run.Fine.later (f : ρ.Fine) (late : 6 ≤ ρ.round) {σ σ'} (e : ρ.session = some σ) (sits : Sits ρ σ') (ready : σ'.stage = 8) (round ch waiting program record)
    (hr : ρ.round ≤ round) (hc : ch = ρ.ch ∨ ch = ρ.ch.sent) (hw : ∀ x ∈ waiting, x.fields = ρ.ask.fields round ∧ record = none)
    (hp : record = none → ∃ p ∈ program, p.L = ρ.ask.L ∧ p.round + 7 = round ∧ p.round ≤ p.L.rounds) (hx : record ≠ none → 7 ≤ round) :
    Run.Fine { ρ with session := some σ', round, ch, waiting, program, record } := by
  obtain ⟨u1, u2, u3, -⟩ := f.upload (by omega)
  have lv := f.leaves
  rw [if_pos (by split <;> omega)] at lv
  have c : ch.parties = ρ.ch.parties ∧ ch.place = ρ.ch.place ∧ ch.party = ρ.ch.party ∧ ch.task = ρ.ch.task := by rcases hc with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨f.place, ⟨c.1.trans f.ch.1, c.2.1.trans f.ch.2.1, c.2.2.1.trans f.ch.2.2.1, fun _ => c.2.2.2.trans (f.ch.2.2.2 (by omega))⟩, hw, f.blocks,
    fun z => by dsimp only at z; omega, fun _ => ⟨u1, u2, u3, σ', rfl, sits⟩, by rw [if_pos (by dsimp only; split <;> omega)]; exact lv,
    fun _ => f.heard (by omega), fun _ => f.listed (by omega), ⟨fun _ => by dsimp only; split <;> omega, fun _ => f.toss.2 (by split <;> omega)⟩,
    fun _ z => ⟨fun _ z => by cases z; exact ready, hp z⟩, hx⟩
theorem multiplied_runs (wait : ρ.waiting = none) (e : ρ.round = 6) : Runs (r.multiplied Y) (ρ.multiplied S y).run (Went ρ l) := by
  obtain ⟨s, σ, es, eσ, hs, sits⟩ := get_session h (by omega)
  have f := h.2; have seat := f.seat
  have hj : ρ.ch.place < ρ.ask.set.length := seat.at' ▸ seat.place
  rw [e] at heard
  unfold pool.Run.multiplied Run.multiplied
  simp only [es, eσ, due, Option.elim, lift_ok]
  refine go_bind (Session.Laws.multiplied 0#usize hs (by rw [sits.size, sits.1]; exact heard_came seat.parties hj heard (List.prefix_refl _)) ?_) ?_ ?_
  · have := (heard.2.1.2 0 _ (by rw [heard.2.2]; rfl)).2 seat.party
    rw [sits.size, sits.1, sits.2.2.1, ← seat.at']
    simpa [Field.own, Plan.field, seat.parties, Ask.places_signers, hj] using this
  swap
  · rintro ⟨x, s'⟩ a ⟨ha, -⟩
    cases alike_err ha
    simp only [plumb, branch_err]
    exact went_err (residual_err _)
  rintro ⟨x, s'⟩ ⟨v, σ'⟩ ⟨ha, -⟩
  obtain ⟨u, rfl, ⟨hu, -⟩, hs', th⟩ := alike_ok ha
  dsimp only at hu hs' th
  have sits' := sits.then th
  have ready : σ'.stage = 8 := th.2.2.2.2.2
  have used := h.1.request.fits.used
  simp only [plumb, branch_ok]
  refine Runs.step (spec_mono (Session.Base.slots hs') fun a ha => Runs.step (spec_mono (Session.Base.squares hs') fun b hb => ?_))
  have run := Program.Laws.start r.request.far (decide (ρ.place = 0)) h.1.request.layout
    (by rw [h.1.request.far]; exact h.1.request.fits.2.2.2.2.2.trans (by norm_num)) ha hb (by rw [hs'.fine.lasting.2.2.1, sits'.1]; exact used)
    (by rw [hs'.fine.squares (by omega), sits'.1]; exact used) hu
  rw [h.1.request.far] at run
  rw [show decide (r.place = 0#usize) = decide (ρ.place = 0) by rw [← h.1.numbers.2.1]; simp [UScalar.eq_equiv]]
  refine go_except run ?_ ?_
  swap
  · intro x a ha
    cases alike_err ha
    simp only [plumb, branch_err]
    exact went_err (residual_err _)
  intro x p ep ha
  obtain ⟨q, rfl, hq⟩ := alike_ok ha
  obtain ⟨p0, pL, -⟩ := Program.start_round ep
  simp only [plumb, branch_ok]
  have wrap : Run.opening { ρ with session := some σ' } p = Run.opening { ρ with session := some σ', program := some p } p := by unfold Run.opening; cases p.next <;> rfl
  rw [wrap]
  refine go_pure (opening_went w (ρ' := { ρ with session := some σ', program := some p }) ?_ rfl hq pL (by simp [p0, e]) ⟨seat.1, seat.2, seat.3, seat.4⟩ rfl ready
    ⟨on.1, fun _ => on.2 (by simp [eσ])⟩ (f.later (by omega) eσ sits' ready) wait open' ⟨rfl, rfl, rfl, by simp [eσ, th.2.2.2.1], fun _ => rfl⟩)
  exact { h.1 with session := .some hs', program := .some hq }
theorem opened_runs (wait : ρ.waiting = none) (e : 7 ≤ ρ.round) :
    Runs (r.opened Y) (do pure (ρ.opening ((← (due ρ.program : Except _ _)).take (y.values Moulin.P 0))) : Go _).run (Went ρ l) := by
  obtain ⟨s, σ, es, eσ, hs, sits⟩ := get_session h (by omega)
  have f := h.2; have seat := f.seat
  obtain ⟨ready, p, ep, pL, pr, le⟩ := f.program e open'
  obtain ⟨q, eq, hq⟩ := rel_some (ep ▸ h.1.program)
  have ready := ready σ eσ
  rw [← pr] at heard
  unfold pool.Run.opened
  simp only [eq, show ρ.program = some p from ep, due, Option.elim, lift_ok]
  refine go_pure (spec_bind (MoulinUnaided.Wire.values_of (wide w) heard (i := 0#usize) rfl (fun _ => .inl (seat.parties ▸ Ask.old (seat.at' ▸ seat.place)))
    ((h.1.request.fits.layout.openings_le _).trans (by norm_num))) fun v ⟨hv, lv⟩ => ?_)
  refine spec_bind (Program.Laws.take hq le (by simpa using hv) (pL ▸ lv)) fun q' hq' => ?_
  have wrap (p') : ρ.opening p' = Run.opening { ρ with session := some σ, program := some p' } p' := by
    unfold Run.opening; rw [← eσ]
  rw [wrap]
  refine opening_went w (ρ' := { ρ with session := some σ, program := some _ }) ?_ rfl hq' pL (show p.round + 1 + 6 = ρ.round by omega)
    ⟨seat.1, seat.2, seat.3, seat.4⟩ rfl ready ⟨on.1, fun _ => on.2 (by simp [eσ])⟩ (f.later (by omega) eσ sits ready) wait open'
    ⟨rfl, rfl, rfl, by simp [eσ], fun _ => rfl⟩
  exact { h.1 with session := eσ ▸ h.1.session, program := .some hq' }
end Refine.GlazeLasting.Pool

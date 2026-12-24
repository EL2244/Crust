import Refine.GlazeLevers.Proof.Pool.Advance
import Refine.GlazeLevers.Proof.Pool.Steps
/-! # A reply of the chain, and Multiply -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLevers.Pool
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store Sends
open GlazeLasting.Pool hiding Ask Run Next RequestIs TaskIs Requests Reads RunIs NextIs Starts Laws Fns Seat Drawn Went Sits Took
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open glaze_lasting (error.Abort)
open Common (Bytes)
open Mldsa (read Gives)
open Glaze (F Four Runs Words64 Holds Canon Small cshake stream digest two eight four fourOf fp ip text strs Runs.step Runs.bind Runs.map Runs.some)
open GlazeJoined (Key Words context cut keyWith zeros)
open MoulinUnaided.Wire (Awaits Came Chan Coin CoinsIs Field FieldsAre Fits Form Heard Holding Landed LandedIs Parties Round RoundIs Side Sized TossesIs Wide
  branch_err branch_ok calls coinOf commitments len nonces packMod plain plumb readMod residual_err senders tossName vec_at)
attribute [local irreducible] Glaze.Runs
open GlazeLasting.Setup.Turns (slice_range slice_from slice_to)
open MoulinUnaided.Wire (slice_at)

def Went (ρ : Run) (l : Loaded) (x : core.result.Result pool.Next error.Abort × pool.Run) (z : Except error.Abort (Next × Run)) : Prop :=
  Alike (fun n v => NextIs n v.1 ∧ RunIs x.2 v.2 ∧ ρ.Then l (v.1, v.2, l)) x.1 z
theorem Sits.holds {ρ s σ} [Ext] (h : Sits ρ σ) (hs : SessionIs s σ) (late : 7 ≤ σ.stage) : ρ.ask.L.Holds σ.slots σ.products :=
  ⟨by rw [hs.fine.lasting.2.2.1, h.1]; rfl, by rw [hs.fine.products late, h.1]; rfl⟩
/-- The state after a round of the chain. -/
theorem Run.Fine.advanced {ρ : Run} (f : ρ.Fine) (late : ρ.ask.multiply ≤ ρ.round) (open' : ¬ ρ.Over) {σ} (sits : Sits ρ σ) (eight : σ.stage = 8) {word : Bool}
    (fits : (ρ.chain.advance word).Fits ρ.ask.L) {v ps rd spare} (begun : Begun ρ.ask.L ρ.programs v ρ.chain.squared) (lp : ps.length = v.length) (lr : rd.length = ρ.ready.length)
    (p3 : ∀ b, b ∉ ρ.chain.running.map (·.1) → ps[b]! = v[b]!) (p4 : ∀ b, (b, ρ.ask.L.rounds) ∉ ρ.chain.running → rd[b]! = ρ.ready[b]!)
    (p5 : ∀ x ∈ ρ.chain.running, if x.2 = ρ.ask.L.rounds then rd[x.1]! ≠ none else ∃ p ∈ ps[x.1]!, p.L = ρ.ask.L ∧ p.round = x.2 + 1)
    (ls : 1 ≤ ρ.chain.round → spare.length = 5 * ρ.ask.L.groups) (ch waiting round)
    (hc : ch.parties = ρ.ch.parties ∧ ch.place = ρ.ch.place ∧ ch.party = ρ.ch.party ∧ ch.task = ρ.ch.task) (hn : ch.next = (round + 1) % 2 ^ 16) :
    let ρ' : Run := { ρ with ch, waiting, round, session := some σ, programs := ps, ready := rd, spare, chain := ρ.chain.advance word }
    (if ρ'.Over then waiting = none ∧ round = ρ.round else waiting = some ⟨ρ.ask.fields round, []⟩ ∧ round = ρ.round + 1) → ρ'.Fine := by
  intro ρ' hw
  have m := Ask.multiply_le (a := ρ.ask); have c := f.chain.2.1; have R := f.chain.1.2.1
  rw [if_neg open'] at c
  have up : ρ.round ≤ round := by split at hw <;> omega
  obtain ⟨u1, u2, u3, -⟩ := f.upload (by omega)
  refine ⟨f.place, ⟨hc.1.trans f.ch.1, hc.2.1.trans f.ch.2.1, hc.2.2.1.trans f.ch.2.2.1, fun _ => hc.2.2.2.trans (f.ch.2.2.2 (by omega))⟩, fun x e => ?_,
    ⟨f.blocks.1, f.blocks.2.1, lp.trans (begun.1.trans f.blocks.2.2.1), lr.trans f.blocks.2.2.2⟩, fun z => by simp only [ρ'] at z; omega, fun _ => ⟨u1, u2, u3, σ, rfl, sits⟩,
    fun _ => f.heard (by omega), ⟨fun _ => by simp only [ρ']; omega, fun _ => f.toss.2 (by omega)⟩, ⟨fits, ?_, nofun⟩, fun _ _ e => by cases e; exact eight, fun x e => ?_,
    fun b => ?_, fun z => ls (by simpa [ρ', Chain.advance] using z), hn⟩
  · split at hw
    · simp [ρ', hw.1] at e
    · rename_i o; cases hw.1.symm.trans e; exact ⟨rfl, o⟩
  · show ρ.chain.round + 1 = round - ρ.ask.multiply + _
    split <;> rename_i o <;> simp only [o, if_true, if_false] at hw <;> omega
  · obtain ⟨e, lt⟩ := Chain.mem_running.1 e
    change _ < ρ.chain.ready at lt
    rcases (Chain.steps_advance ..).1 e with ⟨t, et, s⟩ | ⟨-, -, s⟩
    swap
    · omega
    obtain rfl : x.2 = t := by split at s <;> omega
    rcases Nat.eq_zero_or_pos x.2 with z | z
    · have := begun.2 x.1
      rw [if_pos (Chain.mem_squared.2 (z ▸ et)), ← p3 x.1 fun c => by
        obtain ⟨y, my, ey⟩ := List.mem_map.1 c
        have := (Chain.mem_running.1 my).1; rw [ey, et] at this; have := Option.some.inj this; omega] at this
      exact z ▸ this
    · have := p5 (x.1, x.2 - 1) (Chain.mem_running.2 ⟨by rw [et]; congr 1; dsimp only; omega, by dsimp only; omega⟩)
      rw [if_neg (by dsimp only; omega)] at this
      simpa only [show x.2 - 1 + 1 = x.2 by omega] using this
  · show rd[b]! ≠ none ↔ (ρ.chain.advance word).steps[b]? = some ρ.chain.ready
    rw [Chain.steps_advance]
    by_cases q : (b, ρ.ask.L.rounds) ∈ ρ.chain.running
    · have := p5 _ q; have e := Chain.mem_running.1 q
      rw [if_pos rfl] at this
      exact ⟨fun _ => .inl ⟨_, e.1, by rw [if_pos e.2, R]⟩, fun _ => this⟩
    · rw [p4 b q, f.ready]
      refine ⟨fun e => .inl ⟨_, e, by simp⟩, ?_⟩
      rintro (⟨t, et, s⟩ | ⟨-, -, s⟩)
      · split at s
        · exact absurd (Chain.mem_running.2 ⟨by rw [et]; congr 1; dsimp only; omega, by dsimp only; omega⟩) q
        · exact s ▸ et
      · omega

variable [Ext] (w : Words64) [Requests] [Layout.Laws] [Program.Laws] [Streams.Laws] [Session.Base] [Chain.Laws] [Plan.Laws] {r : pool.Run} {ρ : Run} {L l}
include w
theorem advance_runs (f : ρ.Fine) (wait : ρ.waiting = none) (late : ρ.ask.multiply ≤ ρ.round) (open' : ¬ ρ.Over) (on : ρ.On l) {dg σ0 σ} (e0 : ρ.session = some σ0)
    (h : Reads r { ρ with ch := { ρ.ch with dg }, session := some σ }) (sits : Sits ρ σ) (eight : σ.stage = 8) (spent : σ.spent = σ0.spent) (sums : Slice U64) {x}
    (hx : Holding sums.val x) (lx : x.length = ρ.chain.values ρ.ask.L) (word : Bool) (waits : word → ρ.chain.Waits) (busy : ¬ ρ.chain.Empty ∨ word) :
    Runs (r.advance sums word) (Run.advance { ρ with ch := { ρ.ch with dg }, session := some σ } x word).run (Went ρ l) := by
  have good := h.request.layout.good
  have small := f.chain.1.small good; have c := f.chain.2.1; have m := Ask.multiply_le (a := ρ.ask); have seat := f.seat
  have fits := f.chain.1.advance waits busy
  have ls := hx.size_eq
  obtain ⟨s, -, hs⟩ := rel_some h.session
  have holds := sits.holds hs (by omega)
  unfold pool.Run.advance Run.advance
  simp only [due, Option.elim, lift_ok]
  refine go_except (begin_all_spec w h ⟨rfl, holds, f.chain.1, f.blocks.2.2.1, f.programs⟩ sums hx lx) ?_ ?_
  swap
  · rintro ⟨z, _⟩ a ha
    cases alike_err ha
    simp only [plumb, branch_err, residual_err]
    exact spec.ret rfl
  rintro ⟨z, r1⟩ v - ha
  obtain ⟨n, rfl, hn, h1, begun⟩ := alike_ok ha
  simp only [plumb, branch_ok]
  refine Runs.step (spec_mono (step_all_spec w h1 ⟨rfl, holds, f.chain.1, begun.1.trans f.blocks.2.2.1, fun y m => ?_⟩ sums hx lx f.blocks.2.2.2 n hn) ?_)
  · have := begun.2 y.1
    rw [if_neg fun c => by have a := Chain.mem_squared.1 c; have b := (Chain.mem_running.1 m).1; rw [a] at b; cases b] at this
    exact this ▸ f.programs y m
  rintro ⟨z, r2⟩ ⟨i, _, rfl, ef, h2, ⟨ps, rd, rfl, lp, lr, p3, p4, p5⟩, li⟩
  dsimp only at hn ef h2 li
  simp only [← hn, ef, lift_ok, plumb, branch_ok]
  refine Runs.step (spec_mono (Chain.Laws.tests h2.chain).2.1 fun now hnow => ?_)
  generalize ey : (if ρ.chain.round = 1 then x.drop i.val else ρ.spare) = y
  refine Runs.step (spec_mono (P₀ := fun u : alloc.vec.Vec U64 => Holding u.val y) ?_ fun u hu => ?_)
  · split <;> rename_i q
    · refine spec_bind (slice_from sums i (by omega)) fun t ht => spec_mono (MoulinUnaided.Wire.to_vec_spec' _ (fun _ => rfl) t) fun u hu => ?_
      rw [← ey, if_pos (hnow.1 q), hu, ht]
      unfold Holding nats at *; rw [List.map_drop, hx, List.map_drop]
    · exact spec.ret (by rw [← ey, if_neg (mt hnow.2 q)]; exact h2.spare)
  have ly : 1 ≤ ρ.chain.round → y.length = 5 * ρ.ask.L.groups := fun z => by
    rw [← ey]; split <;> rename_i q
    · rw [if_pos q] at li; simp; omega
    · exact f.spare (by omega)
  refine Runs.step (spec_mono (Chain.Laws.advance h2.chain (by dsimp only; omega) (by dsimp only; omega) word) fun c' hc' => ?_)
  refine Runs.step (spec_mono (Chain.Laws.tests hc').2.2.2.2 fun o ho => ?_)
  let ρ3 : Run := { ρ with ch := { ρ.ch with dg }, session := some σ, programs := ps, ready := rd, spare := y, chain := ρ.chain.advance word }
  have h3 : Reads { r2 with chain := c', spare := u } ρ3 := { h2 with chain := hc', spare := hu }
  have fine := f.advanced late open' sits eight fits begun lp lr p3 p4 p5 ly
  have keeps (ρ' : Run) (k : (ρ'.ask, ρ'.load, ρ'.place, ρ'.session.map (·.spent), ρ'.sid, ρ'.toss, ρ'.e, ρ'.mu, ρ'.seeds, ρ'.leaves, ρ'.list, ρ'.ready, ρ'.spare) =
      (ρ.ask, ρ.load, ρ.place, some σ.spent, ρ.sid, ρ.toss, ρ.e, ρ.mu, ρ.seeds, ρ.leaves, ρ.list, rd, y)) : ρ.Keeps ρ' := by
    simp only [Prod.mk.injEq] at k
    refine ⟨k.1, k.2.1, k.2.2.1, by simp [k.2.2.2.1, e0, spent], fun _ => by simp [k], fun b t => ?_⟩
    have := f.chained t; have e := (f.ready b).1 t
    rw [k.2.2.2.2.2.2.2.2.2.2.2.1, k.2.2.2.2.2.2.2.2.2.2.2.2, ← ey, if_neg (by omega)]
    exact ⟨p4 b fun q => by have := Chain.mem_running.1 q; rw [e] at this; exact absurd this.2 (by rw [← Option.some.inj this.1]; exact lt_irrefl _), rfl⟩
  have on3 : ρ3.On l := ⟨on.1, fun _ => on.2 (by simp [e0])⟩
  split <;> rename_i q
  · have q : ρ3.Over := ho.1 q
    rw [if_pos q]
    obtain ⟨s3, es3, hs3⟩ := rel_some h3.session
    have last := f.advanced (σ := σ.eraseProducts) late open' sits eight fits begun lp lr p3 p4 p5 ly { ρ.ch with dg } _ _
      ⟨rfl, rfl, rfl, rfl⟩ f.next ((if_pos q).mpr ⟨wait, rfl⟩)
    unfold pool.Run.finish
    simp only [show r2.session = some s3 from es3]
    exact go_pure (spec_bind (Session.Base.eraseProducts hs3) fun s4 hs4 => spec.ret
      ⟨trivial, ⟨{ h3 with session := .some hs4 }, last⟩, keeps _ rfl, ⟨on.1, fun _ => on.2 (by simp [e0])⟩, q, rfl⟩)
  have q : ¬ ρ3.Over := mt ho.2 q
  rw [if_neg q]
  have sent := fine (Chan.sent { ρ.ch with dg }) (some ⟨ρ.ask.fields (ρ.round + 1), []⟩) (ρ.round + 1) ⟨rfl, rfl, rfl, rfl⟩
    (by show (ρ.ch.next + 1) % _ = _; rw [f.next]; omega) ((if_neg q).mpr ⟨rfl, rfl⟩)
  refine go_bind (values_runs w h3 ⟨rfl, holds, fits, sent.blocks.2.2.1, sent.programs⟩) ?_ ?_
  swap
  · intro z a ha
    cases alike_err ha
    simp only [plumb, branch_err, residual_err]
    exact spec.ret rfl
  intro z y hz
  obtain ⟨t, rfl, rfl, lt⟩ := alike_ok hz
  simp only [plumb, branch_ok]
  refine go_pure (spec_bind (send_spec w h3 ⟨seat.1, seat.2, seat.3, seat.4⟩ (by simp only [ρ3]; split at c <;> omega) (data := []) rfl
    (by rw [Ask.fields_chain (by simp only [ρ3]; omega)]; exact .nil) t.deref (by simpa [text] using lt.trans (by norm_num))) ?_)
  rintro ⟨z, r4⟩ ⟨msg, rfl, hm, h4⟩
  rw [deref_val] at hm
  simp only [plumb, branch_ok]
  exact spec.ret ⟨hm, ⟨h4, sent⟩, keeps _ rfl, on3, nofun, rfl⟩
variable {S} [Session.Laws S] (h : RunIs r ρ)
include h
theorem chained_runs (wait : ρ.waiting = none) (late : ρ.ask.multiply ≤ ρ.round) (open' : ¬ ρ.Over) (on : ρ.On l) (y : Slice U8) (ly : y.length < 2 ^ 31) :
    Runs (r.chained y) (ρ.chained S (bytes y.val)).run (Went ρ l) := by
  have big := w.max
  have f := h.2; have q := h.1.request; have m := Ask.multiply_le (a := ρ.ask)
  obtain ⟨s, σ, es, eσ, hs, sits⟩ := get_session h (by omega)
  have small := h.small; have most := f.chain.1.values_le h.good; have few := q.fits.size
  have len : r.request.set.len.val = ρ.size := by rw [Run.size, ← q.set, nats_length]; simp
  obtain ⟨t1, -, t3, t4, -⟩ := Chain.Laws.tests h.1.chain
  have ly : y.val.length < 2 ^ 31 := ly
  unfold pool.Run.chained Run.chained
  simp only [es, eσ, due, Option.elim, lift_ok, core.option.Option.is_some, Option.isSome_some]
  rw [GlazeLasting.Pool.check_eq]
  simp only [if_true, plumb, branch_ok]
  refine Runs.step (spec_mono (Chain.Laws.values h.1.chain q.layout (by omega)) fun n hn => Runs.step (spec_mono (MoulinUnaided.Wire.vector_values n) fun form hform =>
    Runs.step (spec_mono t3 fun waits hw => ?_)))
  have forms : MoulinUnaided.Wire.formsOf (Array.make 1#usize [form]).to_slice.val = [.mod Moulin.P n.val] := by simp [MoulinUnaided.Wire.formsOf, hform]
  have el : MoulinUnaided.Wire.len [Form.mod Moulin.P n.val] = (44 * n.val + 7) / 8 := by simp [MoulinUnaided.Wire.len, Form.len, Form.mod, MoulinUnaided.Wire.bitsOf_P, mul_comm]
  refine Runs.step (spec_mono (MoulinUnaided.Wire.len_spec (by rw [forms]; simp [Form.mod, MoulinUnaided.Wire.bitsOf_P]; omega) (by rw [forms, el]; omega)) fun cut hcut => ?_)
  rw [forms, el] at hcut
  have cast : (UScalar.cast_fromBool .Usize waits).val = if waits then 1 else 0 := by cases waits <;> simp
  refine Runs.step (spec_mono (Usize.add_spec (by rw [cast]; split <;> omega)) fun e he => Runs.step (spec_mono t1 fun first hfirst => ?_))
  rw [← hn, ← hcut]
  generalize em : (if ρ.chain.Waits then cut.val + 1 else cut.val) = m' 
  obtain rfl : e.val = m' := by rw [← em, he, cast]; by_cases c : ρ.chain.Waits <;> simp [c, hw]
  refine Runs.step (spec_mono (P₀ := fun x : Usize => x.val = (if ρ.chain.round = 0 then ρ.ask.plan.carries ρ.size ρ.place else 0) ∧ x.val ≤ 2 ^ 30) ?_ fun more ⟨hm, lm⟩ => ?_)
  · split <;> rename_i c
    · have := (Plan.Laws.lengths r.request.plan r.request.set.len r.place (q.plan ▸ q.fits.plan) (len ▸ few.1) (len ▸ few.2) (by rw [len, h.1.numbers.2.1]; exact f.place)).2.2.2.2
      rw [q.plan, len, h.1.numbers.2.1] at this
      exact spec_mono this fun x hx => ⟨by rw [if_pos (hfirst.1 c), hx], hx ▸ (Plan.small q.fits.plan few.2 _).2.2.2.2⟩
    · exact spec.ret (by simp [mt hfirst.2 c])
  have ce : cut.val ≤ e.val ∧ e.val ≤ cut.val + 1 := by rw [← em]; split <;> omega
  refine Runs.step (spec_mono (Usize.add_spec (by omega)) fun all hall => ?_)
  rw [← hm]
  refine Runs.step (spec_mono (P₀ := fun b : Bool => b = true ↔ (bytes y.val).length = e.val + more.val ∧ Fits [.mod Moulin.P n.val] ((bytes y.val).take cut.val)) ?_ fun b hb => ?_)
  · split <;> rename_i c
    · have c : y.val.length = e.val + more.val := by rw [← hall, ← c]; simp
      refine spec_bind (slice_to y cut (by omega)) fun t ht => spec_mono (MoulinUnaided.Wire.fits_spec (by rw [forms]; simpa using mod_fine (by omega)) (by rw [forms, el]; omega) t)
        fun b hb => by rw [hb, forms, ht, bytes_take]; simp [c]
    · exact spec.ret ⟨nofun, fun z => absurd (UScalar.eq_of_val_eq (by simpa [hall] using z.1)) c⟩
  refine go_except (check_need _ hb) (fun _ _ _ hx => ?_) fun _ _ hx => by
    cases alike_err hx
    simp only [plumb, branch_err, residual_err]
    exact spec.ret rfl
  obtain ⟨_, rfl, ey, fit⟩ := alike_ok hx
  rw [bytes_length] at ey
  simp only [plumb, branch_ok]
  have at' (c : ρ.chain.Waits) : y.index_usize cut = ok y.val[cut.val]! ∧ (bytes y.val)[cut.val]! = byte y.val[cut.val]! := by
    have lt : cut.val < y.val.length := by rw [if_pos c] at em; omega
    exact ⟨slice_at y lt, by simp [bytes, lt]⟩
  have one (x : U8) (k : U8) : byte x = byte k ↔ x = k := ⟨fun z => byte_injective z, congrArg _⟩
  generalize eword : decide (ρ.chain.Waits ∧ (bytes y.val)[cut.val]! = 1) = word
  refine Runs.step (spec_mono (P₀ := fun b : Bool => b = word) ?_ fun b hb => ?_)
  · split <;> rename_i c
    · rw [(at' (hw.1 c)).1, bind_tc_ok]
      exact spec.ret (by rw [← eword, (at' (hw.1 c)).2]; simp [hw.1 c, ← one _ 1#u8]; rfl)
    · exact spec.ret (by simp [← eword, mt hw.2 c])
  subst hb
  refine Runs.step (spec_mono (P₀ := fun z : Bool × Bool => z.1 = b ∧ (z.2 = true ↔ ¬ ρ.chain.Waits ∨ b = true ∨ (bytes y.val)[cut.val]! = 0 ∧ ¬ ρ.chain.Empty)) ?_ ?_)
  · split <;> rename_i c
    · have c := hw.1 c
      refine spec_bind (Pₘ := fun z : Bool => z = true ↔ b = true ∨ (bytes y.val)[cut.val]! = 0 ∧ ¬ ρ.chain.Empty) ?_ fun z hz => spec.ret ⟨rfl, by simp [hz, c]⟩
      split <;> rename_i d
      · exact spec.ret (by simp [d])
      rw [(at' c).1, (at' c).2, bind_tc_ok]
      split <;> rename_i z
      · exact spec_bind t4 fun x hx => spec.ret (by simp [d, z, ← hx]; exact fun _ => rfl)
      · exact spec.ret ⟨nofun, fun a => absurd ((one _ 0#u8).1 (a.resolve_left d).1) z⟩
    · exact spec.ret ⟨rfl, by simp [mt hw.2 c]⟩
  rintro ⟨b', z⟩ ⟨eb, hz⟩
  obtain rfl : b = b' := eb.symm
  simp only [plumb]
  refine go_except (check_need _ hz) (fun _ _ _ hx => ?_) fun _ _ hx => by
    cases alike_err hx
    simp only [plumb, branch_err, residual_err]
    exact spec.ret rfl
  obtain ⟨_, rfl, gate⟩ := alike_ok hx
  simp only [plumb, branch_ok]
  refine Runs.step (spec_mono (slice_to y e (by omega)) fun t ht => Runs.step (spec_mono (Chain.Laws.fold r.channel.digest t (by simp [ht]; omega)) fun a ha => ?_))
  rw [show bytes r.channel.digest.val = ρ.last from h.1.channel.dg, ht, bytes_take] at ha
  refine Runs.step (spec_mono (slice_from y e (by omega)) fun t5 h1 => ?_)
  refine go_bind (P := fun (z : _ × pool.Run) v => Alike (fun _ (u : Unit × Sess) => Sits ρ u.2 ∧ u.2.stage = 8 ∧ u.2.spent = σ.spent ∧
      ∃ s, z.2 = { r with channel := { r.channel with digest := a }, session := some s } ∧ SessionIs s u.2) z.1 v) ?_ ?_ ?_
  · unfold pool.Run.carried
    dsimp only
    refine Runs.step (spec_mono t1 fun b hb => ?_)
    split <;> rename_i c
    · rw [if_pos (hb.1 c), ← bytes_drop, ← h1, ← bind_pure (m := Go) (S.multiplied ..)]
      refine go_bind (Session.Laws.multiplied t5 hs) ?_ ?_
      · rintro ⟨z, s2⟩ ⟨_, σ2⟩ ⟨hz, -⟩
        obtain ⟨_, rfl, -, hs2, th⟩ := alike_ok hz
        exact go_pure (spec.ret ⟨sits.then th, th.2.2.2.2.2, th.2.2.2.1, s2, rfl, hs2⟩)
      · rintro ⟨z, s2⟩ a ⟨hz, -⟩
        cases alike_err hz
        exact spec.ret rfl
    · rw [if_neg (mt hb.2 c)]
      exact go_pure (spec.ret ⟨sits, by rw [f.stage late σ eσ, if_neg (mt hb.2 c)], rfl, s, rfl, hs⟩)
  swap
  · rintro ⟨z, s2⟩ a hz
    cases alike_err hz
    simp only [plumb, branch_err, residual_err]
    exact spec.ret rfl
  rintro ⟨z, _⟩ ⟨_, σ2⟩ hz
  obtain ⟨_, rfl, sits2, eight, spent, s2, rfl, hs2⟩ := alike_ok hz
  simp only [plumb, branch_ok]
  refine Runs.step (spec_mono (slice_to y cut (by omega)) fun t2 h2 => Runs.step (spec_mono (MoulinUnaided.Wire.read_into_p t2 (v := []) rfl (by simp [h2]; omega) (by simp [h2]))
    fun u hu => ?_))
  rw [h2, bytes_take, List.nil_append] at hu
  rw [← ha]
  have waits : b = true → ρ.chain.Waits := fun z => by rw [← eword] at z; exact (of_decide_eq_true z).1
  have hr : Reads { r with channel := { r.channel with digest := a }, session := some s2 } { ρ with ch := { ρ.ch with dg := bytes a.val }, session := some σ2 } :=
    { h.1 with channel := { h.1.channel with dg := rfl }, waiting := h.1.waiting, session := .some hs2 }
  refine advance_runs w f wait late open' on eσ hr sits2 eight spent u.deref
    (by simpa using hu) ((MoulinUnaided.Wire.pack_read MoulinUnaided.Wire.count_P fit).1.trans hn) b waits ?_
  rcases gate with c | c | c
  exacts [.inl fun z => open' ⟨z, c⟩, .inr c, .inl c.2]
theorem multiply_runs (hl : IsLoaded L l) (owes : ρ.Owes) : Runs (r.multiply L) (ρ.multiply l S).run fun x z =>
    Alike (fun m v => text m = v.1 ∧ RunIs x.2 v.2 ∧ ρ.Keeps v.2 ∧ v.2.Due) x.1 z := by
  have big := w.max
  obtain ⟨wait, e⟩ := owes
  have f := h.2; have seat := f.seat; have q := h.1.request; have m := Ask.multiply_le (a := ρ.ask)
  obtain ⟨s, σ, es, eσ, hs, sits⟩ := get_session h (by omega)
  obtain ⟨u1, u2, u3, -⟩ := f.upload (by omega)
  unfold pool.Run.multiply Run.multiply
  simp only [es, eσ, due, Option.elim, lift_ok]
  refine go_bind (Session.Laws.multiply hs hl) ?_ ?_
  swap
  · rintro ⟨x, s'⟩ a ⟨ha, -⟩
    cases alike_err ha
    simp only [plumb, branch_err, residual_err]
    exact spec.ret rfl
  rintro ⟨x, s'⟩ ⟨bits, σ'⟩ ⟨ha, -⟩
  obtain ⟨d, rfl, ⟨rfl, ld⟩, hs', th⟩ := alike_ok ha
  dsimp only at ld hs' th
  have small := (Plan.small q.fits.plan q.fits.size.2 0).2.2.2.1
  rw [sits.1, sits.size, bytes_length] at ld
  simp only [plumb, branch_ok]
  have h2 : Reads { r with session := some s' } { ρ with session := some σ' } := { h.1 with session := .some hs' }
  have seven : σ'.stage = 7 := th.2.2.2.2.2
  refine go_bind (values_runs w h2 ⟨rfl, (sits.then th).holds hs' (by omega), f.chain.1, f.blocks.2.2.1, f.programs⟩) ?_ ?_
  swap
  · intro z a ha
    cases alike_err ha
    simp only [plumb, branch_err, residual_err]
    exact spec.ret rfl
  intro z y hz
  obtain ⟨t, rfl, rfl, lt⟩ := alike_ok hz
  have lt : t.val.length ≤ 2 ^ 30 := by simpa [text] using lt
  simp only [plumb, branch_ok]
  refine go_pure (spec_bind (extend_spec d t.deref (by simp; omega)) fun u hu => ?_)
  have seat2 : Seat { ρ with session := some σ' } := ⟨seat.1, seat.2, seat.3, seat.4⟩
  refine spec_mono (send_spec w h2 seat2 (by dsimp only; omega) (data := []) rfl (by rw [Ask.fields_chain (by dsimp only; omega)]; exact .nil) u.deref (by simp [hu]; omega)) ?_
  rintro ⟨x, r'⟩ ⟨msg, rfl, hm, hr⟩
  rw [deref_val, hu, bytes_append, deref_val] at hm hr
  exact ⟨hm, ⟨hr, f.before (ρ' := { ρ with session := some σ' }) q.fits.blocks.1 (by omega) _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ seat2 (f.ch.2.2.2 (by omega)) ⟨f.blocks.1, f.blocks.2.1, u1, u2, u3⟩ rfl (sits.then th)
    (fun _ => f.heard (by omega)) ⟨fun _ => by omega, fun _ => f.toss.2 (by omega)⟩ fun _ => seven⟩,
    ⟨rfl, rfl, rfl, by simp [Run.send, eσ, th.2.2.2.1], fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩, nofun⟩
end Refine.GlazeLevers.Pool

import Refine.GlazeLevers.Proof.Use.Pool
import Refine.GlazeJoined.Proof.Base.Hash
/-! # A round leaves -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLevers.Pool
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store Sends
open GlazeLasting.Pool hiding Ask Run Next RequestIs TaskIs Requests Reads RunIs NextIs Starts Laws Fns Seat Drawn Went Sits Took
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open Common (Bytes)
open Mldsa (read Gives)
open Glaze (F Four Runs Words64 Holds Canon Small cshake stream digest two eight four fourOf fp ip text strs Runs.step Runs.bind Runs.map Runs.some)
open GlazeJoined (Key Words context cut keyWith zeros)
open MoulinUnaided.Wire (Awaits Came Chan Coin CoinsIs Field FieldsAre Fits Form Heard Holding Landed LandedIs Parties Round RoundIs Side Sized TossesIs Wide
  branch_err branch_ok calls coinOf commitments len nonces packMod plain plumb readMod residual_err senders tossName vec_at)
attribute [local irreducible] Glaze.Runs

variable [Ext] (w : Words64) [Requests] {r : pool.Run} {ρ : Run} (h : Reads r ρ)
/-- The channel is that of the request at the own place. -/
structure Seat (ρ : Run) : Prop where
  (place : ρ.place < ρ.size) (parties : ρ.ch.parties = ρ.ask.ps) (at' : ρ.ch.place = ρ.place) (party : ρ.ch.party)
omit w in
theorem Run.Fine.seat (f : ρ.Fine) : Seat ρ := ⟨f.place, f.ch.1, f.ch.2.1, f.ch.2.2.1⟩
omit w in
theorem due_some {T} (a : T) : pool.due (some a) = ok (.Ok a) := rfl
include w h
omit h in
theorem message_short {c ch R rd} (hc : ChanIs c ch) (hp : ch.party) (hr : RoundIs R ch rd) : (ch.message calls rd).length ≤ 2 ^ 60 := by
  have both := hr.sized.length_eq
  have total := MoulinUnaided.Wire.fields_sum hr.fields.few fun f m => (Field.Fine.forms (wide w) hc.fine (hr.fields.fine f m) ch.place).2.1
  have lens : (rd.fields.zip rd.data).map (fun p => (ch.piece calls p.1 p.2).length) = rd.fields.map fun f => len (f.sent ch.parties ch.place) :=
    List.ext_getElem (by simp [both]) fun i a b => by
      simpa using MoulinUnaided.Wire.piece_length hp ((List.forall₂_iff_get.1 hr.sized).2 i (by simpa using b) (by simp at b; omega))
  show ((rd.fields.zip rd.data).flatMap fun p => ch.piece calls p.1 p.2).length ≤ _
  rwa [List.length_flatMap, lens]
theorem send_spec (s : Seat ρ) (few : ρ.round < 2 ^ 20) {d : alloc.vec.Vec (alloc.vec.Vec U8)} {data} (hd : owned d.val = data)
    (sized : List.Forall₂ (Sized ρ.ch) (ρ.ask.fields (ρ.round + 1)) data) (x : Slice U8) (lx : x.val.length ≤ 2 ^ 40) :
    r.send d x ⦃ y => ∃ m, y.1 = .Ok m ∧ text m = (ρ.send data (bytes x.val)).1 ∧ Reads y.2 (ρ.send data (bytes x.val)).2 ⦄ := by
  have big := w.max
  unfold pool.Run.send
  refine spec_bind (Usize.add_spec (by rw [h.numbers.2.2]; simp; omega)) fun i hi => ?_
  have hi : i.val = ρ.round + 1 := by rw [← h.numbers.2.2]; simpa using hi
  refine spec_bind (Requests.fields i h.request (by omega)) fun v hv => ?_
  simp only [moulin_mpc.channel.Round.new, bind_tc_ok]
  have rd : RoundIs ⟨v, d⟩ ρ.ch ⟨ρ.ask.fields (ρ.round + 1), data⟩ := ⟨by rw [s.parties, ← hi]; exact hv, hd, sized⟩
  have short := message_short w h.channel s.party rd
  refine spec_bind (spec_fixed (send_fixed _ _) (chan_send (wide w) h.channel s.party rd)) ?_
  rintro ⟨o, c⟩ ⟨⟨h1, h2, h3⟩, fixed⟩
  have crs : c.crs_seed = none := (congrArg (·.2.crs_seed) fixed).trans h.idle.1
  rw [Ask.senders_fields, s.parties, Ask.places_signers, if_pos (List.mem_range.2 (s.at' ▸ s.place))] at h3
  obtain ⟨m, rfl, hm⟩ := Option.map_eq_some_iff.1 h3
  simp only [due_some, branch_ok, bind_tc_ok, Std.uncurry_apply_pair]
  rw [← hm, bytes_length] at short
  refine spec_bind (extend_spec m x (by omega)) fun u hu => (spec_ok _).2 ⟨u, rfl, by rw [text, hu, bytes_append, hm]; rfl, { h with
    numbers := ⟨h.numbers.1, h.numbers.2.1, hi⟩, channel := h1, waiting := fun _ e => Option.some.inj e ▸ h2, idle := ⟨crs, nofun⟩ }⟩
theorem size_spec : r.request.entry ⦃ x => x.val = ρ.ask.entry ⦄ := (Requests.counts h.request).2.2.1
omit w in
theorem sid_eq : r.sid = ok r.channel.sid := rfl
omit w in
theorem sid_bytes : bytes r.channel.sid.val = ρ.sid := h.channel.sid
omit w in
theorem set_at {j : ℕ} (hj : j < ρ.size) : j < r.request.set.val.length ∧ r.request.set.val[j]!.val = ρ.ask.set[j]! := by
  have e := h.request.set
  have lt : j < r.request.set.val.length := by rw [← nats_length, e]; exact hj
  exact ⟨lt, by rw [← e]; simp [nats, lt]⟩
end Refine.GlazeLevers.Pool

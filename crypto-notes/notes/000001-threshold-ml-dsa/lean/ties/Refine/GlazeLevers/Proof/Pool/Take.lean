import Refine.GlazeLevers.Proof.Pool.Chained
import Refine.GlazeLevers.Proof.Pool.Upload
/-! # The reply to a round -/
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

variable [Ext] (w : Words64) [Requests] [Layout.Laws] [Program.Laws] [Streams.Laws] [Strings.Laws] [Starts] [Load.Laws] {R} [GlazeSamples.Prover.Laws R]
  [Session.Base] [Class.Laws] [Chain.Laws] [Plan.Laws] {r : pool.Run} {ρ : Run} {L l} {S} [Session.Laws S] (h : RunIs r ρ) (hl : IsLoaded L l)
/-- What take gives, from the state ρ and the store L. -/
def Took (ρ : Run) (L : glaze_lasting_samples.store.Loaded) (l : Loaded) (x : core.result.Result pool.Next glaze_lasting.error.Abort × pool.Run × glaze_lasting_samples.store.Loaded) (z : Except glaze_lasting.error.Abort (Next × Run × Loaded)) : Prop :=
  Alike (fun n v => NextIs n v.1 ∧ RunIs x.2.1 v.2.1 ∧ IsLoaded x.2.2 v.2.2 ∧ ρ.Then l v) x.1 z ∧ ∀ e, z = .error e → x.2.2 = L
include hl in
omit w in
theorem took_on {x : Result (core.result.Result pool.Next glaze_lasting.error.Abort × pool.Run)} {z : Go (Next × Run)} (run : Runs x z.run (Went ρ l)) :
    Runs (do let (a, s) ← x; ok (a, s, L)) ((fun x => (x.1, x.2, l)) <$> z).run (Took ρ L l) := by
  refine go_map run ?_
  rintro ⟨a, s⟩ y hy
  refine spec.ret ⟨?_, fun _ _ => rfl⟩
  rcases alike_either hy with ⟨_, _, rfl, rfl, q⟩ | ⟨_, rfl, rfl⟩
  · exact ⟨q.1, q.2.1, hl, q.2.2⟩
  · rfl
include hl in
omit w in
theorem took_sent {x : Result (core.result.Result (alloc.vec.Vec U8) error.Abort × pool.Run)} {z : Go (Bytes × Run)} (run : Runs x z.run (Sent ρ l)) {f}
    (yes : ∀ m s, f (.Ok m, s) = ok (.Ok (.Send m), s, L)) (no : ∀ e s, f (.Err e, s) = ok (.Err e, s, L)) :
    Runs (x >>= f) ((fun x => (.send x.1, x.2, l)) <$> z).run (Took ρ L l) := by
  refine go_map run ?_
  rintro ⟨a, s⟩ y hy
  rcases alike_either hy with ⟨_, _, rfl, rfl, q⟩ | ⟨_, rfl, rfl⟩
  · rw [yes]; exact spec.ret ⟨⟨q.1, q.2.1, hl, q.2.2⟩, nofun⟩
  · rw [no]; exact spec.ret ⟨rfl, fun _ _ => rfl⟩
include w h hl
theorem test_runs (on : ρ.On l) (dg : Std.Array U8 64#usize) {Y y} (heard : Heard ρ.ch (ρ.ask.plan.fields .early) Y y) (wait : ρ.waiting = none)
    (e : ρ.round + 1 = ρ.ask.multiply) :
    Runs (r.test L dg Y) (do
      let ((x, l), σ) ← S.testEarly (← (due ρ.session : Except _ _)) l (bytes dg.val) y 0
      pure (.write x, { ρ with session := some σ }, l) : Go (Next × Run × Loaded)).run (Took ρ L l) := by
  have m := Ask.multiply_le (a := ρ.ask)
  obtain ⟨s, σ, es, eσ, hs, sits⟩ := get_session h (by omega)
  have f := h.2; have seat := f.seat
  obtain ⟨u1, u2, u3, -⟩ := f.upload (by omega)
  unfold pool.Run.test
  simp only [es, eσ, due, Option.elim, lift_ok]
  refine go_bind (Session.Laws.testEarly dg 0#usize hs hl (sits.on eσ on) (by
    rw [sits.size, sits.1]; exact heard_came seat.parties (seat.at' ▸ seat.place) heard (List.prefix_refl _))) ?_ ?_
  · rintro ⟨x, s', L'⟩ ⟨⟨v, l'⟩, σ'⟩ ⟨⟨ha, -⟩, -⟩
    obtain ⟨a, rfl, ⟨h1, h2, failed, ef⟩, hs', th⟩ := alike_ok ha
    dsimp only at h1 h2 hs' th
    simp only [plumb, branch_ok]
    obtain ⟨-, rfl⟩ := Prod.mk.inj ef
    exact go_pure (spec.ret ⟨⟨h1, ⟨{ h.1 with session := .some hs' }, f.place, f.ch, f.waiting, f.blocks, fun z => by dsimp only at z; omega,
      fun _ => ⟨u1, u2, u3, σ', rfl, sits.then th⟩, f.heard, f.toss, f.chain, fun z => by dsimp only at z; omega, f.programs, f.ready, f.spare, f.next⟩, h2,
      ⟨rfl, rfl, rfl, by simp [eσ, th.2.2.2.1], fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩, ⟨on.1, fun _ => on.2 (by simp [eσ])⟩, ⟨wait, e⟩, _, _, ef⟩, nofun⟩)
  · rintro ⟨x, s', L'⟩ a ⟨⟨ha, -⟩, same⟩
    cases alike_err ha
    simp only [plumb, branch_err, residual_err]
    exact spec.ret ⟨rfl, fun _ _ => same _ rfl⟩
theorem take_runs (K : glaze_joined.keys.Key) (ν) (last) (y0 : Slice U8) (ly : y0.length < 2 ^ 31) (due' : ρ.Due) (on : ρ.On l) (hk : Small 31 (ip K.tested.kappa)) :
    Runs (r.take K L last y0) (ρ.take R (keyWith K ν) l S (last.map (bytes ·.val)) (bytes y0.val)).run (Took ρ L l) := by
  have f := h.2; have seat := f.seat; have big := wide w; have small := h.small; have mul := Ask.multiply_le (a := ρ.ask)
  obtain ⟨rd, ew⟩ := Option.ne_none_iff_exists'.1 due'
  obtain ⟨fields, open'⟩ := f.waiting rd ew
  have er := h.1.numbers.2.2
  have hc : MoulinUnaided.Wire.PartiesAre r.channel.parties ρ.ch.parties := MoulinUnaided.Wire.ChannelIs.are (c := seeded r.channel) h.1.channel
  have old : ¬ ρ.ch.parties.IsNew ρ.place := seat.parties ▸ Ask.old seat.place
  unfold pool.Run.take Run.take
  refine Runs.step (spec_mono (Requests.stage r.round h.1.request (by omega)) fun st hst => Runs.step (spec_mono (Requests.fields r.round h.1.request (by omega)) fun fs hf => ?_))
  rw [er] at hst hf
  rw [show (⟨false, ρ.ask.indices, 0⟩ : Parties) = ρ.ch.parties from seat.parties.symm] at hf
  have forms := fun f m => Field.Fine.forms big hc.fine (hf.fine f m) ρ.place
  refine Runs.step (spec_mono (MoulinUnaided.Wire.common_to_spec hc (fs := fs.deref) (by simpa using hf)) fun u hu => ?_)
  rw [h.1.numbers.2.1, if_neg old, List.append_nil, List.flatMap_congr fun f _ => if_pos (.inl old)] at hu
  have ul : len (MoulinUnaided.Wire.formsOf u.deref.val) ≤ 2 ^ 60 := by
    rw [deref_val, hu, MoulinUnaided.Wire.len_flatMap]; exact MoulinUnaided.Wire.fields_sum hf.few fun f m => (forms f m).2.2.1
  refine Runs.step (spec_mono (MoulinUnaided.Wire.len_ok big (fun a ha => ?_) ul) fun i hi => ?_)
  · obtain ⟨f, m, ha⟩ := List.mem_flatMap.1 (by simpa [hu] using ha); exact (forms f m).1 a (by simp [ha])
  refine Runs.step (spec_mono (MoulinUnaided.Wire.private_to_spec hc (fs := fs.deref) (by simpa using hf)) fun v hv => ?_)
  rw [h.1.numbers.2.1] at hv
  have vl : len (MoulinUnaided.Wire.formsOf v.deref.val) ≤ 2 ^ 60 := by
    rw [deref_val, hv, MoulinUnaided.Wire.len_flatMap]; exact MoulinUnaided.Wire.fields_sum hf.few fun f m => (forms f m).2.2.2.1
  refine Runs.step (spec_mono (MoulinUnaided.Wire.len_ok big (fun a ha => ?_) vl) fun i1 hi1 => ?_)
  · obtain ⟨f, m, ha⟩ := List.mem_flatMap.1 (by simpa [hv] using ha); exact (forms f m).1 a (by simp [ha])
  refine Runs.step (spec_mono (Usize.add_spec (by unfold Wide at big; omega)) fun n hn => ?_)
  rw [hi, hi1, deref_val, deref_val, hu, hv] at hn
  rw [show ρ.onChannel = n.val from hn.symm, ← hst]
  simp only [stage_eq, plumb]
  refine Runs.step (spec_mono (P₀ := fun b : Bool => b = true ↔ stageOf st = .upload ∨ stageOf st = .chain) (by cases st <;> simp [stageOf]) fun b hb => ?_)
  refine Runs.step (spec_mono (P₀ := fun z : Bool => z = true ↔ n.val = (bytes y0.val).length ∨ (stageOf st = .upload ∨ stageOf st = .chain) ∧ n.val < (bytes y0.val).length)
    (by rw [← hb]; split_ifs <;> simp_all [UScalar.eq_equiv]) fun z hz => ?_)
  refine go_except (check_need _ hz) (fun x _ _ hx => ?_) fun x e hx => by
    cases alike_err hx
    simp only [plumb, branch_err, residual_err]
    exact spec.ret ⟨rfl, fun _ _ => rfl⟩
  obtain ⟨_, rfl, gate⟩ := alike_ok hx
  have inside : n.val ≤ (bytes y0.val).length := by omega
  simp only [plumb, branch_ok]
  rw [bytes_length] at inside
  refine Runs.step (spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨n⟩ y0 inside) fun y ⟨hy, _⟩ => ?_)
  rw [show (bytes y0.val).take n.val = bytes y.val by rw [hy, ← bytes_take]; simp [List.slice]]
  simp only [ew, MoulinUnaided.Wire.due, MoulinUnaided.Wire.ok_bind]
  refine go_except (P := fun x z => match z with
      | .ok (v, ch) => ∃ Y, x.1 = .Ok Y ∧ Heard ρ.ch rd.fields Y v ∧ ch = ρ.ch.absorb calls v ∧ ChanIs x.2 ch ∧ x.2.crs_seed = none ∧ x.2.waiting = none
      | .error e => ∃ a, e = .Engine a ∧ x.1 = .Err a)
    (spec_mono (spec_fixed (receive_fixed _ _) (chan_receive (wide w) h.1.channel seat.party (h.1.waiting rd ew) (fun t => by
      rw [fields, show ρ.round = 0 by by_contra z; exact t (f.ch.2.2.2 z), Ask.fields_zero]; simp [nonces]) y))
      fun x ⟨hx, fixed⟩ => ?_) ?_ ?_
  · revert hx
    cases ρ.ch.receive calls rd (bytes y.val) with
    | error a => exact fun hx => ⟨a, rfl, hx⟩
    | ok v => exact fun ⟨Y, e, a, b, c, d, g⟩ => ⟨Y, e, ⟨a, d, b⟩, c, g, (congrArg (·.2.crs_seed) fixed).trans h.1.idle.1, congrArg (·.2.waiting) fixed⟩
  swap
  · rintro ⟨x, c⟩ e ⟨a, rfl, rfl⟩
    simp only [plumb, branch_err, engine_err]
    exact spec.ret ⟨rfl, fun _ _ => rfl⟩
  rintro ⟨x, c⟩ ⟨v, ch⟩ - ⟨Y, rfl, heard, ech, hc, idle⟩
  obtain ⟨sid, dg, ea, keep⟩ := MoulinUnaided.Wire.absorb_eq calls ρ.ch v
  rw [ea] at ech
  subst ech
  dsimp only at hc
  simp only [plumb, branch_ok]
  have test : (if r.round > 0#usize then ok (c, true) else do
        let b1 ← core.cmp.PartialEq.ne.trait_default (core.option.Option.Insts.CoreCmpPartialEqOption
          (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)) last (some c.sid)
        ok (c, b1)) ⦃ x => x.1 = c ∧ (x.2 = true ↔ 0 < ρ.round ∨ last.map (bytes ·.val) ≠ some sid) ⦄ := by
    have es : bytes c.sid.val = sid := hc.sid
    split <;> rename_i z
    · exact spec.ret ⟨rfl, by simp [← h.1.numbers.2.2]; left; scalar_tac⟩
    · have : ¬ 0 < ρ.round := by rw [← h.1.numbers.2.2]; scalar_tac
      cases last <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, core.option.Option.Insts.CoreCmpPartialEqOption.eq, array_eq, this, ← es, Aeneas.Std.Array.eq_iff]
  refine Runs.step (spec_mono test ?_)
  rintro ⟨c', b⟩ ⟨ec, hb⟩
  obtain rfl : c = c' := ec.symm
  simp only [plumb]
  refine go_except (check_need _ hb) ?_ ?_
  swap
  · intro x e hx
    cases alike_err hx
    simp only [plumb, branch_err, residual_err]
    exact spec.ret ⟨rfl, fun _ _ => rfl⟩
  intro x _ _ hx
  obtain ⟨_, rfl, -⟩ := alike_ok hx
  simp only [plumb, branch_ok]
  let ρ1 : Run := { ρ with ch := { ρ.ch with sid, dg, task := none }, waiting := none }
  have h1 : RunIs { r with channel := c } ρ1 := ⟨{ h.1 with channel := hc, waiting := nofun, idle := ⟨idle.1, fun _ => idle.2⟩ }, f.place, ⟨f.ch.1, f.ch.2.1, f.ch.2.2.1, fun _ => rfl⟩, nofun,
    f.blocks, f.first, f.upload, f.heard, f.toss, f.chain, f.stage, f.programs, f.ready, f.spare, f.next⟩
  have heard : Heard ρ1.ch (ρ1.ask.fields ρ1.round) Y v := fields ▸ heard
  have back {x z} (run : Runs x z (Took ρ1 L l)) : Runs x z (Took ρ L l) := run.mono fun a y _ ⟨p, q⟩ => ⟨?_, q⟩
  swap
  · rcases alike_either p with ⟨_, _, e, rfl, p1, p2, p3, ⟨k1, k2, k3, k4, k5, k6⟩, p5⟩ | ⟨_, e, rfl⟩ <;> rw [e]
    · refine ⟨p1, p2, p3, ⟨k1, k2, k3, k4, fun t => (k5 t).trans ?_, k6⟩, p5⟩
      have := f.late t
      rw [show ρ1.sid = ρ.sid from keep (f.ch.2.2.2 (by omega))]
    · rfl
  have ed : bytes r.channel.digest.val = ρ.last := h.1.channel.dg
  refine back ?_
  rw [← ed]
  have hj : ρ1.ch.place < ρ1.ask.set.length := seat.at' ▸ seat.place
  rcases Ask.stage_cases (a := ρ.ask) ρ.round with ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, s⟩ | ⟨e, n', s⟩ | ⟨e, s⟩ | ⟨e, s⟩ <;> rw [s] at hst <;> cases st <;> cases hst <;> simp only [stageOf]
  · exact took_sent hl (upload_runs w h1 hl on K ν hk rfl e) (fun _ _ => by simp only [plumb, branch_ok]) fun _ _ => by simp only [plumb, branch_err, residual_err]
  · refine Runs.step (spec_mono (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨n⟩ y0 inside) fun z ⟨hz, lz⟩ => ?_)
    rw [show (bytes y0.val).drop n.val = bytes z.val by rw [hz, bytes_drop]]
    exact took_sent hl (uploaded_runs w h1 hl on _ (e ▸ heard) z (by omega) e) (fun _ _ => by simp only [plumb, branch_ok]) fun _ _ => by simp only [plumb, branch_err, residual_err]
  · exact took_sent hl (toss_runs w h1 hl on _ (e ▸ heard) e) (fun _ _ => by simp only [plumb, branch_ok]) fun _ _ => by simp only [plumb, branch_err, residual_err]
  · refine took_sent hl (early_runs (ρ := ρ1) w hl on h1.2 h1.1 0#usize (heard_came h1.2.seat.parties hj heard ?_) (by simp [ρ1, Ask.multiply, n', e]) (f.toss.2 (by omega)) fun _ => rfl)
      (fun _ _ => by simp only [plumb, branch_ok]) fun _ _ => by simp only [plumb, branch_err, residual_err]
    simp only [ρ1, e, Ask.fields_three n']; exact List.prefix_refl _
  · exact test_runs w h1 hl on _ (Ask.fields_early e ▸ heard) rfl e
  · exact took_on hl (chained_runs w h1 rfl e open' on y0 ly)
end Refine.GlazeLevers.Pool

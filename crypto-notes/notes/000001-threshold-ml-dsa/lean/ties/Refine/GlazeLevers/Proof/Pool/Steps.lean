import Refine.GlazeLevers.Proof.Pool.Toss
import Refine.GlazeLevers.Proof.Pool.List
import Refine.GlazeLasting.Proof.Setup.Transfers.Base
/-! # The rounds from the reply to Upload to the early test -/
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

def Sent (ρ : Run) (l : Loaded) (x : core.result.Result (alloc.vec.Vec U8) error.Abort × pool.Run) (z : Except error.Abort (Bytes × Run)) : Prop :=
  Alike (fun m v => text m = v.1 ∧ RunIs x.2 v.2 ∧ ρ.Then l (.send v.1, v.2, l)) x.1 z
def Sits (ρ : Run) (σ : Sess) : Prop := σ.plan = ρ.ask.plan ∧ σ.pairs.set = ρ.ask.set ∧ σ.pairs.place = ρ.place ∧ σ.load = ρ.load
theorem Sits.then {ρ σ σ' n} (h : Sits ρ σ) (t : σ.Then n σ') : Sits ρ σ' := by
  obtain ⟨a, b, c, -⟩ := t
  rw [Sits, a, b, c]; exact h
theorem Sits.size {ρ σ} (h : Sits ρ σ) : σ.size = ρ.ask.set.length := by rw [Sess.size, h.2.1]
theorem Sits.on {ρ σ l} (h : Sits ρ σ) (e : ρ.session = some σ) (on : ρ.On l) : σ.On l := fun _ => by
  rw [on.2 (by simp [e]), Pairs.party, h.2.1, h.2.2.1]; rfl
/-- A round before the chain leaves, or Multiply does. -/
theorem Run.Fine.before [Ext] {ρ ρ' : Run} (f : ρ.Fine) (g : 1 ≤ ρ.ask.L.blocks) (lt : ρ.round < ρ.ask.multiply) (data x)
    (same : ρ'.ask = ρ.ask ∧ ρ'.round = ρ.round ∧ ρ'.chain = ρ.chain ∧ ρ'.programs = ρ.programs ∧ ρ'.ready = ρ.ready ∧ ρ'.ch.next = ρ.ch.next) (seat : Seat ρ') (task : ρ'.ch.task = none)
    (lens : ρ'.seeds.length = ρ.ask.L.blocks ∧ ρ'.mu.length = ρ.ask.L.blocks ∧ ρ'.rnds.length = 1 ∧ ρ'.e.length = ρ.ask.L.coins ∧
      ρ'.leaves.length = ρ.ask.L.blocks ∧ ∀ x ∈ ρ'.leaves, x.length = 48 * ρ.ask.L.per) {σ} (e : ρ'.session = some σ) (sits : Sits ρ' σ)
    (heard : 1 ≤ ρ.round → ρ'.pieces.length = 128 * ρ'.size ∧ ρ'.list.length = ρ'.size * ρ'.ask.entry) (toss : ρ'.toss ≠ none ↔ 2 ≤ ρ.round)
    (stage : ρ.round + 1 = ρ.ask.multiply → σ.stage = 7) : (ρ'.send data x).2.Fine := by
  obtain ⟨c, o, -⟩ := f.early g lt
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := same
  have zero : ρ.chain.round = 0 := by rw [c]; rfl
  have o' : ¬ (ρ'.send data x).2.Over := by rw [Run.Over, show (ρ'.send data x).2.chain = ρ.chain from s3]; exact o
  refine ⟨seat.1, ⟨seat.2, seat.3, seat.4, fun _ => task⟩, fun _ z => by cases z; exact ⟨rfl, o'⟩, ?_, nofun, fun _ => ?_, fun z => heard (by simpa [Run.send, s2] using z), ?_,
    ?_, fun z _ m => ?_, ?_, ?_, fun z => ?_,
    by show (ρ'.ch.next + 1) % _ = (ρ'.round + 1 + 1) % _; rw [s6, s2, f.next]; omega⟩
  · simpa only [Run.send, s1, s4, s5] using ⟨lens.1, lens.2.1, f.blocks.2.2⟩
  · simpa only [Run.send, s1] using ⟨lens.2.2.1, lens.2.2.2.1, lens.2.2.2.2, σ, e, s1 ▸ sits⟩
  · simp only [Run.send, s2, toss]; omega
  · rw [if_neg o']; simp only [Run.send, s1, s2, s3]; exact ⟨f.chain.1, by omega, f.chain.2.2⟩
  · simp only [Run.send, s1, s2, s3, e, Option.mem_def, Option.some.injEq] at z m ⊢; rw [if_pos zero, ← m]; exact stage (by omega)
  · simpa only [Run.send, s1, s3, s4] using f.programs
  · simpa only [Run.send, s3, s5] using f.ready
  · simp only [Run.send, s3] at z; omega
theorem empty_bytes : bytes (Std.Array.empty U8).to_slice.val = [] := rfl
variable [Ext] (w : Words64) [Requests] {r : pool.Run} {ρ : Run} {L l}
omit w in
theorem get_session (h : RunIs r ρ) (late : 1 ≤ ρ.round) : ∃ s σ, r.session = some s ∧ ρ.session = some σ ∧ SessionIs s σ ∧ Sits ρ σ := by
  obtain ⟨-, -, -, σ, e, k⟩ := h.2.upload late
  obtain ⟨s, es, hs⟩ := rel_some ((show _ = some σ from e) ▸ h.1.session)
  exact ⟨s, σ, es, e, hs, k⟩
include w
theorem sends_sent {ρ'} (h : Reads r ρ') (s : Seat ρ') (few : ρ'.round < 2 ^ 20) {d : alloc.vec.Vec (alloc.vec.Vec U8)} {data} (hd : owned d.val = data)
    (sized : List.Forall₂ (Sized ρ'.ch) (ρ'.ask.fields (ρ'.round + 1)) data) (x : Slice U8) (lx : x.val.length ≤ 2 ^ 40) {y} (ey : bytes x.val = y)
    (fine : (ρ'.send data y).2.Fine) (keeps : ρ.Keeps (ρ'.send data y).2) (on : ρ'.On l) : r.send d x ⦃ z => Sent ρ l z (.ok (ρ'.send data y)) ⦄ :=
  spec_mono (send_spec w h s few hd sized x lx) fun _ ⟨_, e, hm, hr⟩ => by
    subst ey; rw [Sent, e]; exact ⟨hm, ⟨hr, fine⟩, keeps, on, nofun, rfl⟩

variable [Class.Laws] [Chain.Laws] [Plan.Laws] [Strings.Laws] {S} [Session.Laws S] (h : RunIs r ρ) (hl : IsLoaded L l) (on : ρ.On l) (dg : Std.Array U8 64#usize) {Y y}
include h hl on
theorem uploaded_runs (heard : Heard ρ.ch (ρ.ask.fields 1) Y y) (x : Slice U8) (lx : x.length < 2 ^ 31) (e : ρ.round = 1) :
    Runs (r.uploaded L dg Y x) (ρ.uploaded l S (bytes dg.val) y (bytes x.val)).run (Sent ρ l) := by
  have big := w.max
  obtain ⟨s, σ, es, eσ, hs, sits⟩ := get_session h (by omega)
  have f := h.2; have seat := f.seat; have q := h.1.request
  have hj : ρ.ch.place < ρ.ask.set.length := seat.at' ▸ seat.place
  have m := Ask.multiply_le (a := ρ.ask); have few := q.fits.size
  rw [Ask.fields_one] at heard
  have l0 := heard_length seat.parties hj heard (i := 0) rfl trivial
  have l1 := heard_length seat.parties hj heard (i := 1) rfl trivial
  obtain ⟨u1, u2, u3, -⟩ := f.upload (by omega)
  have len : r.request.set.len.val = ρ.size := by rw [Run.size, ← q.set, nats_length]; simp
  have none' : ρ.toss = none := by by_contra z; have := f.late z; omega
  obtain ⟨-, c1, c2, -⟩ := Plan.Laws.lengths r.request.plan r.request.set.len r.place (q.plan ▸ q.fits.plan) (len ▸ few.1) (len ▸ few.2) (by rw [len, h.1.numbers.2.1]; exact f.place)
  rw [q.plan, len] at c1 c2; rw [h.1.numbers.2.1] at c2
  have small := Plan.small q.fits.plan (s := ρ.size) few.2 ρ.place
  unfold pool.Run.uploaded Run.uploaded
  refine Runs.step (spec_mono c1 fun n hn => Runs.step (spec_mono c2 fun i hi => Runs.step (spec_mono (Usize.add_spec (by omega)) fun k hk => ?_)))
  simp only [← hn, ← hi]
  refine go_except (check_need _ (p := n.val + i.val ≤ (bytes x.val).length) (by simp [hk])) (fun _ _ _ hx => ?_) fun _ _ hx => by
    cases alike_err hx
    simp only [plumb, branch_err, residual_err]
    exact spec.ret rfl
  obtain ⟨_, rfl, inside⟩ := alike_ok hx
  rw [bytes_length] at inside
  simp only [plumb, branch_ok, es, eσ, due, Option.elim, lift_ok]
  refine Runs.step (spec_mono (slice_to x n (by omega)) fun t ht => Runs.step (spec_mono (Chain.Laws.fold r.channel.digest t (by simp [ht] at lx ⊢; omega)) fun a ha => ?_))
  rw [show bytes r.channel.digest.val = ρ.last from h.1.channel.dg, ht, bytes_take] at ha
  refine Runs.step (spec_mono (slice_to x n (by omega)) fun t1 h1 => Runs.step (spec_mono (slice_range x n k ⟨by omega, by omega⟩) fun t2 h2 =>
    Runs.step (spec_mono (slice_from x k (by omega)) fun t3 h3 => ?_)))
  have run := Session.Laws.uploaded dg 2#usize t1 t2 t3 hs hl (sits.on eσ on) (by
    rw [sits.size, sits.1]; exact heard_came seat.parties hj heard (List.prefix_refl _)) (by simp [h3] at lx ⊢; omega)
  rw [h1, h2, h3, bytes_take, bytes_take, bytes_drop, bytes_drop, hk, Nat.add_sub_cancel_left] at run
  refine go_bind run ?_ ?_
  swap
  · rintro ⟨x, s'⟩ a ⟨ha, -⟩
    cases alike_err ha
    simp only [plumb, branch_err, residual_err]
    exact spec.ret rfl
  rintro ⟨z, s'⟩ ⟨_, σ'⟩ ⟨hz, -⟩
  obtain ⟨_, rfl, -, hs', th⟩ := alike_ok hz
  dsimp only at hs' th
  simp only [plumb, branch_ok]
  refine go_bind (P := fun (z : _ × pool.Run) v => Alike (fun (d : alloc.vec.Vec (alloc.vec.Vec U8)) (u : List Bytes × Sess) => owned d.val = u.1 ∧ d.val.length ≤ 1 ∧
      List.Forall₂ (Sized ρ.ch) (if ρ.ask.hashed then ρ.ask.plan.fields .project else []) u.1 ∧ Sits ρ u.2 ∧ u.2.spent = σ.spent ∧
      ∃ s, z.2 = { r with channel := { r.channel with digest := a }, session := some s } ∧ SessionIs s u.2) z.1 v) ?_ ?_ ?_
  · unfold pool.Run.hashed
    dsimp only
    refine Runs.step (spec_mono (hashed_spec q) fun b hb => ?_)
    split <;> rename_i c
    · rw [if_pos (hb.1 c), if_pos (hb.1 c), ← ha, ← bind_pure (m := Go) (S.project ..)]
      refine go_bind (Session.Laws.project a hs') ?_ ?_
      · rintro ⟨z, s2⟩ ⟨data, σ2⟩ ⟨hz, -⟩
        obtain ⟨d, rfl, sent, hs2, th2⟩ := alike_ok hz
        obtain ⟨sized, one⟩ := sized_sends seat.parties sent ⟨(sits.then th).1, (sits.then th).2.1, (sits.then th).2.2.1.trans seat.at'.symm⟩
        exact go_pure (spec.ret ⟨sent.1, by rw [← sent.1] at one; simpa [owned] using one.le, sized, (sits.then th).then th2, th2.2.2.2.1.trans th.2.2.2.1, s2, rfl, hs2⟩)
      · rintro ⟨z, s2⟩ a ⟨hz, -⟩
        cases alike_err hz
        exact spec.ret rfl
    · rw [if_neg (mt hb.2 c), if_neg (mt hb.2 c)]
      exact go_pure (spec.ret ⟨rfl, by simp, .nil, sits.then th, th.2.2.2.1, s', rfl, hs'⟩)
  swap
  · rintro ⟨z, s2⟩ a hz
    cases alike_err hz
    simp only [plumb, branch_err, residual_err]
    exact spec.ret rfl
  rintro ⟨z, _⟩ ⟨data, σ2⟩ hz
  obtain ⟨d, rfl, hd, ld, sized, sits2, spent, s2, rfl, hs2⟩ := alike_ok hz
  dsimp only at hd sized sits2 spent hs2
  simp only [plumb, branch_ok, to_vec_eq]
  refine go_pure (spec_bind (MoulinUnaided.Wire.common_spec (wide w) heard.1 (i := 0#usize) (by rw [heard.2.2]; simp)) fun c0 h0 => ?_)
  refine spec_bind (MoulinUnaided.Wire.common_spec (wide w) heard.1 (i := 1#usize) (by rw [heard.2.2]; simp)) fun c1 h1 => ?_
  have l64 : ρ.rnds[0]!.length = 64 := h.1.tosses.2.2.2.1 _ (by rw [getElem!_pos ρ.rnds _ (by omega)]; exact List.getElem_mem _)
  refine spec_bind (MoulinUnaided.Wire.tosses_opening h.1.tosses (i := 1#u8) (by simp; omega)) fun o ho => ?_
  have ho : bytes o.val = ρ.rnds[0]! := by rw [ho]; simp [u1]
  have lo : o.val.length = 64 := by rw [← bytes_length, ho, l64]
  step as ⟨v, hv⟩
  rw [Glaze.array_zeroize _ 0#u8 fun _ => rfl]
  simp only [plumb]
  refine spec_bind (MoulinUnaided.Wire.append_val _ d (by rw [one_val]; simp; omega)) ?_
  rintro ⟨all, _⟩ hall
  simp only [plumb]
  let ρ1 : Run := { ρ with ch := { ρ.ch with dg := Chain.fold ρ.last ((bytes x.val).take n.val) }, session := some σ2, pieces := y.common.getD 0 [], list := y.common.getD 1 []
                           secret := zeros 32 }
  have seat1 : Seat ρ1 := ⟨seat.1, seat.2, seat.3, seat.4⟩
  have hr : Reads { r with channel := { r.channel with digest := a }, session := some s2, pieces := ⟨c0⟩
                           listed := { r.listed with list := ⟨c1⟩, secret := Array.repeat 32#usize 0#u8 } } ρ1 := { h.1 with
    channel := { h.1.channel with dg := ha }, waiting := h.1.waiting, session := .some hs2, pieces := ⟨h.1.pieces.1, h0⟩, heard := h1, secret := by simp [ρ1, bytes, zeros]; rfl }
  refine sends_sent w (ρ := ρ) hr seat1 (by simp [ρ1, e]) (by rw [hall, one_val, ← hd, ← ho, ← h.1.secret]; simp [owned, hv]) ?_ _ (by simp) empty_bytes
    (f.before (ρ' := ρ1) q.fits.blocks.1 (by omega) _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ seat1 (f.ch.2.2.2 (by omega)) ⟨f.blocks.1, f.blocks.2.1, u1, u2, u3⟩ rfl sits2
      (fun _ => ⟨by simp only [ρ1, l0]; simp [Run.size, mul_comm, MoulinUnaided.Wire.len], by simpa [ρ1, Run.size] using l1⟩) (by simp [ρ1, none', e]) (by omega))
    ⟨rfl, rfl, rfl, by simp [Run.send, ρ1, eσ, spent], fun t => absurd none' t, fun _ _ => ⟨rfl, rfl⟩⟩ ⟨on.1, fun _ => on.2 (by simp [eσ])⟩
  simp only [ρ1, e]
  rw [Ask.fields_two]
  exact .cons (sized_plain (.inl trivial) (by rw [List.length_append, l64, ← h.1.secret]; simp [MoulinUnaided.Wire.len])) sized
omit h in
/-- K3 and the early test, from a state ρ' that differs from ρ in the toss alone. -/
theorem early_runs (f : ρ.Fine) {ts toss} (h : Reads r { ρ with tossed := ts, toss }) (i : Usize) (came : Came Y y ρ.ask.set.length i.val (ρ.ask.plan.fields .project))
    (e : ρ.round + 2 = ρ.ask.multiply) (seeded : toss ≠ none) (keep : ρ.toss ≠ none → toss = ρ.toss) :
    Runs (r.early L Y i) (Run.early { ρ with tossed := ts, toss } l S y i.val).run (Sent ρ l) := by
  have m := Ask.multiply_le (a := ρ.ask); have seat := f.seat
  obtain ⟨u1, u2, u3, σ, eσ, sits⟩ := f.upload (by omega)
  have eσ : ρ.session = some σ := eσ
  have sits : Sits ρ σ := sits
  obtain ⟨s, es, hs⟩ := rel_some (eσ ▸ h.session)
  unfold pool.Run.early Run.early
  simp only [es, eσ, due, Option.elim, lift_ok]
  refine go_bind (Session.Laws.projected i hs (by rw [sits.size, sits.1]; exact came)) ?_ ?_
  swap
  · rintro ⟨x, s'⟩ a ⟨ha, -⟩
    cases alike_err ha
    simp only [plumb, branch_err, residual_err]
    exact spec.ret rfl
  rintro ⟨z, s'⟩ ⟨_, σ'⟩ ⟨hz, -⟩
  obtain ⟨_, rfl, -, hs', th⟩ := alike_ok hz
  dsimp only at hs' th
  simp only [plumb, branch_ok]
  have run := Session.Laws.early r.tossed r.channel.digest hs' hl (fun z => by rw [th.1]; exact sits.on eσ on (z.trans th.2.2.1))
  rw [show bytes r.channel.digest.val = ρ.ch.dg from h.channel.dg, h.pieces.1] at run
  refine go_bind run ?_ ?_
  swap
  · rintro ⟨x, s'⟩ a ⟨ha, -⟩
    cases alike_err ha
    simp only [plumb, branch_err, residual_err]
    exact spec.ret rfl
  rintro ⟨z, s2⟩ ⟨data, σ2⟩ ⟨hz, -⟩
  obtain ⟨d, rfl, sent, hs2, th2⟩ := alike_ok hz
  dsimp only at sent hs2 th2
  obtain ⟨sized, -⟩ := sized_sends seat.parties sent ⟨(sits.then th).1, (sits.then th).2.1, (sits.then th).2.2.1.trans seat.at'.symm⟩
  simp only [plumb, branch_ok]
  let ρ1 : Run := { ρ with tossed := ts, toss, session := some σ2 }
  have seat1 : Seat ρ1 := ⟨seat.1, seat.2, seat.3, seat.4⟩
  refine go_pure ?_
  have hr : Reads { r with session := some s2 } ρ1 := { h with session := .some hs2 }
  exact (sends_sent w (ρ := ρ) hr seat1 (by simp [ρ1]; omega) sent.1 (by rw [Ask.fields_early (by simpa [ρ1] using e)]; exact sized) _ (by simp)
    empty_bytes (f.before (ρ' := ρ1) h.request.fits.blocks.1 (by omega) _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ seat1 (f.ch.2.2.2 (by omega)) ⟨f.blocks.1, f.blocks.2.1, u1, u2, u3⟩ rfl
      ((sits.then th).then th2) (fun _ => f.heard (by omega)) ⟨fun _ => by omega, fun _ => seeded⟩ (by omega))
    ⟨rfl, rfl, rfl, by simp [Run.send, ρ1, eσ, th2.2.2.2.1, th.2.2.2.1], fun t => by simp [Run.send, ρ1, keep t, Run.sid, Chan.sent], fun _ _ => ⟨rfl, rfl⟩⟩
    ⟨on.1, fun _ => on.2 (by simp [eσ])⟩)
theorem toss_runs (heard : Heard ρ.ch (ρ.ask.fields 2) Y y) (e : ρ.round = 2) :
    Runs (pool.Run.impl.toss r L dg Y) (ρ.tossing' l S (bytes dg.val) y).run (Sent ρ l) := by
  have big := w.max
  obtain ⟨s, σ, es, eσ, hs, sits⟩ := get_session h (by omega)
  have f := h.2; have seat := f.seat; have q := h.1.request
  have hj : ρ.ch.place < ρ.ask.set.length := seat.at' ▸ seat.place
  have few : ρ.size ≤ 32 := q.fits.size.2
  rw [Ask.fields_two] at heard
  obtain ⟨u1, u2, u3, -⟩ := f.upload (by omega)
  have hd := f.heard (by omega)
  have none' : ρ.toss = none := by by_contra z; have := f.late z; omega
  unfold pool.Run.impl.toss Run.tossing'
  refine go_except (total_spec w h.1 seat hd.1 hd.2 heard) ?_ ?_
  swap
  · intro x a ha
    cases alike_err ha
    simp only [plumb, branch_err, residual_err]
    exact spec.ret rfl
  rintro x ⟨sum, secrets⟩ - ha
  obtain ⟨⟨c, v⟩, rfl, rfl, rfl, ls⟩ := alike_ok ha
  have lv : v.val.length = ρ.size * 32 := by simpa [text] using ls
  simp only [plumb, branch_ok, moulin_mpc.toss.Coin.on, MoulinUnaided.Wire.coin_stream _ (show (0#usize).val < 2 ^ 16 ∧ (0#usize).val < 2 ^ 16 by simp)]
  refine Runs.step (spec_mono (MoulinUnaided.Wire.stream_bytes (MoulinUnaided.Wire.yields_opened ..) 64#usize) fun ⟨ts, _⟩ ⟨hts, _⟩ => ?_)
  simp only [plumb]
  refine Runs.step (spec_mono (Strings.Laws.tossSeed _ _ dg v.deref (by simp) (by simp; omega)) fun a ha => ?_)
  rw [to_slice_val, q.key, q.sn, deref_val, ← text] at ha
  have ets : bytes ts.val = (Coin.stream calls ⟨ρ.sid, 1, bytes c.val⟩ 0 0).first 64 := by rw [hts, ← sid_bytes h.1]; rfl
  rw [← ets, ← ha]
  have h1 : Reads { r with tossed := ts, toss := some a } { ρ with tossed := bytes ts.val, toss := some (bytes a.val) } := { h.1 with pieces := ⟨rfl, h.1.pieces.2⟩, toss := rfl }
  refine Runs.step (spec_mono (hashed_spec q) fun b hb => ?_)
  split <;> rename_i c
  · have c := hb.1 c
    rw [if_pos c] at heard ⊢
    exact early_runs w hl on f h1 1#usize (heard_came seat.parties hj heard (List.prefix_refl _)) (by simp [Ask.multiply, c, e]) nofun fun t => absurd none' t
  have c := mt hb.2 c
  rw [if_neg c]
  simp only [es, eσ, due, Option.elim, lift_ok]
  refine go_bind (Session.Laws.project ts hs) ?_ ?_
  swap
  · rintro ⟨x, s'⟩ a ⟨ha, -⟩
    cases alike_err ha
    simp only [plumb, branch_err, residual_err]
    exact spec.ret rfl
  rintro ⟨z, s2⟩ ⟨data, σ2⟩ ⟨hz, -⟩
  obtain ⟨d, rfl, sent, hs2, th⟩ := alike_ok hz
  dsimp only at sent hs2 th
  obtain ⟨sized, -⟩ := sized_sends seat.parties sent ⟨sits.1, sits.2.1, sits.2.2.1.trans seat.at'.symm⟩
  simp only [plumb, branch_ok]
  let ρ1 : Run := { ρ with tossed := bytes ts.val, toss := some (bytes a.val), session := some σ2 }
  have seat1 : Seat ρ1 := ⟨seat.1, seat.2, seat.3, seat.4⟩
  have m : ρ.ask.multiply = 5 := if_neg c
  refine go_pure ?_
  have hr : Reads { r with tossed := ts, toss := some a, session := some s2 } ρ1 := { h1 with session := .some hs2 }
  exact (sends_sent w (ρ := ρ) hr seat1 (by simp [ρ1, e]) sent.1 (by simp only [ρ1, e]; rw [Ask.fields_three c]; exact sized) _ (by simp)
    empty_bytes (f.before (ρ' := ρ1) q.fits.blocks.1 (by omega) _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ seat1 (f.ch.2.2.2 (by omega)) ⟨f.blocks.1, f.blocks.2.1, u1, u2, u3⟩ rfl
      (sits.then th) (fun _ => hd) ⟨fun _ => by omega, fun _ => nofun⟩ (by omega))
    ⟨rfl, rfl, rfl, by simp [Run.send, ρ1, eσ, th.2.2.2.1], fun t => absurd none' t, fun _ _ => ⟨rfl, rfl⟩⟩ ⟨on.1, fun _ => on.2 (by simp [eσ])⟩)
end Refine.GlazeLevers.Pool

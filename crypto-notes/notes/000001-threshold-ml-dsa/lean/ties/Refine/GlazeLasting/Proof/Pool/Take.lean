import Refine.GlazeLasting.Proof.Pool.Rounds
import Refine.GlazeLasting.Proof.Pool.Upload
/-! # The reply to a round, and Multiply -/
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

variable [Ext] (w : Words64) [Requests] [Layout.Laws] [Program.Laws] [Streams.Laws] [Strings.Laws] [Tossed.Laws] [Relation.Leaves] {R} [Relation.Proves R]
  [Relation.Fixes R] [Session.Base] {r : pool.Run} {ρ : Run} {L l} {S} [Session.Laws S] (h : RunIs r ρ) (hl : IsLoaded L l)
/-- What take gives, from the state ρ and the store L. -/
def Took (ρ : Run) (L : store.Loaded) (l : Loaded) (x : core.result.Result pool.Next error.Abort × pool.Run × store.Loaded) (z : Except error.Abort (Next × Run × Loaded)) : Prop :=
  Alike (fun n v => NextIs n v.1 ∧ RunIs x.2.1 v.2.1 ∧ IsLoaded x.2.2 v.2.2 ∧ ρ.Then l v) x.1 z ∧ ∀ e, z = .error e → x.2.2 = L
include hl in
omit w in
theorem took_on {x : Result (core.result.Result pool.Next error.Abort × pool.Run)} {z : Go (Next × Run)} (run : Runs x z.run (Went ρ l)) :
    Runs (do let (a, s) ← x; ok (a, s, L)) ((fun x => (x.1, x.2, l)) <$> z).run (Took ρ L l) := by
  refine go_map run ?_
  rintro ⟨a, s⟩ y hy
  refine spec.ret ⟨?_, fun _ _ => rfl⟩
  rcases alike_either hy with ⟨_, _, rfl, rfl, q⟩ | ⟨_, rfl, rfl⟩
  · exact ⟨q.1, q.2.1, hl, q.2.2⟩
  · rfl
include w h hl
theorem test_runs (on : ρ.On l) (dg : Std.Array U8 64#usize) {Y y} (heard : Heard ρ.ch (ρ.ask.fields 5) Y y) (wait : ρ.waiting = none) (e : ρ.round = 5) :
    Runs (r.test L dg Y) (do
      let ((x, l), σ) ← S.testEarly (← (due ρ.session : Except _ _)) l (bytes dg.val) y 0
      pure (.write x, { ρ with session := some σ }, l) : Go (Next × Run × Loaded)).run (Took ρ L l) := by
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
      fun _ => ⟨u1, u2, u3, σ', rfl, sits.then th⟩, f.leaves, f.heard, f.listed, f.toss, fun z => by dsimp only at z; omega, f.record⟩, h2,
      ⟨rfl, rfl, rfl, by simp [eσ, th.2.2.2.1], fun _ => rfl⟩, ⟨on.1, fun _ => on.2 (by simp [eσ])⟩, ⟨wait, e⟩, _, _, ef⟩, nofun⟩)
  · rintro ⟨x, s', L'⟩ a ⟨⟨ha, -⟩, same⟩
    cases alike_err ha
    simp only [plumb, branch_err, residual_err]
    exact spec.ret ⟨rfl, fun _ _ => same _ rfl⟩
theorem take_runs (K : glaze_joined.keys.Key) (ν) (last) (y : Slice U8) (due' : ρ.Due) (on : ρ.On l) (hk : Small 31 (ip K.tested.kappa)) :
    Runs (r.take K L last y) (ρ.take R (keyWith K ν) S l (last.map (bytes ·.val)) (bytes y.val)).run (Took ρ L l) := by
  have f := h.2; have seat := f.seat
  obtain ⟨rd, ew⟩ := Option.ne_none_iff_exists'.1 due'
  obtain ⟨fields, open'⟩ := f.waiting rd ew
  unfold pool.Run.take Run.take
  simp only [ew, MoulinUnaided.Wire.due, MoulinUnaided.Wire.ok_bind]
  refine go_except (P := fun x z => match z with
      | .ok (v, ch) => ∃ Y, x.1 = .Ok Y ∧ Heard ρ.ch rd.fields Y v ∧ ch = ρ.ch.absorb calls v ∧ ChanIs x.2 ch ∧ x.2.crs_seed = none ∧ x.2.waiting = none
      | .error e => ∃ a, e = .Engine a ∧ x.1 = .Err a)
    (spec_mono (spec_fixed (receive_fixed _ _) (chan_receive (wide w) h.1.channel seat.party (h.1.waiting rd ew) (fun _ => fields ▸ Ask.fields_ne _) y))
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
    f.blocks, f.first, f.upload, f.leaves, f.heard, f.listed, f.toss, f.program, f.record⟩
  have heard : Heard ρ1.ch (ρ1.ask.fields ρ1.round) Y v := fields ▸ heard
  have back {x z} (run : Runs x z (Took ρ1 L l)) : Runs x z (Took ρ L l) := run.mono fun a y _ ⟨p, q⟩ => ⟨?_, q⟩
  swap
  · rcases alike_either p with ⟨_, _, e, rfl, p1, p2, p3, ⟨k1, k2, k3, k4, k5⟩, p5⟩ | ⟨_, e, rfl⟩ <;> rw [e]
    · refine ⟨p1, p2, p3, ⟨k1, k2, k3, k4, fun t => (k5 t).trans ?_⟩, p5⟩
      have := f.late t
      rw [show ρ1.sid = ρ.sid from keep (f.ch.2.2.2 (by split at this <;> omega))]
    · rfl
  have ed : bytes r.channel.digest.val = ρ.last := h.1.channel.dg
  have er := h.1.numbers.2.2
  refine back ?_
  rw [← ed, er]
  clear back
  obtain ⟨_, _, _, round, _⟩ := ρ
  rcases round with _ | _ | _ | _ | _ | _ | _ | n
  · exact took_on hl (upload_runs w h1 hl on open' K ν hk rfl rfl)
  · exact took_on hl (uploaded_runs w h1 hl on _ heard open' rfl)
  · exact took_on hl (project_runs w h1 on _ heard open' K ν hk rfl)
  · exact took_on hl (projected_runs w h1 on heard open' rfl)
  · exact took_on hl (testing_runs w h1 hl on _ heard open' rfl)
  · exact test_runs w h1 hl on _ heard rfl rfl
  · exact took_on hl (multiplied_runs w h1 on heard open' rfl rfl)
  · exact took_on hl (opened_runs w h1 on heard open' rfl (Nat.le_add_left 7 n))
theorem multiply_runs (owes : ρ.Owes) : Runs (r.multiply L) (ρ.multiply S l).run fun x z =>
    Alike (fun m v => text m = v.1 ∧ RunIs x.2 v.2 ∧ ρ.Keeps v.2 ∧ v.2.Due) x.1 z := by
  obtain ⟨wait, e⟩ := owes
  obtain ⟨s, σ, es, eσ, hs, sits⟩ := get_session h (by omega)
  have f := h.2; have seat := f.seat
  obtain ⟨u1, u2, u3, -⟩ := f.upload (by omega)
  have open' : ρ.record = none := by by_contra z; have := f.record z; omega
  have lv := f.leaves
  unfold pool.Run.multiply Run.multiply
  simp only [es, eσ, due, Option.elim, lift_ok]
  refine go_bind (Session.Laws.multiply hs hl) ?_ ?_
  swap
  · rintro ⟨x, s'⟩ a ⟨ha, -⟩
    cases alike_err ha
    simp only [plumb, branch_err, residual_err]
    exact spec.ret rfl
  rintro ⟨x, s'⟩ ⟨data, σ'⟩ ⟨ha, -⟩
  obtain ⟨d, rfl, sent, hs', th⟩ := alike_ok ha
  dsimp only at sent hs' th
  obtain ⟨sized, -⟩ := sized_sends seat.parties sent ⟨sits.1, sits.2.1, sits.2.2.1.trans seat.at'.symm⟩
  simp only [plumb, branch_ok]
  have h2 : Reads { r with session := some s' } { ρ with session := some σ' } := { h.1 with session := .some hs' }
  refine go_pure (spec_bind (send_spec w h2 ⟨seat.1, seat.2, seat.3, seat.4⟩ (by simp [e]) sent.1 (by dsimp only; rw [e]; exact sized)) ?_)
  rintro ⟨x, r'⟩ ⟨m, rfl, hm, hr⟩
  simp only [plumb, branch_ok]
  exact spec.ret ⟨hm, ⟨hr, f.place, ⟨f.ch.1, f.ch.2.1, f.ch.2.2.1, fun _ => f.ch.2.2.2 (by omega)⟩, fun _ z => by cases z; exact ⟨rfl, open'⟩, f.blocks, nofun,
    fun _ => ⟨u1, u2, u3, σ', rfl, sits.then th⟩, by revert lv; simp only [Run.send, e]; cases ρ.ask.tossed <;> simp, fun _ => f.heard (by omega),
    fun _ => f.listed (by omega), ⟨fun _ => by simp only [Run.send, e]; split <;> omega, fun _ => f.toss.2 (by split <;> omega)⟩,
    fun z => by simp [Run.send, e] at z, fun z => absurd open' z⟩, ⟨rfl, rfl, rfl, by simp [Run.send, eσ, th.2.2.2.1], fun _ => rfl⟩, nofun⟩
end Refine.GlazeLasting.Pool

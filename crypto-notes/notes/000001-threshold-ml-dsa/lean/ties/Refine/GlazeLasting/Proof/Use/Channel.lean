import Refine.GlazeLasting.Statement.Channel
import Refine.MoulinUnaided.Proof.ToolsPads
import Refine.MoulinUnaided.Proof.ToolsToss
import Refine.MoulinUnaided.Proof.ToolsFields
import Refine.MoulinUnaided.Proof.StoredCode
/-! # The calls of a channel do not read its reference seed -/
noncomputable section
namespace Refine.GlazeLasting
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Classical
open Refine.MoulinUnaided.Wire

theorem maps_bind {α β γ : Type} {x : Result α} {k : α → Result γ} {k' : α → Result β} {g : β → Result γ} (h : ∀ a, k a = k' a >>= g) :
    x >>= k = (x >>= k') >>= g := by
  rw [LawfulMonad.bind_assoc]; exact congrArg _ (funext h)
theorem spec_of_maps {β γ : Type} {x : Result β} {f : β → γ} {y : Result γ} {Q : γ → Prop} (e : y = x >>= fun b => ok (f b)) (h : y ⦃ Q ⦄) :
    x ⦃ b => Q (f b) ⦄ := by
  subst e
  cases x <;> simp_all
theorem spec_fixed {β : Type} {x : Result β} {f : β → β} {Q : β → Prop} (e : x = x >>= fun b => ok (f b)) (h : x ⦃ Q ⦄) : x ⦃ b => Q b ∧ b = f b ⦄ := by
  obtain ⟨b, rfl, hb⟩ := spec_imp_exists h
  rw [bind_tc_ok] at e
  have : (ok (f b) : Result β) ⦃ y => y = b ⦄ := e ▸ (spec_ok _).2 rfl
  exact (spec_ok _).2 ⟨hb, ((spec_ok _).1 this).symm⟩
variable [X : moulin_unaided.Ext]
theorem send_fixed (c R) : channel.Channel.send c R = channel.Channel.send c R >>= fun x => ok (x.1, { x.2 with crs_seed := c.crs_seed }) := by
  unfold channel.Channel.send
  refine maps_bind fun s => maps_bind fun b => maps_bind fun m => maps_bind fun v => maps_bind fun i => ?_
  split <;> rw [bind_tc_ok]
theorem absorb_fixed (c L) : channel.Channel.absorb c L = channel.Channel.absorb c L >>= fun x => ok { x with crs_seed := c.crs_seed, waiting := c.waiting } := by
  unfold channel.Channel.absorb
  exact maps_bind fun (a, a1) => maps_bind fun a2 => by rw [bind_tc_ok]
theorem receive_fixed (c y) :
    channel.Channel.receive c y = channel.Channel.receive c y >>= fun x => ok (x.1, { x.2 with crs_seed := c.crs_seed, waiting := none }) := by
  unfold channel.Channel.receive
  refine maps_bind fun r => maps_bind fun cf => ?_
  cases cf
  case Break => exact maps_bind fun _ => by rw [bind_tc_ok]
  refine maps_bind fun _ => maps_bind fun _ => maps_bind fun _ => maps_bind fun _ => maps_bind fun cf => ?_
  cases cf
  case Break => exact maps_bind fun _ => by rw [bind_tc_ok]
  refine maps_bind fun _ => maps_bind fun _ => maps_bind fun _ => maps_bind fun _ => maps_bind fun cf => ?_
  cases cf
  case Break => exact maps_bind fun _ => by rw [bind_tc_ok]
  refine maps_bind fun _ => maps_bind fun _ => maps_bind fun _ => maps_bind fun _ => maps_bind fun _ => maps_bind fun _ => maps_bind fun L =>
    maps_bind fun _ => maps_bind fun _ => maps_bind fun _ => maps_bind fun cf => ?_
  cases cf
  case Break => exact maps_bind fun _ => by rw [bind_tc_ok]
  refine maps_bind fun _ => maps_bind fun _ => maps_bind fun _ => maps_bind fun cf => ?_
  cases cf
  case Break => exact maps_bind fun _ => by rw [bind_tc_ok]
  exact (congrArg (· >>= _) (absorb_fixed { c with waiting := _ } L)).trans (by simp only [LawfulMonad.bind_assoc, bind_tc_ok])
theorem derive_fixed (c s) : coins.Coins.derive c s = coins.Coins.derive c s >>= fun x => ok { x with secret := alloc.vec.Vec.new U8, string := alloc.vec.Vec.new U8 } := by
  unfold coins.Coins.derive
  simp only [coins.erased, plumb]
  exact maps_bind fun _ => maps_bind fun _ => maps_bind fun _ => by rw [bind_tc_ok]
theorem message_seeded (c R) : channel.Channel.message (seeded c) R = channel.Channel.message c R := rfl
theorem send_seeded (c R) : channel.Channel.send (seeded c) R = channel.Channel.send c R >>= fun x => ok (x.1, seeded x.2) := by
  unfold channel.Channel.send
  rw [message_seeded]
  refine maps_bind fun s => maps_bind fun b => maps_bind fun m => maps_bind fun v => maps_bind fun i => ?_
  split <;> (rw [bind_tc_ok]; rfl)
theorem absorb_seeded (c L) : channel.Channel.absorb (seeded c) L = channel.Channel.absorb c L >>= fun x => ok (seeded x) := by
  unfold channel.Channel.absorb
  exact maps_bind fun (a, a1) => maps_bind fun a2 => by rw [bind_tc_ok]; rfl
theorem pad_seeded (c x) : pads.pad_openings (seeded c) x = pads.pad_openings c x := rfl
theorem draw_seeded (t c k) : toss.Tosses.draw t (seeded c) k = toss.Tosses.draw t c k := rfl
theorem receive_seeded (c y) : channel.Channel.receive (seeded c) y = channel.Channel.receive c y >>= fun x => ok (x.1, seeded x.2) := by
  unfold channel.Channel.receive
  refine maps_bind fun r => maps_bind fun cf => ?_
  cases cf
  case Break => exact maps_bind fun _ => by rw [bind_tc_ok]; rfl
  refine maps_bind fun _ => maps_bind fun _ => maps_bind fun _ => maps_bind fun _ => maps_bind fun cf => ?_
  cases cf
  case Break => exact maps_bind fun _ => by rw [bind_tc_ok]; rfl
  refine maps_bind fun _ => maps_bind fun _ => maps_bind fun _ => maps_bind fun _ => maps_bind fun cf => ?_
  cases cf
  case Break => exact maps_bind fun _ => by rw [bind_tc_ok]; rfl
  refine maps_bind fun _ => maps_bind fun _ => maps_bind fun _ => maps_bind fun _ => maps_bind fun _ => maps_bind fun _ => maps_bind fun L =>
    maps_bind fun _ => maps_bind fun _ => maps_bind fun _ => maps_bind fun cf => ?_
  cases cf
  case Break => exact maps_bind fun _ => by rw [bind_tc_ok]; rfl
  refine maps_bind fun _ => maps_bind fun _ => maps_bind fun _ => maps_bind fun cf => ?_
  cases cf
  case Break => exact maps_bind fun _ => by rw [bind_tc_ok]; rfl
  exact (congrArg (· >>= _) (absorb_seeded { c with waiting := _ } L)).trans (by simp only [LawfulMonad.bind_assoc, bind_tc_ok])

variable (w : Wide) {c : channel.Channel} {ch : Chan} (h : ChanIs c ch)
include w h
theorem chan_send (hp : ch.party) {R r} (hr : RoundIs R ch r) : channel.Channel.send c R ⦃ x =>
    ChanIs x.2 ch.sent ∧ Awaits x.2 ch.sent r ∧
      x.1.map (bytes ·.val) = if ch.place ∈ ch.parties.places (senders r.fields) then some (ch.message calls r) else none ⦄ :=
  spec_of_maps (send_seeded c R) (send_spec w answers h hp hr)
theorem chan_receive (hp : ch.party) {r} (ha : Awaits c ch r) (first : ch.task ≠ none → r.fields ≠ []) (y : Slice U8) :
    channel.Channel.receive c y ⦃ x => match ch.receive calls r (bytes y.val) with
      | .error a => x.1 = .Err a
      | .ok (l, ch') => ∃ L, x.1 = .Ok L ∧ LandedIs L l ∧ l.fields = r.fields ∧ ch' = ch.absorb calls l ∧ l.Formed ch ∧ ChanIs x.2 ch' ⦄ :=
  spec_of_maps (receive_seeded c y) (receive_spec w answers h hp ha first y)
theorem chan_absorb {L l} (hl : LandedIs L l) (hr : l.rest ≠ none → l.parties.reshare ∧ l.toward true = [])
    (first : ch.task ≠ none → l.fields ≠ []) : channel.Channel.absorb c L ⦃ c' => ChanIs c' (ch.absorb calls l) ⦄ :=
  spec_of_maps (absorb_seeded c L) (absorb_spec w answers h hl hr first)
theorem chan_pad {x : Slice U64} {v : List Fp} (hx : Holding x.val v) (hv : v.length ≤ 2 ^ 28) :
    pads.pad_openings c x ⦃ z => Holding z.val (Prep.pending calls ch v) ⦄ := pad_seeded c x ▸ pad_openings_spec w h hx hv
theorem chan_draw {t a k cs C} (hp : ch.party) (hc : CoinsIs cs C) (ht : TossesIs ch t a k [] none) (hk : a + k ≤ 5) :
    toss.Tosses.draw t c cs ⦃ r => Ends (fun y z => bytes y.val = z.1 ∧ y.val.length = 128 * k ∧ z.2.length = k ∧
      TossesIs ch r.2 a k z.2 none) r.1 (tossing calls ch C (List.range' a k)) ⦄ := draw_seeded t c cs ▸ tosses_draw w h hp hc ht hk
end Refine.GlazeLasting

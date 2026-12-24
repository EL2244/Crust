import Refine.MoulinSealedBound.Keys.Inner.Frames
import Refine.MoulinSealedBound.Inner.Land
open Common MoulinMajority
/-! # Taking a reply with a list -/
noncomputable section
namespace Refine.Moulin.ShutKey
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Moulin.Key
open Refine.Moulin.Shut hiding bare Place InnerAt Shown Goes' InnerClaim Inner Turned EarlyGoes
variable {G : Setup} {X : Tables} {e : Bool} {ch c₀ : channel.Channel} {H : Here G} {s : keygen.KeyGen} {d : wire.Landed} {y : Slice U8}

theorem put_self (s : keygen.KeyGen) : put s s.ch.view s.ch.tail s.task.sealed = s := rfl
/-- A call that commutes with put leaves the hash, the list and the flag. -/
theorem kept {β : Type} {f : keygen.KeyGen → Result (β × keygen.KeyGen)} (h : ∀ a T b, f (put s a T b) = (fun z => (z.1, put z.2 a T b)) <$> f s) {a T b Q}
    (q : f (put s a T b) ⦃ Q ⦄) : f s ⦃ z => Q (z.1, put z.2 a T b) ∧ z.2.ch.view = s.ch.view ∧ z.2.ch.tail = s.ch.tail ⦄ := by
  obtain ⟨z, ez, u⟩ := spec_imp_exists (transfer (h a T b) q)
  have k := h s.ch.view s.ch.tail s.task.sealed
  rw [put_self, ez, map_ok] at k
  have k := congrArg (·.2) (Result.ok_injective k)
  rw [ez]
  exact (spec_ok _).2 ⟨u, congrArg (·.ch.view) k, congrArg (·.ch.tail) k⟩
/-- The call g on the channel ch, beside the result r and the channel c₀ of the same call without the list. -/
def Beside (X : Tables) (ch c₀ : channel.Channel) (v₀ : Array U8 64#usize) (g : Result (core.result.Result wire.Landed Abort × channel.Channel)) :
    core.result.Result wire.Landed Abort → Prop
  | .Ok d => ∃ u, d.common.all = ok u ∧ g = channel.chained (X := X.ext) v₀ u ch.tail.deref >>= fun v => ok (.Ok d, putCh c₀ v ch.tail)
  | .Err a => g = ok (.Err a, putCh c₀ ch.view ch.tail)
theorem open_two {t : committee.Task} {r} (h : channel.Channel.open (X := X.ext) (bareCh ch) t y = ok (r, c₀)) :
    Beside X ch c₀ c₀.session (channel.Channel.open (X := X.ext) ch t y) r := by
  unfold channel.Channel.open at h ⊢
  rw [test_bare (E := X.ext), then_map] at h
  obtain ⟨⟨r', c⟩, e, h⟩ := MoulinSealed.of_bind h
  obtain rfl := test_closes (E := X.ext) ch e
  rw [e, bind_tc_ok]
  cases r' with
  | Err a =>
    simp only [Std.uncurry_apply_pair, try_err, residual_eq, bind_tc_ok] at h ⊢
    cases Result.ok_injective h; rfl
  | Ok d =>
    simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok] at h ⊢
    obtain ⟨_, e1, h⟩ := MoulinSealed.of_bind h
    obtain ⟨_, e2, h⟩ := MoulinSealed.of_bind h
    obtain ⟨_, e3, h⟩ := MoulinSealed.of_bind h
    obtain ⟨_, -, h⟩ := MoulinSealed.of_bind h
    cases Result.ok_injective h
    exact ⟨_, e3, by simp only [e1, e2, e3, bind_tc_ok]; rfl⟩
theorem take_two {r} (h : channel.Channel.take (X := X.ext) (bareCh ch) y = ok (r, c₀)) :
    Beside X ch c₀ ch.view (channel.Channel.take (X := X.ext) ch y) r := by
  unfold channel.Channel.take at h ⊢
  rw [test_bare (E := X.ext), then_map] at h
  obtain ⟨⟨r', c⟩, e, h⟩ := MoulinSealed.of_bind h
  obtain rfl := test_closes (E := X.ext) ch e
  rw [e, bind_tc_ok]
  cases r' with
  | Err a =>
    simp only [Std.uncurry_apply_pair, try_err, residual_eq, bind_tc_ok] at h ⊢
    cases Result.ok_injective h; rfl
  | Ok d =>
    simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok] at h ⊢
    obtain ⟨_, e1, h⟩ := MoulinSealed.of_bind h
    obtain ⟨_, -, h⟩ := MoulinSealed.of_bind h
    obtain ⟨_, e3, h⟩ := MoulinSealed.of_bind h
    cases Result.ok_injective h
    have e3 : ch.round + 1#usize = ok _ := e3
    exact ⟨_, e1, by simp only [e1, e3, bind_tc_ok]; rfl⟩
/-- The channel c after a reply with the pieces x: under the hash of an unsealed session it holds the state after the reply, and its own hash covers the list. -/
def Landed (X : Tables) (e : Bool) (H : Here G) (common tail : Bytes) (c : channel.Channel) (x : Cut G) : Prop :=
  (∃ a, ChannelIs .live e 0 (viewCh c a) { H with l := H.linkAt X x common }) ∧ bytes c.view.val = shutView X H x common tail
theorem takes_shut {r : core.result.Result wire.Landed Abort} (hc : ChannelIs .live e 0 (bareCh ch) H) (ht : ch.tail.val ≠ []) {v₀ : Array U8 64#usize} {g : Result (core.result.Result wire.Landed Abort × channel.Channel)}
    (T : Takes X .live H (unframe (bytes y.val)) (fun x => ChannelIs .live e 0 c₀ { H with l := H.linkAt X x (unframe (bytes y.val)).1 }) r) (cl : Closed c₀)
    (hv : ∀ x, ChannelIs .live e 0 c₀ { H with l := H.linkAt X x (unframe (bytes y.val)).1 } → bytes v₀.val = if H.l.n = 0 then H.ridAt X x else H.l.digest)
    (h : Beside X ch c₀ v₀ g r) :
    g ⦃ z => Closed z.2 ∧ z.2.tail = ch.tail ∧ Takes X .live H (unframe (bytes y.val)) (Landed X e H (unframe (bytes y.val)).1 (bytes ch.tail.val) z.2) z.1 ⦄ := by
  simp only [Takes] at T ⊢
  split at T
  · obtain ⟨d, rfl, hd, q⟩ := T
    obtain ⟨w, ew, rfl⟩ := h
    have hw := hd.all_spec
    rw [ew, spec_ok] at hw
    refine spec_bind (chained_shut (X := X) v₀ w (t := ch.tail.deref) (by rwa [deref_val])) fun v ev => (spec_ok _).2 ⟨cl, rfl, d, rfl, hd, ⟨c₀.view, ?_⟩, ?_⟩
    · have : viewCh (putCh c₀ v ch.tail) c₀.view = c₀ := by
        have t := q.tail
        obtain ⟨_⟩ := c₀
        simp only [viewCh, bareCh, putCh, channel.Channel.mk.injEq, true_and, and_true]
        exact (alloc.vec.Vec.ext _ _ t).symm
      rw [this]; exact q
    · show bytes v.val = _
      rw [ev, hv _ q, hw, deref_val, shutView]
  · obtain ⟨a, rfl, q⟩ := T
    obtain rfl : g = _ := h
    exact (spec_ok _).2 ⟨cl, rfl, a, rfl, q⟩
theorem land_shut (hc : ChannelIs .live e 0 (bareCh s.ch) H) (w : Key.Waiting' X .live (bare s) H)
    (h0 : H.l.n = 0 → H.l.attempts = 0 ∧ TaskIs (unflag s.task) H.l.task H.l.parts) (ht : s.ch.tail.val ≠ []) (y : Slice U8) :
    keygen.KeyGen.land (X := X.ext) s y ⦃ z => ∃ c, z.2 = { s with ch := c } ∧ Closed c ∧ c.tail = s.ch.tail ∧
      Takes X .live H (unframe (bytes y.val)) (Landed X e H (unframe (bytes y.val)).1 (bytes s.ch.tail.val) c) z.1 ⦄ := by
  have rd : s.ch.round.val + _ = _ := hc.round
  rw [w.start] at rd
  unfold keygen.KeyGen.land
  split
  · have n0 : H.l.n = 0 := by scalar_tac
    obtain ⟨⟨r, c₀⟩, e0, T, cl, -⟩ := spec_imp_exists
      (hc.open_spec w.flies w.waits ⟨n0, w.start⟩ (first_flies .live hc.group.sound n0 (h0 n0).1).2 ((h0 n0).2.session X) y)
    have e1 : channel.Channel.open (X := X.ext) (bareCh s.ch) s.task y = ok (r, c₀) := e0
    exact spec_bind (takes_shut hc ht T cl (fun x q => by rw [if_pos n0]; exact q.session (Nat.succ_ne_zero _)) (open_two e1))
      fun ⟨r, c⟩ q => (spec_ok _).2 ⟨c, rfl, q⟩
  · have n0 : H.l.n ≠ 0 := by scalar_tac
    obtain ⟨⟨r, c₀⟩, e0, T, cl, -⟩ := spec_imp_exists (hc.take_spec w.flies w.waits n0 y)
    exact spec_bind (takes_shut hc ht T cl (fun x q => by rw [if_neg n0]; exact hc.view n0) (take_two e0)) fun ⟨r, c⟩ q => (spec_ok _).2 ⟨c, rfl, q⟩
end Refine.Moulin.ShutKey

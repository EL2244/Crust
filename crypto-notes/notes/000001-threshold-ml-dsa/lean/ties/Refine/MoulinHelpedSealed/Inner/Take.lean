import Refine.MoulinHelpedSealed.Inner.Programs
open Common MoulinMajority MoulinHelped
/-! # Taking a reply with a list, and the state after it -/
noncomputable section
namespace Refine.Helped.Shut
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Prep
variable {G : Setup} {X : Tables} {role : Role} {early : Bool} {skew : ℕ} {ch : channel.Channel} {H H' : Here G} {x : Cut G} {common tail secret : Bytes}
  {d : wire.Landed} {e : prepare.Early} {key : KeyInfo}

/-- The state with another hash. -/
def rehash (H : Here G) (v : Bytes) : Here G := { H with l := { H.l with digest := v } }
theorem chained_shut (v : Array U8 64#usize) (c : Slice U8) {t : Slice U8} (ht : t.val ≠ []) :
    channel.chained (X := X.ext) v c t ⦃ r => bytes r.val = hashed X "view" [bytes v.val, bytes c.val, bytes t.val] ⦄ := by
  unfold channel.chained
  step as ⟨b, hb⟩
  rw [if_neg (by simp [hb, ht])]
  simp only [Std.lift, bind_tc_ok]
  exact spec_mono (hash_hashed X label_view _) fun r e => by simpa [parts] using e
theorem hashed_array (w : String) (p : List Bytes) : ∃ a : Array U8 64#usize, bytes a.val = hashed X w p := ⟨arr 64#usize (X.hashOf w p), bytes_arr ..⟩
/-- Past the first reply the state is that of an unsealed batch with any hash, but for its own hash. -/
theorem shut_eq (hn : H.l.n ≠ 0) (hp : H.l.parts = []) (v : Bytes) :
    shutAfter X H secret x common tail = rehash ((rehash H v).afterAt X idle x common) (shutView X H x common tail) := by
  obtain ⟨⟨_⟩⟩ := H
  dsimp only at hn hp
  subst hp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rfl
theorem rehash_self (H : Here G) : rehash H H.l.digest = H := rfl
theorem landing_rehash (v : Bytes) : (rehash H v).landingAt X x common = H.landingAt X x common := rfl
theorem shut_facts (hn : H.l.n ≠ 0) : let H' := shutAfter X H secret x common tail
    H'.l.task = H.l.task ∧ H'.l.party = H.l.party ∧ H'.l.n = H.l.n + 1 ∧ H'.l.sid = H.l.sid ∧ H'.l.start = H.l.start ∧ H'.keys = H.keys ∧
      H'.runs = H.runs ∧ H'.l.digest = hashed X "view" [H.l.digest, common, tail] ∧ H'.l.parts = [] := by
  simp only [shutAfter, shutView, Here.afterAt, Here.tailAt, Here.landingAt, Here.linkAt, Here.ridAt, if_neg hn, and_self]
theorem FieldIs.rehash {l : Link G} {c f} (h : FieldIs l c f) (v : Bytes) : FieldIs { l with digest := v } c f :=
  ⟨h.route, h.called, h.senders, h.entry, h.targets, h.given⟩
theorem RoundOk.rehash {l : Link G} (h : RoundOk l) (v : Bytes) : RoundOk { l with digest := v } :=
  ⟨⟨h.sound, h.few, h.senders, h.targets, h.small⟩, h.nodup, h.once, h.spread, h.sums, h.rounds⟩
theorem LandedIs.rehash (h : LandedIs role H.l d x common) (v : Bytes) : LandedIs role (rehash H v).l d x common :=
  ⟨RoundOk.rehash h.ok v, h.fields.imp fun _ _ f => FieldIs.rehash f v, h.shared, h.cut, h.short, h.bare⟩
theorem PartIs.rehash {b fs m} (h : PartIs X role H b fs m) (v : Bytes) : PartIs X role (rehash H v) b fs m :=
  ⟨h.fields.imp fun _ _ f => FieldIs.rehash f v, h.entries⟩
theorem EarlyBut.rehash (h : EarlyBut X role e H) (v : Bytes) {c : channel.Channel} : EarlyBut X role { e with ch := c } (rehash H v) :=
  ⟨h.task, h.params, h.early, h.seeds, h.seedsSized, h.session, h.salt, h.widths, h.named, h.keyed, h.dith, h.audit, h.long⟩
theorem ChannelIs.rehash (h : ChannelIs role early skew ch H) {a : Array U8 64#usize} {v : Bytes} (e : bytes a.val = v) :
    ChannelIs role early skew { ch with view := a } (rehash H v) :=
  ⟨h.group, h.member, h.me, h.session, fun _ => e, h.round, h.small, h.keys, h.own, h.runs, h.erased, h.tail⟩
theorem Goes.rehash {P : Type} {A : P → Here G → EarlyRest G → Prop} {out f r} (v : Bytes) (h : Goes X .live A out H f r) :
    Goes X .live (fun p H' k => A p (rehash H' H.l.digest) k) out (rehash H v) f r := by
  cases f with
  | send s k =>
    simp only [Goes] at h ⊢
    split_ifs at h ⊢
    · exact h
    · obtain ⟨m, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
      exact ⟨m, a1, a2, PartIs.rehash a3 v, a4, a5, a6, a7, a8⟩
  | ask x => exact nomatch x
  | _ => exact h
/-- A reply past the first that has passed the tests. -/
theorem take_shut (hc : ChannelIs .live early skew (bareCh ch) H) (hn : H.l.n ≠ 0) (hr : H.l.n ≤ H.l.start + 32) (ht : ch.tail.val ≠ []) {y : Slice U8}
    (e : channel.Channel.test (X := X.ext) ch y = ok (.Ok d, { ch with fields := alloc.vec.Vec.new _, listed := alloc.vec.Vec.new _ }))
    (ha : d.common.all ⦃ r => bytes r.val = common ⦄) : ∃ a n, channel.Channel.take (X := X.ext) ch y =
      ok (.Ok d, { ch with fields := alloc.vec.Vec.new _, listed := alloc.vec.Vec.new _, view := a, round := n }) ∧ n.val = ch.round.val + 1 ∧
      ∀ x secret, ChannelIs .live early skew (bareCh { ch with fields := alloc.vec.Vec.new _, listed := alloc.vec.Vec.new _, view := a, round := n })
        (shutAfter X H secret x common (bytes ch.tail.val)) := by
  have r1 : ch.round.val + H.l.start = H.l.n + 1 + skew := hc.round
  have := hc.small; have := hc.group.sound.max
  obtain ⟨s, es, hs⟩ := spec_imp_exists ha
  obtain ⟨a, ea, hv⟩ := spec_imp_exists (chained_shut (X := X) ch.view s (t := alloc.vec.Vec.deref ch.tail) (by rwa [deref_val]))
  obtain ⟨n, en, hn'⟩ := spec_imp_exists (Usize.add_spec (x := ch.round) (y := 1#usize) (by scalar_tac))
  refine ⟨a, n, ?_, by simpa using hn', fun x secret => ?_⟩
  · unfold channel.Channel.take
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, es, ea, en]
  · obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, -⟩ := shut_facts (X := X) (secret := secret) (x := x) (common := common) (tail := bytes ch.tail.val) hn
    refine ⟨f1 ▸ hc.group, by rw [f1, f2]; exact hc.member, by rw [f1, f2]; exact hc.me, fun _ => f4 ▸ hc.session hn, fun _ => ?_, ?_, hc.small,
      by rw [f1, f2, f6]; exact hc.keys, by rw [f1, f2, f6]; exact hc.own, by rw [f1, f2, f7]; exact hc.runs, hc.erased, rfl⟩
    · rw [f8, ← hc.view hn, ← hs]; simpa [deref_val, bareCh] using hv
    · rw [f3, f5]; show n.val + _ = _; simp at hn'; omega
theorem take_err {y : Slice U8} {a c} (e : channel.Channel.test (X := X.ext) ch y = ok (.Err a, c)) : channel.Channel.take (X := X.ext) ch y = ok (.Err a, c) := by
  unfold channel.Channel.take
  simp only [e, bind_tc_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, err_residual]
end Refine.Helped.Shut

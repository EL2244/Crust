import Refine.ChainBoard.Proof.EntriesBytes
import Refine.Seed.Proof.Session.Ends

/-! # The test of T signatures on a root, from the premise on posts alone -/

namespace Refine.ChainBoard.Proof
open Spec Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow varve Refine.Seed Rust
open Refine.Seed.Session.Proof (wraps nats_slice bytesOf_dig)
open Refine.Seed.Session.Proof.Ends (sig_val chain_iff)

theorem proved_spec [varve.Ext] {H : Log.Calls} {st : setup.Setup} (hH : Log.CallsAre H) (hs : SetupOk st)
    (hk : Log.KeysOk st.keys) (step : U8) (root : Std.Array U8 48#usize) (b : Slice U8) :
    session.proved st step root b ⦃ y => y = true ↔ Proves st H step.val (dig root) (nats b.val) ⦄ := by
  have big := usize_big
  have ht : st.t.val ≤ 128 := by obtain ⟨-, a, -, c, -⟩ := hs; omega
  have sv := sig_val
  unfold session.proved
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  split
  · rename_i c
    refine ret ⟨by simp, fun h => ?_⟩
    have := h.1
    rw [Rust.nats_length] at this
    exact absurd (by scalar_tac) (bne_iff_ne.1 c)
  rename_i c
  have hl : b.val.length = st.t.val * 3310 := by
    have : b.val.length = i2.val := by simpa using c
    scalar_tac
  unfold Proves session.proved_loop
  rw [chain_iff, Rust.nats_length]
  set f : ℕ → ℕ := fun k => (nats b.val).getD (3310 * k) 0 with hf
  set S : ℕ → Prop := fun k => Log.signedBy H st.keys (f k) Log.context
    (Log.bytesOf (Log.idOf H (dig st.sid) (f k) step.val (Log.bytesOf (dig root)) []))
    (((nats b.val).drop (3310 * k + 1)).take 3309) with hS
  refine span_loop stepsSize _ (fun k (l : U16) => l.val = (if k = 0 then 0 else f (k - 1)) ∧
    ∀ i < k, (if i = 0 then 0 else f (i - 1)) < f i ∧ S i) _ _ _ _ (by simp) ?_ ?_
  · rintro k it it' l - hk' e ⟨hl1, hl2⟩
    unfold session.proved_loop.body
    simp only [e, bind_tc_ok]
    have hb : 3310 * k.val + 3310 ≤ b.val.length := by rw [hl]; nlinarith
    step as ⟨j1, hj1⟩
    step as ⟨a, ha⟩
    have ea : a.val = 3310 * k.val := by rw [ha, hj1, sv]; ring
    step as ⟨x, hx⟩
    have ex : x.val = f k.val := by
      rw [hx]; simp only [hf, ← ea]; exact (Log.Proof.nats_getD _ _ (by omega)).symm
    simp only [wraps, bind_tc_ok]
    have ej : (UScalar.cast .U16 x).val = f k.val := by rw [← ex]; simp
    split
    · rename_i c
      refine ret (.inr ⟨_, rfl, by simp, fun h => ?_⟩)
      have := h.2.1 k.val hk'
      scalar_tac
    rename_i c
    step as ⟨a1, ha1⟩
    step as ⟨a2, ha2⟩
    step as ⟨a3, ha3⟩
    step as ⟨s, hs1, hs2⟩
    refine spec_bind (Log.Proof.log_signed_spec H hH st.keys hk st.sid step _ _ s (by simp; omega)) fun y hy => ?_
    have ey : y = true ↔ S k.val := by
      rw [hy, ej, to_slice_val, ← bytesOf_dig, hs1, nats_slice, hS, ha1, ha3, ha2, ea, sv]
      simp only [show 3310 * k.val + 1 + 3309 - (3310 * k.val + 1) = 3309 by omega]
    split
    · rename_i d
      refine ret (.inl ⟨_, rfl, by simpa using ej, fun i hi => ?_⟩)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c' | rfl
      · exact hl2 i c'
      · exact ⟨by scalar_tac, ey.1 d⟩
    · rename_i d
      exact ret (.inr ⟨_, rfl, by simp, fun h => absurd (ey.2 (h.2.2 k.val hk')) d⟩)
  · rintro it it' l e ⟨-, h⟩
    unfold session.proved_loop.body
    simp only [e, bind_tc_ok]
    have m : max (0#usize).val st.t.val = st.t.val := by simp
    rw [m] at h
    exact ret ⟨_, rfl, fun _ => ⟨hl, fun k hk => (h k hk).1, fun k hk => (h k hk).2⟩, fun _ => rfl⟩

end Refine.ChainBoard.Proof

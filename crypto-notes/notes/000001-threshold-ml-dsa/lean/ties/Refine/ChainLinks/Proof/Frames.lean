import Refine.ChainLinks.Statement
import Refine.Handshake.Proof.Steps
/-! The calls of frames.rs. -/
namespace Refine.ChainLinks
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Common Consensus Channels Refine.Handshake
open chain_handshake chain_links

theorem bound_spec (n : Usize) :
    frames.bound n ⦃ r => if n.val < 2 ^ 32 then ∃ b, r = .Ok b ∧ b.val = n.val else r = .Err .Length ⦄ := by
  have top : UScalar.max .U32 = 2 ^ 32 - 1 := by simp [U32.max_eq]
  unfold frames.bound core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from core.num.tryFromUScalar
  by_cases c : n.val < 2 ^ 32
  · rw [if_pos (by omega), bind_tc_ok]
    simp only [spec_ok, c, if_true]
    exact ⟨_, rfl, by simp [UScalar.cast_val_eq]; omega⟩
  · rw [if_neg (by omega), bind_tc_ok]
    simp only [spec_ok, c, if_false]
theorem bound_ok (n : Usize) (h : n.val < 2 ^ 32) : ∃ b, frames.bound n = ok (.Ok b) ∧ b.val = n.val := by
  obtain ⟨r, e, hr⟩ := spec_imp_exists (bound_spec n)
  rw [if_pos h] at hr
  obtain ⟨b, rfl, hb⟩ := hr
  exact ⟨b, e, hb⟩

theorem bounds_spec (a n : Usize) (hn : n.val ≤ cap) : frames.bounds a n ⦃ r => if a.val < 2 ^ 32 then ∃ x, r = .Ok x ∧
    x.hello.val = a.val ∧ x.syn.val = 1701 ∧ x.syn_ack.val = 1701 + n.val + 32 ∧ x.ack.val = n.val + 32
    else r = .Err .Length ⦄ := by
  unfold cap at hn
  unfold frames.bounds
  by_cases c : a.val < 2 ^ 32
  swap
  · obtain ⟨r, e, hr⟩ := spec_imp_exists (bound_spec a)
    rw [if_neg c] at hr
    simp only [if_neg c]
    simp [e, hr, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  obtain ⟨b1, e1, h1⟩ := bound_ok a c
  obtain ⟨i2, r2, g2⟩ := spec_imp_exists syn_spec
  obtain ⟨b2, e2, h2⟩ := bound_ok i2 (by omega)
  obtain ⟨i3, r3, g3⟩ := spec_imp_exists (syn_ack_len_spec n (by omega))
  obtain ⟨b3, e3, h3⟩ := bound_ok i3 (by omega)
  obtain ⟨i4, r4, g4⟩ := spec_imp_exists (ack_len_spec n (by omega))
  obtain ⟨b4, e4, h4⟩ := bound_ok i4 (by omega)
  simp only [e1, r2, e2, r3, e3, r4, e4, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, spec_ok, c, if_true]
  exact ⟨_, rfl, h1, h2.trans g2, h3.trans g3, h4.trans g4⟩

variable {T : Type} {inst : steps.Identity T} {me : T} {I : Channels.Identity} {signs} (A : Handshake.Answers inst me I signs)
include A

theorem hedge_spec (h : signs (ascii "pq-links/hedge") []) : frames.hedge inst me ⦃ r => bytes r.val = List.ofFn fun i : Fin 32 =>
    Fips204.Keccak.cshake256 (ascii "pq-links/hedge") (I.sign (ascii "pq-links/hedge") []) i ⦄ := by
  have e : bytes frames.HEDGE.val = ascii "pq-links/hedge" := by unfold frames.HEDGE; decide
  have l : frames.HEDGE.val.length = 14 := by unfold frames.HEDGE; rfl
  have z : (Array.to_slice (Std.Array.empty U8)).val = [] := rfl
  unfold frames.hedge
  simp only [lift, bind_tc_ok]
  refine spec_bind (A.sign _ _ (by simp [l, cap]) (by simp [z]) (by rw [e, z]; exact h)) fun s hs => ?_
  refine spec_bind (hedge_hash _) fun r hr => ?_
  step
  rw [hr, deref_val, hs.1, e, z]; rfl

theorem opening_spec (syn : alloc.vec.Vec U8) :
    frames.opening inst me syn ⦃ r => r.val.map (bytes ·.val) = [I.«name», bytes syn.val] ⦄ := by
  unfold frames.opening
  refine spec_bind A.own fun v hv => (spec_ok _).2 ?_
  simp [Array.make, hv]

omit A in
theorem frames_hold : Frames := by
  refine ⟨fun _ _ _ _ _ A => ⟨hedge_spec A, opening_spec A⟩, bounds_spec, bound_spec, fun X P I kdf ns peer x y k msg R => ?_⟩
  have ek : (composite P).ekLen = 1701 := by show P.inner.ekLen + 133 = _; rw [R.ekLen]
  have ct : (composite P).ctLen = 1701 := by show P.inner.ctLen + 133 = _; rw [R.ctLen]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨r, e⟩
    unfold listenStart at e
    split at e
    · cases e
    · omega
  · rintro ⟨r, e⟩
    unfold dialEnd at e
    split at e
    · cases e
    · omega
  · rintro ⟨r, e⟩
    unfold listenEnd at e
    split at e
    · cases e
    · omega

end Refine.ChainLinks

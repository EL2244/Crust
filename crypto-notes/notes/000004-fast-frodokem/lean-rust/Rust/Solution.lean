import Rust.Challenge
import Rust.Proof.Code.Made
import Rust.Proof.Math.Correct

/-! The claims of Challenge.lean, proved. -/

open Aeneas Aeneas.Std FrodoAsm.Verus FrodoAsm.Verus.Kem

namespace FrodoRust.Solution

namespace Standard
open Kem.Standard

theorem GENERATE : Challenge.Standard.GENERATE := fun alg n =>
  WP.spec_mono (generate alg n) fun _ => And.imp_right <| OkIff.mono fun _ ⟨a, b⟩ =>
    ⟨a, (congrArg Prod.snd (b.pair.2.2.2 _ rfl).2).symm⟩

theorem FROM_BYTES : Challenge.Standard.FROM_BYTES := fun alg bytes =>
  WP.spec_mono (from_bytes alg bytes) fun _ => OkIff.mono fun _ ⟨a, _, b⟩ => ⟨a, b⟩

theorem FROM_SEED : Challenge.Standard.FROM_SEED := fun alg bytes =>
  WP.spec_mono (from_seed alg bytes) fun _ => OkIff.mono fun _ ⟨a, b⟩ =>
    ⟨a, (congrArg Prod.snd (b.pair.2.2.2 _ rfl).2).symm⟩

theorem EXPOSE_BYTES : Challenge.Standard.EXPOSE_BYTES := fun key seed h => by
  obtain ⟨_, _, h⟩ := h.holds
  exact WP.spec_mono (frodo.kem.SecretKey.bytes_spec key.key) fun r e => ⟨e, e ▸ h.pair.2.1⟩

theorem EXPOSE_SEED : Challenge.Standard.EXPOSE_SEED := fun key seed h => by
  obtain ⟨_, _, h⟩ := h.holds
  have pair := h.pair.2.2.2
  obtain ⟨hw, hs, rfl⟩ := h
  refine WP.spec_mono (frodo.kem.SecretKey.seed_form_spec key.key hw) fun r ⟨a, b⟩ => ?_
  have hp : PublicKey.spec_set (SecretKey.spec_public key.key) = paramSet key.alg := hs
  rw [hp] at b
  rcases hseed : SecretKey.spec_seed key.key with _ | s <;> rcases r with _ | r <;> simp only [hseed] at a b pair ⊢
  · simp
  · simp at a
  · simp at a
  · obtain ⟨b, c⟩ := b
    simp only [Option.getD_some] at b
    refine ⟨congrArg some b, fun t ht => ?_⟩
    cases ht
    refine ⟨b ▸ c, ?_⟩
    have := (pair s rfl).1
    unfold seed_form
    apply Seq.ext <;> grind

theorem ENCAPSULATION_KEY : Challenge.Standard.ENCAPSULATION_KEY := fun key seed h => by
  obtain ⟨_, _, h⟩ := h.holds
  exact WP.spec_mono (encapsulation_key h) fun r ⟨a, _, c⟩ =>
    ⟨a, c ▸ h.pair.2.2.1, fun s hs => c ▸ (h.pair.2.2.2 s hs).2⟩

theorem PUBLIC_FROM_BYTES : Challenge.Standard.PUBLIC_FROM_BYTES := fun alg bytes =>
  WP.spec_mono (public_from_bytes alg bytes) fun _ => OkIff.mono fun _ ⟨a, _, b⟩ => ⟨a, b⟩

theorem PUBLIC_BYTES : Challenge.Standard.PUBLIC_BYTES := fun key h => by
  obtain ⟨_, _, h⟩ := h.holds
  refine WP.spec_mono (frodo.kem.PublicKey.bytes_spec key.key) fun r e => ⟨e, ?_⟩
  have l := PublicKey.lemma_len _ h.1
  rw [← e, len_by8] at l
  exact h.2 ▸ l

theorem PUBLIC_CLONE : Challenge.Standard.PUBLIC_CLONE := fun key h => by
  obtain ⟨_, _, h⟩ := h.holds
  exact WP.spec_mono (clone h) fun r ⟨a, _, c⟩ => ⟨a, c⟩

theorem ENCAPSULATE : Challenge.Standard.ENCAPSULATE := fun key n h => by
  obtain ⟨-, -, h⟩ := h.holds
  unfold fastfrodo.frodo.EncapsulationKey.encapsulate
  running
  step as ⟨ps, hp⟩
  rw [← hp] at h ⊢
  exact encapsulate_spec ps key.key h

theorem ENCAPSULATE_WITH : Challenge.Standard.ENCAPSULATE_WITH := fun key n h _ _ call kdf post hk => by
  obtain ⟨-, -, h⟩ := h.holds
  unfold fastfrodo.frodo.EncapsulationKey.encapsulate_with
  running
  step as ⟨ps, hp⟩
  rw [← hp] at h hk ⊢
  exact encapsulate_with_spec call ps key.key kdf post h hk

theorem DECAPSULATE : Challenge.Standard.DECAPSULATE := fun key seed c h => by
  obtain ⟨-, -, h⟩ := h.holds
  unfold fastfrodo.frodo.DecapsulationKey.decapsulate
  step as ⟨ps, hp⟩
  rw [← hp] at h ⊢
  exact decapsulate_spec ps key.key c h

theorem DECAPSULATE_WITH : Challenge.Standard.DECAPSULATE_WITH := fun key seed c h _ _ call kdf post hk => by
  obtain ⟨-, -, h⟩ := h.holds
  unfold fastfrodo.frodo.DecapsulationKey.decapsulate_with
  step as ⟨ps, hp⟩
  rw [← hp] at h hk ⊢
  exact decapsulate_with_spec call ps key.key c kdf post h hk

theorem SETS : Challenge.Standard.SETS := by
  simp [Challenge.Standard.SETS, global_simps, paramSet, vLevel, vPrg]

theorem ALGORITHM : Challenge.Standard.ALGORITHM :=
  ⟨fun _ => (WP.spec_ok _).2 rfl, fun _ => (WP.spec_ok _).2 rfl⟩

theorem LENGTHS : Challenge.Standard.LENGTHS := fun alg => by
  unfold fastfrodo.frodo.Algorithm.decapsulation_key_len fastfrodo.frodo.Algorithm.encapsulation_key_len fastfrodo.frodo.Algorithm.ciphertext_len fastfrodo.frodo.Algorithm.shared_secret_len fastfrodo.frodo.Algorithm.seed_form_len
  have := draw_suffices (paramSet alg)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> step as ⟨ps, hp⟩ <;> rw [← hp] at this ⊢ <;> step*

end Standard

namespace Ephemeral
open Kem.Ephemeral

theorem GENERATE : Challenge.Ephemeral.GENERATE := fun alg n =>
  WP.spec_mono (generate alg n) fun _ => And.imp_right <| OkIff.mono fun _ ⟨a, b⟩ =>
    ⟨a, (congrArg Prod.snd (b.pair.2.2.2 _ rfl).2).symm⟩

theorem FROM_BYTES : Challenge.Ephemeral.FROM_BYTES := fun alg bytes =>
  WP.spec_mono (from_bytes alg bytes) fun _ => OkIff.mono fun _ ⟨a, _, b⟩ => ⟨a, b⟩

theorem EXPOSE_BYTES : Challenge.Ephemeral.EXPOSE_BYTES := fun key seed h => by
  obtain ⟨_, _, h⟩ := h.holds
  exact WP.spec_mono (frodo.kem.SecretKey.bytes_spec key.key) fun r e => ⟨e, e ▸ h.pair.2.1⟩

theorem ENCAPSULATION_KEY_BYTES : Challenge.Ephemeral.ENCAPSULATION_KEY_BYTES := fun key seed h => by
  obtain ⟨_, _, h⟩ := h.holds
  unfold fastfrodo.frodo.ephemeral.DecapsulationKey.encapsulation_key_bytes
  step as ⟨pk, hp⟩
  step as ⟨r, hr⟩
  subst hp
  have e : by8 r.val = pkOf key.key.public := hr
  have l := PublicKey.lemma_len _ h.pair.1.1
  have l : r.val.length = pk_len (params (vParamSet key.key.public.set)) := by rw [← len_by8, e]; exact l
  exact ⟨e ▸ h.pair.2.2.1, h.2.1 ▸ l, fun s hs => e ▸ (h.pair.2.2.2 s hs).2⟩

theorem PUBLIC_FROM_BYTES : Challenge.Ephemeral.PUBLIC_FROM_BYTES := fun alg bytes =>
  WP.spec_mono (public_from_bytes alg bytes) fun _ => OkIff.mono fun _ ⟨a, _, b⟩ => ⟨a, b⟩

theorem ENCAPSULATE : Challenge.Ephemeral.ENCAPSULATE := fun key n h => by
  obtain ⟨-, -, h⟩ := h.holds
  unfold fastfrodo.frodo.ephemeral.EncapsulationKey.encapsulate
  running
  step as ⟨ps, hp⟩
  rw [← hp] at h ⊢
  exact encapsulate_spec ps key.key h

theorem ENCAPSULATE_WITH : Challenge.Ephemeral.ENCAPSULATE_WITH := fun key n h _ _ call kdf post hk => by
  obtain ⟨-, -, h⟩ := h.holds
  unfold fastfrodo.frodo.ephemeral.EncapsulationKey.encapsulate_with
  running
  step as ⟨ps, hp⟩
  rw [← hp] at h hk ⊢
  exact encapsulate_with_spec call ps key.key kdf post h hk

theorem DECAPSULATE : Challenge.Ephemeral.DECAPSULATE := fun key seed c h => by
  obtain ⟨-, -, h⟩ := h.holds
  unfold fastfrodo.frodo.ephemeral.DecapsulationKey.decapsulate
  step as ⟨ps, hp⟩
  rw [← hp] at h ⊢
  exact decapsulate_spec ps key.key c h

theorem DECAPSULATE_WITH : Challenge.Ephemeral.DECAPSULATE_WITH := fun key seed c h _ _ call kdf post hk => by
  obtain ⟨-, -, h⟩ := h.holds
  unfold fastfrodo.frodo.ephemeral.DecapsulationKey.decapsulate_with
  step as ⟨ps, hp⟩
  rw [← hp] at h hk ⊢
  exact decapsulate_with_spec call ps key.key c kdf post h hk

theorem SETS : Challenge.Ephemeral.SETS := by
  simp [Challenge.Ephemeral.SETS, global_simps, paramSet, vLevel, vPrg]

theorem ALGORITHM : Challenge.Ephemeral.ALGORITHM :=
  ⟨fun _ => (WP.spec_ok _).2 rfl, fun _ => (WP.spec_ok _).2 rfl⟩

theorem LENGTHS : Challenge.Ephemeral.LENGTHS := fun alg => by
  unfold fastfrodo.frodo.ephemeral.Algorithm.decapsulation_key_len fastfrodo.frodo.ephemeral.Algorithm.encapsulation_key_len fastfrodo.frodo.ephemeral.Algorithm.ciphertext_len fastfrodo.frodo.ephemeral.Algorithm.shared_secret_len
  have := draw_suffices (paramSet alg)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> step as ⟨ps, hp⟩ <;> rw [← hp] at this ⊢ <;> step*

end Ephemeral

theorem OUTPUTS : Challenge.OUTPUTS :=
  ⟨fun ct => by
    simp [fastfrodo.frodo.Ciphertext.Insts.CoreConvertAsRefSliceU8.as_ref, alloc.vec.Vec.as_slice, alloc.vec.Vec.val],
   fun ct => by
    unfold fastfrodo.frodo.Ciphertext.Insts.CoreCloneClone.clone alloc.vec.CloneVec.clone
    obtain ⟨s, e, rfl⟩ := WP.spec_imp_exists
      (Aeneas.Std.Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := ct.slice) fun _ _ => rfl)
    simp [e],
   held_spec⟩

theorem CORRECT : Challenge.CORRECT := correct_lemma_correct_for_seed

theorem FAILS_OUTSIDE_MARGIN : Challenge.FAILS_OUTSIDE_MARGIN := correct_lemma_fails_outside_margin

theorem ACCEPTS_ONLY_ENCAPSULATIONS : Challenge.ACCEPTS_ONLY_ENCAPSULATIONS := correct_lemma_accepts_only_encapsulations

end FrodoRust.Solution

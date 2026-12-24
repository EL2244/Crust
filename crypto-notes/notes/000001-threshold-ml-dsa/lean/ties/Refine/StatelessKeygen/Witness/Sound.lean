import Refine.StatelessKeygen.Statement.Bodies
import Refine.StatelessKeygen.Statement.Restart
import Fips204.Main
import Fips204.Witness.Check
/-! # The crate's own calls are sound -/
noncomputable section
namespace Refine.StatelessKeygen.Witness
open Common Rust Classical

/-- The premise of Restarts holds at the crate's own calls, for each secret. Some secret gives a key. -/
def SoundReal : Prop := (∃ sk, (publicOf sk).isSome) ∧ ∀ k j (u : Purpose) sk, (realCalls k).Sound j u sk
theorem sound (k j) (u : Purpose) (sk) : (realCalls k).Sound j u sk :=
  ⟨(by decide : 1 < 2 ^ 32), fun _ _ => Fips204.h_length .., fun x s hs => by
    simp only [realCalls, Option.mem_def, Option.bind_eq_some_iff, Option.filter_eq_some_iff, decide_eq_true_eq] at hs ⊢
    obtain ⟨_, -, -, h⟩ := hs
    exact ⟨h.1, h⟩⟩
open Fips204 Fips204.Witness Fips204.Twin in
set_option maxRecDepth 100000 in
theorem some_key : (publicOf (integerToBytes 0 32)).isSome := by
  have h : (now zetasN fun Z => keyT ml65 Z (integerToBytes 0 32) fun _ _ _ => true) = true := by decide +kernel
  rw [now_eq] at h
  obtain ⟨_, pk, sk, e, -⟩ := key_spec (.inr (.inl rfl)) h
  replace e : keyGen ml65 real Mldsa.used (integerToBytes 0 32) = some (pk, sk) :=
    keyGenInternal_keeps _ _ _ (by unfold Bound.Le; decide) _ e
  rw [publicOf, keysOf, if_pos (by decide), e]; rfl
theorem soundReal : SoundReal := ⟨⟨_, some_key⟩, sound⟩

end Refine.StatelessKeygen.Witness

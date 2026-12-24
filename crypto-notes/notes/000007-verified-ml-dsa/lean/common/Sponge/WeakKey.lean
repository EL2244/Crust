import Sponge.WeakDef
import OnProgram.VerifyMath
/-! Under every oracle the verifier does not refuse the forgery under the key with t₁ = 0. -/
namespace MlDsa.Signer.Weak
open Lean.Grind Sig Sig.NP Sig.Polys Sig.Encode MlDsa.PPf MlDsa.Lang MlDsa.Orc
attribute [local instance] Semiring.natCast Ring.intCast

theorem ofInts_zero {f : Nat → Int} (h : ∀ j < 256, f j = 0) : ofInts f = 0 := by
  rw [← ofInts_coef 0]; exact ofInts_congr fun j hj => by rw [h j hj, coef_zero]
theorem few : weightTo (fun _ _ => false) = fun _ => 0 := funext fun n => by
  induction n with
  | zero => rfl
  | succ n ih => simp [weightTo, ih, Sig.Encode.ones]
theorem key_ne : key ≠ [] := fun e => by
  have := Codec.length_pkEncode (.replicate 32 0) fun _ _ => 0
  rw [show Codec.pkEncode _ _ = key from rfl, e] at this; cases this
theorem forged_bytes {x : Bytes} (h : IsBytes x) : IsBytes (forged x) := sigEncode_lt _ _ _
attribute [local irreducible] stream wOf rowsA ballO key forged
theorem passes (O : Oracle) {M : Bytes} (hM : M ≠ []) :
    verifyO O key M (forged (stream O .shake256 (stream O .shake256 (stream O .shake256 key 64 ++ M) 64 ++ w1Encode fun _ _ => 0) 64)) ≠ some false := by
  generalize hμ : stream O .shake256 (stream O .shake256 key 64 ++ M) 64 = μ
  generalize hx : stream O .shake256 (μ ++ w1Encode fun _ _ => 0) 64 = x
  have hl : x.length = 64 := hx ▸ length_stream ..
  have w : weight (fun _ _ => false) = 0 := by rw [Sig.Encode.weight_to, few]
  obtain ⟨a, b, h, c, d⟩ := sig_roundtrip (sigC x) (fun _ _ => 0) (fun _ _ => false) (length_sigC x) (OnLists.sigC_lt x) (by omega)
  have n := length_sigEncode (sigC x) (fun _ _ => 0) (fun _ _ => false) (by omega)
  obtain ⟨k1, -, k2⟩ := Codec.pk_roundtrip (.replicate 32 0) rfl (by unfold Encode.IsBytes; decide) (fun _ _ => 0) fun _ _ => by decide
  rw [show sigEncode (sigC x) _ _ = forged x by unfold forged; rfl] at a b c n
  rw [show Codec.pkEncode _ _ = key by unfold key; rfl] at k1 k2
  have z := fun i j u v => (b i j u v).2 (by decide)
  rw [verifyO, if_neg (by simp [k1, n, hM]), c]
  dsimp only
  split
  · nofun
  · rw [hμ, w1Encode_congr (b := fun _ _ => 0) fun i j u v => ?_]
    · refine fun e => of_decide_eq_false (Option.some.inj e) ⟨fun l u j v => by rw [z l j u v]; decide +kernel, ?_⟩
      rw [a, sigC_take (σ := x) (by omega) fun b m => (hx ▸ stream_lt _ _ _ _ : IsBytes x) b (List.mem_of_mem_take m), ← hx]
      unfold stream; simp [List.take_take]
    · have t : keyT key i = 0 := by
        rw [← ofInts_zero (f := fun _ => (0 : Nat)) fun _ _ => rfl, ← k2 i u, keyT, Codec.pkT1, List.drop_drop, Nat.mul_comm]
      rw [wOf_rows _ _ _ _ _ u v, d i j u v, t, matVec, sumTo_eq_zero fun l u => by rw [ofInts_zero fun j v => z l j u v]; grind]
      rw [show ∀ y : Rq, (0 : Rq) - y * (0 * 8192) = 0 from fun _ => by grind, coef_zero]
      decide +kernel
end MlDsa.Signer.Weak

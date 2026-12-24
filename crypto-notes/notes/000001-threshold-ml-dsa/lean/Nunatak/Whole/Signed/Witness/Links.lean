import Nunatak.Whole.Signed.Main
import Nunatak.Whole.Signed.Witness.Play
/-! # Sure signers under the keys and the verifier of ML-DSA-65

The plays of the game with signed broadcasts take a signer that draws nothing and always answers with a signature that verifies
(`Sure`). ML-DSA-65's signer on ideal draws is not such a signer. A scheme with its keys and its verifier is one, if it picks a valid signature for each
message by choice. No claim is made on forgeries against that scheme. -/
noncomputable section
namespace Nunatak.Whole.Signed.Witness
open Classical Function Common Nunatak.Protocol Nunatak.Engine
open Nunatak.Engine.Keygen.Signed (Scheme)
open Nunatak.Engine.Keygen.Signed.Witness (Sure)
variable (H : Bytes → Out) (expandA : Rho → Mat) (P : ℕ)
/-- The keys and the verifier of `mldsa`, with a signer that picks one valid signature for each key and message. The coefficients of the key
are drawn as values below 9. -/
def picking : Scheme :=
  { mldsa H expandA P with
    keygen := do
      let rho ← sample (unif Rho)
      let u ← sample (unif (Vec 5 (Fin 9)))
      let v ← sample (unif (Vec 6 (Fin 9)))
      let s : Pair := (fun i => -4 + (u i).val, fun i => -4 + (v i).val)
      pure ((PK.of (rho, expandA rho) (image (expandA rho) s)).encode, (rho, expandA rho), s)
    sign k m := pure (some (epsilon fun σ => accepts (World.plain H expandA).hash 55 (.of k.1 (image k.1.2 k.2)) m σ = pure True)) }
/-- **The premise on the signer.** It holds at `picking`, whose pairs of keys have the distribution of those of `mldsa` and whose verifier
is the same, and it fails at `mldsa` for every number of passes. -/
theorem sure_links : Sure (picking H expandA P) ∧
    Env.closed.law (picking H expandA P).keygen = Env.closed.law (mldsa H expandA P).keygen ∧
    (picking H expandA P).verify = (mldsa H expandA P).verify ∧ ¬ Sure (mldsa H expandA P) := by
  refine ⟨fun rho u v m => ⟨_, rfl, ?_⟩, ?_, rfl, fun h => ?_⟩
  · have short {n : ℕ} (u : Fin n → Fin 9) : size (fun i => -4 + ((u i).val : ℤ)) ≤ 4 := size_le_iff.2 fun i => by
      have := (u i).isLt; omega
    exact (congrFun₂ (verify_encode H expandA P rho _) m _).trans
      (epsilon_spec (Nunatak.Witness.valid_exists H (rho, expandA rho)
        (s := (fun i => -4 + (u i).val, fun i => -4 + (v i).val)) (And.intro (short u) (short v)) m))
  · refine (Env.law_sample_seq _ _ _).trans (Eq.trans (congrArg _ (funext fun rho => ?_)) (Env.law_sample_seq _ _ _).symm)
    let out (s : Pair) := Env.closed.law (pure ((PK.of (rho, expandA rho) (image (expandA rho) s)).encode, (rho, expandA rho), s))
    have key (f : Pair → PMF (Bytes × (Rho × Mat) × Pair)) : Stock.key.bind f = (unif (Vec 5 (Fin 9))).bind fun u =>
        (unif (Vec 6 (Fin 9))).bind fun v => f (fun i => -4 + (u i).val, fun i => -4 + (v i).val) := by
      show (Stock.key >>= f) = unif _ >>= fun u => unif _ >>= fun v => _
      simp only [Stock.key, boxInt, LawfulMonad.bind_assoc, bind_map_left, LawfulMonad.pure_bind]
    refine Eq.trans ?_ (Env.law_sample_seq _ Stock.key fun s => pure
      ((PK.of (rho, expandA rho) (shown false (image (expandA rho) s))).encode, (rho, expandA rho), s)).symm
    refine (Env.law_sample_seq _ _ _).trans ((congrArg _ (funext fun u => Env.law_sample_seq _ _ _)).trans
      ((key out).symm.trans (congrArg _ (funext fun s => ?_))))
    simp only [out, PK.of, Ladder.high_shown]
  · obtain ⟨σ, e, -⟩ := h 0 0 []
    rcases P with _ | P
    · exact nomatch Prog.ret.inj e
    · exact nomatch (e : Prog.draw _ _ = Prog.ret _)
end Nunatak.Whole.Signed.Witness

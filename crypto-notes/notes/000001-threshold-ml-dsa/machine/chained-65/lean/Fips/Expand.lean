import Calls.Base
/-! The samplers of FIPS 204 that the verifier runs, at ML-DSA-65, on the oracles of the games. -/
namespace Threshold.Fips
export OnLists (coeffs)

def rejNTTPoly : Bytes → Orc (List Nat) := OnLists.rejNTTPoly (hash .shake128)
def expandA : Bytes → Orc (List (List Nat)) := OnLists.expandA (hash .shake128)
def sampleInBall : Bytes → Orc ((Nat → Int) × Nat) := OnLists.sampleInBall (hash .shake256) 256

theorem rejNTTPoly_eq (seed : Bytes) : rejNTTPoly seed = (hash .shake128 seed 1008 >>= fun s => pure ((coeffs s).take 256)) := rfl
theorem expandA_eq (ρ : Bytes) : expandA ρ = (List.range 30).mapM fun n => rejNTTPoly (ρ ++ [n % 5, n / 5]) := rfl
theorem sampleInBall_eq (ct : Bytes) : sampleInBall ct = (hash .shake256 ct 256 >>= fun s =>
    pure (Sig.sibLoop (fun t => (s.getD (t / 8) 0).testBit (t % 8)) (s.drop 8) 207 fun _ => 0)) := rfl
end Threshold.Fips

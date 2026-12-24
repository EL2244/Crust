import Shamir.Spec.Programs
import Rep3.Spec.KeyGenListing
/-!
# The listing for key generation at t-of-n

This is the listing of Rep3/Spec/KeyGenListing.lean with t - 1 coefficients for each share. The proof is in Shamir/EndToEnd/KeyGenListing.lean.
-/
namespace Faest.Shamir
open Rep3 hiding keyGenProgram dealListing keyGenFrom keyGenListing KeyGenListingValid
open List (range' finRange)

/-- Draw ξ, compute θ = ξ (ξ² + k), draw the coefficients, and open each member's shares to it. -/
def dealListing (G : Group) (sched : Scheduler) (stage : Nat) (k : Sec G.K) : Listing :=
  let coin := coinElement G.C.P.lam
  .drawElements G.C.P.lam [0] <| .compute sched stage (mulField 0 (coin 0) fun σ => coin 0 σ ^ 2 + k σ) fun θ =>
  .drawElements G.C.P.lam (range' 2 (3 * (G.t - 1))) <|
  .revealTo 0 (fun σ => allShares (G.shareOf #v[k σ, coin 0 σ, θ σ] (Vector.ofFn fun d => Vector.ofFn fun c => coin (2 + (3 * d + c)) σ)) 0) .done

variable (s : ParamSet) (T : Tables s.params) (sk : Bool) (n t f : Nat) (records : Bool) (sched : Scheduler) (plan : List Stretch)

/-- From candidate number j on. -/
def keyGenFrom (j : Nat) : (candidates : Nat) → Listing
  | 0 => .done
  | others + 1 =>
    let C := faest s T sk
    let k := coinElement C.P.lam (2 + 3 * (t - 1) + j)
    .drawElements C.P.lam [2 + 3 * (t - 1) + j] <|
    .compute sched j (mulBits 0 (fun σ => (k σ).val.getLsbD 0) fun σ => (k σ).val.getLsbD 1) fun both =>
    .reveal (fun σ => [both σ]) fun v => if v = [true] then keyGenFrom (j + 1) others else
    .drawElements C.P.lam [1] <|
    .reveal (fun σ => toBits ((coinElement C.P.lam 1 σ).val.setWidth C.P.nx)) fun x =>
    .compute sched (j + 1) (owfCircuit s T sk plan 0 (ofBits _ x) fun σ => (k σ).val) fun y =>
    .reveal (fun σ => toBits (y σ)) fun _ =>
    dealListing ⟨C, n, t, f, records⟩ sched (j + 2) k

def keyGenListing (retries : Nat) : Listing := keyGenFrom s T sk n t f records sched plan 0 (retries + 1)

/-- For the four 128-bit sets, every n and t, every sound scheduler and every choice of gadgets for the ten layers of the cipher. -/
def KeyGenListingValid : Prop := ∀ (s : ParamSet) (T : Tables s.params) (sk : Bool) (n t f : Nat) (records : Bool) (sched : Scheduler)
  (plan : List Stretch) (retries : Nat), s.params.lam = 128 → sched.Sound → (plan.map Stretch.depth).sum = 10 →
    (keyGenListing s T sk n t f records sched plan retries).Valid (keyGenProgram ⟨faest s T sk, n, t, f, records⟩ retries)

end Faest.Shamir

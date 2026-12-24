import Rep3.Spec.Forest
import Rep3.Spec.Programs
/-!
# The listing for key generation

The paper prints only the program. The order of the steps here is that of the implementation, which does all ten layers of S-boxes
directly. Like `keyGenProgram`, the listing gives up after `retries + 1` candidates.
The proof is in `Rep3/Circuit/KeyGen.lean`.
-/
namespace Faest.Rep3

def Listing.revealTo (i : Party) (x : Sec Bits) (next : Listing) : Listing :=
  .step (.give fun j => (if j = i then some x else none).map wiresOf) fun _ => next

/-- Draw `ξ`, compute `θ = ξ (ξ² + k)`, and open each party's shares to it. -/
def dealListing (C : Ctx) (sched : Scheduler) (stage : Nat) (k : Sec C.K) : Listing :=
  let coin := coinElement C.P.lam
  .drawElements C.P.lam [0] <| .compute sched stage (mulField 0 (coin 0) fun σ => coin 0 σ ^ 2 + k σ) fun θ =>
  let shares (i : Party) : Sec Bits := fun σ =>
    bitsK ((trio C).shareOf #v[k σ, coin 0 σ, θ σ] #v[#v[coin 1 σ, coin 2 σ, coin 3 σ]] i).toList
  .drawElements C.P.lam [1, 2, 3] <| .revealTo 0 (shares 0) <| .revealTo 1 (shares 1) <| .revealTo 2 (shares 2) .done

variable (s : ParamSet) (T : Tables s.params) (sk : Bool) (sched : Scheduler) (plan : List Stretch)

/-- From candidate number `n` on. -/
def keyGenFrom (n : Nat) : (candidates : Nat) → Listing
  | 0 => .done
  | others + 1 =>
    let C := faest s T sk
    let k := coinElement C.P.lam (5 + n)
    .drawElements C.P.lam [5 + n] <|
    .compute sched n (mulBits 0 (fun σ => (k σ).val.getLsbD 0) fun σ => (k σ).val.getLsbD 1) fun both =>
    .reveal (fun σ => [both σ]) fun v => if v = [true] then keyGenFrom (n + 1) others else
    .drawElements C.P.lam [4] <|
    .reveal (fun σ => toBits ((coinElement C.P.lam 4 σ).val.setWidth C.P.nx)) fun x =>
    .compute sched (n + 1) (owfCircuit s T sk plan 0 (ofBits _ x) fun σ => (k σ).val) fun y =>
    .reveal (fun σ => toBits (y σ)) fun _ =>
    dealListing C sched (n + 2) k

def keyGenListing (retries : Nat) : Listing := keyGenFrom s T sk sched plan 0 (retries + 1)

/-- For the four 128-bit sets, every sound scheduler and every choice of gadgets for the ten layers of the cipher. -/
def KeyGenListingValid : Prop := ∀ (s : ParamSet) (T : Tables s.params) (sk : Bool) (sched : Scheduler) (plan : List Stretch) (retries : Nat),
  s.params.lam = 128 → sched.Sound → (plan.map Stretch.depth).sum = 10 →
    (keyGenListing s T sk sched plan retries).Valid (keyGenProgram (faest s T sk) retries)

end Faest.Rep3

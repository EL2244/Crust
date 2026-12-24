import Refine.Serac.Statement.Honest
/-! # Steps toward the claims on honest messages: pads cancel, and points give values -/
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical Polynomial
open serac.profile (Profile)
open Refine.NunatakCores (block deg keyBytes Ident slotF byPlace)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ntt)

/-- The sum over the openers of a block, in K bit by bit, and modulo q. -/
def xorOver (S O : ℕ) (y : ℕ → ℕ) : ℕ := ((listed S).filter O.testBit).foldl (fun n j => n ^^^ y j) 0
def sumOver {R : Type} [AddCommMonoid R] (O : ℕ) (y : ℕ → R) : R := ∑ j ∈ members O, y j
/-- The message of each signer, followed by bytes that the sum does not read. -/
def Rising (S : ℕ) (msg more : ℕ → Bytes) (answers : List Bytes) : Prop := answers = (listed S).map fun j => msg j ++ more j

/-- The terms of a release toward each keeper before their pads: the first values of signer j and the last one. -/
def releaseTerms (sh : key.Share) (S : ℕ) (vw : Bytes) (s : Shown) (a : attempts.Attempt) (rest : List Fq) (point : Fp) (κ : items.Kit)
    (σ : Secrets) : Option (List Four) := do
  let p := sh.group.profile
  let j := sh.me.val
  let L := atSlot sh S
  let (top, low) ← weighed sh vw s a rest
  pure ((List.range (f p + 1)).map fun i =>
    (∑ b ∈ Finset.range (slots p), σ.top b i * (top[b]! * L b) + (σ.keys i).1 * L 0,
      ((σ.blinds i).1 * low + (σ.keys i).2.1) * inF (weight pointQ 0 S j),
      ((σ.blinds i).2.1 * inSix (point - s.d) + (σ.keys i).2.2.1) * inSix (weight pointP 0 S j),
      (σ.blinds i).2.2 * (failing (deg p.cores) κ s.d * L κ.slot.val) + (σ.keys i).2.2.2 * L 0))
/-- The values of Open and of Answer before their pads. -/
def openTerms (sh : key.Share) (layer : List Bytes) (κ : items.Kit) (kit nonce : Ident) (c : MoulinCores.Chal) (D : ℕ) (β : Twin)
    (u : List Fp) : Option Twin := do
  let p := sh.group.profile
  let S := κ.signers.val
  let (L, L', a) := (weights sh (everyone p), weights sh S, twin κ.screens)
  let Δ := statistic p.scale.val c u (resPs sh.gamma.val) + resP κ.mask - D
  let hand := weigh p.scale.val c D (← hands sh layer S kit.1 .pool) (← hands sh layer S kit.1 (.kit kit.2))
    (← hands sh layer S kit.1 (.nonce nonce.1 nonce.2))
  pure (β.1 * inSix (Δ * L.1) - a.1 * inSix L'.1 - hand.1, β.2 * failing (deg p.cores) κ D * L.2 + a.2 * L'.2 + hand.2)

/-- **Points on a polynomial of degree under the count of a set give its value under the weights of the set.** -/
def Rebuilt : Prop := ∀ (R : Type) [Field R] (x : ℕ → R) (O : ℕ) (F : R[X]) (z : R), Set.InjOn x (members O) → F.natDegree < (members O).card →
  ∑ j ∈ members O, weight x z O j * F.eval (x j) = F.eval z

/-- **The pads cancel.** The replies to the top and to a stage, D, the private sums and the sum of Open are the sums of the terms before
their pads. -/
def Cancels : Prop := ∀ g S sh layer, Team g S sh layer → ∀ (d : Bytes), let p := g.profile
  (∀ (a : ℕ → attempts.Attempt) answers, (∀ j ∈ members S, FitAttempt p (a j)) →
    Rising S (fun j => topMessage (sh j) (layer j) S d (a j)) (fun _ => []) answers →
    topReply p S answers = (blocks p S).flatMap fun x => le (topBytes p x) (xorOver S x.2.2 fun j => topBits (sh j) (a j) x)) ∧
  (∀ s (rest : ℕ → List Fq) (b more : ℕ → Bytes) answers, s < stages p → (∀ j ∈ members S, (rest j).length = block p.cores) →
    (∀ j ∈ members S, stageMessage (sh j) (layer j) S d s (rest j) = some (b j)) → Rising S b more answers →
    stageReply p S answers = some (pack 23 ((blocks p S).flatMap fun x => (List.range x.2.1).map fun k =>
      (sumOver x.2.2 fun j => weight pointQ 0 x.2.2 j * (rest j)[x.1 + k]!).val))) ∧
  (∀ (point : ℕ → Fp) (b m more : ℕ → Bytes) answers, (∀ j ∈ members S, (b j).length = stageEnd p S j) →
    (∀ j ∈ members S, maskMessage (sh j) (layer j) S d (point j) = some (m j)) → Rising S (fun j => b j ++ m j) more answers →
    maskReply p S answers = some (pack 49 [(sumOver S fun j => weight pointP 0 S j * point j).val])) ∧
  (∀ (c : Rq) (a : ℕ → attempts.Attempt) (b : ℕ → Bytes) (own : ℕ → F × K) (t : ℕ → Bytes) answers, p.kind = .First →
    (∀ j ∈ members S, FitAttempt p (a j) ∧ (b j).length = stageEnd p S j + 7) →
    (∀ j ∈ members S, tagsMessage (sh j) (layer j) S d c (a j) = some (t j, own j)) → Rising S (fun j => b j ++ t j) (fun _ => []) answers →
    ∃ sums : ℕ → F × K, tagReplies p S answers = some ((listed S).map fun v => fBytes (sums v).1 ++ kBytes (sums v).2) ∧ ∀ v ∈ members S,
      let i := (listed S).idxOf v
      own v + sums v = (sumOver S (fun j => (elF (a j).zeta.val[i]!.1 + dot (elsF (((sh j).sigmas.val.drop (256 * v)).take 256))
          ((ntt c).toList.map inF)) * inF (weight pointQ 0 S j)) + elF (a v).shown.1,
        sumOver S (fun j => elK (a j).zeta.val[i]!.2 * weight (pointE (deg p.cores)) 0 S j) + elK (a v).shown.2)) ∧
  ∀ (κ : ℕ → items.Kit) kit nonce c D (β : ℕ → Twin) (u : ℕ → List Fp) (x : ℕ → Twin) (o : ℕ → Bytes) k (pool sums nonceSums : Both),
    (∀ j ∈ members S, (κ j).signers.val = S) → (∀ j ∈ members S, openTerms (sh j) (layer j) (κ j) kit nonce c D (β j) (u j) = some (x j) ∧
      openMessage (sh j) (layer j) (κ j) kit d nonce c D (β j) (u j) = some (o j)) →
    openReply k c D pool sums nonceSums ((listed S).map o) = some (Both.write
      (Both.add ⟨[(weigh k c D pool sums nonceSums).1], [(weigh k c D pool sums nonceSums).2]⟩ ⟨[sumOver S (x · |>.1)], [sumOver S (x · |>.2)]⟩))

/-- **A release opens on the keepers' keys.** If the terms toward each keeper add up to its own keys, the coordinator takes the wraps and
locks off and gets the sum of the responses. -/
def OpensHonest : Prop := ∀ g S sh layer, Team g S sh layer → g.profile.kind = .Second → ∀ (vw : Bytes) (k : Shown) (a : ℕ → attempts.Attempt)
    (rest : ℕ → List Fq) (point : ℕ → Fp) (κ : ℕ → items.Kit) (σ : ℕ → Secrets) (terms : ℕ → List Four) (msg : ℕ → Bytes), let p := g.profile
  (∀ j ∈ members S, FitAttempt p (a j) ∧ releaseTerms (sh j) S vw k (a j) (rest j) (point j) (κ j) (σ j) = some (terms j) ∧
    releaseMessage (sh j) (layer j) S vw k (a j) (rest j) (point j) (κ j) (σ j) = some (msg j)) →
  (∀ i < f p + 1, let l := (keepers (sh ((listed S)[0]!)) S)[i]!
    sumOver S (fun j => (terms j)[i]!) = (σ l).own) →
  released (f p + 1) vw S ((listed S).map msg) = some (.ok ((List.range 1280).map fun i => sumOver S fun j => (response (sh j) S k.c (a j))[i]!))

end Refine.Serac

import Aggregate.Circuit.Proof.Fidelity.VerifierAux
import Aggregate.Unregistered.Statement.Fidelity.Inner
open Aggregate.Iop.ClaimFold Aggregate.Iop.Inner

open Finset hiding val
open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.Top.Any

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.Inner hiding Parts Rm itemLen itemsA nItems packA packB pinnedClasses frontA
open Aggregate.Iop.Inner.Any (Rm itemLen itemsA nItems packA packB pinnedClasses any6 any8 any10)
open Aggregate.Iop.InnerGame hiding half openingQ trees
open Aggregate.Iop.InnerGame.Any (half openingQ trees)
open Aggregate.Circuit.Unregistered.Gm (claimK)
open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4) (σ : ℕ → K)

def ItemsAre (p : Top.Pins) (b : Both R) (lo : ℕ) (t : Items K) : Prop :=
  ∀ i < b.length, Words σ (b.getD i ([], [])).1 (Any.itemLen p.n p.queries (lo + i)) (t 0 (lo + i)) ∧
    Words σ (b.getD i ([], [])).2 (Any.itemLen p.n p.queries (lo + i)) (t 1 (lo + i))

variable (p : Top.Pins) (c : Ran.Any.Class) (Z : Any.Digested)

def FrontAOk : Prop :=
  SpecT X σ (frontA X.O p) fun m r m' => ∃ t₀, Runs X Z.parts.frontA (stepsA X p) m t₀ m' ∧
    r.length = Any.itemsA p.n ∧ ItemsAre σ p r 0 t₀

def RegistryOk : Prop :=
  SpecT X σ (registry X.O p) fun m r m' => ∃ (s : Inner.Rounds K) (fu : Read K 2 2),
    (∀ F : Inner.Rounds K → Read K 2 2 → Items K, Runs X ((roundsTree p.gRound 2 2 (p.n + 6) 0).bind
      fun s => send (Read K 2 2) fun fu => ret (F s fu)) (stepsR X p) m (F s fu) m') ∧
    r.length = 3 * p.n + 20 ∧ ∀ l t₀ mu qs, ItemsAre σ p r (5 * p.n + 271 + p.queries)
      (Any.packB Fields.β l p.n p.queries t₀ mu qs s fu)

def OracleOk : Prop :=
  ∀ o < 2, ∀ n, SpecT X σ (readOracle X.O p o n) fun m r m' => r.1.length = 7 * n ∧
    (∀ a ∈ r.1, IsWord σ a) ∧ ∃ s, Runs X (sampled Z.pins.g₁ (o : E4))
      (stepsS X φ (p.logMsg + 6 + (p.kappa - 1))) (m.digests X n (r.1.map (vk σ))) s m' ∧
      IsClaim φ σ Z.pins.g₁ r.2 s

def OpeningsOk : Prop :=
  ∀ salt (com : List (Lc R)) ws, Spec X σ
    (openings X.O salt p (Paths.digestsOf (2 ^ p.capLog) (com.drop 1)) ws) fun r =>
    com.length = 1 + 7 * 2 ^ p.capLog →
    (∀ o ∈ r, o.tree = 0 ∧ o.row.length = p.lw0 + p.lw1 ∧ (∀ a ∈ o.row, IsWord σ a)) ∧
    ∀ wd, Drawn X σ p ws wd → r.length = p.queries ∧
      (∀ o ∈ r, ∃ tr ∈ (Ran.Any.sizes Z)[0]?, Ran.Any.Opens X c (fun l => vk σ (salt l)) tr
        ((com.map (vk σ)).drop 1) (opened σ o)) ∧
      ∀ q < p.queries, ∀ o ∈ r[q]?,
        (opened σ o).x = index p.capLog ((queryList p.queries p.capLog wd).getD q 0)

def CountedOk : Prop :=
  ∀ cnt, Spec X σ (counted X.O p cnt) fun b => Ran.num (vk σ cnt) < 2 ^ (p.n + 1) ∧
    Holds X σ cnt (Ran.num (vk σ cnt)) ∧ Spells σ b (p.n + 1) (Ran.num (vk σ cnt))

def RegionOk : Prop :=
  ∀ (sBits : List (Lc R)) (b : Both R) (t : Items K), σ (stmt 0) = 1 →
    Spells σ sBits (p.n + 1) Z.M.s → b.length = Any.nItems p.n p.queries → ItemsAre σ p b 0 t →
    regionFits p ((sItems sBits ++ b).map (·.1)) = true →
    regionFits p ((sItems sBits ++ b).map (·.2)) = true →
    IsRegion σ Z t 0 (region p ((sItems sBits ++ b).map (·.1))) ∧
      IsRegion σ Z t 1 (region p ((sItems sBits ++ b).map (·.2)))

def StackOk : Prop :=
  ∀ (Cz : ℕ) (key : List (Entry E4)) (s b : TableClaim R) (ws : List (Wire R)) (a : MessageClaim R),
    σ (stmt 0) = 1 → Stacked Z p.stack.mu p.stack.m Cz key → pointsFit p s b ws = true →
    (b.row = s.row ∧ b.lambda = s.lambda ∧ ∃ pj ps : List (Lc R), pj.length = 17 ∧ ps.length = 6 ∧
      s.col = pj.take 8 ++ pj.drop 12 ++ [[]] ++ ps ∧ b.col = pj.take 7 ++ pj.drop 12 ++ [[], one X.O] ++ ps) →
    let claim := claimK p.stack.mu p.stack.m Cz p.n 0 (leftOf φ σ p s b ws a)
    ((claimsOf X.O p s b ws).map fun a => (a.1.map (val φ σ), val φ σ a.2)) =
      (List.range 6).map (fun i => (List.ofFn (claim i).1, (claim i).2)) ∧
    ∀ (s' b' : Leaving E4) (w' : Fin 4 → Leaving E4), IsTable φ σ s s' → IsTable φ σ b b' →
      (∀ k : Fin 4, IsWire φ σ Z.data k.succ (ws.getD k ⟨[], [], []⟩) (w' k)) →
      (∀ i < 6, ClaimFold.Holds (entrySum p.stack.mu p.stack.m key) (claim i)) →
      ∀ x ∈ s' :: b' :: List.ofFn w', x.Holds Z.data

end Aggregate.Iop.Fidelity.Top.Any

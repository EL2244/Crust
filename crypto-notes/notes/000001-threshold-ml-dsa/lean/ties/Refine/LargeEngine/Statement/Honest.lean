import Refine.LargeEngine.Statement.Setup
import Refine.LargeEngine.Statement.List
/-! # Both ends fit

Claims on the specification alone: what honest holders send passes the coordinator and the receiver. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.points (Terms)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open large_engine.list (Part)
open Refine.Mldsa (read)

/-- Keys of all holders of t, with one key for each pair. -/
def Matched (t : Terms) (K : ℕ → Keys) : Prop :=
  ∀ j < t.n.val, (K j).terms = t ∧ (K j).me.val = j ∧ ∀ l < t.n.val, pairAt (K j) l = pairAt (K l) j

/-- **Honest MACs pass.** The sum of the coordinator is the sum that the receiver tests. -/
def MacsPass : Prop := ∀ t K use g, Valid t → Matched t K →
  macSums ((List.range t.n.val).map fun j => macsTo (K j) use g) = .ok ((List.range t.n.val).map fun v => macsFrom (K v) use g)

/-- **A list passes if its points are those that the handed points extend to.** If the points of each holder are those that the handed bytes b extend to, the coordinator hands out b, and it and
all holders take the same slots. -/
def ListPasses : Prop := ∀ t K ν (l : List Part) (b : Bytes) x (own : ℕ → List Vector), Valid t → Matched t K → b.length = handedBytes l →
  openParts t l b = .ok x → (∀ j < t.n.val, (own j).flatMap Vector.bytes = x.2 j) →
  ∃ replies, listRelayed t l ((List.range t.n.val).map fun j => listSent (K j) ν (own j)) = .ok (replies, x.1) ∧
    ∀ v < t.n.val, replies[v]!.take b.length = b ∧ listTaken (K v) ν l (own v) replies[v]! = .ok x.1

/-- Both ends of each pair hold the same stream. -/
def Twin (n : ℕ) (s : ℕ → List Source) : Prop := ∀ j < n, (s j).length = n ∧ ∀ l < n, (s j)[l]? = (s l)[j]?
/-- **Pads cancel** in the sum over all holders. The streams of a round start as twins and stay so, vector after vector. -/
def PadsCancel : Prop := (∀ t K r g, Matched t K → Twin t.n.val fun j => padsOf (K j) r g) ∧
  ∀ n ρ s (x : ℕ → Grid) (y : ℕ → Grid × List Source) planes count, Twin n s →
    (∀ j < n, (x j).planes = planes ∧ (x j).count = count ∧ underPads ρ j (s j) (x j) = some (y j)) →
    (∀ c i, ∑ j ∈ Finset.range n, (y j).1.val c i = ∑ j ∈ Finset.range n, (x j).val c i) ∧ Twin n fun j => (y j).2

/-- One round: the coordinator relays the messages, and each holder takes its reply. -/
def roundOf {σ τ : Type} (relay : List Bytes → Except Abort (List Bytes)) (step : σ → Bytes → Except Abort τ) (all : List (σ × Bytes)) :
    Except Abort (List τ) := do (all.zip (← relay (all.map (·.2)))).mapM fun x => step x.1.1 x.2
/-- All holders and the coordinator follow the specification, on the seeds d and the fresh bytes s. -/
def honestPairs (κ : Kem) (t : Terms) (d s : ℕ → Bytes) : Except Abort (List Ring3) :=
  (List.range t.n.val).mapM (fun j => pairStart κ t j ((List.range t.n.val).map fun l => κ.key (d l)) (d j) (s j)) >>=
    roundOf (pairRelayed t 1) (·.step κ) >>= roundOf (pairRelayed t 2) (·.step κ) >>= roundOf (pairRelayed t 3) Pairing.finish
def honestGroups (t : Terms) (k : ℕ → Ring3) (s : ℕ → Bytes) : Except Abort (List Ring3) :=
  (List.range t.n.val).mapM (fun j => grouping (k j) (s j)) >>=
    roundOf (groupRelayed t 1) Grouping.step >>= roundOf (groupRelayed t 2) Grouping.step >>= roundOf (groupRelayed t 3) Grouping.finish
/-- The holders of t have one name, one digest of holders and one key for each pair. -/
def Joint (t : Terms) (k : ℕ → Ring3) : Prop := ∀ j < t.n.val, (k j).terms = t ∧ (k j).me = j ∧
  ∀ l < t.n.val, (k j).sid = (k l).sid ∧ (k j).holders = (k l).holders ∧ (l ≠ j → (k j).pair l = (k l).pair j)

/-- The coins of j toward l in this run. -/
def runCoins (κ : Kem) (t : Terms) (d s : ℕ → Bytes) (j l : ℕ) : Bytes :=
  let sid := digest "large-engine/setup-name" (termBytes t ++ ((List.range t.n.val).map fun l => κ.key (d l)).flatten ++
    (List.range t.n.val).flatMap fun j => digest "large-engine/setup-salt" (s j ++ d j))
  read (oracle "large-engine/setup-coins" (d j ++ s j ++ sid ++ two j l)) 0 32
/-- **An honest set-up of pair keys ends** with joint keys, if no holder's fresh bytes are all zero, the encapsulation keys differ and, on the coins of this run, each encapsulation gives
a secret that decapsulation finds. -/
def PairsAgree : Prop := ∀ (κ : Kem) t d s, κ.Sized → Valid t → Whole t → (∀ j < t.n.val, ¬ Unfilled (s j)) → ((List.range t.n.val).map fun l => κ.key (d l)).Nodup →
  (∀ j < t.n.val, ∀ l ∈ others t.n.val j, ∃ y, κ.encaps (κ.key (d l)) (runCoins κ t d s j l) = some y ∧ κ.decaps (d l) y.1 = some y.2) →
  ∃ k, honestPairs κ t d s = .ok ((List.range t.n.val).map k) ∧ Joint t k ∧ ∀ j < t.n.val, (k j).groups = []
/-- **An honest set-up of keys of three ends** with one key for each group, on joint keys of a whole list, if no holder's fresh bytes are all zero. -/
def GroupsAgree : Prop := ∀ t k s, Valid t → Whole t → (∀ j < t.n.val, ¬ Unfilled (s j)) → Joint t k → (∀ j < t.n.val, (k j).groups = []) →
  ∃ k', honestGroups t k s = .ok ((List.range t.n.val).map k') ∧ Joint t k' ∧ ∀ j < t.n.val, (k' j).pair = (k j).pair ∧
    (k' j).groups.length = (groupsOf t.n.val j).length ∧ ∀ l < t.n.val, ∀ G ∈ groupsOf t.n.val j, l ∈ G →
      (k' j).groups[(groupsOf t.n.val j).idxOf G]! = (k' l).groups[(groupsOf t.n.val l).idxOf G]!

/-- **Joint keys are matched** in the code's form. -/
def JointMatched : Prop := ∀ t k K, Joint t k → (∀ j < t.n.val, Stores (K j) (k j)) → Matched t K

/-- **Seven holders play both set-ups** through the relays, on some KEM, if no holder's fresh bytes are all zero. -/
def SetUpsMet : Prop := ∀ t, IsList t 7 2 2 → Valid t → ∀ s s', (∀ j < 7, ¬ Unfilled (s j) ∧ ¬ Unfilled (s' j)) → ∃ (κ : Kem) (d : ℕ → Bytes) (k k' : ℕ → Ring3), κ.Sized ∧
  honestPairs κ t d s = .ok ((List.range 7).map k) ∧ honestGroups t k s' = .ok ((List.range 7).map k') ∧ Joint t k' ∧
  ∀ j < 7, (k' j).groups.length = (groupsOf 7 j).length
/-- **A list can be taken.** In each ring, seven holders with keys in shape send a list with one part, and each takes its slots. -/
def ListMet : Prop := Words64 → ∀ ρ, ∃ (t : Terms) (K : ℕ → Keys) (a : Part) (own : ℕ → base.Data) (g : ℕ → Grid) (slots : List Vector),
  IsList t 7 2 2 ∧ Matched t K ∧ a.ring = ρ ∧ 1 ≤ a.count.val ∧ PartsOk [a] ∧ slots ≠ [] ∧ ∀ ν, ∃ replies,
    listRelayed t [a] ((List.range 7).map fun j => listSent (K j) ν [some (ρ, g j)]) = .ok (replies, slots) ∧
    ∀ v < 7, Fit (K v) ∧ AreData [own v] [some (ρ, g v)] ∧ Light [some (ρ, g v)] ∧ listTaken (K v) ν [a] [some (ρ, g v)] replies[v]! = .ok slots

end Refine.LargeEngine

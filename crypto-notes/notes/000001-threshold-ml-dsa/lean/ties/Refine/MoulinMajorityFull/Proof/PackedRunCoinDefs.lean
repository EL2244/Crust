import Refine.MoulinMajorityFull.Proof.CheckBase
import Refine.MoulinMajorityFull.Proof.CircuitCoins
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.PackedProgSendBase
import Refine.MoulinMajorityFull.Proof.Game.Run.Shows
open Moulin MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
variable {G : Setup}

def Follows (t : MoulinMajority.Task G) (V : Dealt) (n : ℕ) (Q : Program Fp (ℕ → Option (ℕ → Fp))) : Prop :=
  ∀ V', Packed.Agrees t n V V' → (prog t (n - 4)).Maps' (readAt V') (fun a c => c = coinMap' (readAt V') a) Q
def rowsOf {α : Type} (K : ℕ) (f : ℕ → List α) : List α := (List.range K).flatMap f
def coinsOn (K : ℕ) (b p : ℕ → ℕ → Fp) (n : ℕ) (L : List (List (Fp × Fp))) (H : List (Program Fp (ℕ → Fp))) :
    Program Fp (ℕ → Option (ℕ → Fp)) := (testsOf n L).par (sideBySide H) >>= fun z => coinsLast K b p z.1 z.2
def coinsLeft (K n : ℕ) (b p : ℕ → ℕ → Fp) (L : ℕ → List (List (Fp × Fp))) (s : ℕ → ℕ → ℕ → Fp) : Program Fp (ℕ → Option (ℕ → Fp)) :=
  if n = 6 then coinsOn K b p 5 (coinTests K b p) (coinHots K b p)
  else if n = 7 then coinsOn K b p 4 (rowsOf K L) (rowsOf K fun i => [hotAfter (s i 0), hotAfter (s i 1)])
  else coinsOn K b p (11 - n) (rowsOf K L) (rowsOf K fun i => [.done (hotEnd (s i 0)), .done (hotEnd (s i 1))])
def lensAt : ℕ → List ℕ
  | 0 => List.replicate 13 12 ++ List.replicate 2 11
  | j + 1 => (lensAt j).map fun n => (n + 1) / 2
structure CoinAt (n : ℕ) (m : Prog) (x : circuit.Coin) (b : ℕ → Fp) (p : Ys → ℕ → Fp) (L : Ys → List (List (Fp × Fp)))
    (s : ℕ → Ys → ℕ → Fp) : Prop where
  bits : ∃ B, CoinBits m x B b
  pairs : ∃ Q, CoinPairs m x Q p ∧ ¬ m.Waits (Wv.run Q 320)
  segs : if n = 6 then segsOf x.comparisons = [] else (segsOf x.comparisons).map (·.length) = lensAt (n - 7) ∧
    (∀ ys, m.SegsAt ys (segsOf x.comparisons) (L ys)) ∧ m.SegsFree (segsOf x.comparisons)
  sets : n ≠ 6 → CoinSets m x (if n = 7 then made1 else made2) s ∧ CoinSetsFree m x (if n = 7 then made1 else made2)
def CoinsAt (t : MoulinMajority.Task G) (V : Dealt) (n : ℕ) (m : Prog) (coins : List circuit.Coin) : Prop := coins.length = attemptGroups t ∧
  ∃ (b : ℕ → ℕ → Fp) (p : ℕ → Ys → ℕ → Fp) (L : ℕ → Ys → List (List (Fp × Fp))) (s : ℕ → ℕ → Ys → ℕ → Fp),
    (∀ i (hi : i < coins.length), CoinAt n m coins[i] (b i) (p i) (L i) (s i)) ∧
    ∀ ys, Follows t V n (coinsLeft (attemptGroups t) n b (p · ys) (L · ys) fun i k => s i k ys)
def tailing (t : MoulinMajority.Task G) (n : ℕ) : List SlotRelation :=
  (claimsAt t n).zipIdx.map fun y => ⟨y.1.pairs, y.1.v - plainValue t (Packed.start t n + y.2), 0⟩
end Refine.MoulinMajorityFull.PackedRun

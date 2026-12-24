import Refine.MoulinMajorityFull.Proof.CircuitCoins
import Refine.MoulinMajorityFull.Proof.Class
open Moulin
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Program Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
variable (r : Row) (kept e : ℕ → Fp) (K : ℕ) (live : ℕ → ℕ)

abbrev Tried := (ℕ → ℕ → Fp) × (ℕ → ℕ → Fp) × (ℕ → ℕ → Fp)
def liveAt (g : ℕ) : Fp := kept (2816 * live (g / 2816) + g % 2816)
def coinBits (i j : ℕ) : Fp := bit (e (61952 * K + 764 * i + j))
def shownOf (y : ℕ → ℕ → Fp) (i : ℕ) : ℕ → Fp := below 2816 (after (2816 * (i % 4)) (y (i / 4)))
def nxOf (y : ℕ → ℕ → Fp) (i : ℕ) : ℕ → Fp := below 2816 fun g => after (2816 * live i) kept g + shownOf y i g • (1 : Fp)
def attemptsSix (y : ℕ → ℕ → Fp) : Program Fp Tried :=
  all K (fun i => maskedOpen true 256 ((List.range 11).map fun b => (fun k => scaleOf r b • slot (nxOf kept live y i) b k,
    fun k => slot (after (5632 * K) kept) b (255 - k))) 0) >>= fun u => pure (shownOf y, nxOf kept live y, u)
def attemptsFive (made : ℕ → ℕ → Fp) : Program Fp Tried :=
  all (K / 4) (fun b => blockEnd (after (247808 * b) e) (made b) fun g => liveAt kept live (11264 * b + g)) >>= attemptsSix r kept K live
def coinsAt (p : ℕ → ℕ → Fp) (n : ℕ) (L : List (List (Fp × Fp))) (H : List (Program Fp (ℕ → Fp))) : Program Fp (ℕ → Option (ℕ → Fp)) :=
  (testsOf n L).par (sideBySide H) >>= fun z => coinsLast K (coinBits e K) p z.1 z.2
def outsOf (x : Tried) (coin : ℕ → Option (ℕ → Fp)) : Outputs Fp := ⟨fun i => (coin i).map fun _ => x.1 i, fun
  | .keyMask => below 2816 (after (5632 * K) kept) | .nonce i => (coin i).elim 0 fun _ => x.2.1 i | .cross i => (coin i).elim 0 fun _ => x.2.2 i
  | .noise i => (coin i).getD 0 | _ => 0⟩
def stage (T : Program Fp Tried) (C : Program Fp (ℕ → Option (ℕ → Fp))) : Program Fp (Outputs Fp) :=
  T.par C >>= fun z => pure (outsOf kept K z.1 z.2)
def rows {α : Type} (f : ℕ → List α) : List α := (List.range K).flatMap f
def hotsAfter (s : ℕ → ℕ → ℕ → Fp) : List (Program Fp (ℕ → Fp)) := rows K fun i => [hotAfter (s i 0), hotAfter (s i 1)]
def hotsDone (s : ℕ → ℕ → ℕ → Fp) : List (Program Fp (ℕ → Fp)) := rows K fun i => [.done (hotEnd (s i 0)), .done (hotEnd (s i 1))]

def stage5 (made p : ℕ → ℕ → Fp) : Program Fp (Outputs Fp) := stage kept K (attemptsFive r kept e K live made)
  (coinsAt e K p 5 (coinTests K (coinBits e K) p) (coinHots K (coinBits e K) p))
def stage6 (p y : ℕ → ℕ → Fp) (L : ℕ → List (List (Fp × Fp))) (s : ℕ → ℕ → ℕ → Fp) : Program Fp (Outputs Fp) :=
  stage kept K (attemptsSix r kept K live y) (coinsAt e K p 4 (rows K L) (hotsAfter K s))
def stageLate (p : ℕ → ℕ → Fp) (x : Tried) (n : ℕ) (L : ℕ → List (List (Fp × Fp))) (s : ℕ → ℕ → ℕ → Fp) : Program Fp (Outputs Fp) :=
  stage kept K (.done x) (coinsAt e K p n (rows K L) (hotsDone K s))
def stageEnd (x : Tried) (y : ℕ → Fp) (tied : ℕ → ℕ → Fp) : Program Fp (Outputs Fp) :=
  if ∀ k < 2 * K, y k = 0 ∨ y k = 1 then
    .done (outsOf kept K x fun i => if i < K then ([2 * i, 2 * i + 1].find? (y · = 1)).map tied else none) else .fail
def shownAt (ys : Ys) (c n w i : ℕ) : ℕ → Fp := if i < n then below w (after (c + w * i) ys) else 0
def keptAt (pts : Bool → ℕ → Fp) (ys : Ys) (a c n w i : ℕ) : ℕ → Fp :=
  if i < n then below w fun t => pts true (a + w * i + t) + ys (c + w * i + t) else 0
end Refine.MoulinMajorityFull.Batch

import Refine.MoulinMajorityFull.Proof.Game.Run.CodePow
import Refine.MoulinMajorityFull.Proof.Game.Run.Tab
import Refine.MoulinMajorityFull.Proof.Game.Run.CodeProgram
open Moulin Moulin.Proof.Nonce
namespace MoulinMajority
open Finset Shared.Games Moulin.Proof MoulinMajority.Run

def halfP' : Fp := 8238285127681
def psiP' : Fp := 11602859195429
def psiInvP' : Fp := 11917613721794
def inv256P' : Fp := 16412208652801
def sumTo (f : ℕ → Fp) : ℕ → Fp → Fp
  | 0, acc => acc
  | n + 1, acc => sumTo f n (acc + f n)
def horner (w : Fp) (x : ℕ → Fp) (o : ℕ) : ℕ → Fp → Fp
  | 0, acc => acc
  | n + 1, acc => horner w x o n (acc * w + x (o + n))
def slotG (x : ℕ → Fp) (g : ℕ) : Fp := horner (powF' 10 psiP' (2 * (g % 256) + 1)) x (256 * (g / 256)) 256 0
def inttG (b : ℕ → Fp) (i : ℕ) : Fp :=
  inv256P' * powF' 10 psiInvP' (i % 256) * horner (powF' 10 psiInvP' (2 * (i % 256))) b 0 256 0
def bitF' (e : Fp) : Fp := halfP' * (1 + e)
def sylF (g : ℕ) : Bool := pop (g / 256 &&& g % 256) 8 % 2 = 0
def palF (g : ℕ) : Fp := (Pal (g / 44) (g % 44) : ℤ)
def sylT : Array Bool := tab' 65536 sylF
def palT : Array Fp := tab' 1936 palF
def innerG (v : ℕ → Fp) (g : ℕ) : Fp := let i := 256 * (g % 256); let o := 256 * (g / 256)
  sumTo (fun j => if look sylT sylF (i + j) then v (o + j) else -v (o + j)) 256 0
def outerG (w : ℕ → Fp) (g : ℕ) : Fp := let a := 44 * (g % 11264 / 256); let i := g % 256
  sumTo (fun b => look palT palF (a + b) * w (256 * b + i)) 44 0
def weightF (w : Fin 14 → ℤ) (i : ℕ) : Fp := (w (.ofNat 14 i) : ℤ)
def vT : Array Fp := tab' 14 (weightF V)
def mT : Array Fp := tab' 14 (weightF M)
def halfF (w e : ℕ → Fp) (g : ℕ) : Fp := halfP' * sumTo (fun i => w i * e (11264 * i + g)) 14 0

def blockF (e cx : ℕ → Fp) : Program Fp (ℕ → Fp) := do
  let made ← mulShared 11264 (halfF (look vT (weightF V)) e) fun g => sumTo (fun i => bitF' (e (11264 * (14 + i) + g))) 7 0
  let v (h : ℕ) := halfF (look mT (weightF M)) e h + made h
  let vt := tab' 11264 v
  let wt := tab' 11264 (innerG (look vt v))
  reveal 11264 [(after (11264 * 21) e, outerG (look wt (innerG (look vt v))))] (-cx)

def batchingF (r : Row) (kept e : ℕ → Fp) (K : ℕ) (live : ℕ → ℕ) : Program Fp (Outputs Fp) := do
  let cx (i : ℕ) := after (2816 * live i) kept; let m := after (5632 * K) kept
  let tries : Program Fp _ := do
    let y ← all (K / 4) fun b => blockF (after (247808 * b) e) fun g => cx (4 * b + g / 2816) (g % 2816)
    let y' (g : ℕ) := y (g / 11264) (g % 11264)
    let yt := tab' (2816 * K) y'
    let shown (i : ℕ) := below 2816 fun g => look yt y' (2816 * i + g)
    let nx (i : ℕ) := below 2816 fun g => cx i g + shown i g
    let mt := tab' 2816 (slotG m)
    let u ← all K fun i => let xt := tab' 2816 (nx i); let st := tab' 2816 (slotG (look xt (nx i)))
      maskedOpen true 256 ((List.range 11).map fun b =>
        (fun k => scaleOf r b * look st (slotG (look xt (nx i))) (256 * b + k % 256), fun k => look mt (slotG m) (256 * b + (255 - k) % 256))) 0
    pure (shown, nx, u)
  let ((shown, nx, u), coin) ← tries.par (coinsC K fun i j => bitF' (e (61952 * K + 764 * i + j)))
  pure ⟨fun i => (coin i).map fun _ => shown i, fun
    | .keyMask => below 2816 m | .nonce i => (coin i).elim 0 fun _ => nx i | .cross i => (coin i).elim 0 fun _ => u i
    | .noise i => (coin i).getD 0 | _ => 0⟩

def gramF (r : Row) (s : ℕ → Fp) : Program Fp ((ℕ → Fp) × Fp) := do
  let st := tab' 2816 (slotG s)
  let half ← maskedOpen true 128 ((List.range 11).map fun b =>
    (fun k => scaleOf r b ^ 2 * look st (slotG s) (256 * b + k % 256), fun k => look st (slotG s) (256 * b + (255 - k) % 256))) 0
  let h (k : ℕ) := half (if k < 128 then k else 255 - k)
  let ht := tab' 256 h
  let g := below 128 (inttG (look ht h))
  let gt := tab' 128 g
  let c := powF' 64 ((r.sc1 : Fp) ^ 2) (P - 2)
  let low (i _ : ℕ) : Fp := c * look gt g i
  pure (look gt g, (← maskedOpen false 1 ((List.range 127).map fun i => (low (i + 1), low (i + 1))) 0) 0)

def tritsF (n : ℕ) (a : ℕ → Fp) : Program Fp (ℕ → Fp) := do
  let sq ← mulShared n a a
  let y ← reveal n [(a, sq)] 0
  needC (∀ i < n, y i ≠ 0)
  pure <| below n fun i => let u := powF' 64 (y i) 12815110198613; 573881758233 * (u * a i - u * u * sq i)
def makingF (r : Row) (kept e : ℕ → Fp) : Program Fp (Outputs Fp) := do
  let b (i : ℕ) := bitF' (e i)
  let keyed : Program Fp _ := do
    let t ← tritsF 5632 (after 33 kept)
    let f (i : ℕ) : Fp := 3 * t (2 * i) + t (2 * i + 1)
    let st := tab' 2816 f; let s := look st f
    (maskedOpen true 4352 [] fun i => if i < 2816 then s i else horner 2 b (20 * (i - 2816)) 20 0).par (gramF r s)
  let gates : Program Fp (ℕ → (ℕ → Fp) × Fp) := all 6 fun c => do
    let p ← paired 22 (after (30720 + 44 * c) b)
    let lt ← Num.lessC ⟨22, after (30720 + 44 * c) b, p⟩ P
    pure (p, (← goodC 1 fun _ => lt) 0)
  let ((tied, gm, x1), gates) ← keyed.par gates
  let found := (List.range 6).filter fun c => (gates c).2 = 1
  needC (2 ≤ found.length)
  let bits ← keyTestC r (fun i => let c := found.getD i 0; ⟨22, after (30720 + 44 * c) b, (gates c).1⟩)
    fun i => if i = 0 then powF' 64 ((r.sc1 : Fp) ^ 2) (P - 2) * gm 0 else x1
  pure ⟨fun _ => none, fun
    | .key => fun i => if i < 2816 then tied i else gm (i - 2816) | .quotient => after 2816 tied | .testBits => bits
    | .tieMask => below 21 kept | .seedCoin => below 12 (after 21 kept) | _ => 0⟩
end MoulinMajority

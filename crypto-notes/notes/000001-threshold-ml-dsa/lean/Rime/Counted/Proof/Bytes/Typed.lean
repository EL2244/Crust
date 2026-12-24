import Quantum.Proof.BuiltOwn
import Rime.Counted.Claim
import Rime.Counted.Proof.Library.Programs.AlgTab
open Cost
noncomputable section
namespace Rime.Counted
open Classical Finset
open Rime
open Common (Bytes)
open Rime.Encoding (padded setNo)
variable (x : Caps)

def slice (p a m : ℕ) : ℕ := p / 2 ^ (8 * a) % 2 ^ (8 * m)
abbrev Slot := ℕ × (ℕ → Prop)
def laidOut (p n : ℕ) : ℕ → List Slot → Prop
  | a, [] => n = a | a, f :: l => slice p a 8 = f.1 ∧ f.2 (slice p (a + 8) f.1) ∧ laidOut p n (a + 8 + f.1) l
def spell (s : String) : ℕ := body (ascii s)
def setMask (n m : ℕ) : ℕ := ∑ S : {S : Finset (Fin n) // #S = m}, 2 ^ setNo S.1
def free (l : ℕ) : Slot := (l, fun _ => True)
def spelt (s : String) : Slot := (s.length, (· = spell s))
def aSet (m : ℕ) : Slot := (2, fun v => setMask x.ρ.n m / 2 ^ v % 2 ^ 1 = 1)
def aParty : Slot := (2, fun v => 1 ≤ v ∧ v ≤ x.ρ.n)
def aTry : Slot := (2, (· < x.ρ.K))
def entryLen (l : ℕ) : Prop := l = 0 ∨ l = 48 ∨ l = 1600 ∨ l < 384 ∧ l % 2 ^ 6 = 32 ∧ 96 ≤ l ∨ l < 640 ∧ l % 2 ^ 7 = 64 ∨
  (l - 128) % 4416 % 2 ^ 7 = 0 ∧ (l - 128) % 4416 ≤ 512 ∧ 4544 ≤ l
def forms (n : ℕ) : List (String × List Slot) := [
  ("rime/keygen/identity", [free 32]), ("rime/keygen/run", [free 32, free 64, free 32]),
  ("rime/keygen/draw", [free 64, free 64, spelt "nonce"]), ("rime/keygen/draw", [free 64, free 64, spelt "role"]),
  ("rime/keygen/draw", [free 64, free 64, spelt "kem"]), ("rime/keygen/draw", [free 64, free 64, spelt "sig"]),
  ("rime/keygen/draw", [free 64, free 64, spelt "m", free 2, free 1568]), ("rime/keygen/entry", [(n - 72, fun _ => entryLen (n - 72))]),
  ("rime/keygen/round", [free 64, free 2, free 2, free 64]), ("rime/keygen/pair", [free 32, free 64, free 2, free 2, free 1568]),
  ("rime/keygen/pad", [free 64]), ("rime/keygen/tag", [free 64, (n - 144, fun _ => (n - 144) % 2 ^ 5 = 0)]),
  ("rime/keygen/give", [free 64]), ("rime/keygen/group", [free 64, free 64, free 64]),
  ("rime/keygen/mac", [free 32, free 64, free 2, free (n - 194)]), ("rime/keygen/box", [free 32, free 64]),
  ("rime/keygen/certify", [free 64, free 2, (n - 154, fun _ => 64 ≤ n - 154)]), ("rime/masked-65/id", [free 64]),
  ("rime/masked-65/piece", [free 64, aSet x (x.ρ.t - 1), (1, (· < 64))]), ("rime/masked-65/piece/key", [free 32, free 64, aSet x (x.ρ.t - 1)]),
  ("rime/masked-65/dkg/draw", [free 64, spelt "coin", (2, (· = 0))]), ("rime/masked-65/dkg/draw", [free 64, spelt "root", (2, (· = 0))]),
  ("rime/masked-65/dkg/draw", [free 64, spelt "seed", aSet x (x.ρ.t - 1)]), ("rime/masked-65/dkg/draw", [free 64, spelt "opening", free 64]),
  ("rime/masked-65/root/key", [free 32]), ("rime/masked-65/dkg/coin", [free 64, aParty x, free 32]),
  ("rime/masked-65/dkg/deal", [free 64, aParty x, aParty x, (n - 164, fun _ => (n - 164) % 2 ^ 5 = 0)]),
  ("rime/masked-65/dkg/rho", [free 64, free (32 * x.ρ.n)]), ("rime/masked-65/dkg/pairkey", [free 64]),
  ("rime/masked-65/dkg/image", [free 64, aParty x, free 48]), ("rime/masked-65/handle", [free 48]),
  ("rime/masked-65/token", [free 64, aParty x, free 64, free 32]), ("rime/masked-65/nonce", [free 64, aTry x]),
  ("rime/masked-65/coin", [free 64, free 64, aTry x]), ("rime/masked-65/mask", [free 64, aTry x]), ("rime/masked-65/commit", [free 64, aParty x, free 48]),
  ("rime/masked-65/challenges", [free 64, free (48 * x.ρ.K)])]
def viewAt (p s n m : ℕ) : Prop := slice s 64 8 = 64 ∧ slice s 136 8 = 2 ∧ m % 2 ^ 6 = 0 ∧ 162 + m ≤ n ∧
  slice (p / 2 ^ (8 * (n - (n - m)))) 154 8 = n - (162 + m)
def ctTail : ℕ := 26 + 64 * x.ρ.t + 192 * bits 1 * x.ρ.K
def ctAt (p s n : ℕ) : Prop := slice s 64 8 = 64 ∧ slice s 136 8 = n - (144 + ctTail x) ∧ 144 + ctTail x ≤ n ∧
  laidOut (slice p (n - ctTail x) 400) (ctTail x) 0 [aSet x x.ρ.t, free (64 * x.ρ.t), free (192 * bits 1 * x.ρ.K)]
def under23 : ℕ → ℕ → Prop
  | 0, p => p % 2 ^ 23 < 8380417 | k + 1, p => under23 k (p % 2 ^ (23 * 2 ^ k)) ∧ under23 k (p / 2 ^ (23 * 2 ^ k))
def pubStart : ℕ := 168 + 32 * x.ρ.n * (x.ρ.n + 1)
def pubImages : ℕ := 4416 * (pieceSets x.G).length
def pubAt (p s n : ℕ) : Prop := n = pubStart x + pubImages x ∧ slice s 64 8 = n - 72 ∧ under23 14 (slice p (pubStart x) (pubImages x))
def ownAt (p s n h : ℕ) : Prop := n < 2 ^ 64 ∧ ((∃ f ∈ forms x n, h = spell f.1 ∧ laidOut s n 64 f.2) ∨
  h = spell "rime/keygen/view" ∧ viewAt p s n (slice s 146 8) ∨ p / 2 ^ (8 * ctTail x) ≠ 0 ∧ h = spell "rime/masked-65/session" ∧ ctAt x p s n ∨
  p / 2 ^ (8 * pubImages x) ≠ 0 ∧ h = spell "rime/keygen/public" ∧ pubAt x p s n)
def typedAt (p s n h : ℕ) : Prop := 64 ≤ n ∧ slice s 26 38 = 0 ∧
  (h = spell "rime/keygen/description" ∨ h = spell "rime/keygen/sub" ∨ ownAt x p s n h)
def typed (y : Bytes) : Prop := typedAt x (pack y) (pack y % 2 ^ 2048) y.length (pack y % 2 ^ 208)
def paramsHead : ℕ := body (([1, x.suite, .ofNat 256 x.ρ.t, .ofNat 256 x.ρ.n] : Bytes))
def paramsAt (s n : ℕ) : Prop := slice s 64 8 = n - 72 ∧ slice s 72 4 = paramsHead x ∧ n = 77 + slice s 76 1 + 2592 * x.ρ.n
def rootedAt (s n h : ℕ) : Prop := 64 ≤ n ∧ slice s 26 38 = 0 ∧
  (h = spell "rime/keygen/sub" ∨ h = spell "rime/keygen/description" ∧ ¬ paramsAt x s n)
def rooted (y : Bytes) : Prop := rootedAt x (pack y % 2 ^ 2048) y.length (pack y % 2 ^ 208)
end Rime.Counted

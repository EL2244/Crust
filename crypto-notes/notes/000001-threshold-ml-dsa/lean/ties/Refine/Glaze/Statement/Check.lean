import Refine.Glaze.Statement.Steps
/-! # Two sums over the members of a set

These are identities on the specification's functions. They bound no chance. -/
noncomputable section
namespace Refine.Glaze
open Rust Classical
open Common (Bytes Fq q)
open Finset

/-- Members i and j of T hold one key for their pair. -/
def Shared (pairs : ℕ → List Bytes) (T : Finset ℕ) : Prop := ∀ i ∈ T, ∀ j ∈ T, (pairs i)[j]! = (pairs j)[i]!

/-- The key shares of the members of S sum to Delta, and their MACs to Delta times E and mu. -/
structure Macs (S : Finset ℕ) (coin : ℕ → Coin) (E : F) (mu : Four) (Δ : F3) : Prop where
  key : ∑ i ∈ S, (coin i).key = Δ
  e : ∑ i ∈ S, (coin i).macs 0 = E • Δ
  mu : ∀ j : Fin 4, ∑ i ∈ S, (coin i).macs j.succ = mu j • Δ

/-- **What the MAC check tests.** Let the members T of the set compute their check shares on one view, one toss, one list of
links and one rho. Their padded shares, with the bare shares of the other members and without the pads toward these, sum to
the sum of rho Delta (true link - opened link). If T is the whole set, this is the sum that Pool7 tests for zero. -/
def MacCheck : Prop := ∀ (H : Hash) (set : List ℕ) (T : Finset ℕ) (pairs : ℕ → List Bytes) (coins : ℕ → List Coin) (n : ℕ)
  (E : ℕ → F) (mu : ℕ → Four) (Δ : ℕ → F3) (pool view : Bytes) (lambda : Four) (links : List Four) (rho : List F3)
  (pad : ℕ → F3), set.Nodup → T ⊆ set.toFinset → Shared pairs T → (∀ i ∈ set, (coins i).length = n) →
  (∀ k < n, Macs set.toFinset (fun i => (coins i)[k]!) (E k) (mu k) (Δ k)) →
  (∀ i ∈ T, checkPad H (pairs i) i set pool view = some (pad i)) →
  let across (i j : ℕ) := (pairPad H (pairs i)[j]! pool view i j).getD 0
  ∑ i ∈ T, (checkShare (coins i) lambda links rho + pad i) + ∑ j ∈ set.toFinset \ T, checkShare (coins j) lambda links rho -
      ∑ i ∈ T, ∑ j ∈ set.toFinset \ T, (if i < j then across i j else -across i j) =
    ∑ k ∈ range n, ∑ j : Fin 4, rho[4 * k + j.val]! * ((mu k j + lambda j * E k - links[k]! j) • Δ k)

/-- **Toward a true link.** Let the shares x that are opened on this view sum to zero, as Pool7 tests, and let those of T be
their padded shares. Then the sum of rho Delta (true link - opened link) is minus what the other members added to their bare
shares, the pads toward them included. That this forces true links, but for a small chance over Delta and rho, is Lemma 4 (a) of proofs/glaze.md, and no part of this claim. -/
def Offsets : Prop := ∀ (H : Hash) (set : List ℕ) (T : Finset ℕ) (pairs : ℕ → List Bytes) (coins : ℕ → List Coin) (n : ℕ)
  (E : ℕ → F) (mu : ℕ → Four) (Δ : ℕ → F3) (pool view : Bytes) (lambda : Four) (links : List Four) (rho : List F3)
  (pad x : ℕ → F3), set.Nodup → T ⊆ set.toFinset → Shared pairs T → (∀ i ∈ set, (coins i).length = n) →
  (∀ k < n, Macs set.toFinset (fun i => (coins i)[k]!) (E k) (mu k) (Δ k)) →
  (∀ i ∈ T, checkPad H (pairs i) i set pool view = some (pad i) ∧ x i = checkShare (coins i) lambda links rho + pad i) →
  ∑ i ∈ set.toFinset, x i = 0 →
  let across (i j : ℕ) := (pairPad H (pairs i)[j]! pool view i j).getD 0
  ∑ k ∈ range n, ∑ j : Fin 4, rho[4 * k + j.val]! * ((mu k j + lambda j * E k - links[k]! j) • Δ k) =
    -∑ j ∈ set.toFinset \ T, (x j - checkShare (coins j) lambda links rho + ∑ i ∈ T, if i < j then across i j else -across i j)

/-- **The masks cancel.** If all members of a set share their pair keys and answer on one content and attempt, their masks
sum to zero. -/
def Cancels : Prop := ∀ (O : Outside) (p : Pool) (key : ℕ → Key) (content : Bytes) (k x : ℕ), p.set.Nodup →
  (∀ i ∈ p.set, (key i).id = i) → Shared (fun i => (key i).pairs) p.set.toFinset →
  ∑ i ∈ p.set.toFinset, p.masks O (key i) content k x = 0

end Refine.Glaze

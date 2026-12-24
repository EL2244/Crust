import Refine.FrazilRobust.Statement.Safe
import Refine.Frazil.Statement.Honest
/-! # The terms of honest signers add up

T honest signers hold keys from one set-up and lists with one public view. Then the pads drop out of the sums of their messages, and the sums are those
of section 6 of specs/frazil-robust.md: the coin, each key of the coin plus its blinds times the error of the reported coin, the masked numbers, each key of a
keeper plus its blinds times the errors of the reported numbers, and the reject or the accept seed of each signer by the verdict bit. That batches share
numbers and bits is a premise. No claim says that a key stays hidden when an error is not zero. -/
noncomputable section
namespace Refine.FrazilRobust
open Aeneas Aeneas.Std Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.key (Group)
open seed_engine.keys (Keys)
open Common (Bytes)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Honest (Shares SharesN Dealt)

/-- The signers of the view y hold shares of one group on such keys, and lists with this view. -/
structure Team (g : Group) (all : Keys) (y : Tale) (h : ℕ → holder.Holder) (o : ℕ → Opened) : Prop where
  row : Robust g.profile ∧ Frazil.Serves all.terms g.profile
  keys : Dealt all fun j => (h j).keys
  signers : card y.signers = g.profile.t.val ∧ y.signers < 2 ^ g.profile.n.val
  own : ∀ j ∈ members y.signers, (h j).share.group = g ∧ (o j).tale = y
namespace Tale
variable (aes : Cipher) (k : Keys) (y : Tale)
/-- The shared values: totals over all seeds that avoid the owner. -/
def wholeK (source block owner : ℕ) : K := onSource aes k y.sources source (·.ownK block owner)
def wholeSix (source block owner : ℕ) : Large.Six := onSource aes k y.sources source (·.ownSix block owner)
/-- The points that List keeps: the coin, and for each signer its key and both blinds. -/
def gates : List K := [y.kappa aes k 0, y.kappa aes k 1] ++ (rising y.signers).flatMap fun l =>
  (List.range 3).map fun n => y.ofCoin aes k (coinKeyAt y.coin.2 l + 2 * n) (if n = 0 then 2 ^ l else 0)
end Tale

/-- **The coin and its keys.** -/
def CoinSums : Prop := ∀ aes g all (y : Tale) h o (z : ℕ → Opened × Bytes), Team g all y h o → let S := members y.signers
  let κ (c : ℕ) := y.wholeK aes all y.coin.1 (coinAt y.coin.2 + 2 * c) 0
  let key (l n : ℕ) := y.wholeK aes all y.coin.1 (coinKeyAt y.coin.2 l + 2 * n) (if n = 0 then 2 ^ l else 0)
  (∀ μ coin l n, (∀ j ∈ S, starts aes (h j) y μ coin l n = some (z j)) →
    (∀ j ∈ S, (z j).1.points = y.gates aes (h j).keys ∧ (z j).1.chain = chainStart y.first j (kBytes (key j 0))) ∧
    ∃ t : ℕ → List K, (∀ j ∈ S, (z j).2 = (t j).flatMap kBytes ∧ (t j).length = 2) ∧ ∀ c : ℕ, c < 2 → ∑ j ∈ S, (t j)[c]! = κ c) ∧
  ((∀ j ∈ S, (o j).points = y.gates aes (h j).keys ∧ (o j).coinKeys (h j) = some (.ok (z j))) →
    let gap (c : ℕ) := κ c + kOf ((y.shown.drop (32 * c)).take 32)
    ∃ t : ℕ → List K, (∀ j ∈ S, (z j).2 = (t j).flatMap kBytes ∧ (t j).length = g.profile.t.val) ∧
      ∀ r : ℕ, ∀ l ∈ (rising y.signers)[r]?, ∑ j ∈ S, (t j)[r]! = key l 0 + (key l 1 * gap 0 + key l 2 * gap 1))

/-- **Masked numbers and keepers,** for numbers that share the values v. -/
def NumberSums : Prop := ∀ aes g all (y : Tale) h o (z : ℕ → Opened × Bytes) (v : ℕ → Large.Fp) (a : ℕ), Team g all y h o → let S := members y.signers
  let f := g.profile.f.val; let shared (i : ℕ) := SharesN Large.pointP 0 f y.signers (fun j => (o j).numbers[i]!) (v i)
  (∀ c, (∀ n < c, shared (a + n)) → (∀ j ∈ S, (o j).masks (h j) a c = some (.ok (z j))) →
    ∃ t : ℕ → List Large.Six, (∀ j ∈ S, (z j).2 = pack 49 ((t j).map fun x => (Large.sixCoeffs x)[0]!) ∧ (t j).length = c) ∧
      ∀ n < c, ∑ j ∈ S, (t j)[n]! = Large.inSix (v (a + n))) ∧
  ((∀ i, a ≤ i → i < y.numbers.length → shared i) → (∀ j ∈ S, (o j).bodies.length = a ∧ (o j).keepers aes (h j) = some (.ok (z j))) →
    let G := (rising y.signers).take (f + 1)
    let key l := y.wholeSix aes all y.seats[a]!.kit.1 (keeperKeyAt y.seats[a]!.kit.2 l) (2 ^ l)
    let blind (i : ℕ) l := y.wholeSix aes all y.seats[i]!.kit.1 (keeperBlindAt y.seats[i]!.kit.2 l) 0
    (∀ l ∈ G, (z l).1.chain = chainKept (o l).chain (Large.sixBytes (key l))) ∧
    ∃ t : ℕ → List Large.Six, (∀ j ∈ S, (z j).2 = (t j).flatMap Large.sixBytes ++ tagOf y.d a j 2 (z j).1.chain ∧ (t j).length = G.length) ∧
      ∀ r : ℕ, ∀ l ∈ G[r]?, ∑ j ∈ S, (t j)[r]! =
        key l + ((List.range' a (y.numbers.length - a)).map fun i => blind i l * Large.inSix (v i - y.numbers[i]!)).sum)

/-- **Bodies,** for kits that share the bit b at the cell of the reported number. The response lies under the accept seed, and the chain moves on the reject seed. -/
def BodySums : Prop := ∀ aes g all (y : Tale) h o (m : ℕ → Shelf) (z : ℕ → Opened × Bytes) (kit : ℕ → items.Kit) (b : K) (i : ℕ), Team g all y h o →
  let S := members y.signers; let p := g.profile
  let seed (l n : ℕ) := y.wholeK aes all y.seats[i]!.kit.1 (seedAt y.seats[i]!.kit.2 l + 2 * n) (2 ^ l)
  y.slot i < p.slots.val → Shares (pointE (deg p)) (slotK p (y.slot i)) p.f.val y.signers (fun j => inE (deg p) (nats (kit j).bits.val)[y.cell p i]!) b →
  (∀ j ∈ S, (o j).bodies.length = i ∧ ((m j).kit (o j).positions[i]!.2).map (·.1.1) = some (kit j) ∧ (o j).body aes (h j) (m j) = some (.ok (z j))) →
  ∃ t : ℕ → Sealed, (∀ j ∈ S, let reject := kBytes (seed j 0); let accept := kBytes (seed j 0 + seed j 1)
      (z j).1.bodies = (o j).bodies ++ [t j] ∧ (t j).accept = accept ∧ (t j).terms.length = p.t.val ∧ (z j).1.chain = chainRejected (o j).chain reject ∧
      (z j).2 = tagOf y.d i j 0 reject ++ tagOf y.d i j 1 accept ++ wrapped y.d i (o j).chain
        ((t j).terms.flatMap kBytes ++ locked y.d i j accept (pack 23 (Opened.bundled p j (t j).places)))) ∧
    ∀ r : ℕ, ∀ l ∈ (rising y.signers)[r]?, ∑ j ∈ S, (t j).terms[r]! = seed l 0 + b * seed l 1

/-- **Each row has a team.** -/
def TeamMet : Prop := Words64 → ∀ p, Robust p → ∃ g all y h o, Team g all y h o ∧ g.profile = p

/-- The sums of honest messages. -/
def Summed : Prop := CoinSums ∧ NumberSums ∧ BodySums ∧ TeamMet

end Refine.FrazilRobust

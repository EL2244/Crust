import Rime.Mldsa87.Statement.Numbers
import Fips204.ReadsOn.Wide.Statement
import Fips204.ReadsOn.Proof.More
/-! # Rime at ML-DSA-87 where SampleInBall reads on

The bounds of the masked form on both hashes hold for every game that runs as the model's up to an answer of SHAKE256 that is short at ML-DSA-87 (`Fips204/ReadsOn/Wide`). -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.ReadsOn
open Common _root_.ReadsOn Finset Shared.Games Shared.GamesRime
open Rime.Mldsa87.Encoding Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.MaskedForm.Model.Closed
open Rime.Mldsa87.MaskedForm.Numbers (partyTerms identityTerms namedRndTerms)
open Rime.Mldsa87.MaskedForm.Model.Identity (Rarely)
variable {ρ : Row} {W : World ρ.n}

/-- The calls of SHAKE256, whose answers have at least 256 bytes, with the first 256 of them. -/
def hash (w : Wire (setting ρ W)) (whole : Bool) (h : 256 ≤ (code w).L) : HashAt (both (code w) whole).ν short87 :=
  ⟨fun | .inr (.o _) => true | _ => false, fun | .inr (.o _), o => fun i => o (i.castLE h) | _, _ => 0,
    fun | .inr (.o _), _ => unif_first h | .inr (.a _), e | .inl _, e => nomatch e⟩
/-- A wins each game that follows the forgery game with chance at most y. -/
def Wins (x : Tests) (w : Wire (setting ρ W)) (whole : Bool) (k : Model.Counts) (least : Prop) (weak : Bool)
    (A : Player (both (code w) whole) (Output ρ W)) (y : ℝ) : Prop :=
  ∃ h, WithinGames (game x (both (code w) whole) k least weak) (hash w whole h) Sum.isLeft (fun vk => (·, 0) <$> A vk) y
/-- The step, for classical and quantum adversaries. The game makes at most 2^24 calls for each move. -/
def Step : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) x w whole k least weak (A : Player (both (code (W := W) w) whole) (Output ρ W)) (v : Gains) N,
  v.Bounds Sum.isLeft A → Sends Sum.isLeft A N →
  Wins x w whole k least weak A (chance x _ k least weak A + max 0 (v.search 1 (2 ^ 24 * (N + 2)) (1 / 2 ^ 331)))
/-- The bounds of `Numbers.Hedged` and `Numbers.NamedRnd`. -/
def Lead : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (U : PieceSet (setting ρ W)) dl, Bound.Fit U dl → Closed.Capped W →
  ∀ (x : Tests) (k : Model.Counts) weak q N w whole (A : Player (both (code w) whole) (Output ρ W)), x.Ok ρ → k.Under W → Wired w →
    (∀ i, Law.Calls Sum.isLeft (A i) q) → Sends Sum.isLeft A N →
    let ε := eps (Closed.size ρ W whole q N); let s : ℝ := (q + 2 ^ 24 * (N + 2) : ℕ) / 2 ^ 331
    (∀ δ d, Rarely W.identity δ →
      Wins x w whole k True weak A (∑ h ∈ univ \ W.C, partyTerms (W := counting W h) weak U dl (inner h A) ε
        (identityTerms (W := counting W h) δ d (inner h A) ε N) + s) ∧
      Wins x w whole k False weak A (partyTerms weak U dl (direct A) ε (identityTerms δ d (direct A) ε N) + s)) ∧
    Wins x w whole k True weak A
      (∑ h ∈ univ \ W.C, partyTerms (W := counting W h) weak U dl (inner h A) ε (namedRndTerms (W := counting W h) (inner h A)) + s) ∧
    Wins x w whole k False weak A (partyTerms weak U dl (direct A) ε (namedRndTerms (direct A)) + s)
/-- The bounds of `Identity.Quantum` on both hashes. -/
def Quantum : Prop := Bound.Each fun ρ W C' ld y => ∀ δ d (x : Tests) (k : Model.Counts) weak N, Rarely W.identity δ → x.Ok ρ → k.Under W →
  ∀ w, Wired w → ∀ whole (F : _root_.Quantum.Attacker _ _ (Replies (both (code w) whole)) (Output ρ W)) q l c,
    F.Caps Sum.isLeft 1 q l c → Sends Sum.isLeft F.shadow N →
    let s := max 0 ((Gains.quantum q l c).search 1 (2 ^ 24 * (N + 2)) (1 / 2 ^ 331))
    Wins x w whole k False weak F.shadow (Identity.onBoth δ d C' ld y weak F.shadow (looks q l c) N + s) ∧
    Wins x w whole k True weak F.shadow (Identity.onFewest δ d C' ld y weak F.shadow (looks q l c) N + s)
/-- The answers that count as short are those of SHAKE256. -/
def Marks : Prop := ∀ (ρ : Row) (W : World ρ.n) (w : Wire (setting ρ W)) whole (h : 256 ≤ (code w).L) y o,
  o ∈ (hash w whole h).short (.inr (.o y)) ↔ (fun i => o (i.castLE h)) ∈ short87
/-- A call of FIPS 204's hash reads the 256 bytes that are tested, and the forgery game is among the games that A wins. -/
def Pins : Prop := ∀ (ρ : Row) (W : World ρ.n) (w : Wire (setting ρ W)) whole,
  (∀ h y, (both (code w) whole).text (.f y) = .ask (.inr (.o y)) fun o => .ret ((hash w whole h).read (.inr (.o y)) o)) ∧
  ∀ x k least weak A y, Wins x w whole k least weak A y → chance x _ k least weak A ≤ y
/-- The verifier's SampleInBall gives the standard's challenge at each bound from 256 bytes on, unless the answer is short. -/
def Challenge : Prop := ∀ (X : Fips204.Xof) (b : Fips204.Bound) ct, 256 ≤ b.ball → X.out ct ∉ short87 →
  ∃ c ∈ Fips204.sampleInBall Fips204.ml87 X b ct, Mldsa87.sampleInBall (X.out ct) = c.get
end Rime.Mldsa87.MaskedForm.Model.ReadsOn

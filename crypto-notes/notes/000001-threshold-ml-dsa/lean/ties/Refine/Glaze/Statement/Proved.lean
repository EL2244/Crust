import Refine.Glaze.Statement.Past
import Refine.GlazeProof.Statement.Sound
/-! # The signer, the verifier and the model's total -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Rust glaze Classical
open Common (Bytes Fq q)
open _root_.Glaze (Scene Fits excess unit)
open Argument

/-- The statement against which the signer checked the reply r at place l. -/
def Asked.input (O : Outside) (Γ : Setting) (A : Asked) (l : ℕ) (r : Pool.Proved) : Option Input :=
  A.p.statement O Γ A.t A.p.set[l]! A.b A.k A.pick.c A.bd.content A.sent[l]! r.links r.block r.values
/-- The rows from before the toss: those that the block's commitment binds, plus the opened leaf. -/
def rowsOf (st : Input) (bound : Place → F) : Place → F := fun p => bound p + offsets st.opened [] p

/-- What member i of the scene reads of the cheater j. The signer checked its reply against st. The open step Extracts holds
for that proof on the rows bound. The hashed shares are the entries of the rows, and the scores open to j are those that the
relation allows. -/
def Asked.Cheater (O : Outside) (Γ : Setting) (A : Asked) (L : Level) {n : ℕ} [NeZero n] {P C K T : Type}
    (sc : Scene n F P C K T) (i j : ZMod n) (st : Input) (bound : Place → F) : Prop :=
  (∀ r ∈ A.proved Γ j.val, A.input O Γ j.val r = some st ∧ Extracts st cshake L bound r.proof) ∧
  (sc.entriesAt i).hashedCoin j = rowsOf st bound (tail 2) ∧
  (∀ t : Fin 4, (sc.entriesAt i).hashedMask j t = rowsOf st bound (tail (3 + t))) ∧
  ∀ θ, sc.relation (sc.view i).pool (sc.view i).content (sc.view i).attempt j θ ↔ Allows st (rowsOf st bound) θ

/-- **A signer that answers holds a proved total.** Let the verifier be that of glaze-proof's specification. Take a scene
whose honest member i sees what the signer holds. The premise Sound of OneView is replaced by Extracts for each cheater's
proof, and its other premises stay. Then the listed scores sum to E, the honest scores and scores that the relation allows,
and lie in the window. At the numbers of a row, the cheaters' part is an integer a, with u a between the least and the
largest total that the named shells leave. The exponential, the entries and scores of the other members and the rows bound
are free values of the scene, which the premises tie. The sum holds modulo P, about 27.7 nat. -/
def Totals : Prop := ∀ [Ext] g K O ρ, Premises g K O ρ → ∀ L, O.verify = accepts cshake L → ∀ s, Reached g K s →
  ∀ (msg : Slice U8) out s', msg.length < 2 ^ 32 → Ask.run s (.answer msg) = .ok (.ok out, s') →
  let Γ := setting g
  ∃ A : Asked, A.At (signerOf s) (bytes msg.val) ∧ A.Seated Γ (keyOf K) (bytes msg.val) ∧
    ∀ (n : ℕ) [NeZero n] (P C K T : Type) (sc : Scene n F P C K T) (i : ZMod n) (st : ZMod n → Input)
      (bound : ZMod n → Place → F), A.Sees O Γ sc i → i ∉ sc.cheaters → sc.Honest → sc.OwnPairs i →
      sc.linkAt i = (sc.entriesAt i).link (sc.tossAt i) → ¬ Fits (sc.entriesAt i).off (sc.tossAt i) →
      (∀ j ∈ sc.cheaters, A.Cheater O Γ L sc i j (st j) (bound j)) →
      sc.TotalAt i ∧ ∀ (S B : ℝ) (top : ℕ) (h : ℤ), (∀ j ∈ sc.cheaters, AtRow (st j) S B top h) →
        let rows j := rowsOf (st j) (bound j)
        let part := fun j ξ => lengthOf (rows j) * excess (lowOf (st j) (rows j)) (highOf (st j) (rows j)) ξ
        ∃ a : ℤ, A.sent.sum = (sc.entriesAt i).coin + ∑ j ∈ sc.cheatersᶜ, sc.score j + a ∧
          ∑ j ∈ sc.cheaters, (-B ^ 2 / 2 - tolerance S B top h - part j (-cosineOf (st j) S (rows j))) ≤ unit * a ∧
          unit * a ≤ ∑ j ∈ sc.cheaters, (-B ^ 2 / 2 + tolerance S B top h + part j (cosineOf (st j) S (rows j)))

/-- **The signer's own pair is true**, as the premise Honest asks. Read its entries from the coin that was delivered for the
attempt, and its score from the dithered score that Score drew on the latent of Commit. Then it sent the pair of these values. -/
def OwnPair : Prop := ∀ [Ext] g K O ρ, Premises g K O ρ → ∀ h s, After g K h s → ∀ (msg : Slice U8) out s',
  msg.length < 2 ^ 32 → Ask.run s (.answer msg) = .ok (.ok out, s') →
  let Γ := setting g; let κ := keyOf K
  ∃ A : Asked, A.At (signerOf s) (bytes msg.val) ∧ ∃ o : Origin, o.Of O Γ κ h A.p ∧ ∃ seed out₁ pad lat nonce m₃ seed', ∃ units : ℤ,
    let coin := o.coins.shares[A.attempt Γ]!
    [(.commit (A.p.id ++ two A.b) seed, .ok out₁), (.score m₃ seed', .ok (putF A.bd.scores))].Sublist o.later ∧
    Drew O Γ κ A.p A.t A.b A.k o.made seed out₁ pad lat nonce ∧ nonce.y = A.y ∧
    Scores O κ A.p A.b A.k A.bd seed' lat coin.e ∧ A.bd.scores[A.k]! = coin.e + units ∧
    ∀ (n : ℕ) [NeZero n] (P C K T : Type) (sc : Scene n F P C K T) (m : ZMod n), A.Sees O Γ sc m →
      (sc.entriesAt m).hashedCoin m = coin.e → (sc.entriesAt m).hashedMask m = coin.mu → sc.score m = units →
      sc.sent m = (sc.entriesAt m).pair (sc.tossAt m) m (sc.score m)

end Refine.Glaze

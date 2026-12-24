import Graupel.Adaptive.Statement.Shares
import Graupel.Adaptive.Whole.Proof.SignPlan
import Graupel.Adaptive.Whole.Statement.Sums
import Graupel.Proof.WholeCountCost
/-! # Graupel under adaptive corruption: the game on sums, and the step to one ideal signer -/
noncomputable section
namespace Graupel.Falls.Sums
open Classical Finset Function Common Graupel.Adaptive Graupel.Proof
open Common (Game)
open Graupel.Release (nearest)
variable {Z Y : Type} {R : Z → Type} {k : Kind} (E : Evaluator) (T : Table)

/-- Under the opening key ok, the ciphertexts of party j hold l' and an accepting bit. -/
def Holds (ok : rowsOk.Sec) (j : Party) (b : E.Block) (a : Attempt) (c : Challenge) (l' : Fin P4) : Prop :=
  nearest P4 (coefficients (phase ok (E.valueAt j T b a.position c)) 0) = l' ∧
    nearest P (coefficients (phase ok (E.rejectAt j T b a.position (rangeOf l'))) 0) = 0
variable (f : Party → RQ) (read : (z : Place) → Prog Z R z.Ans)
/-- The noisy values of party j. -/
def noisy (y : Family k) (j : Party) : Prog Z R (Fin k.n → ℤ) :=
  (fun u i => smudge E k.noise k.m (y.part j (f j) i) (k.coins.symm u i)) <$> read (y.place j)
/-- Their sum over the signers H. -/
def total (y : Family k) (H : Finset Party) : Prog Z R (Fin k.n → ℤ) :=
  (fun v => ∑ j, v j) <$> each 128 fun j => if j ∈ H then noisy E f read y j else pure 0
/-- The real sums on the shares f. The state lists the values μ of attempts whose lock was given on a true value and an
accepting bit at each honest signer. -/
def real (ok : rowsOk.Sec) (up : (z : Top) → Prog Z R (z.Ans engine)) : Code R (Vec 5 Fq) (List Bytes) where
  up := up
  piece _ := sample (unif Digest)
  shown _ wide narrow _ H s := do
    let y ← total E f read wide H; let y' ← total E f read narrow H
    pure (Common.image T.A (y, y'), modq y, s)
  told _ y _ H s := (fun r => ((r 0 : ValueShare), s)) <$> total E f read y H
  sealed h y keys H s := do
    let r ← total E f read y H
    let m ← each 128 fun j => if j ∈ H then read (h.string keys j) >>= Up.masking up h.x.τ j else pure 0
    pure (raised h.y + Up.fine r + ∑ j, m j, s)
  locked h y _ l' _ keys H s := do
    let r ← total E f read y H
    let sd ← each 128 fun j => if j ∈ H then read (h.string keys j) else pure 0
    pure (fun π => if π.val < lockPlaces #h.x.S then (r π : ZMod (2 ^ 11)) + (∑ j ∈ H, encodeString h.x.S j (sd j) π : ℕ) else 0,
      if ∀ j ∈ H, Holds E T ok j (E.eval T h.α) h.x.τ.2 h.c l' then h.mu :: s else s)
  fall i s := pure (f i, s)
  look z _ := read z
/-- The oracles of the game on sums. -/
abbrev Cell := Top ⊕ Place
abbrev Cell.Ans : Cell → Type := Two (Sign.Top.Ans engine) Place.Ans
def Cell.law : (z : Cell) → PMF z.Ans := laws (Sign.Top.dist engine) Place.law
/-- The game on sums for the threshold n. It draws the dealer's keys and shares, and the caller wins by a valid signature
on a message whose μ is not on the list that rel chooses. -/
def sums (n : ℕ) (rel : Bool) : Game (Public engine) Call.Reply Output :=
  let up (z : Top) : Prog Cell Cell.Ans (z.Ans engine) := call (Sum.inl z)
  .on Cell.law (do
      let κ ← (Two.Up.start engine).via up; let a ← sample (unif (Fin (n - 1) → RQ))
      pure (κ.table.toPublic, (κ, shares n (ringElement κ.x') a), (Tries.start : Tries (Vec 5 Fq)), ([] : List Bytes)))
    (fun x s => (fun r => (r.1, s.1, r.2)) <$>
      (real E (.above s.1.1.table) s.1.2 (fun z => call (Sum.inr z)) s.1.1.x' up).serve E (.above s.1.1.table) n x s.2)
    fun o s => Up.forges s.1.1.table up o (if rel then s.2.2 else s.2.1.mus)

/-- The noise hides the shares, and one ideal signer stands for the honest parties. -/
def Smudged : Prop := ∀ (E : Evaluator) (n : ℕ) (ε : ℝ) rel B, 1 ≤ n → n ≤ 128 → 0 ≤ ε → E.Correct ε →
  (sums E n rel).chance B ≤
    ε + 1 / 2 ^ 193 + (1.04 * (Signer.sign caps engine rel).chance ((toSign E n).run B)) ^ (4095 / 4096 : ℝ)
/-- Weights on the calls of the ideal signer: d for an oracle, s for a string and g for any other call. -/
def _root_.Graupel.Falls.Signer.Call.rate {Z γ : Type} (d s g : ℕ) : Signer.Call Z γ → ℕ
  | .ora _ => d | .round (.string ..) => s | _ => g
/-- The same on the requests for sums, with s for a look at coins. -/
def Call.rate (d s g : ℕ) : Call → ℕ | .ora _ => d | .look _ => s | _ => g
/-- What the layer's steps cost below. -/
def Paid : Prop := ∀ (E : Evaluator) n d s g,
  Whole.Pays (toSign E n) (Signer.Call.rate d s g) 0 (Call.rate d s (35 * d + g)) (3 * d) 0
end Graupel.Falls.Sums

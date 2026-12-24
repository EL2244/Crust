import Refine.Stateless.Statement.Forger
/-!
# The forger of MACs, with its tables drawn on demand

The forger of Statement.Forger draws piece J of each item, and the masks of J's tags, for all labels of 64 bytes at once, so as
written it costs more than a search for a key. The forger here keeps these values as a table by label, and draws an entry when an
ask of the model first reads its label. An entry holds about 2^32 values, for the 2^20 attempts of one message. Each ask names one
session, and so reads one label. The bounds of SecurePrf hold with this program in the term for the MAC. No claim counts its
draws, its asks for tags or its time, and the other limits of Statement.Forger stand.
-/
noncomputable section
namespace Refine.Stateless.Code
open Aeneas Aeneas.Std Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function Finset
open _root_.Nunatak (NoncePiece)
open Refine.Nunatak (H)
open Refine.Nunatak.Code (LinkAsk macWins prfAdvantage teller)

/-- What one label reads: piece J of its nonces and attempts, and the masks of J's tags for each verifier. -/
abbrev Cell := (Index → NoncePiece × (Index → AttemptPiece)) × (Party → Item → Poly → Tag)
/-- The parts of J's tag keys that serve all labels. -/
abbrev Lasting := Party → (Poly → Fin 9 → Fin 256 → Fq) × (Poly → Fin 256 → Tag)
/-- A program that asks the holder of keys and reads entries by label. -/
abbrev Demanding := Prog (LinkAsk ⊕ Dig) (Two LinkAsk.Reply fun _ => Cell)
def toHolder {α : Type} (p : Asking α) : Demanding α := p.via fun x => call (R := Two LinkAsk.Reply fun _ => Cell) (.inl x)
/-- The message of the session that an ask names. -/
def askedOn : Ask → Bytes
  | .nonces S | .attempts S | .step6 S | .step7 S _ | .step8 S _ | .step9 S .. | .check S .. => S.msg
variable (J : Party) (M : Names) (a : Rho × Mat) (s : Pair) (n : Named) (key : Party → KeyPiece) (κ₀ : Lasting)
/-- The model's parties, which read the entry of the ask's label. -/
def parties (y : Ask) (b : Book) : Demanding (y.Reply × Book) := do
  let t := image a.2 s
  let e : Cell ← call (R := Two LinkAsk.Reply fun _ => Cell) (.inr (label (muOf H (.of a t) (askedOn y))))
  let F : Pieces := fun l ν => (update (n.pieces l ν).1 J (e.1 ν).1, fun i => update ((n.pieces l ν).2 i) J ((e.1 ν).2 i))
  let κ := update n.tagKey J fun W => ((κ₀ W).1, (κ₀ W).2, fun _ => e.2 W)
  let held (mu : Bytes) (W : Party) (i : Item) :=
    itemTags (κ J W) (label mu) i (itemPart a.2 ((F (label mu) i.1).1 W) ((F (label mu) i.1).2 i.2 W))
  pure (respond H a.2 (.of a t) t J (trueValues H a.2 s key F κ) held y b)
/-- A move as in asking, against these parties. -/
def askingOn (pair : Party → Fin 32 → Fin 256) (m : Move) (u : Notes × Book) : Demanding (m.Reply × Notes × Book) := do
  let t := image a.2 s
  let g := guess J M a t u.1 m
  let run (l : List (Point × Bytes)) : Demanding ((m.Reply × Notes) × Book) :=
    (relay a t J n (byName J M pair l (g.elim [] (·.2))) (Expands a.1) m u.1).serve (parties J a s n key κ₀) u.2
  toHolder (g.elim (pure ()) fun g => (fun _ => ()) <$> call (R := LinkAsk.Reply) (.test g.1.1 g.1.2.1 g.1.2.2 g.2))
  let r ← run (← toHolder (fetch J M u.1.made))
  let r ← run (← toHolder (fetch J M r.1.2.made))
  pure (r.1.1, r.1.2, r.2)
set_option synthInstance.maxSize 2048 in
/-- **The forger on demand.** It keeps the table of entries as an oracle of its own. -/
def onDemand {β : Type} (A : Adversary β) : Asking Unit := do
  let rho ← sample (unif Rho); let s ← sample Stock.key
  let a := (rho, expand rho)
  let (n, pair, x) ← sample (A.first (a, image a.2 s))
  (heldNames J).forM fun id => call (R := LinkAsk.Reply) (.fresh id)
  let key := update n.key J ((modq s.1, modq s.2) - ∑ j ∈ univ.erase J, n.key j)
  let κ₀ ← sample (unif Lasting)
  aside (fun _ => unif Cell) do
    let _ ← (A.rest x fun W => keyTags ((κ₀ W).1, (κ₀ W).2, 0) (key W)).serve (askingOn J M a s n key κ₀ pair)
      (⟨[], 0, [], false⟩, ⟨∅, ∅, ∅⟩)

/-- **The bounds of SecurePrf, at the forger that draws on demand.** -/
def SecureOnDemand : Prop := Words64 → ∀ (C : Outside) (M : Names) (J : Party) (A : Adversary Output) (N m n L : ℕ), M.Ok →
  (∀ x U, (A.rest x U).Calls Move.isStep n) → (∀ x U, (A.rest x U).Calls Move.isAttempts m) → 6 ≤ L →
  let last := prfAdvantage M.mac (teller m (onDemand J M A)) + m / 2 ^ 256
  forgery J M A ≤ macWins M.mac (onDemand J M A) ∧ forgery J M A ≤ last ∧
  world.Pr (game J C M (· ≤ N) A) ≤ Listed.bound65 H expand J N (toListed H J (toModel J M A)) L + 9 * n / (q : ℝ) ^ 9 + last ∧
  world.Pr (game J C M (fun _ => True) A) ≤
    Listed.bound65 H expand J (2 ^ 20 * m) (toListed H J (toModel J M A)) L + 9 * n / (q : ℝ) ^ 9 + last

end Refine.Stateless.Code

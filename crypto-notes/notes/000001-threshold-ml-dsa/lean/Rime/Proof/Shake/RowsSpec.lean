import Rime.Proof.Shake.Spec
open Common.Hop Rime.Bound Rime.Model
noncomputable section
namespace Rime.Shake.Rows
open Classical Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
variable {ρ : Row} {σ VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK} {w : Encoding.Wire (setting ρ (marked W₀ lab σ))}

def labour (W : World ρ.n) : ℕ := work (setting ρ W) (Share.work ρ)
def Forging (k : ℕ) (adds : Prop) : Prop := Always fun ρ W₀ _ σ lab w S c =>
  ∀ (C' : PieceSet (setting ρ (marked W₀ lab σ))) ld, Bound.Fit C' ld → ∀ use i,
  Solver ((marker (code w) S).comp (forger (code w) S use i)) Sum.isLeft Sum.isLeft
    (fun A => (forger (code w) S use i).run ((marker (code w) S).run A)) (fun _ => ((), ())) (fun _ => True) k
    (ρ.n * (c + 3) + 3 + 3 * (720 * labour (marked W₀ lab σ) + ρ.n * c)) adds
def Forger : Prop := Forging 1 False
def Usual : Prop := Forging 2 True

/-- The list holds at most n exchanges. -/
def Carried (n : ℕ) (d : Option (List (VK × VK))) : Prop := ∀ l ∈ d, l.length ≤ n
variable (S : Coded (code w).L VK σ) (c : ℕ)
def Over {I Q α D : Type} {R : Q → Type} (L : Layer (Model.Keys ρ (marked W₀ lab σ)) (Call.Reply (T := signer ρ (marked W₀ lab σ)))
    (Forgery (setting ρ (marked W₀ lab σ))) I R α) (o : Q → Bool) (F : Rime.Attacker (signer ρ (marked W₀ lab σ)) → I → Prog Q R α)
    (data : L.σ → D) (fits : D → Prop) (j n : ℕ) : Prop :=
  Solver ((lift (code w) S).comp ((toSpots (code w)).comp ((toMat (code w)).comp ((Model.down ρ _ _).comp
      ((toBytes (code w) true).comp ((Whole.toTyped (code w) true).comp L)))))) Sum.isLeft o
    (fun A => F (typedOf ((lift (code w) S).run A))) (fun s => (s.1.2.2, (), (), (), (), (), data s.2.2.2.2.2.2))
    (fun d => Carried ρ.n d.1 ∧ fits d.2.2.2.2.2.2) (j + 2) ((ρ.n + 1) * (c + 4) * (j + 2) + 96 * n) False
def Behind : Prop := Always fun ρ W₀ _ σ lab _ S c => ∀ (I Q α D : Type) (R : Q → Type)
  (L : Layer (Model.Keys ρ (marked W₀ lab σ)) (Call.Reply (T := signer ρ (marked W₀ lab σ))) (Forgery (setting ρ (marked W₀ lab σ))) I R α)
  o (data : L.σ → D) ans k (fits : D → Prop) Inv n, L.Reads Call.isOra o data ans k →
  L.Steps Call.isOra (Sum.elim o fun _ => true) Inv n → (∀ s, Inv s → fits (data s)) → Over S c L o L.run data fits (k 1) n
def Below (C' : PieceSet (setting ρ (marked W₀ lab σ))) (ld : Fin ρ.n) (y : Choice) (weak : Bool) (r : ℕ) : Prop :=
  let W := marked W₀ lab σ; let T := signer ρ W; let V := Keygen.upper C' ld T r; let n := labour W * (labour W + 2)
  let D := toDealt T C' ld r; let L := Share.toSums C'; let J := Core.Many.toIdeal C'; let B := Core.Many.frame ρ W y.tries
  let j := width (setting ρ W); let own (n : ℕ) := atop (setting ρ W) (Share.work ρ) 2 (Share.work ρ + 3 * ((ρ.K + 1) * n))
  (∀ m i, Over S c ((V.comp (toKem T (Model.claim weak) C' ld)).comp (toPair W.kem (ρ.n ^ 2) m i)) (fun _ => false)
    (fun A => (toPair W.kem (ρ.n ^ 2) m i).run ((toKem T (Model.claim weak) C' ld).run (V.run A))) (fun _ => ((), ())) (fun _ => True) 1 n) ∧
  (∀ i, Over S c ((V.comp (toPrf T (Model.claim weak) C' ld)).comp (toKey W.prf i)) (fun _ => false)
    (fun A => (toKey W.prf i).run ((toPrf T (Model.claim weak) C' ld).run (V.run A))) (fun s => (s.1.2.data, ())) (·.1.Fits ld) 1 (2 * n + 1)) ∧
  Over S c (D.comp (L.comp (J.comp (Core.toKey B (.claim weak))))) (fun _ => false)
    (fun A => (Core.toKey B (.claim weak)).run (J.run (L.run (D.run A))))
    (fun s => (s.1.2.1.data, s.2.1.cells, (), s.2.2.2.g, s.2.2.2.set))
    (fun d => d.1.Fits ld ∧ Bound.Cells W.qC d.2.1 ∧ Written (8 * B.na) d.2.2.2) j (own (9 * (y.tries + 1))) ∧
  Over S c (D.comp (L.comp (J.comp (Core.toSis B)))) (fun _ => true)
    (fun A => (Core.toSis B).run (J.run (L.run (D.run A))))
    (fun s => (s.1.2.1.data, s.2.1.cells, (), s.2.2.2.g, s.2.2.2.set))
    (fun d => d.1.Fits ld ∧ Bound.Cells W.qC d.2.1 ∧ Written B.na d.2.2.2) j (own (16 * (y.tries + 1)))
def Held : Prop := Always fun ρ W₀ _ σ lab _ S c => ∀ (C' : PieceSet (setting ρ (marked W₀ lab σ))) ld y weak r, Bound.Fit C' ld →
  Below S c C' ld y weak r
def Claims : Prop := Forger ∧ Usual ∧ Behind ∧ Held
end Rime.Shake.Rows

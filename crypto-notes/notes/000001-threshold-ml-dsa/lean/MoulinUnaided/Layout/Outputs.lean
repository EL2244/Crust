import MoulinUnaided.Layout.Rounds
/-! # The rows that the later protocol reads from the outputs -/
open Moulin
noncomputable section
namespace MoulinUnaided.Layout
open Classical Finset Function MoulinUnaided.Box Shared.Games
variable {S ι : Type} (sh : Lab → Fp) (f : Out → S)

/-- Row `r` from the outputs, with its masks numbered by `ix`. -/
def rowFrom (r : RowId) (ix : ι → Fin r.size) (tie : ι → Fp) : Row ι S :=
  ⟨tie, fun i => f (.mask r (ix i)), fun l => f (.key r l), fun l i => f (.prod r l (ix i))⟩
/-- The opened ties of these masks. -/
def tiesOf (r : RowId) (ix : ι → Fin r.size) (i : ι) : Fp := sh (.tie (.mask r (ix i)))
/-- The places in a key row. -/
def keyIx : (Fin 3 ⊕ Fin 3) ⊕ Fin 3 → Fin 9
  | .inl (.inl a) => ⟨3 + a, by omega⟩ | .inl (.inr a) => ⟨6 + a, by omega⟩ | .inr a => ⟨a, by omega⟩
/-- The places in a row of share conversion. -/
def tieIx : Fin (5 * 256) ⊕ Fin 3 → Fin 1283 | .inl i => ⟨i, by omega⟩ | .inr a => ⟨1280 + a, by omega⟩
/-- The places in a row for the image of the key. -/
def tzIx : Fin 5 ⊕ Fin 3 → Fin 8 | .inl e => ⟨e, by omega⟩ | .inr a => ⟨5 + a, by omega⟩
/-- The places in the row for the rejection test. -/
def gateIx : TestMask → Fin 3201
  | .inl (.inl i) => ⟨i, by omega⟩ | .inl (.inr i) => ⟨1280 + i, by omega⟩ | .inr (.inl i) => ⟨2816 + i, by omega⟩
  | .inr (.inr (.inl i)) => ⟨3072 + i, by omega⟩ | .inr (.inr (.inr _)) => 3200
/-- The masks for the key and their rows. -/
def entryFrom : Loading S :=
  ⟨.of (fun b a => f (.mask (.key b) (keyIx (.inr a)))) (fun l => f (.key .tag l)) fun b a => f (.mt (b, a)),
    fun b => rowFrom f (.key b) keyIx (Sum.elim (tiesOf sh (.key b) (keyIx ∘ .inl)) 0)⟩
/-- The rows of share conversion and of the late seed. -/
def moveFrom : Conversion S :=
  ⟨fun g => rowFrom f (.tie g) tieIx (Sum.elim (tiesOf sh (.tie g) (tieIx ∘ .inl)) 0), fun g => rowFrom f (.omega g) id 0⟩
/-- The rows of the test bits and of the image. -/
def teeFrom : Image S := ⟨rowFrom f .bits id (tiesOf sh .bits id), fun x => rowFrom f (.tz x) tzIx (tiesOf sh (.tz x) tzIx)⟩
/-- The rows of attempt `i`. -/
def liveFrom (i : Tn) : Attempt S :=
  ⟨rowFrom f (.gate i) gateIx (tiesOf sh (.gate i) gateIx), rowFrom f (.cell i) id (tiesOf sh (.cell i) id),
    fun g => rowFrom f (.digit i g) id 0,
    fun g => rowFrom f (.cover i g) (fun _ => 0) fun _ => if g.val < 3 then 0 else sh (.tie (.mask (.cover i g) 0))⟩
/-- A batch of `nb` blocks. A void attempt has no rows. -/
def batchFrom (nb : ℕ) : Batch S :=
  ⟨entryFrom sh f, fun i => if i.1.val < nb then (takenBy sh i).map fun _ => liveFrom sh f i else none⟩
/-- A family from its list. -/
def unlisted {ι : Type} [Fintype ι] (l : List Fp) (i : ι) : Fp := l.getD (Fintype.equivFin ι i) 0
end MoulinUnaided.Layout

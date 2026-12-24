import Block.Joined.Layout.Rounds
/-! # The rows that the later protocol reads from the outputs -/
open Moulin
noncomputable section
namespace Block.Joined.Layout
open Classical Finset Function MoulinUnaided.Box Shared.Games
variable {S ι : Type} (sh : Lab → Fp) (f : Out → S)

/-- Row `r` from the outputs, with its masks numbered by `ix`. -/
def rowFrom (r : RowId) (ix : ι → Fin r.size) (tie : ι → Fp) : Row ι S :=
  ⟨tie, fun i => f (.mask r (ix i)), fun l => f (.key r l), fun l i => f (.prod r l (ix i))⟩
/-- The opened ties of these masks. -/
def tiesOf (r : RowId) (ix : ι → Fin r.size) (i : ι) : Fp := sh (.tie (.mask r (ix i)))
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
/-- A block. A void attempt has no rows. -/
def blockFrom : Box.Block S := ⟨entryFrom sh f, fun i => (takenBy sh i).map fun _ => liveFrom sh f i⟩
end Block.Joined.Layout

import LargeTables.Proof.Join.Steps
import MoulinTables.Proof.Engine.Kernel

/-! # The middle game: the laws of a first pass, as claims -/
noncomputable section
namespace LargeTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
namespace Over
variable {p : Profile} {F : Frame p} (C' : Finset p.Party)
/-- The outputs of a first pass, on these pieces. -/
def outsOf (P : F.setting.Program) (given : F.setting.Vectors) (priv : p.Party → F.setting.Priv) (shift : F.setting.Vals) (y : F.setting.Vectors)
    (piece : F.setting.Vals) : p.Party → F.setting.Outs := P.outs C' (P.run (P.start C' given priv piece shift) P.depth) y
/-- The functionality with these outputs under the digest g. -/
def setMade (f : F.setting.Func) (g : F.Dg) (o : p.Party → F.setting.Outs) : F.setting.Func := { f with made := update f.made g (some o) }
/-- The given wires of a batch of attempts hold the key s, or s + 4 if it is carried. -/
def HoldsKey (P : F.setting.Program) (given : F.setting.Vectors) (kid : Option F.Dg) (s : Pair) : Prop := ∀ e a,
  (P.shape .short (.key e)).values univ (given .short (.key e)) a = ((coefficient s e + if kid.isSome then 4 else 0 : ℤ) : F.short.P)
/-- The law of a coefficient from the circuit, and that of the seed with the secret. -/
def drawnKey (F : Frame p) : PMF (Rho × Pair) :=
  let one : PMF ℤ := (unif (Fin F.key.drawn → MoulinCores.Circuits.Bit)).map fun b => (F.key.value b : ℤ) - 4
  do pure (← unif Rho, ← indep₂ (fun _ => one) fun _ => one)
end Over
open Over

/-- The outputs of a batch of attempts are those on fresh pieces, with ideal draws at the places in use. -/
def LawAttempts : Prop := ∀ (p : Profile) (F : Frame p) (L : F.Layout) (C' : Finset p.Party) (kid : Option F.Dg) (n : ℕ) (s : Pair) given priv shift y
  (f : F.setting.Func) (g : F.Dg), F.Ok → #C' = p.f → let P := (F.attempts kid n).program L; HoldsKey P given kid s → P.Within shift →
  P.pieces.map (outsOf C' P given priv shift y) = P.pieces.bind fun u => let f' := setMade f g (outsOf C' P given priv shift y u)
    (itemsLaw F).map fun d => refill C' f' g (itemSlots s f' g n d)
/-- The same for kits. -/
def LawKits : Prop := ∀ (p : Profile) (F : Frame p) (L : F.Layout) (C' : Finset p.Party) (n : ℕ) (s : Pair) given priv shift y
  (f : F.setting.Func) (g : F.Dg), F.Ok → #C' = p.f → let P := (F.kits n).program L; P.Within shift →
  P.pieces.map (outsOf C' P given priv shift y) = P.pieces.bind fun u => let f' := setMade f g (outsOf C' P given priv shift y u)
    (itemsLaw F).map fun d => refill C' f' g (itemSlots s f' g n d)
/-- The outputs of a first batch are those on fresh pieces, set to a key from its law. -/
def LawFirst : Prop := ∀ (p : Profile) (F : Frame p) (L : F.Layout) (C' : Finset p.Party) (M : Mat) given priv shift y
  (f : F.setting.Func) (g : F.Dg), F.Ok → #C' = p.f → let P := F.firstBatch.program L; P.Within shift →
  P.pieces.map (fun u => setMade f g (outsOf C' P given priv shift y u)) = P.pieces.bind fun u =>
    (drawnKey F).map fun c => setKey C' ((c.1, M), c.2) (setMade f g (outsOf C' P given priv shift y u)) g

end LargeTables.Run

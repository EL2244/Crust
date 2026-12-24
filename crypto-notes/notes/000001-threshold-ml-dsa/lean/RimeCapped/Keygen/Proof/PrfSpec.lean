import RimeCapped.Keygen.Proof.EndSpec
import RimeCapped.Keygen.Proof.KemSpec
/-! # The layer to F under hidden keys -/
noncomputable section
namespace RimeCapped.Keygen.Hops
open Classical Function Shared.Games Common
variable {G : Setting} {T : Signer G}
/-- Code on F under the hidden keys, the public oracles and the cells. -/
abbrev PrfLow (T : Signer G) := Prog (HiddenKey G × Use ⊕ Ora T ⊕ Cell G) (Two (fun c : HiddenKey G × Use => c.2.Ans) (Below T))
/-- The cells for F under the key of an honest party or pair go to the game on F. -/
def toRandom : (z : Ora T ⊕ Cell G) → PrfLow T (Below T z)
  | .inr (.own a u) => if h : Honest a then call (Sum.inl (Sum.inl ⟨a, h⟩, u)) else call (Sum.inr (Sum.inr (Cell.own a u)))
  | .inr (.both a j u) => if h : Honest a ∧ Honest j ∧ G.pairs ∧ a < j then
      call (Sum.inl (Sum.inr (Sum.inl ⟨(⟨a, h.1⟩, ⟨j, h.2.1⟩), h.2.2⟩), u)) else call (Sum.inr (Sum.inr (Cell.both a j u)))
  | z => call (Sum.inr z)
variable (C' : PieceSet G) (ld : Party G)
/-- The search for the hidden piece, with its labels and strings from the given sources. It fails if a label repeats. -/
def triesBy {Z : Type} {V : Z → Type} (lab lab' : Fin 64 → Prog Z V Dig) (str : Dig → Prog Z V Strings) (tape : Dig → Prog Z V Tape) :
    List (Fin 64) → List Dig → List G.Samples → OptionT (Prog Z V) (Option (Tried G × Pair))
  | [], _, _ => pure none
  | r :: l, used, seen => OptionT.lift (lab r) >>= fun x => if x ∈ used then failure else OptionT.lift (str x) >>= fun y =>
    match G.draw y with
    | none => pure none
    | some E => OptionT.lift (lab' r) >>= fun x' => if x' ∈ x :: used then failure else OptionT.lift (tape x') >>= fun y' =>
      if G.check E (G.samples y') then pure (some ((r, seen ++ [G.samples y']), E))
      else triesBy lab lab' str tape l (x' :: x :: used) (seen ++ [G.samples y'])
/-- The call tries of the box, with the search f. -/
def triesWith {Z : Type} {V : Z → Type} (f : ℕ → Dig → OptionT (Prog Z V) (Option (Tried G × Pair))) (s : Box' T) :
    Prog Z V (Option (Option (Tried G)) × Box' T) :=
  if s.lost ∨ s.won then pure (none, s) else match s.piece, starAt s ld, s.seen with
    | none, some m, some x => (fun r => (r.map (·.map (·.1)), r.elim { s with lost := true } fun r => { s with piece := some r })) <$>
        (f m x.2.2.1).run
    | _, _, _ => pure (none, { s with lost := true })
/-- The box at level 10, with each use of F under a hidden key sent down. -/
def prfAnswer : (x : Op T) → Box' T → PrfLow T (x.Reply × Box' T)
  | .tries, s => triesWith ld (fun _ sid => triesBy (G := G) (fun r => kemSide (base (.h (.piece sid C' r))))
      (fun r => kemSide (base (.h (.check sid C' r)))) (fun x => call (Sum.inl (Sum.inr (Sum.inr ()), Use.piece x)))
      (fun x => call (Sum.inl (Sum.inr (Sum.inr ()), Use.check x))) (List.finRange 64) [] []) s
  | x, s => (answer C' ld 10 x s).via toRandom
/-- The layer stands for level 9 if F is real and for level 10 if it is random, and it outputs the box's verdict. -/
def toPrf (T : Signer G) (c : Win T) (C' : PieceSet G) (ld : Party G) : ToPrf T where
  σ := Box' T
  Z := Ora T ⊕ Cell G
  V := Below T
  ν := laws Ora.law Cell.law
  first _ := kemSide (boxFirst T)
  host := prfAnswer C' ld
  last o s := kemSide (boxLast c o s)
/-- The distinguisher for F answers a call of an oracle by one call, and makes at most work (work + 2) calls for each move. -/
def PrfShape : Prop := ∀ G (T : Signer G) c C' ld w r o', Fit T C' ld w → let L := (upper C' ld T r).comp (toPrf T c C' ld)
  L.Reads Call.isOra o' (·.2.data) (fun d => callsBy (ask C' ld 10 (d.box T))) (fun _ => 1) ∧
  ∃ Inv, (∀ s, Inv s → s.2.data.Fits ld) ∧ L.Steps Call.isOra (Sum.elim o' fun _ => true) Inv (work G w * (work G w + 2))
end RimeCapped.Keygen.Hops

import Pingo.Game.Inner.Ledger.Host
import Pingo.Game.Inner.Ledger.Lookup
import Pingo.Game.Inner.Ledger.Seats
import Pingo.Seeds.Statement.Lock
import Pingo.Relation.Main
import Pingo.Folding.Proof.Algebra
import Pingo.Seeds.Proof.Sharing

/-! # Pingo: stages 8 and 9 as a program in front of the game on keys

The cells of keys, blinds and pads of honest groups are read by the calls part and tryKey alone. The program `front` asks the game
on keys for them. Behind the protocol of that game it is stage 8, and behind its simulator it is stage 9. -/
noncomputable section
namespace Pingo.Game.Locks
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family}

/-- A view and a keeper. -/
abbrev Label (Γ : Family) := Dig × Party Γ
abbrev Streams (Γ : Family) := Seeds.Lock.Cell (Label Γ) Γ.row.T Γ.row.f → F
abbrev Call (Γ : Family) := Seeds.Lock.Call (Label Γ) Γ.places Γ.row.f
/-- The cells of keys, blinds and pads. -/
def Locked : Cell Γ → Prop
  | .elem (.key ..) | .elem (.blind ..) | .elem (.pad ..) => True
  | _ => False
/-- The table `H` with the streams `t` in these cells. -/
def plant (H : Hid Γ) (t : Streams Γ) : Hid Γ
  | .elem (.key vw i), .inl U => t ((vw, i), .inl U)
  | .elem (.blind vw i), .inl U => t ((vw, i), .inr (.inl U))
  | .elem (.pad vw i), .inr p => t ((vw, i), .inr (.inr p))
  | c, z => H c z
/-- Two tables agree at all other cells. -/
def Alike (H H' : Hid Γ) : Prop := ∀ c, ¬ Locked c → H c = H' c
/-- A state with another table, other keys and other locks. -/
def recast (s : St Γ) (H : Hid Γ) (K : Dig → Party Γ → Option F) (Λ : Dig → Option (Place Γ → Vec 5 Fq)) : St Γ :=
  { s with hid := H, key := K, locks := Λ }
/-- The calls that differ in the two stages. -/
def Special : Inner Γ → Prop
  | .part .. | .tryKey .. => True
  | _ => False
/-- The scene of a view with its pool, block and layout. -/
def found (l : Ledger Γ) (vw : Dig) : Option (Scene Γ × Dig × Serial × Layout Γ) := (l.scene vw).bind fun x => (l.place x.ct).map (x, ·)

/-- The points of the check value of a view lie on one polynomial. -/
theorem shared (T : Tapes Γ) (L : Layout Γ) (x : Scene Γ) : Γ.places.Shares univ Γ.row.f
    (fun l => Folding.total x.γ fun p => (x.item p).pointAt T L l) (Folding.total x.γ fun p => (x.item p).delta T L) := by
  refine Folding.affineTotal _ _ _ _ _ _ (fun l p => (x.item p).pointAt T L l) fun p => ?_
  have k := fun q => (Seeds.Proof.knownTo _ Γ.row.f F Γ.places (x.item p).p q).1
  have c := fun w => carries _ F Γ.places univ Γ.row.f Γ.row (x.item p).P _ _ w _ _
    (pointsShare _ _ F Γ.places (x.item p).p (masksAt T L (x.item p).name (x.item p).p) ⟨(x.item p).κ, (x.item p).π.leaf, (x.item p).π.later⟩)
    (k (foldsAt T L (x.item p).name none))
  refine Folding.affine Γ.places univ _ 9 _ _ _ _ _ _ _ _ (fun i hi => ?_) (fun i hi => ?_) ?_ fun l => ?_
  · simp only [claim, seq, dif_pos (show i < 512 from hi)]; exact ((c 0).1 _).1
  · simp only [claim, seq, dif_pos (show i < 512 from hi)]; exact ((c _).1 _).2
  · simp only [claim]; exact (c _).2
  · simp only [levels]; exact ⟨k _, k _⟩

section
variable {C : Finset (Party Γ)} (few : #C ≤ Γ.row.f) (key : KeyOnly.Public) (part : Parts Γ)
/-- What a view and its keeper `i` fix in the game on keys. -/
def named (s : St Γ) (L : Layout Γ) (x : Scene Γ) (vw : Dig) (i : Place Γ) : Seeds.Lock.Scene Γ.places Γ.row.f where
  corrupt := Seeds.within L.S.toEmbedding C
  few := (card_within L C).trans few
  keeper := i
  check l := Folding.total x.γ fun p => (x.item p).pointAt (s.at C L) L l
  delta := Folding.total x.γ fun p => (x.item p).delta (s.at C L) L
  shared := shared _ L x
  key := cellsAt s.tapes L (.elem (.key vw (L.S i)))
  blind := cellsAt s.tapes L (.elem (.blind vw (L.S i)))
  pad := pairAt s.tapes L (.elem (.pad vw (L.S i)))
variable (C) in
/-- The parts toward slot `p` that are known before the last one. -/
def before (l : Ledger Γ) (s : St Γ) (L : Layout Γ) (x : Scene Γ) (vw : Dig) (i : Place Γ) (p : Slot Γ) : F :=
  ∑ q, if L.S q ∈ C then x.partAt s.tapes L vw i q else (l.got (.part vw q p)).getD 0
variable (C) in
/-- The state after a closing with the key `ξ`. -/
def closed (s : St Γ) (vw : Dig) (i : Party Γ) (ξ : F) : St Γ :=
  { s with
    key := if i ∈ C then s.key else update s.key vw (update (s.key vw) i (some ξ))
    locks := update s.locks vw (some fun q => (s.lock vw q).getD 0) }
variable (C) in
/-- The view clears and all honest signers have sent their parts toward the keeper `i`. -/
def Released (l : Ledger Γ) (T : Tapes Γ) (L : Layout Γ) (b : Serial) (x : Scene Γ) (vw : Dig) (i : Place Γ) : Prop :=
  x.Clears T L C ∧ ∃ a, Γ.seat i b a = i ∧ ∀ j, L.S j ∉ C → l.Has (.part vw j a)
/-- The ledger with one more entry, and a new state. -/
def push (w : Whole Γ) (x : Inner Γ) (r : x.Ans × St Γ) : x.Ans × Whole Γ := (r.1, (⟨x, r.1⟩ :: w.1.1, w.1.2.1, r.2), w.2)
abbrev Front (Γ : Family) := Common.Prog (Call Γ) fun _ => Option F
def ask (x : Call Γ) : Front Γ (Option F) := call (R := fun _ => Option F) x
/-- The program in front of the game on keys. -/
def front : (x : Bytes ⊕ Inner Γ) → Whole Γ → Front Γ (Reply Γ x × Whole Γ)
  | .inr (.part vw j p), w => let l := w.1.1; let s := w.1.2.2
    if l.Allows C s.tapes s.pick (.part vw j p) then (found l vw).elim (pure (push w (.part vw j p) (0, s))) fun (x, _, b, L) => do
      let i := Γ.seat j b p
      let _ ← ask (.name (vw, L.S i) (named few s L x vw i))
      let a := (← ask (.part (vw, L.S i) j)).getD 0
      pure (push w (.part vw j p) (a, if l.Closes C L vw j p ∧ x.Clears s.tapes L C then
        closed C s vw (L.S i) (a + before C l s L x vw i p) else s))
    else sample (hostAt 9 C key part (.inr (.part vw j p)) w)
  | .inr (.tryKey vw i ξ), w => let l := w.1.1; let s := w.1.2.2
    (found l vw).elim (pure (push w (.tryKey vw i ξ) (none, s))) fun (x, _, b, L) =>
      if e : ∃ p, L.S p = i ∧ i ∉ C ∧ p ∈ Γ.keepers b then do
        let _ ← ask (.name (vw, i) (named few s L x vw e.choose))
        let a ← ask (.test (vw, i) ξ)
        pure (push w (.tryKey vw i ξ) (if a = none then (none, s) else
          if Released C l s.tapes L b x vw e.choose then (s.lock vw e.choose, s) else (none, { s with bad := True })))
      else pure (push w (.tryKey vw i ξ) (none, s))
  | x, w => sample (hostAt 9 C key part x w)
end
end Pingo.Game.Locks

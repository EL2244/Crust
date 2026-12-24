import RobustTables.Proof.Blame.Tools
import RobustTables.Proof.Sworn.Truth
import RobustTables.Proof.Sworn.Rows
import RobustTables.Proof.Sworn.RowWide

/-! # Rows that are zero on the true points make the claim true -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
open MoulinTables.Wire.Ends (Names)
open Bridge
namespace Back
variable {C' : Finset p.Party} {key : Key} {a : All X} {t : PairKeys X} {s : X.State} {j : p.Party}

/-- A statement with no input reads the points of the wires alone. -/
theorem sound_back {S : Y.Statement} (hS : ∀ r, (S r).inner = []) {u : (c : Ring) → X.WireOf c → Y.carrier c} {h : (Y.accounting C).Hand} {e}
    (hh : ∀ r, (h r).1 = u r) (z : Checks.Sound (G := (Y.accounting C).toChecks) S h e) :
    Checks.Sound (G := (Y.accounting C).toChecks) S (fun c => (u c, 0)) 0 := fun c => by
  have := z c
  simp only [RobustTools.Claim.wires, hS, List.length_nil, Nat.not_lt_zero, if_false] at this ⊢
  rw [← hh c]; exact this
/-- The terms of a party on a list whose points are laid, read from the record or from the wires of the sources. -/
theorem terms_laid (k : Kept C C' key a s) {d : X.Dispute} (h : Laid s.2.1.desk d.view.list) (w : Firm.Within d.view) (mine ψ side) :
    termsIn C' (worldOf key a t s.1 s.2.2 (sourcesOf (.inr (.row d mine ψ))) side) (s.2.1.desk.setting d.chals).A d j =
      terms C' s.2.1.desk (values key s.2.2) (After.secs (wiresOf a) d.view) d.view d.chals j := by
  have item {y} (e : Names d.view.list y) : y ∈ (sourcesOf (X := X) (.inr (.row d mine ψ))).items := mem_sources.2 e
  have named {y} (e : Names d.view.list y) : (worldOf key a t s.1 s.2.2 (sourcesOf (.inr (.row d mine ψ))) side).named (some y) = s.2.1.desk.at' (some y) :=
    (named_some _ _ _ (item e)).trans (at_eq k (h.2 y (item e))).2.symm
  have first : (worldOf key a t s.1 s.2.2 (sourcesOf (.inr (.row d mine ψ))) side).named none = s.2.1.desk.at' none :=
    (named_none ..).trans (at_eq k h.1).2.symm
  have c₀ : Names d.view.list (.coin d.view.list.coin) := .inl rfl
  have total : d.view.total ≤ d.view.list.positions.length := w.1
  refine After.gathered_congr j d.view fun l hl => ?_
  rcases After.mem_trail.1 hl with rfl | ⟨n, -, -, rfl⟩
  · simp only [Label.gather, term, named c₀, Desk.setting]
    rw [show (worldOf key a t s.1 s.2.2 (sourcesOf (.inr (.row d mine ψ))) side).values.toss d.view.list.coin = _ from if_pos (item c₀)]
  · have le := After.upTo_total d.view n
    have at_ {i} (hi : i < (upTo d.view n).total) := Ends.Real.names_at (v := d.view) (i := i) (hi.trans_le (le.trans total))
    refine gather_step (le.trans (total.trans w.2)) (named c₀) (if_pos (item c₀)) (if_pos (item c₀)) (fun i hi => named (at_ hi).2)
      (fun i hi => ?_) (fun i hi => if_pos (item (at_ hi).2)) fun i hi => if_pos (item (at_ hi).2)
    have pos : position (upTo d.view n) i = position d.view i := rfl
    simp only [Setting.masked, Setting.attempt, Setting.kit, Desk.setting, pos, first, named (at_ hi).1, named (at_ hi).2]
    congr 1
    · exact if_pos (item (at_ hi).1)
    · exact if_pos (item (at_ hi).2)
end Back
open Back

theorem converse : Converse := fun p X Y C C' _ ε key g fine ok s l j c side h e k placed laid hh sound => by
  have z := sound_back (inner_nil _ c) hh sound
  have row := rowsExact_of rowKey rowWide p X Y C C' ε (worldOf key (low g) (keysIn g) s.1 s.2.2 (sourcesOf c) side) j fine ok
  rcases c with (⟨n, K, x, y⟩ | ⟨n, y⟩) | ⟨v, i, c, x, y⟩ | ⟨d, mine, ψ⟩
  · have m : Item.attempt n ∈ (sourcesOf (X := X) (.inl (.sums n K x y))).items := List.mem_singleton_self _
    refine ((row.1 n _ y).1 z).trans ?_
    dsimp only
    rw [named_some _ _ _ m]
    simp only [worldOf, Ledger.named, if_pos m]; rfl
  · have m : Item.attempt n ∈ (sourcesOf (X := X) (.inl (.keys n y))).items := List.mem_singleton_self _
    refine ((row.2.1 n y).1 z).trans ?_
    simp only [worldOf, Ledger.named, if_pos m]; rfl
  · have lay := laid _ placed.1
    have b₂ := (at_eq k (lay.2 _ (List.mem_cons.2 (Ends.Real.names_at (v := v) placed.2).1))).2
    have b₄ := (at_eq k lay.1).2
    have m : Item.attempt (position v i).attempt ∈ (sourcesOf (X := X) (.inr (.lanes v i c x y))).items := List.mem_singleton_self _
    refine ((row.2.2.1 _ c _ y).1 z).trans ?_
    dsimp only
    rw [named_some _ _ _ m, named_none, placesAt, b₂, b₄]
    simp only [worldOf, if_pos m]; rfl
  · have lay := laid _ placed.1
    have total : d.view.total ≤ d.view.list.positions.length := placed.2.1.1
    rw [statementOf, onRow_slot (slot' := fun κ => ((worldOf key (low g) (keysIn g) s.1 s.2.2 (sourcesOf (.inr (.row d mine ψ))) side).named (some (.kit κ))).slot)
      fun i hi => by rw [named_some _ _ _ (mem_sources.2 (Ends.Real.names_at (hi.trans_le ((Ends.done_le _).trans total))).2)]] at z
    refine Eq.trans ?_ ((row.2.2.2 d (latesOf (low g) (.inl (.weights d))) mine ψ (s.2.1.desk.setting d.chals).A (residues k _ side) placed.2.2).1 z)
    congr 1
    · exact (terms_laid k lay placed.2.1 mine ψ side).symm
    · exact (if_pos (List.mem_singleton_self _)).symm

end RobustTables.Blame

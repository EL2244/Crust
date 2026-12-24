import Gyre.Records.Late.Witness.Signs
/-! # Witness: the premises can be met together at nine parties -/
noncomputable section
namespace Gyre.Records.Late.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows trim Event View Plan Coins Suite Ext header gyre gyreGood Valid muOf)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Reshare.Witness (honest nine roomy_first roomy_second first_fit second_fit honest_first honest_second)
variable {p : Setup} {N N' : Type}

/-- Three digests, contexts that are pairs of committees, and dealings of all rows. -/
abbrev toy (p : Setup) (N : Type) : Kinds p where
  Key := Unit; Digest := Fin 3; Node := N; Context := Committee p × Committee p; Spare := Unit; Aux := Unit; Parcel := Unit
  Digests := Unit; Long := Unit; Slot := Unit
  kappa _ := 0; item _ _ := 0; spread _ _ := 0; pick _ _ _ _ := none; sized _ _ := True; coeff _ _ _ := .refl _
  cuts c _ _ v := ⟨fun h => funext fun e => by by_cases a : e.val ≤ c.f <;> simp_all [Committee.cut],
    fun h e he => by have := congrFun h e; simp_all [Committee.cut, Nat.not_le.2 he]⟩
  com := (·.1); next := (·.2); setting _ _ := p.rows
def copyJob : Job (toy p N) → Job (toy p N') | .keygen c => .keygen c | .sign c a w B => .sign c a w B | .reshare c a => .reshare c a
def copy : Datum (toy p N) → Datum (toy p N')
  | .list x M o k => .list (copyJob x) M o k | .parcel w => .parcel w | .dealt a i d => .dealt a i d
  | .first a c m D h u => .first a c m D (fun i => (h i).map fun k => ⟨k.digests, k.sums⟩) u
  | .next V e => .next V e | .group V G => .group V G | .body v => .body v | .name a V rho t => .name a V rho t
theorem copy_copy (a : Datum (toy p N)) : copy (copy (N' := N') a) = a := by
  cases a with
  | list x => cases x <;> rfl
  | first a c m D h u => exact congrArg (Datum.first a c m D · u) (funext fun i => by dsimp only; cases h i <;> rfl)
  | _ => rfl
/-- Each datum is one input of the hash. -/
def single (p : Setup) : Format (toy p (Datum (toy p Unit))) := ⟨fun a => call (copy a), fun _ _ _ => (), fun _ => (), fun _ => True⟩
theorem single_ok : (single p).Ok (fun _ => univ) 1 3 where
  plain _ := ⟨rfl, Nat.one_pos, fun _ => trivial⟩
  few _ := le_rfl
  binds g a b _ _ e := by
    by_cases h : a = b
    · exact .inl (.inl h)
    · exact .inr ⟨_, List.mem_singleton_self _, _, List.mem_singleton_self _, fun x => h (by rw [← copy_copy a, x, copy_copy]), e⟩
  reached g a _ x hx := ⟨_, List.mem_singleton_self _, rfl, by rw [List.mem_singleton.1 hx]⟩
  root g a := ⟨_, List.mem_singleton_self _, rfl⟩
  refs g a _ d _ := ⟨_, List.mem_singleton_self _, mem_univ _⟩
theorem single_plain : ∃ T, Plain (single p) T := by
  refine ⟨fun
    | .hash (.list (.keygen _) ..) => 0 | .hash (.list (.sign ..) ..) => 1 | .hash (.list (.reshare ..) ..) => 2 | .hash (.name sid ..) => sid
    | .hash _ => 0 | .kappa .. => 0 | .challenge _ => Ext.of 1 | .stream .. => () | .pad .. => 0,
    fun _ _ => trivial, fun _ => rfl, fun x y _ _ _ _ _ _ h e => ?_, fun _ _ _ _ _ _ h => h⟩
  cases x <;> cases y <;> first | exact h rfl | cases e
/-- Witness. One format meets the laws of the late game, has a table as the witness of signing needs, and has a scene at nine parties: a key moves
from 3 of 4 with one corrupt member to 5 of 5 other parties at other points. It has three digests, so its runs have collisions. It has one place for pads, so
the game refuses parts in each round of more than one value. -/
theorem meets_nine : ∃ (κ : Kinds (nine 46674)) (F : Format κ), (∃ names, F.Ok names 1 3) ∧ (∃ T, Plain F T) ∧
    ∃ c₁ c₂ c₃ d d', κ.com c₁ = Reshare.Witness.first ∧ κ.com c₃ = Reshare.Witness.second ∧ Scene F c₁ c₂ c₃ d d' :=
  let a := Reshare.Witness.first; let b := Reshare.Witness.second
  ⟨_, single _, ⟨_, single_ok⟩, single_plain, (a, a), (a, b), (b, b), (), (), rfl, rfl,
    rfl, rfl, ⟨trivial, fun _ => ⟨trivial, trivial⟩⟩, roomy_first le_rfl (by decide), roomy_first le_rfl (by decide), roomy_second le_rfl (by decide),
    ⟨le_rfl, by decide⟩, ⟨first_fit, second_fit⟩, by simp only [a, b, honest_first, honest_second]; rfl, trivial, trivial⟩
end Gyre.Records.Late.Witness

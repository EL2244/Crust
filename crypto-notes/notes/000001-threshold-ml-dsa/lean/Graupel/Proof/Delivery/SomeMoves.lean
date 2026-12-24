import Graupel.Proof.Delivery.SomeOnly
open Common.Hop Graupel.Control Graupel.Proof.Sign.Table
/-! # Graupel: the honest coordinator does not depend on the PRF -/
noncomputable section
namespace Graupel.Luck.Some
open Classical Function Common Common.Threshold Graupel.Control Graupel.Live Graupel.Out Graupel.Proof.Hops.Tool
open Graupel.Proof.Sign.Table (via_call)
open Graupel.Proof.Text (via_twice)
variable {E : Evaluator} {α : Type} (F : Primitives E) (f : Key → (x : PrfInput) → x.Ans) (T N : ℕ) (C : Finset Party)

/-- The same hash with another PRF. -/
abbrev withPrf : Primitives E := ⟨F.hash, f⟩
/-- A move of the game with F as a move of the game with the other PRF. Moves at corrupt parties are refused. -/
def carry : (x : Move (scheme F T N)) → Player (withPrf F f) T N x.Reply
  | .oracle z => call (Move.oracle (S := scheme (withPrf F f) T N) z)
  | .step i r x => if i ∈ C then pure none else call (Move.step (S := scheme (withPrf F f) T N) i r x)
  | .corrupt _ => pure none
  | .ideal _ x => x.elim
theorem asks_carry (p : Prog Oracle Oracle.Ans α) : (asks F T N p).via (carry F f T N C) = asks (withPrf F f) T N p :=
  (via_twice ..).trans (congrArg p.via (funext fun _ => Proof.Sign.Table.via_call ..))
theorem code_carry {p : Code E α} (h : Only (fun x => ∀ j y, x ≠ .prf j y) p) :
    (asks F T N (p.via (primitives F fun _ => 0))).via (carry F f T N C) =
      asks (withPrf F f) T N (p.via (primitives (withPrf F f) fun _ => 0)) := by
  rw [asks_carry, h.via_eq (f' := primitives (withPrf F f) fun _ => 0) fun x hx => ?_]
  rcases x with _ | _ | ⟨j, y⟩; exacts [rfl, rfl, absurd rfl (hx j y)]
theorem round_carry (run x) {l : List Party} (h : ∀ j ∈ l, j ∉ C) :
    (Control.round F T N run x l).via (carry F f T N C) = Control.round (withPrf F f) T N run x l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have one : (call (Move.step (S := scheme F T N) j run x) : Player F T N _).via (carry F f T N C) =
        call (Move.step (S := scheme (withPrf F f) T N) j run x) := (Proof.Sign.Table.via_call ..).trans (if_neg (h j List.mem_cons_self))
    rw [Control.round, Control.round, Hop.via_bind, one]
    refine congrArg _ (funext fun y => ?_)
    rw [Hop.via_bind, ih fun k m => h k (List.mem_cons_of_mem _ m)]
    rfl
variable {t : Task} (honest : ∀ j ∈ t.signers, j ∉ C)
include honest
theorem listed : ∀ j ∈ t.signers.toList, j ∉ C := fun j m => honest j (Finset.mem_toList.1 m)
theorem prepare_carry : (prepare F T N t).via (carry F f T N C) = prepare (withPrf F f) T N t := by
  simp only [prepare, Hop.via_bind, round_carry F f T N C _ _ (listed C honest), Hop.via_pure]
theorem requested_carry (pk I msg) : (requested F T N pk t I msg t.signers.toList).via (carry F f T N C) =
    requested (withPrf F f) T N pk t I msg t.signers.toList := by
  simp only [requested, Hop.via_bind, Hop.via_map, prepare_carry F f T N C honest, round_carry F f T N C _ _ (listed C honest)]
theorem firstRounds_carry (pk I msg) :
    (firstRounds F T N pk t I msg).via (carry F f T N C) = firstRounds (withPrf F f) T N pk t I msg := by
  have ora (z : Oracle) : ∀ j y, Call.oracle (E := E) z ≠ .prf j y := nofun
  unfold firstRounds
  dsimp only
  rw [Hop.via_bind, requested_carry F f T N C honest]
  refine congrArg _ (funext fun ⟨⟨rid, x⟩, r⟩ => ?_)
  dsimp only
  rw [Hop.via_bind, code_carry F f T N C (only_each fun _ => only_each fun _ => only_unmask ora ..)]
  refine congrArg _ (funext fun o => ?_)
  rw [Hop.via_bind, code_carry F f T N C (only_digest ora ..)]
  refine congrArg _ (funext fun μ => ?_)
  rw [Hop.via_bind, code_carry F f T N C (only_each fun a => ?_)]
  · refine congrArg _ (funext fun c => ?_)
    rw [Hop.via_bind, round_carry F f T N C _ _ (listed C honest)]
    rfl
  · split_ifs
    · refine (only_openAll (fun _ _ => only_oracle ora _) ..).bind fun y => ?_
      cases y; exacts [trivial, (only_offset ora ..).map]
    · trivial
end Graupel.Luck.Some

import RobustTables.Proof.Coded.Kept
import RobustTables.Proof.Coded.Yields

/-! # Accounts on finite data: the calls of the game beside accounts -/
noncomputable section
namespace RobustTables.Coded
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Checks Accounting holding only veil Mask)
open Adaptive.Records (Scheme)
set_option linter.unusedSectionVars false
namespace Sworn
open Firm Firm.Ledger
variable {p : Profile} {X : Firm p} [X.Letters] {Y : X.Ledger} [Y.Letters] {C : Finset p.Party}
variable (T t : Y.Streams C) (C' : Finset p.Party) (Q : ℕ) (key : Key) (s : X.State) (O : Oath Y C)

theorem left_signing (j l d mine ψ) : left T t (signing (truePorts key s) j l d mine ψ) = right t (Ledger.signing (Ledger.truePorts key s) j l d mine ψ) := by
  simp only [signing, Ledger.signing, left_ite, left_bind, left_pure, left_port, right_ite, right_bind, right_pure, right_port,
    port_told, port_holds]
  rfl
theorem left_pointing (g j l d ψ ψ' σ σ') : left T t (pointing C' (truePorts key s) O False g j l d ψ ψ' σ σ') =
    right t (Ledger.pointing C' (Ledger.truePorts key s) (O.read T) False g j l d ψ ψ' σ σ') := by
  rcases O with ⟨_ | n, _⟩
  · rfl
  simp only [pointing, Ledger.pointing, Oath.read, Option.map_some, Option.elim_some, left_ite, left_bind, left_map, left_pure, left_port, right_ite,
    right_bind, right_map, right_pure, right_port, port_world]
  rfl
/-- A deed that keeps the record. -/
theorem still {β : Type} {x : Over Y C (Inside Y C) Inside.Val β} {y : Y.Over C (Y.Oracle C) Ledger.Oracle.Val β} (e : left T t x = right t y) (good : O.Good) :
    ((fun r : β × X.State × Oath Y C => (r.1, r.2.1, r.2.2.read T)) <$> left T t ((fun r : β × Oath Y C => (r.1, s, r.2)) <$> (·, O) <$> x)).Same
      (right t ((fun r : β × Y.Oath C => (r.1, s, r.2)) <$> (·, O.read T) <$> y)) ∧
    Yields (fun r => r.2.2.Good) (left T t ((fun r : β × Oath Y C => (r.1, s, r.2)) <$> (·, O) <$> x)) := by
  simp only [left_map, right_map, Functor.map_map, e]
  exact ⟨.refl _, .map_all _ fun _ => good⟩
theorem left_move (x : X.Move) (b : Bare x) : (fun r => (r.1, r.2.1, r.2.2.read T)) <$> left T t (host C' Q key (.inr (.move x b)) (s, O)) =
    right t (Ledger.host C' Q key (.inr (.move x)) (s, O.read T)) := by
  simp only [host, Ledger.host]
  split
  · rfl
  · cases x <;> simp only [left_map, right_map, left_port, right_port, below_kept, thru_routed, Functor.map_map]
theorem move_good (x : X.Move) (b : Bare x) (good : O.Good) : Yields (fun r => r.2.2.Good) (left T t (host C' Q key (.inr (.move x b)) (s, O))) := by
  simp only [host]
  split
  · exact good
  · cases x <;> simp only [left_map] <;> exact .map_all _ fun _ => good

/-- The claim for one call. -/
def OneCall (x : Bytes ⊕ Deed Y C) : Prop :=
  ((fun r => (r.1, r.2.1, r.2.2.read T)) <$> left T t (host C' Q key x (s, O))).Same (right t ((decoding T x).serve (Ledger.host C' Q key) (s, O.read T))) ∧
    Yields (fun r => r.2.2.Good) (left T t (host C' Q key x (s, O)))
theorem serve_go (x : Y.Deed C) (u) : (own (V := Ledger.Deed.Reply) x : Y.Player C x.Reply).serve (Ledger.host C' Q key) u = Ledger.host C' Q key (.inr x) u :=
  serve_call ..
variable {O}
theorem on_move (good : O.Good) (x h) : OneCall T t C' Q key s O (.inr (.move x h)) :=
  ⟨.of_eq ((left_move T t C' Q key s O x h).trans (congrArg (right t) (serve_go C' Q key (.move x) _).symm)), move_good T t C' Q key s O x h good⟩
theorem on_ask (good : O.Good) (z) : OneCall T t C' Q key s O (.inr (.ask z)) := by cases z <;> exact ⟨.refl _, fun _ => good⟩
theorem on_secret (good : O.Good) (j) : OneCall T t C' Q key s O (.inr (.secret j)) := by
  by_cases h : j ∈ C
  · simp only [OneCall, host, deed, decoding, if_pos h]
    erw [serve_go]
    simp only [Ledger.host, Ledger.deed, if_pos h]
    exact ⟨.refl _, fun _ => good⟩
  · simp only [OneCall, host, deed, decoding, if_neg h]
    erw [serve_go]
    simp only [Ledger.host, Ledger.deed, if_neg h]
    exact ⟨.refl _, good⟩
theorem on_fix (good : O.Good) (n) : OneCall T t C' Q key s O (.inr (.fix n)) :=
  ⟨.of_eq (congrArg (fun u => (pure ((), s, u) : Low Y C _)) (read_fix O n)), good⟩
theorem on_sign (good : O.Good) (j l d mine ψ) : OneCall T t C' Q key s O (.inr (.sign j l d mine ψ)) := by
  simp only [OneCall, host, deed, decoding]
  erw [serve_go]
  simp only [Ledger.host, Ledger.deed]
  exact still T t s O (left_signing T t key s j l d mine ψ) good
theorem on_point (good : O.Good) (g j l d ψ ψ' σ σ') : OneCall T t C' Q key s O (.inr (.point g j l d ψ ψ' σ σ')) := by
  simp only [OneCall, host, deed, decoding]
  erw [serve_go]
  simp only [Ledger.host, Ledger.deed]
  exact still T t s O (left_pointing T t C' key s O g j l d ψ ψ' σ σ') good

theorem gameRest : GameRest := by
  rintro p X _ Y _ C C' Q key T t x s O - ⟨a, b⟩ good
  change OneCall T t C' Q key s O x
  rcases x with z | x
  · exact ⟨.refl _, fun _ => good⟩
  cases x with
  | move x h => exact on_move T t C' Q key s good x h
  | ask z => exact on_ask T t C' Q key s good z
  | known z => cases z <;> exact ⟨.refl _, good⟩
  | pairs => exact ⟨.refl _, fun _ => good⟩
  | keys => exact ⟨.refl _, fun _ => good⟩
  | secret j => exact on_secret T t C' Q key s good j
  | fix n => exact on_fix T t C' Q key s good n
  | prove j c => exact (a ⟨j, c, rfl⟩).elim
  | answer l z σ => exact (b ⟨l, z, σ, rfl⟩).elim
  | sign j l d mine ψ => exact on_sign T t C' Q key s good ..
  | point g j l d ψ ψ' σ σ' => exact on_point T t C' Q key s good ..
end Sworn
end RobustTables.Coded

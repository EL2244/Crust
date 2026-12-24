import Refine.RimeSeeded.Proof.Links
import Refine.Rime.Proof.LoadModel
/-! # Piece and Load at fixed functions -/
noncomputable section
namespace Rime.Tie.Seeded
attribute [local instance] flagsForm
open Classical Common
open Rime.Encoding hiding entryBytes publicBytes
open Rime.Tie (leastNo map_idxOf value_via value_bind value_each value_ite value_call)
variable {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} (O : Oracles (ρ := ρ.toRow) φ κ) {δ : Type} (v : δ)

/-! ## Piece -/
/-- Try r of a piece. -/
def tryAt (key : Key) (sid : Dig) (C : PieceSet (G φ κ)) (r : Fin 64) : Option Pair :=
  ρ.dist.draw (φ.F.use key (.piece (hk O (.piece sid C r))))
/-- At T < N the first try is the piece. -/
def pieceAt (seed : Key) (sid : Dig) (C : PieceSet (G φ κ)) : Option (Fin 64 × Pair) :=
  (tryAt O (hk O (.pieceKey seed sid C)).1 sid C 0).map (0, ·)
theorem run_piece (h : ρ.t < ρ.n) (seed : Key) (sid : Dig) (C : PieceSet (G φ κ)) : run O v (piece seed sid C) = pieceAt O seed sid C := by
  unfold Estimates.Repair.piece pieceAt
  rw [run_bind, run_H, Option.bind_some, List.finRange_succ, Estimates.Repair.pieceTries, run_bind, run_H, Option.bind_some, run_bind, run_need]
  show (tryAt O _ sid C 0).bind _ = _
  cases tryAt O _ sid C 0 with
  | none => rfl
  | some E => rw [Option.bind_some, if_pos (.inl h)]; rfl

/-! ## Load -/
section
variable (P : Public (G φ κ)) (i : Party (G φ κ)) (secret : List Key)
def seedAt (C : PieceSet (G φ κ)) : Key := if i ∈ C.1 then 0 else secret.getD ((held i).idxOf C) 0
def SeedListed (C : PieceSet (G φ κ)) : Prop := P.id C = some (hk O (.pieceKey (seedAt i secret C) P.sid C)).2
def keyAt (j : Party (G φ κ)) : Key := hk O (.partyKey P.sid {i, j} ((common i j).map (seedAt i secret)))
def drawnAt (C : PieceSet (G φ κ)) : Option (Fin 64 × Pair) := pieceAt O (seedAt i secret C) P.sid C
/-- The piece of C, or zero where its draw fails. -/
def pieceOr (C : PieceSet (G φ κ)) : Pair := ((drawnAt O P i secret C).map (·.2)).getD 0
/-- The share that Load gives if its checks pass. -/
def heldAt : Held (G φ κ) := ⟨⟨i, 0, fun C => if C ∈ held i then pieceOr O P i secret C else 0⟩, keyAt O P i secret i,
  fun j => if j = i then 0 else keyAt O P i secret j, seedAt i secret⟩
def Loads : Prop := (∀ C ∈ held i, SeedListed O P i secret C) ∧ (∀ C ∈ held i, (drawnAt O P i secret C).isSome) ∧
  (∀ C ∈ held i, Common.image (O.matrix P.rho) (pieceOr O P i secret C) = P.img C) ∧
  Estimates.Masked.ready i (heldAt O P i secret).E (noiseAt O P.sid (heldAt O P i secret)) = true
theorem noise_heldAt : noiseAt O P.sid (heldAt O P i secret) = fun j => φ.F.estimating.use (keyAt O P i secret j) (.dither (hs O (.estimate P.sid))) :=
  funext fun j => by
    unfold noiseAt heldAt
    by_cases c : j = i
    · subst c; simp
    · simp [c]
theorem value_noise (a : Held (G φ κ)) (sid : Dig) : value (oracle O) v ((Estimates.noise ((T φ κ).tag sid) ((T φ κ).label sid) a.i).via
    (a.answer (T := T φ κ))) = noiseAt O sid a := by
  unfold Estimates.noise
  simp only [value_via, value_bind, value_each, value_ite, value_call]
  funext j
  unfold noiseAt
  split <;> rfl
theorem run_load (h : ρ.t < ρ.n) : run O v (load P i secret) = if Loads O P i secret then some (heldAt O P i secret) else none := by
  have hE : (fun D => (((held i).map fun D => (drawnAt O P i secret D).getD (0, 0))[(held i).idxOf D]?.map (·.2)).getD 0) =
      (heldAt O P i secret).E := by
    funext D; rw [map_idxOf]; simp only [heldAt, pieceOr]; split
    · cases drawnAt O P i secret D <;> rfl
    · rfl
  have hk' (j : Party (G φ κ)) : ((parties (G φ κ)).map (keyAt O P i secret)).getD j 0 = keyAt O P i secret j := by
    simp [parties, List.getD_eq_getElem?_getD]
  unfold Estimates.Repair.load Loads
  rw [run_bind, run_all]
  simp only [run_bind, run_seedId, Option.bind_some, run_test, ite_some_iff, implies_true, if_true]
  rw [ite_bind]
  by_cases h1 : ∀ C ∈ held i, SeedListed O P i secret C
  swap
  · rw [if_neg (by exact h1), if_neg fun h => h1 h.1]
  rw [if_pos (by exact h1), run_mapM_some O v _ _ (keyAt O P i secret) fun _ _ => rfl, Option.bind_some, run_expandA, Option.bind_some]
  by_cases h3 : ∀ C ∈ held i, (drawnAt O P i secret C).isSome
  swap
  · rw [if_neg fun h => h3 h.2.1, run_mapM_none]; · rfl
    push Not at h3; obtain ⟨C, hC, hn⟩ := h3
    exact ⟨C, hC, by rw [run_piece O v h]; simpa [drawnAt, seedAt] using hn⟩
  rw [run_mapM_some O v _ _ (fun D => (drawnAt O P i secret D).getD (0, 0)) fun D hD => by
    rw [run_piece O v h]; obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (h3 D hD); rw [hx]; exact hx, Option.bind_some]
  have hE' := congrFun hE
  simp only [hE', hE, hk', ite_bind, run_lift, Option.bind_some, run_pure]
  have e4 : (∀ C ∈ held i, Common.image (O.matrix P.rho) ((heldAt O P i secret).E C) = P.img C) ↔
      ∀ C ∈ held i, Common.image (O.matrix P.rho) (pieceOr O P i secret C) = P.img C :=
    forall₂_congr fun C hC => by simp only [heldAt, if_pos hC]
  by_cases h4 : ∀ C ∈ held i, Common.image (O.matrix P.rho) (pieceOr O P i secret C) = P.img C
  swap
  · rw [if_neg (mt e4.1 h4), if_neg fun h => h4 h.2.2.1]
  rw [if_pos (e4.2 h4)]
  have := value_noise O v (heldAt O P i secret) P.sid
  erw [this]
  by_cases h5 : Estimates.Masked.ready i (heldAt O P i secret).E (noiseAt O P.sid (heldAt O P i secret)) = true
  · rw [if_pos h5, if_pos ⟨h1, h3, h4, h5⟩]; rfl
  · rw [if_neg h5, if_neg fun h => h5 h.2.2.2]
theorem loadBlame_eq (h : ρ.t < ρ.n) : loadBlame O P i secret =
    (unnamed (parties (G φ κ)) (fun j => ∃ C ∈ held i, dealer C = some j ∧ ¬ SeedListed O P i secret C) <|>
      unnamed (parties (G φ κ)) (fun j => ∃ C ∈ held i, dealer C = some j ∧ drawnAt O P i secret C = none) <|>
      unnamed (parties (G φ κ)) fun j => ∃ C ∈ held i, dealer C = some j ∧ ∃ x ∈ drawnAt O P i secret C,
        Common.image (O.matrix P.rho) x.2 ≠ P.img C).getD
      (if (∀ j, (Estimates.Masked.estimate i (heldAt O P i secret).E (noiseAt O P.sid (heldAt O P i secret)) j).isSome) ∧
        ¬ Estimates.Masked.ready i (heldAt O P i secret).E (noiseAt O P.sid (heldAt O P i secret)) then .keyCheck else .nobody) := by
  simp only [loadBlame, run_piece O () h, noise_heldAt]
  rfl
end
theorem unnamed_least (Q : Party (G φ κ) → Prop) : unnamed (parties _) Q =
    if leastNo Q = 0 then none else some .nobody := by
  unfold unnamed leastNo parties
  cases (List.finRange _).find? fun j => decide (Q j) with
  | none => rfl
  | some j => simp
end Rime.Tie.Seeded

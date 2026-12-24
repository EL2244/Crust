import Refine.RimeOpen.Proof.Eval
import Refine.Rime.Proof.LoadModel
/-! # Piece, Load, Check and Recover of the open form at fixed functions -/
noncomputable section
namespace Rime.Tie.OpenTie
set_option linter.unusedSectionVars false
attribute [local instance] plainForm
attribute [local irreducible] keyCheck
open Classical Common Rime Rime.Encoding
open Rime.Tie (map_idxOf mem_others leastNo)
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} (O : Oracles φ κ) {δ : Type} (v : δ)

/-! ## Piece -/
def tryAt (key : Key) (sid : Dig) (C : PieceSet (G φ κ)) (r : Fin 64) : Option Pair :=
  (G φ κ).dist.draw ((G φ κ).W.prf.use key (.piece (hk O (.piece sid C r))))
def triesAt (key : Key) (sid : Dig) (C : PieceSet (G φ κ)) (l : List (Fin 64)) : Option (Fin 64 × Pair) :=
  l.foldr (fun r acc => (tryAt O key sid C r).bind fun E =>
    if (G φ κ).t < (G φ κ).n ∨ (G φ κ).redraw (scaled E) then some (r, E) else acc) none
def pieceAt (seed : Key) (sid : Dig) (C : PieceSet (G φ κ)) : Option (Fin 64 × Pair) :=
  triesAt O (hk O (.pieceKey seed sid C)) sid C (List.finRange 64)
theorem run_pieceTries (key : Key) (sid : Dig) (C : PieceSet (G φ κ)) :
    ∀ l, run O v (pieceTries (T := T φ κ) key sid C l) = triesAt O key sid C l
  | [] => rfl
  | r :: l => by
    rw [pieceTries, triesAt, List.foldr_cons, ← triesAt, tryAt, run_bind, run_H, Option.bind_some, run_bind, run_need]
    refine congrArg _ (funext fun E => ?_)
    rw [run_ite, run_pieceTries key sid C l]; rfl
@[simp] theorem run_piece (seed : Key) (sid : Dig) (C : PieceSet (G φ κ)) :
    run O v (piece (T := T φ κ) seed sid C) = pieceAt O seed sid C := by
  unfold piece pieceAt; rw [run_bind, run_H, Option.bind_some, run_pieceTries]

/-! ## Load -/
section
variable (P : Public (G φ κ)) (i : Party (G φ κ)) (secret : List Key)
def rootAt : Key × Key := hk O (.rootKey (secret.getD 0 0))
def OwnListed : Prop := keyIdAt O (rootAt O secret).1 P.sid i i = (P.ids i).1
/-- The session key's identity key is the listed one. -/
def SessionListed : Prop := (P.ids i).2.2 = some (φ.pub (rootAt O secret).2)
def seedAt (C : PieceSet (G φ κ)) : Key := secret.getD (1 + (held i).idxOf C) 0
def drawnAt (C : PieceSet (G φ κ)) : Option (Fin 64 × Pair) := pieceAt O (seedAt i secret C) P.sid C
def pieceOr (C : PieceSet (G φ κ)) : Pair := ((drawnAt O P i secret C).map (·.2)).getD 0
/-- The share that Load gives if its checks pass. The open form keeps no pair keys. -/
def heldAt : Held (G φ κ) := ⟨⟨i, (rootAt O secret).2, fun C => if C ∈ held i then pieceOr O P i secret C else 0⟩,
  (rootAt O secret).1, fun _ => 0⟩
def Loads : Prop := OwnListed O P i secret ∧ SessionListed O P i secret ∧
  (∀ C ∈ held i, (drawnAt O P i secret C).isSome) ∧
  (∀ C ∈ held i, Common.image (O.matrix P.rho) (pieceOr O P i secret C) = P.img C) ∧
  ∀ S : SignerSet (G φ κ), i ∈ S.1 → (G φ κ).check i S.1 (shareOf (heldAt O P i secret).E i S)
set_option maxRecDepth 8000 in
theorem run_load : run O v (load (T := T φ κ) P i secret) = if Loads O P i secret then some (heldAt O P i secret) else none := by
  have hE : (fun D => (((held i).map fun D => (drawnAt O P i secret D).getD (0, 0))[(held i).idxOf D]?.map (·.2)).getD 0) =
      (heldAt O P i secret).E := by
    funext D; rw [map_idxOf]; simp only [heldAt, pieceOr]; split
    · cases drawnAt O P i secret D <;> rfl
    · rfl
  unfold load
  simp only [run_bind, run_H, run_expandA, Option.bind_some, run_keyId, run_test, run_pure]
  simp only [Bool.false_eq_true, if_false, false_and, not_false_eq_true, true_implies, forall_const, add_zero, run_bind, run_pure, run_test]
  rw [Rime.Tie.ite_bind]
  by_cases h1 : keyIdAt O (hk O (.rootKey (secret.getD 0 0))).1 P.sid i i = (P.ids i).1 ∧
      (P.ids i).2.2 = some (φ.pub (hk O (.rootKey (secret.getD 0 0))).2)
  swap
  · simp only [if_neg h1, if_neg (show ¬ Loads O P i secret from fun h => h1 ⟨h.1, h.2.1⟩)]
  simp only [if_pos h1]
  by_cases h3 : ∀ C ∈ held i, (drawnAt O P i secret C).isSome
  swap
  · rw [run_mapM_none]
    · simp only [Option.bind_none, if_neg (show ¬ Loads O P i secret from fun h => h3 h.2.2.1)]
    push Not at h3; obtain ⟨C, hC, hn⟩ := h3
    exact ⟨C, hC, by rw [run_piece]; simpa [drawnAt, seedAt] using hn⟩
  rw [run_mapM_some O v _ _ (fun D => (drawnAt O P i secret D).getD (0, 0)) fun D hD => by
    rw [run_piece]; obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (h3 D hD); rw [hx]; exact hx, Option.bind_some]
  have hE' := congrFun hE
  simp only [hE', Rime.Tie.ite_bind]
  have e4 : (∀ C ∈ held i, Common.image (O.matrix P.rho) ((heldAt O P i secret).E C) = P.img C) ↔
      ∀ C ∈ held i, Common.image (O.matrix P.rho) (pieceOr O P i secret C) = P.img C :=
    forall₂_congr fun C hC => by simp only [heldAt, if_pos hC]
  by_cases h4 : ∀ C ∈ held i, Common.image (O.matrix P.rho) (pieceOr O P i secret C) = P.img C
  swap
  · simp only [if_neg (mt e4.1 h4), if_neg (show ¬ Loads O P i secret from fun h => h4 h.2.2.2.1)]
  simp only [if_pos (e4.2 h4)]
  by_cases h5 : ∀ S : SignerSet (G φ κ), i ∈ S.1 → (G φ κ).check i S.1 (shareOf (heldAt O P i secret).E i S)
  · simp only [if_pos h5, if_pos (show Loads O P i secret from ⟨h1.1, h1.2, h3, h4, h5⟩)]; simp [heldAt, rootAt]
  · simp only [if_neg h5, if_neg (show ¬ Loads O P i secret from fun h => h5 h.2.2.2.2)]
theorem loadBlame_eq : loadBlame O P i secret =
    if ¬ (φ.made (rootAt O secret).2 ∧ SessionListed O P i secret ∧ OwnListed O P i secret) then .nobody else
    (unnamed (parties (G φ κ)) (fun j => ∃ C ∈ held i, dealer C = some j ∧ drawnAt O P i secret C = none) <|>
      unnamed (parties (G φ κ)) fun j => ∃ C ∈ held i, dealer C = some j ∧ ∃ x ∈ drawnAt O P i secret C,
        Common.image (O.matrix P.rho) x.2 ≠ P.img C).getD (if ∀ S : SignerSet (G φ κ), i ∈ S.1 →
          (G φ κ).check i S.1 (shareOf (heldAt O P i secret).E i S) then .nobody else .keyCheck) := by
  simp only [loadBlame, run_keyId, run_piece, ne_eq, Option.some.injEq]
  exact if_congr (by simp only [SessionListed, OwnListed, rootAt]; tauto) rfl rfl
end
variable (p : Description (G φ κ)) (r : RecoveryData (G φ κ))
def gidAt : Dig := hk O (.group (OpenTie.pid O p) r.view (hk O (.publicValues r.publicValues)))
/-- The group of a name and public values. -/
def groupOf (gid : Dig) (P : Public (G φ κ)) : Group (G φ κ) := ⟨gid, P.rho, O.matrix P.rho, P.img, fun j => (P.ids j).2.2⟩
def Certified (j : Party (G φ κ)) : Prop := φ.verify (p.keys j) (context "certify")
  (hk O (.certify (gidAt O p r) (number j) (r.certifications j).1)).bytes (r.certifications j).2 = true
theorem run_check {b : Bytes} (h : IsRecord p b r) : run O v (check (T := T φ κ) p r) =
    if ∀ j, Certified O p r j then some (groupOf O (gidAt O p r) r.publicValues) else none := by
  unfold check
  simp only [run_bind, run_H, run_expandA, Option.bind_some, run_test, run_pure, run_all, Rime.Tie.ite_some_iff]
  rw [if_pos h.1, Option.bind_some, Rime.Tie.ite_bind]
  exact if_congr ⟨fun k j => k j (List.mem_finRange j), fun k j _ => k j⟩ rfl rfl
end Rime.Tie.OpenTie

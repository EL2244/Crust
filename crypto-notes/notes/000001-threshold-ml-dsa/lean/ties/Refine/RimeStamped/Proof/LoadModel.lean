import Refine.RimeStamped.Statement.Blame
import Refine.RimeStamped.Proof.Eval
import Refine.RimeStamped.Abs
import Refine.Rime87.Proof.LoadModel
/-! # Piece, Load, Check and Recover at fixed functions -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
attribute [local instance] plainForm
set_option linter.unusedSectionVars false
open Classical Common Rime.Mldsa87.Encoding
export MaskedForm.Tie (map_idxOf leastNo find_finRange leastNo_spec leastNo_of leastNo_none leastNo_congr leastNo_or leastNo_eq_zero)
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} (O : Oracles φ κ) {δ : Type} (v : δ)

/-! ## Piece -/
/-- Try r of a piece. -/
def tryAt (key : Key) (sid : Dig) (C : PieceSet (G φ κ)) (r : Fin 64) : Option Pair :=
  ρ.dist.draw (Prf.use φ.F key (.piece (hk O (.piece sid C r))))
def triesAt (key : Key) (sid : Dig) (C : PieceSet (G φ κ)) : List (Fin 64) → Option (Fin 64 × Pair)
  | [] => none
  | r :: l => (tryAt O key sid C r).bind fun E => if ρ.t < ρ.n ∨ ρ.keeps (scaled E) then some (r, E) else triesAt key sid C l
def pieceAt (seed : Key) (sid : Dig) (C : PieceSet (G φ κ)) : Option (Fin 64 × Pair) :=
  triesAt O (hk O (.pieceKey seed sid C)) sid C (List.finRange 64)
theorem run_pieceTries (key : Key) (sid : Dig) (C : PieceSet (G φ κ)) :
    ∀ l, run O v (pieceTries key sid C l) = triesAt O key sid C l
  | [] => rfl
  | r :: l => by
    unfold pieceTries triesAt tryAt
    rw [run_bind, run_H, Option.bind_some, run_bind, run_need]
    refine congrArg _ (funext fun E => ?_)
    rw [run_ite, run_pieceTries key sid C l]; rfl
@[simp] theorem run_piece (seed : Key) (sid : Dig) (C : PieceSet (G φ κ)) :
    run O v (piece seed sid C) = pieceAt O seed sid C := by
  unfold piece pieceAt; rw [run_bind, run_H, Option.bind_some, run_pieceTries]

/-! ## Load -/
section
variable (P : Public (G φ κ)) (i : Party (G φ κ)) (secret : List Key)
def rootAt : Key × Key := hk O (.rootKey (secret.getD 0 0))
def OwnListed : Prop := keyIdAt O (rootAt O secret).1 P.sid i i = (P.ids i).1
def pairKey (j : Party (G φ κ)) : Key := secret.getD (1 + (others i).idxOf j) 0
def PairListed (j : Party (G φ κ)) : Prop :=
  (P.ids (min i j)).2.1[(above (min i j)).idxOf (max i j)]? = some (keyIdAt O (pairKey i secret j) P.sid i j)
def seedAt (C : PieceSet (G φ κ)) : Key := secret.getD (ρ.n + (held i).idxOf C) 0
def drawnAt (C : PieceSet (G φ κ)) : Option (Fin 64 × Pair) := pieceAt O (seedAt i secret C) P.sid C
/-- The piece of C, or zero where its draw fails. -/
def pieceOr (C : PieceSet (G φ κ)) : Pair := ((drawnAt O P i secret C).map (·.2)).getD 0
/-- The share that Load gives if its checks pass. -/
def heldAt : Held (G φ κ) := ⟨⟨i, (rootAt O secret).2, fun C => if C ∈ held i then pieceOr O P i secret C else 0⟩,
  (rootAt O secret).1, fun j => if j ≠ i then pairKey i secret j else 0⟩
def Loads : Prop := OwnListed O P i secret ∧ (∀ j ∈ others i, PairListed O P i secret j) ∧
  (∀ C ∈ held i, (drawnAt O P i secret C).isSome) ∧
  (∀ C ∈ held i, image (O.matrix P.rho) (pieceOr O P i secret C) = P.img C) ∧
  ∀ S : SignerSet (G φ κ), i ∈ S.1 → keyCheckOne ρ.nb ρ.nom ρ.off ρ.filt (shareOf (heldAt O P i secret).E i S)
theorem run_load : run O v (load P i secret) = if Loads O P i secret then some (heldAt O P i secret) else none := by
  have hn : 1 + (ρ.n - 1) = ρ.n := by have : i.val < ρ.n := i.isLt; omega
  have hE : (fun D => (((held i).map fun D => (drawnAt O P i secret D).getD (0, 0))[(held i).idxOf D]?.map (·.2)).getD 0) =
      (heldAt O P i secret).E := by
    funext D; rw [map_idxOf]; simp only [heldAt, pieceOr]; split
    · cases drawnAt O P i secret D <;> rfl
    · rfl
  have hp : run O v (all (others i) fun j => do
      test ((P.ids (min i j)).2.1[(above (min i j)).idxOf (max i j)]? =
        some (← keyId (if True ∧ j ≠ i then secret.getD (1 + (others i).idxOf j) 0 else 0) P.sid i j))) =
      if ∀ j ∈ others i, PairListed O P i secret j then some () else none := by
    simp only [run_all, run_bind, run_keyId, Option.bind_some, run_test, ite_some_iff]
    refine if_congr (forall₂_congr fun j hj => ?_) rfl rfl
    have : j ≠ i := (mem_others i j).1 hj
    simp [PairListed, pairKey, this]
  unfold load Loads
  simp only [run_bind, run_H, run_expandA, Option.bind_some, run_keyId, run_test, run_pure, if_true, hn]
  rw [ite_bind]
  by_cases h1 : OwnListed O P i secret
  swap
  · rw [if_neg fun h => h1 h.1, if_neg fun h => h1 h.1]
  rw [if_pos ⟨h1, fun h => absurd trivial h⟩, hp, ite_bind]
  by_cases h2 : ∀ j ∈ others i, PairListed O P i secret j
  swap
  · rw [if_neg h2, if_neg fun h => h2 h.2.1]
  rw [if_pos h2]
  by_cases h3 : ∀ C ∈ held i, (drawnAt O P i secret C).isSome
  swap
  · rw [if_neg fun h => h3 h.2.2.1, run_mapM_none]; · rfl
    push Not at h3; obtain ⟨C, hC, hn⟩ := h3
    exact ⟨C, hC, by rw [run_piece]; simpa [drawnAt, seedAt] using hn⟩
  rw [run_mapM_some O v _ _ (fun D => (drawnAt O P i secret D).getD (0, 0)) fun D hD => by
    rw [run_piece]; obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (h3 D hD); rw [hx]; exact hx, Option.bind_some]
  have hE' := congrFun hE
  simp only [hE', ite_bind]
  have e4 : (∀ C ∈ held i, image (O.matrix P.rho) ((heldAt O P i secret).E C) = P.img C) ↔
      ∀ C ∈ held i, image (O.matrix P.rho) (pieceOr O P i secret C) = P.img C :=
    forall₂_congr fun C hC => by simp only [heldAt, if_pos hC]
  by_cases h4 : ∀ C ∈ held i, image (O.matrix P.rho) (pieceOr O P i secret C) = P.img C
  swap
  · rw [if_neg (mt e4.1 h4), if_neg fun h => h4 h.2.2.2.1]
  rw [if_pos (e4.2 h4)]
  by_cases h5 : ∀ S : SignerSet (G φ κ), i ∈ S.1 → keyCheckOne ρ.nb ρ.nom ρ.off ρ.filt (shareOf (heldAt O P i secret).E i S)
  · rw [if_pos h5, if_pos ⟨h1, h2, h3, h4, h5⟩]; simp [heldAt, rootAt, pairKey]
  · rw [if_neg h5, if_neg fun h => h5 h.2.2.2.2]
theorem loadBlame_eq : loadBlame O P i secret = if ¬ OwnListed O P i secret then .nobody else
    (unnamed (parties (G φ κ)) (fun j => j ≠ i ∧ ¬ PairListed O P i secret j) <|>
      unnamed (parties (G φ κ)) (fun j => ∃ C ∈ held i, dealer C = some j ∧ drawnAt O P i secret C = none) <|>
      unnamed (parties (G φ κ)) fun j => ∃ C ∈ held i, dealer C = some j ∧ ∃ x ∈ drawnAt O P i secret C,
        image (O.matrix P.rho) x.2 ≠ P.img C).getD (if ∀ S : SignerSet (G φ κ), i ∈ S.1 →
          keyCheckOne ρ.nb ρ.nom ρ.off ρ.filt (shareOf (heldAt O P i secret).E i S) then .nobody else .keyCheck) := by
  simp only [loadBlame, run_keyId, run_piece, ne_eq, Option.some.injEq]
  exact if_congr Iff.rfl rfl rfl
end

/-! ## The least party that fails -/
theorem unnamed_least (Q : Party (G φ κ) → Prop) : unnamed (parties _) Q =
    if leastNo Q = 0 then none else some .nobody := by
  unfold unnamed leastNo parties
  cases (List.finRange _).find? fun j => decide (Q j) with
  | none => rfl
  | some j => simp

/-! ## Check and Recover -/
variable (p : Description (G φ κ)) (r : RecoveryData (G φ κ))
def gidAt : Dig := hk O (.group (pid O p) r.view (hk O (.publicValues r.publicValues)))
/-- The group of a name and public values. -/
def groupOf (gid : Dig) (P : Public (G φ κ)) : Group (G φ κ) := ⟨gid, P.rho, O.matrix P.rho, P.img, fun j => (P.ids j).2.2⟩
def Certified (j : Party (G φ κ)) : Prop := φ.verify (p.keys j) (context "certify")
  (hk O (.certify (gidAt O p r) (number j) (r.certifications j).1)).bytes (r.certifications j).2 = true
theorem run_check {b : Bytes} (h : IsRecord p b r) : run O v (check p r) =
    if ∀ j, Certified O p r j then some (groupOf O (gidAt O p r) r.publicValues) else none := by
  unfold check
  simp only [run_bind, run_H, run_expandA, Option.bind_some, run_test, run_pure, run_all, ite_some_iff]
  rw [if_pos h.1, Option.bind_some, ite_bind]
  exact if_congr ⟨fun k j => k j (List.mem_finRange j), fun k j _ => k j⟩ rfl rfl
end Rime.Mldsa87.StampedTie

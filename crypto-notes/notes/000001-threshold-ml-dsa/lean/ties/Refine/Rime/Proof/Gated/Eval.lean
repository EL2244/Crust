import Refine.Rime.Statement.Gated.World
import Refine.Rime.Proof.LoadModel
/-! # Bound sessions: the programs of key generation at fixed functions -/
noncomputable section
namespace Rime.Tie.Gated
variable [Form]
set_option linter.unusedSectionVars false
open Classical Common Rime.Encoding
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} (O : Oracles φ κ) {α β δ ι : Type} (v : δ)
@[simp] theorem run_pure (a : α) : run O v (pure a) = some a := rfl
@[simp] theorem run_failure : run O v (failure : BoundSessions.Y (T φ κ) α) = none := rfl
@[simp] theorem run_lift (p : BoundSessions.X (T φ κ) α) : run O v (OptionT.lift p) = some (value (oracle O) v p) := value_bind _ v p _
@[simp] theorem run_bind (y : BoundSessions.Y (T φ κ) α) (f : α → BoundSessions.Y (T φ κ) β) : run O v (y >>= f) = (run O v y).bind fun a => run O v (f a) := by
  show value _ v (y.run >>= _) = _
  rw [value_bind]; cases h : value (oracle O) v y.run <;> simp only [run, h] <;> rfl
@[simp] theorem run_map (f : α → β) (y : BoundSessions.Y (T φ κ) α) : run O v (f <$> y) = (run O v y).map f := by
  show run O v (y >>= fun a => pure (f a)) = _
  rw [run_bind]; cases run O v y <;> rfl
@[simp] theorem run_ite (p : Prop) [Decidable p] (a b : BoundSessions.Y (T φ κ) α) :
    run O v (if p then a else b) = if p then run O v a else run O v b := by split <;> rfl
@[simp] theorem run_H (x : BoundSessions.Point (G φ κ)) : run (α := no_index x.Ans) O v (BoundSessions.H x) = some (hk O x) := rfl
@[simp] theorem run_expandA (rho : Key) : run O v (BoundSessions.expandA rho) = some (O.matrix rho) := rfl
@[simp] theorem run_test (p : Prop) : run O v (BoundSessions.test p) = if p then some () else none := by unfold BoundSessions.test; split <;> rfl
@[simp] theorem run_need (o : Option α) : run O v (BoundSessions.need o) = o := rfl
theorem run_discard (y : BoundSessions.Y (T φ κ) α) : run O v (discard y) = (run O v y).map fun _ => () := by
  rw [show discard y = (fun _ => ()) <$> y from rfl, run_map]
theorem run_mapM (f : ι → BoundSessions.Y (T φ κ) α) : ∀ l : List ι, run O v (l.mapM f) = l.mapM fun i => run O v (f i)
  | [] => by simp [List.mapM_nil]
  | i :: l => by
    rw [List.mapM_cons, List.mapM_cons, run_bind]; simp only [run_bind, run_pure, run_mapM f l]; rfl
theorem run_all (f : ι → BoundSessions.Y (T φ κ) Unit) : ∀ l : List ι, run O v (BoundSessions.all l f) = if ∀ i ∈ l, run O v (f i) = some () then some () else none
  | [] => by simp [BoundSessions.all, List.forM]
  | i :: l => by
    have := run_all f l
    simp only [BoundSessions.all, List.forM_eq_forM, List.forM_cons] at this ⊢
    rw [run_bind]; cases h : run O v (f i) <;> simp [h, this]
/-- A list of steps that all pass. -/
theorem run_mapM_some (l : List ι) (f : ι → BoundSessions.Y (T φ κ) α) (w : ι → α) (h : ∀ i ∈ l, run O v (f i) = some (w i)) :
    run O v (l.mapM f) = some (l.map w) := by
  rw [run_mapM]; induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, h a (by simp), ih fun i hi => h i (by simp [hi])]
/-- A list of steps of which one fails. -/
theorem run_mapM_none (l : List ι) (f : ι → BoundSessions.Y (T φ κ) α) (h : ∃ i ∈ l, run O v (f i) = none) : run O v (l.mapM f) = none := by
  rw [run_mapM]; induction l with
  | nil => simp at h
  | cons a l ih =>
    obtain ⟨i, hi, hn⟩ := h
    rcases List.mem_cons.1 hi with rfl | hi
    · simp [List.mapM_cons, hn]
    · simp [List.mapM_cons, ih ⟨i, hi, hn⟩]

/-! ## The hash at the points that both models have -/
theorem hk_identity (s) : hk O (.identity s) = Tie.hk O (.identity s) := rfl
theorem hk_description (p) : hk O (.description p) = Tie.hk O (.description p) := rfl
theorem hk_run (s V r) : hk O (.run s V r) = Tie.hk O (.run s V r) := rfl
theorem hk_draw (s V x) : hk O (.draw s V x) = Tie.hk O (.draw s V x) := rfl
theorem hk_round (V k j e) : hk O (.round V k j e) = Tie.hk O (.round V k j e) := rfl
theorem hk_view (V k es c) : hk O (.view V k es c) = Tie.hk O (.view V k es c) := rfl
theorem hk_pair (k V i j ct) : hk O (.pair k V i j ct) = Tie.hk O (.pair k V i j ct) := rfl
theorem hk_pad (p) : hk O (.pad p) = Tie.hk O (.pad p) := rfl
theorem hk_tag (p x) : hk O (.tag p x) = Tie.hk O (.tag p x) := rfl
theorem hk_give (p) : hk O (.give p) = Tie.hk O (.give p) := rfl
theorem hk_group (a V b) : hk O (.group a V b) = Tie.hk O (.group a V b) := rfl
theorem hk_publicValues (P) : hk O (.publicValues P) = Tie.hk O (.publicValues P) := rfl
theorem hk_mac (s g i x) : hk O (.mac s g i x) = Tie.hk O (.mac s g i x) := rfl
theorem hk_box (s m) : hk O (.box s m) = Tie.hk O (.box s m) := rfl
theorem hk_certify (g j b) : hk O (.certify g j b) = Tie.hk O (.certify g j b) := rfl
theorem hk_id (s) : hk O (.id s) = Tie.hk O (.id s) := rfl
theorem hk_piece (s C r) : hk O (.piece s C r) = Tie.hk O (.piece s C r) := rfl
theorem hk_pieceKey (s d C) : hk O (.pieceKey s d C) = Tie.hk O (.pieceKey s d C) := rfl
theorem hk_dealDraw (r x) : hk O (.dealDraw r x) = Tie.hk O (.dealDraw r x) := rfl
theorem hk_rootKey (r) : hk O (.rootKey r) = Tie.hk O (.rootKey r) := rfl
theorem hk_coin (p i c) : hk O (.coin p i c) = Tie.hk O (.coin p i c) := rfl
theorem hk_dealDigest (p i j x) : hk O (.dealDigest p i j x) = Tie.hk O (.dealDigest p i j x) := rfl
theorem hk_rho (V c) : hk O (.rho V c) = Tie.hk O (.rho V c) := rfl
theorem hk_pairKey (p) : hk O (.pairKey p) = Tie.hk O (.pairKey p) := rfl
theorem hk_image (V i s) : hk O (.image V i s) = Tie.hk O (.image V i s) := rfl
theorem hk_one (e) : hk O (.entry (.one e)) = Tie.hk O (.entry (.one e)) := rfl
theorem hk_two (e) : hk O (.entry (.two e)) = Tie.hk O (.entry (.two e)) := rfl
theorem hk_three (e) : hk O (.entry (.three e)) = Tie.hk O (.entry (.three e)) := rfl

/-! ## Small programs -/
theorem run_view (V : Dig) (k : ℕ) (es : Party (G φ κ) → BoundSessions.Entry (G φ κ)) :
    run O v (BoundSessions.view V k es) = some (hk O (.view V k ((parties _).map fun j => hk O (.entry (es j))) [])) := by
  unfold BoundSessions.view; rw [run_bind, run_mapM_some O v _ _ (fun j => hk O (.entry (es j))) fun _ _ => rfl]; rfl
@[simp] theorem run_dealSeeds (rs : Dig) (i j : Party (G φ κ)) : run O v (BoundSessions.dealSeeds rs i j) = some (seedsAt O rs i j) :=
  run_mapM_some O v _ _ _ fun _ _ => run_H O v _
@[simp] theorem run_keyId (K : Key) (sid : Dig) (i j : Party (G φ κ)) :
    run O v (BoundSessions.keyId K sid i j) = some (keyIdAt O K sid i j) := rfl
@[simp] theorem run_identitySign (seed : Key) (c : String) (m : Dig) (rnd : Key) :
    run (α := no_index (B 4627)) O v (BoundSessions.Model.identitySign (ρ := ρ) (W := φ.world κ) seed c m rnd) =
      φ.sign (Tie.hk O (.identity seed)) (context c) m.bytes rnd := rfl
theorem run_unbox (seed : Key) (gid : Dig) (i : ℕ) (b : Box) :
    run O v (BoundSessions.unbox seed gid i b) = Tie.run O v (unbox seed gid i b) := by
  simp only [BoundSessions.unbox, unbox, run_bind, run_H, run_test, Tie.run_bind, Tie.run_H, Tie.run_test, Option.bind_some]; rfl
theorem run_pieceTries (key : Key) (sid : Dig) (C : PieceSet (G φ κ)) :
    ∀ l, run O v (BoundSessions.pieceTries key sid C l) = triesAt O key sid C l
  | [] => rfl
  | r :: l => by
    unfold BoundSessions.pieceTries triesAt tryAt
    rw [run_bind, run_H, Option.bind_some, run_bind, run_need]
    refine congrArg _ (funext fun E => ?_)
    rw [run_ite, run_pieceTries key sid C l]; rfl
@[simp] theorem run_piece (seed : Key) (sid : Dig) (C : PieceSet (G φ κ)) :
    run O v (BoundSessions.piece seed sid C) = pieceAt O seed sid C := by
  unfold BoundSessions.piece pieceAt; rw [run_bind, run_H, Option.bind_some, run_pieceTries]; rfl

theorem run_load (P : Public (G φ κ)) (i : Party (G φ κ)) (secret : List Key) :
    run O v (BoundSessions.load P i secret) = if Loads O P i secret then some (holding (heldAt O P i secret)) else none := by
  have hn : 1 + (ρ.n - 1) = ρ.n := by have : i.val < ρ.n := i.isLt; omega
  have hE : (fun D => (((held i).map fun D => (drawnAt O P i secret D).getD (0, 0))[(held i).idxOf D]?.map (·.2)).getD 0) =
      (heldAt O P i secret).E := by
    funext D; rw [map_idxOf]; simp only [heldAt, pieceOr]; split
    · cases drawnAt O P i secret D <;> rfl
    · rfl
  have hp : run O v (BoundSessions.all (others i) fun j => do
      BoundSessions.test ((P.ids (min i j)).2.1[(above (min i j)).idxOf (max i j)]? =
        some (← BoundSessions.keyId (if True ∧ j ≠ i then secret.getD (1 + (others i).idxOf j) 0 else 0) P.sid i j))) =
      if ∀ j ∈ others i, PairListed O P i secret j then some () else none := by
    simp only [run_all, run_bind, run_keyId, Option.bind_some, run_test, ite_some_iff]
    refine if_congr (forall₂_congr fun j hj => ?_) rfl rfl
    have : j ≠ i := (mem_others i j).1 hj
    simp [PairListed, pairKey, this]
  unfold BoundSessions.load Loads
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
  have e4 : (∀ C ∈ held i, Common.image (O.matrix P.rho) ((heldAt O P i secret).E C) = P.img C) ↔
      ∀ C ∈ held i, Common.image (O.matrix P.rho) (pieceOr O P i secret C) = P.img C :=
    forall₂_congr fun C hC => by simp only [heldAt, if_pos hC]
  by_cases h4 : ∀ C ∈ held i, Common.image (O.matrix P.rho) (pieceOr O P i secret C) = P.img C
  swap
  · rw [if_neg (mt e4.1 h4), if_neg fun h => h4 h.2.2.2.1]
  rw [if_pos (e4.2 h4)]
  by_cases h5 : ∀ S : SignerSet (G φ κ), i ∈ S.1 → keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (shareOf (heldAt O P i secret).E i S)
  · rw [if_pos h5, if_pos ⟨h1, h2, h3, h4, h5⟩]; simp [holding, heldAt, rootAt, pairKey]; exact ⟨rfl, rfl⟩
  · rw [if_neg h5, if_neg fun h => h5 h.2.2.2.2]
theorem run_load' (P : Public (G φ κ)) (i : Party (G φ κ)) (secret : List Key) :
    run O v (BoundSessions.load P i secret) = (Tie.run O v (load P i secret)).map holding := by
  rw [run_load, Tie.run_load]; split <;> rfl
theorem run_check (p : Description (G φ κ)) (r : RecoveryData (G φ κ)) : run O v (BoundSessions.check p r) = Tie.run O v (check p r) := by
  simp only [BoundSessions.check, check, run_bind, run_H, run_test, run_all, run_expandA, run_pure, Tie.run_bind, Tie.run_H, Tie.run_test,
    Tie.run_all, Tie.run_expandA, Tie.run_pure, Option.bind_some]; rfl
theorem same : Same := fun φ _ κ O p s i r c m rnd => ⟨run_check O () p r, by
  simp only [BoundSessions.recover, recover, run_bind, Tie.run_bind, run_check, run_unbox, run_load', run_pure, Tie.run_pure,
    Option.map_bind, Option.bind_map, Function.comp_def, Option.map_some], rfl⟩
end Rime.Tie.Gated

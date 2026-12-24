import Refine.RimeSeeded.Proof.Estimate
/-! # share.rs: Load -/
noncomputable section
namespace Rime.Tie.Seeded
attribute [local instance] flagsForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Sess
open Common hiding fixed
open Rime.Encoding hiding entryBytes publicBytes
variable {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} {O : Oracles (ρ := ρ.toRow) φ κ} {row : params.Row}

theorem loaded_seeds (hρ : ρ ∈ Estimates.rows) {P : Public (G φ κ)} {i : Party (G φ κ)} {l : List Key} {a} (hl : l.length = secretLength i)
    (h : run O () (load P i l) = some a) : a.i = i ∧ (held i).map a.seed = l := by
  rw [run_load O () P i l (sizes ρ hρ).2.1] at h
  split at h <;> cases h
  exact ⟨rfl, map_seedAt hl⟩
/-- The seeds of a loaded share are the secret of its box. -/
theorem IsShare.secret (hρ : ρ ∈ Estimates.rows) {P : Public (G φ κ)} {i : Party (G φ κ)} {z : Bytes} {a sid x}
    (lz : z.length = 32 * secretLength i) (h : run O () (load P i (keys z)) = some a) (hx : IsShare O row sid x a) :
    x.i.val = number i ∧ bytes x.seeds.val = z := by
  obtain ⟨e1, e2⟩ := loaded_seeds hρ (by rw [keys_eq, chunks_length, lz]; omega) h
  have hs := hx.seeds; have hi := hx.i
  rw [e1] at hs hi
  exact ⟨hi, by rw [hs, e2, keys_eq, flat, flatMap_chunks _ lz]⟩
theorem held_eq (hr : IsRow row ρ) {j : U16} {i : Party (G φ κ)} (hi : IsParty j i) {v : alloc.vec.Vec U16} (hv : ArePieces v.val (held i)) :
    sets.held row.t row.n j = ok v := by
  obtain ⟨w, e, hw⟩ := spec_imp_exists (held_row hr hi)
  have : nats w.val = nats v.val := hw.trans hv.symm
  rw [e, alloc.vec.Vec.ext w v (List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) this)]
variable [X : rime.Ext]
theorem load_spec (hX : Computes φ O) {p : Description (G φ κ)} {g : group.Group} {gid : Dig} {P : Public (G φ κ)} (h : HoldsKey O p g gid P)
    {a : U16} {i : Party (G φ κ)} (ha : IsParty a i) (secret : Slice U8) {l : List Key} (hs : bytes secret.val = flat l)
    (hl : l.length = secretLength i) : share.load g a secret ⦃ r =>
      Matches r (run O () (load P i l)) (loadBlame O P i l) (IsShare O g.row P.sid) ⦄ := by
  have hr := h.group.row; have := hr.sizes; have lt := (sizes ρ hr.mem).2.1
  rw [run_load O () P i l lt, loadBlame_eq O P i l lt]
  unfold share.load
  refine spec_bind (keyed_spec h hX ha secret hs hl) fun r k => ?_
  have none_iff (Q : Party (G φ κ) → Prop) : unnamed (parties (G φ κ)) Q = none ↔ ∀ j, ¬ Q j := by
    rw [unnamed_least, ← leastNo_eq_zero]; split <;> simp [*]
  cases c2 : unnamed (parties (G φ κ)) fun j => ∃ C ∈ held i, dealer C = some j ∧ ¬ SeedListed O P i l C with
  | some z =>
    rw [c2] at k
    obtain ⟨e, rfl, he⟩ := k
    rw [if_neg fun u => by rw [(none_iff _).2 fun j ⟨C, y1, _, y2⟩ => y2 (u.1 C y1)] at c2; cases c2]
    refine try_err _ _ ?_
    simp only [Sess.residual]
    exact (spec_ok _).2 ⟨e, rfl, he⟩
  | none =>
  rw [c2] at k
  obtain ⟨x, rfl, k⟩ := k
  have c2 : ∀ C ∈ held i, SeedListed O P i l C := fun C hC => by
    obtain ⟨j, hj, -⟩ := dealer_le ((mem_held i C).1 hC)
    exact by_contra fun y => (none_iff _).1 c2 j ⟨C, hC, hj, y⟩
  refine try_ok _ _ (spec_bind (draw_pieces_spec h hX _ _ (by simpa using k.held) (by simpa using k.seeds)) ?_)
  rintro ⟨pieces, f⟩ ⟨hp, hf⟩
  refine spec_bind (require_least hf) fun r k1 => ?_
  cases c3 : unnamed (parties (G φ κ)) fun j => ∃ C ∈ held i, dealer C = some j ∧ drawnAt O P i l C = none with
  | some z =>
    rw [c3] at k1
    obtain ⟨e, rfl, he⟩ := k1
    rw [if_neg fun u => by
      rw [(none_iff _).2 fun j ⟨C, y1, _, y2⟩ => by have := u.2.1 C y1; rw [y2] at this; cases this] at c3; cases c3]
    refine try_err _ _ ?_
    simp only [Sess.residual]
    exact (spec_ok _).2 ⟨e, rfl, he⟩
  | none =>
  rw [c3] at k1
  obtain rfl : r = .Ok () := k1
  have c3 : ∀ C ∈ held i, (drawnAt O P i l C).isSome := fun C hC => by
    obtain ⟨j, hj, -⟩ := dealer_le ((mem_held i C).1 hC)
    exact Option.isSome_iff_ne_none.2 fun y => (none_iff _).1 c3 j ⟨C, hC, hj, y⟩
  refine try_ok _ _ (spec_bind (wrong_image_spec h _ _ (by simpa using k.held) (by simpa using hp.imp fun _ _ y => y.1)) fun f hf => ?_)
  have same (j : Party (G φ κ)) : (∃ C ∈ held i, dealer C = some j ∧ Common.image (O.matrix P.rho) (pieceOr O P i l C) ≠ P.img C) ↔
      ∃ C ∈ held i, dealer C = some j ∧ ∃ x ∈ drawnAt O P i l C, Common.image (O.matrix P.rho) x.2 ≠ P.img C :=
    exists_congr fun C => and_congr_right fun hC => and_congr_right fun _ => by
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (c3 C hC); simp [pieceOr, hy]
  refine spec_bind (require_least (hf.trans (leastNo_congr same))) fun r k2 => ?_
  cases c4 : unnamed (parties (G φ κ)) fun j => ∃ C ∈ held i, dealer C = some j ∧ ∃ x ∈ drawnAt O P i l C,
      Common.image (O.matrix P.rho) x.2 ≠ P.img C with
  | some z =>
    rw [c4] at k2
    obtain ⟨e, rfl, he⟩ := k2
    rw [if_neg fun u => by
      rw [(none_iff _).2 fun j y => let ⟨C, y1, _, y2⟩ := (same j).2 y; y2 (u.2.2.1 C y1)] at c4; cases c4]
    refine try_err _ _ ?_
    simp only [Sess.residual]
    exact (spec_ok _).2 ⟨e, rfl, he⟩
  | none =>
  rw [c4] at k2
  obtain rfl : r = .Ok () := k2
  have c4 : ∀ C ∈ held i, Common.image (O.matrix P.rho) (pieceOr O P i l C) = P.img C := fun C hC => by
    obtain ⟨j, hj, -⟩ := dealer_le ((mem_held i C).1 hC)
    exact by_contra fun y => (none_iff _).1 c4 j ((same j).1 ⟨C, hC, hj, y⟩)
  have hp' : List.Forall₂ (fun e C => IsPiece e ((heldAt O P i l).E C)) pieces.val (held i) :=
    List.forall₂_iff_get.2 ⟨hp.length_eq, fun m m1 m2 => by
      simp only [heldAt, List.get_eq_getElem, if_pos (List.getElem_mem m2)]; exact (List.forall₂_iff_get.1 hp).2 m m1 m2⟩
  refine try_ok _ _ (spec_bind (estimated_spec h hX (x := { x with pieces }) ⟨k.i', k.root, k.held, k.pairs, k.seeds, k.estimates⟩ hp') ?_)
  rw [← noise_heldAt]
  generalize hY : noiseAt O P.sid (heldAt O P i l) = Y
  have ready : Estimates.Masked.ready i (heldAt O P i l).E Y = true ↔ (∀ j, (Estimates.Masked.estimate i (heldAt O P i l).E Y j).isSome) ∧
      ∀ S : SignerSet (G φ κ), i ∈ S.1 → keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (Estimates.Masked.rest i (heldAt O P i l).E Y S) := decide_eq_true_iff
  rintro _ (⟨w, rfl, hw⟩ | ⟨rfl, j, hj⟩)
  swap
  · have no : ¬ ∀ j, (Estimates.Masked.estimate i (heldAt O P i l).E Y j).isSome := fun u => by have := u j; rw [hj] at this; cases this
    rw [if_neg fun u => no (ready.1 (hY ▸ u.2.2.2)).1, if_neg fun u => no u.1]
    refine try_err _ _ ?_
    simp only [Sess.residual]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  have all (j) : (Estimates.Masked.estimate i (heldAt O P i l).E Y j).isSome := by
    by_cases c : j ∈ guessed i
    · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem c
      obtain ⟨-, z, hz, -⟩ := (List.forall₂_iff_get.1 hw).2 m (hw.length_eq ▸ hm) hm
      exact Option.isSome_of_mem hz
    · rw [Estimates.Masked.estimate, noise_off hr.mem c]; rfl
  have rest := fun S s => rest_spec hr (x := { x with pieces, estimates := w }) (S := S) (s := s) k.i' k.held hp' hw
  refine try_ok _ _ (spec_bind (sets_model hr.n (by omega)) fun v ⟨_, v1, v2⟩ => ?_)
  rw [hr.t] at v1 v2
  refine spec_bind (short_in_all_spec hr (x := { x with pieces, estimates := w }) (y := heldAt O P i l) k.i' rest _ (by simpa using v1) (by simpa using v2)) fun b hb => ?_
  simp only [ct.open, bind_tc_ok]
  split
  · have fine := hb.1 ‹_›
    rw [if_pos ⟨c2, c3, c4, hY ▸ ready.2 ⟨all, fine⟩⟩]
    refine (spec_ok _).2 ⟨_, rfl, k.i', k.root, k.held, k.seeds, fun j b hb hj => pair_spec (a := heldAt O P i l)
      (k.pairs.trans (List.map_congr_left fun j hj => ?_)) hb hj, fun S s hs hS => scaled_spec hr (x := { x with pieces, estimates := w }) k.i' k.held hp' hs hS,
      fun S s hs hS => spec_mono (rest S s hs hS) fun y ⟨y1, y2⟩ => ?_⟩
    · simp only [heldAt, if_neg ((mem_others i j).1 hj)]
    · rw [hY]
      exact ⟨isPair_of_both (c := 2 ^ 31) ⟨y1, y2, fun q _ k _ => by unfold co1; scalar_tac, fun q _ k _ => by unfold co1; scalar_tac⟩
        (keyCheck_small (fine S hS)), fine S hS⟩
  · rw [if_neg fun u => ‹¬ b = true› (hb.2 (ready.1 (hY ▸ u.2.2.2)).2), if_pos ⟨all, fun u => ‹¬ b = true› (hb.2 (ready.1 u).2)⟩]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
end Rime.Tie.Seeded

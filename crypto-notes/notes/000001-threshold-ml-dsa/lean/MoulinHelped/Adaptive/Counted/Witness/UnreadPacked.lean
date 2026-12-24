import MoulinHelped.Adaptive.Counted.Witness.HeldPacked
/-! # The packed engine goes on alike under trimmed replies -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Counted.Witness.Slots
open Classical Finset Function Shared.Games Moulin.Proof Common Cost
open Front MoulinHelped.Adaptive.Packed
local instance : Bad := ⟨fun _ => False⟩
variable {G : Setup} {β : Type} {t : Task G} (i : Party G)

/-- The relations with their right sides at the slots of the batch alone. -/
def atSlots (t : Task G) (l : List SlotRelation) : List SlotRelation := l.map fun x => { x with z := fun s => if s < t.slots then x.z s else 0 }
theorem packedPart_slots (v x r σ l) : packedPart t v x r σ (atSlots t l) = packedPart t v x r σ l := by
  simp only [packedPart, atSlots, List.map_map, comp_def]
theorem plainPart_slots (v r σ l l') : plainPart t v r σ (atSlots t l) l' = plainPart t v r σ l l' := by
  simp only [plainPart, atSlots, List.length_map, List.zipIdx_map, List.map_map, comp_def, Prod.map_fst, Prod.map_snd, id]
  rw [List.map_congr_left fun y _ => sum_congr rfl fun s hs => by rw [if_pos (mem_range.1 hs)]]
theorem check_slots (l l') : check t i (atSlots t l) l' = check t i l l' := by simp only [check, packedPart_slots, plainPart_slots]
theorem quad_near {x y : Vals} {n : ℕ} (h : ∀ k < n + 8, (x k).1 = (y k).1) : quad x n = quad y n :=
  congrArg Check.ofCoords (funext fun c => h _ (by omega))
theorem alike_ite {p p' : Prop} [Decidable p] [Decidable p'] {S : β → β → Prop} {a a' : β} (h : p → p') (e : S a a') :
    Front.Alike t (held t) S (if p then .done a else .fail : PreCommit G β) (if p' then .done a' else .fail) := by
  by_cases u : p
  · rw [if_pos u, if_pos (h u)]; exact e
  · rw [if_neg u]; trivial
theorem alike_fold (n R σ) {x x' y y' : PartyState G → Check.InnerProduct} {m m' : PartyState G → ℕ → Check.Kp} (hx : ∀ o, x' (held t o) = x o)
    (hy : ∀ o, y' (held t o) = y o) (hm : ∀ o, m' (held t o) = m o) :
    Front.Alike t (held t) Eq (Packed.foldRound t i n R σ x y m) (Packed.foldRound t i n R σ x' y' m') :=
  (alike_exchange fun o => by simp only [hx, hy, hm, held_padOver o fun j h => joins_party (t := t) h]).map fun _ _ e =>
    funext fun k => quad_near fun j hj => by rw [e]; exact (congrArg _ (Front.head_at _ (by omega))).symm
section
variable (r : Broadcast G)
theorem candidate_trim : candidateOf t (trimmed t r) = candidateOf t r := rfl
theorem tied_trim : tiedOf t (trimmed t r) = tiedOf t r := rfl
theorem slot_trim : nonceSlot t (trimmed t r) = nonceSlot t r := rfl
theorem leading_trim : leading t (trimmed t r) = leading t r := by funext n; simp only [leading, slot_trim]
theorem coeffs_trim : nonceCoeffs t (trimmed t r) = nonceCoeffs t r := by funext τ; simp only [nonceCoeffs, slot_trim]
theorem cross_trim : crossRelations t (trimmed t r) = crossRelations t r := by simp only [crossRelations, coeffs_trim]
theorem covered_trim : covered t i (trimmed t r) = covered t i r := rfl
end
variable (F : Facts t)
include F
theorem mask_held (o) : t.plan.nonceMask t i (held t o) = t.plan.nonceMask t i o := by
  simp only [Plan.nonceMask, if_neg (show t.slots ≠ 0 by have := F.k2; omega), nonceMask_held i o F]
theorem alike_slots {r : Broadcast G} (hr : r.audited ⊆ range 64) : ∀ (p : Program Affine β) s f n seen u u',
    p.Prof (fun _ => True) s f → (∀ j, 11 ≤ n + j → (f j).1.length ≤ 2 ^ 16) → (∀ k < 2 ^ 22, u' k = u k) →
    Front.Alike t (held t) (fun y y' => (∀ s < t.slots, y'.1 s = y.1 s) ∧ atSlots t y'.2.1 = atSlots t y.2.1 ∧ ∀ k < 2 ^ 22, y'.2.2 k = y.2.2 k)
      (openings t i r p n seen u) (openings t i (trimmed t r) p n seen u')
  | .done _, _, _, _, _, _, _, _, _, _ | .fail, _, _, _, _, _, _, _, _, _ => trivial
  | .step _ _, 0, _, _, _, _, _, h, _, _ => h.elim
  | .step c k, s + 1, f, n, seen, u, u', h, hf, hu => by
    rw [openings, openings, leading_trim]
    by_cases hn : n < 11
    · rw [if_pos hn, if_pos hn]
      refine ⟨⟨⟨rfl, rfl⟩, fun o => ?_⟩, fun y _ => alike_slots hr _ _ _ _ _ _ _ (h.2.2 _ (by simp)) (fun j hj => hf _ (by omega)) fun e he => ?_⟩
      · simp only [held_audit (mask_held i F o) (F.cands_le.2.2.trans (by norm_num)) hr, covered_held i o F, held_padded, eval_held i o F,
          covered_trim, cross_trim]
      · split_ifs
        exacts [Front.head_at _ he, hu e he]
    · rw [if_neg hn, if_neg hn]
      refine ⟨⟨⟨rfl, rfl⟩, fun o => by simp only [covered_held i o F, covered_trim]⟩, fun y _ => ?_⟩
      have len : c.length ≤ 2 ^ 16 := by simpa [← h.1] using hf 0 (by omega)
      have w (s) (hs : s < t.slots) (j) (hj : j < c.length) : (trimmed t y).word (t.slots * j + s) = y.word (t.slots * j + s) :=
        Front.head_at _ (by have := F.k63; nlinarith)
      simp only [tied_trim]
      generalize (trimmed t y).word = v at w
      have e {γ : Type} (x : ℕ → ℕ → Moulin.Fp → γ) (s) (hs : s < t.slots) : ((List.range c.length).map fun j => x s j (v (t.slots * j + s)).1) =
          (List.range c.length).map fun j => x s j (y.word (t.slots * j + s)).1 := List.map_congr_left fun j hj => by rw [w s hs j (List.mem_range.1 hj)]
      have e' := e fun s j a => (a, (if j < 2 * attemptGroups t then 0 else cell true (tieAt t (tiedOf t r n j) s)) + a • (1 : Affine))
      refine alike_ite (fun a s hs => by rw [e' s hs]; exact a s hs) ⟨fun s hs => by dsimp only; rw [e' s hs], ?_, hu⟩
      simp only [atSlots, List.map_append, List.map_map, comp_def]
      refine congrArg _ (List.map_congr_left fun z hz => congrArg _ (funext fun s => ite_congr rfl (fun hs => ?_) fun _ => rfl))
      rw [w s hs _ (List.snd_lt_of_mem_zipIdx hz)]
variable (hG : G.Fit) (ht : t.Ok)
include hG ht
attribute [local irreducible] Front.Alike in
theorem alike_check (l l') : Front.Alike t (held t) (fun _ _ => True) (check t i l l') (check t i l l') := by
  have D := dealers_many hG ht
  have fits := F.old; have keep := F.keep
  unfold check; dsimp only
  have pt (o) := points_held i o F
  have ev (o) := eval_held i o F
  refine Front.Alike.bind (fun e _ he => ?_) (alike_listing i _ _ fun o => by simp only [pt]); subst he
  refine Front.Alike.bind (fun c c' hc => ?_) (alike_fitted_heads hG D.1 D.2 (fun j h => joins_dealer (List.mem_toFinset.1 h)) e)
  have near (k) (hk : k < 16) : c' 0 k = c 0 k := by rw [hc 0 (Nat.zero_le _), Front.head_at _ (by omega)]
  rw [wide_near near, quad_near (x := c' 0) (y := c 0) fun k hk => by rw [near k hk]]
  refine Front.Alike.bind (fun _ _ _ => ?_) (alike_require id)
  iterate 2
    refine Front.Alike.bind (fun _ _ h => ?_) (alike_fold i _ _ _ (fun o => by simp only [pt, ev]) (fun o => by simp only [pt, ev]) fun o => by simp only [pt]); subst h
    refine Front.Alike.bind (fun _ _ h => ?_) (alike_openCoin hG ht i fun o => by simp only [pt]); subst h
  refine Front.Alike.bind (fun _ _ _ => ?_) (alike_require id)
  refine Front.Alike.bind (fun e _ he => ?_) (alike_listing i _ _ fun o => by simp only [fitOf, pt, ev]); subst he
  refine Front.Alike.bind (fun p p' hp => ?_) (alike_fitted hG ht.1 (by omega) (24, 0) fun j h => by
    rw [heads_at (joins_party h), cut_head _ (by norm_num) (by norm_num)]
    funext k; simp only [MoulinMajority.cut]; split_ifs <;> rfl)
  refine Front.Alike.bind (fun w w' hw => ?_) (alike_fitted hG (F.keepOld.trans ht.1) (by omega) _ fun j h => by
    rw [heads_at (joins_party (F.keepOld h)), skip_head])
  have a (x n) (hn : n ≤ 8) : quad (curve (deg t) p' x) n = quad (curve (deg t) p x) n := by
    rw [show curve (deg t) p' x = MoulinMajority.cut (24, 0) (curve (deg t) p x) from
      (sum_congr rfl fun k hk => by rw [hp k (Nat.lt_succ_iff.1 (mem_range.1 hk))]).trans (cut_curve ..).symm]
    exact quad_near fun k hk => if_pos (by omega)
  have b (n) (hn : n ≤ 16) : quad (w' 0) n = quad (w 0) n := by
    rw [hw 0 (Nat.zero_le _)]; exact quad_near fun k hk => if_pos (by omega)
  simp only [a _ 0 (by omega), a _ 8 le_rfl, b 0 (by omega), b 8 (by omega), b 16 le_rfl]
  exact alike_ite id trivial
attribute [local irreducible] Front.Alike in
theorem alike_engine : Front.Alike t (held t) (fun κ κ' : PrepResult G => κ'.revealed = κ.revealed ∧ ∀ j o, κ'.out j (held t o) = κ.out j o)
    (engine t i) (engine t i) := by
  have hT := F.T_le; have hC := F.cands_le.1; have hK := F.K32; have k2 := F.k2
  unfold engine; dsimp only
  refine Front.Alike.bind (fun _ _ _ => ?_) (alike_exchange fun o => by simp only [entry_held i o F, told_held i o F])
  refine Front.Alike.bind (fun ⟨r, _⟩ _ e => ?_) (alike_exchange fun o => by simp only [covered_held i o F, held_rounding (mask_held i F o) (by omega)]); subst e
  refine Front.Alike.bind (fun _ _ h => ?_) (alike_require id)
  refine Front.Alike.bind (fun ⟨x, l, u⟩ ⟨x', l', u'⟩ ⟨hx, hl, hu⟩ => ?_) (alike_slots i F (h.2.trans (range_subset_range.2 (by omega))) _ _ _ _ _ _ _
    (program_prof F coins_prof) (fun j hj => by
      simp only [progProf, coinProf]
      split_ifs <;> simp only [List.length_replicate, List.length_append, List.length_nil] <;> omega) fun _ _ => rfl)
  dsimp only at hx hl hu ⊢
  rw [cross_trim, ← check_slots i l, ← check_slots i l', hl, List.map_congr_left (f := fun y : _ × ℕ => (y.1, (u' y.2).1)) (g := fun y => (y.1, (u y.2).1)) fun y hy => by
    have := List.snd_lt_of_mem_zipIdx hy
    simp only [crossRelations, List.length_map, List.length_range] at this
    rw [hu _ (by omega)]]
  refine Front.Alike.bind (fun _ _ _ => ?_) (alike_check i F hG ht _ _)
  refine Front.Alike.bind (fun _ _ _ => ?_) (alike_exchange fun _ => rfl)
  have c (τ) : x' (τ % t.slots) = x (τ % t.slots) := hx _ (Nat.mod_lt _ (by omega))
  refine (alike_require id).map fun _ _ _ => ⟨by simp only [c], fun j o => funext₂ fun y n => ?_⟩
  cases y <;> simp only [c, eval_held j o F, points_held j o F, coeffs_trim, candidate_trim]
  refine ite_congr rfl (fun h => ?_) fun _ => rfl
  rw [hu _ (by have := h.2; split_ifs at h; omega; simp at h)]
end MoulinHelped.Adaptive.Counted.Witness.Slots
namespace MoulinHelped.Adaptive.Counted.Witness
open Front
theorem alike_packed {G : Setup} {t : Task G} (hG : G.Fit) (ht : t.Ok) (hk : t.slots ≠ 0) (i : Party G) : Front.Alike t (held t)
    (fun κ κ' : PrepResult G => κ'.revealed = κ.revealed ∧ ∀ j o, κ'.out j (held t o) = κ.out j o) (t.plan.party t i) (t.plan.party t i) := by
  let _ := Bad.of (G := G) ∅
  unfold Plan.party
  refine Front.Alike.bind (fun _ _ _ => ?_) (alike_exchange fun _ => rfl)
  simp only [if_pos hk]
  exact Slots.alike_engine i (Packed.Ok.facts ⟨hG, ht, hk⟩) hG ht
end MoulinHelped.Adaptive.Counted.Witness

import RobustTables.Proof.Run.Plan
import RobustTables.Proof.RunPasses

/-! # The run for `u`: what messages and entries read, and what they add to -/
noncomputable section
namespace RobustTables.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open scoped ENNReal
open Passes
open SeedEngine.Points (Shares)
open RobustTools (word only)
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C C' : Finset p.Party} {U : Sets p.Party p.f}
  {G G' : Y.Ground} {b : Name} {j : p.Party} {u : Y.Sight}
namespace Points

/-! ## Equal points give equal messages -/
/-- The party `j` holds the same points for the batch on both grounds. -/
structure Alike (C' : Finset p.Party) (G G' : Y.Ground) (b : Name) (j : p.Party) : Prop where
  key : G.key C' j = G'.key C' j
  nonce : ∀ a ∈ X.attempts b, G.nonce C' j a = G'.nonce C' j a
  cover : ∀ a ∈ X.attempts b, G.cover C' j a = G'.cover C' j a
  mask : G.mask C' j = G'.mask C' j
  last : ∀ s, Y.pts.fill (Y.slotsΛ.a s) C' (G.masks.2 s) (fun l => (G.offer.masks l).2 s) j =
    Y.pts.fill (Y.slotsΛ.a s) C' (G'.masks.2 s) (fun l => (G'.offer.masks l).2 s) j
  known : G.known = G'.known
  offer : G.offer = G'.offer

theorem joined_congr {n : ℕ} {g g' : Name → Vec n X.R.R₁} (h : ∀ a ∈ X.attempts b, g a = g' a) (s : X.R.Slot) : u.joined b g s = u.joined b g' s :=
  funext fun _ => sum_congr rfl fun a ha => by rw [h a (List.mem_toFinset.1 (mem_filter.1 ha).1)]
theorem Alike.start (h : Alike C' G G' b j) : u.start C' G b j = u.start C' G' b j := by
  have e₁ : u.joined b (fun a => (G.nonce C' j a).1) = u.joined b fun a => (G'.nonce C' j a).1 :=
    funext (joined_congr fun a ha => congrArg Prod.fst (h.nonce a ha))
  have e₂ : u.joined b (fun a => (G.nonce C' j a).2) = u.joined b fun a => (G'.nonce C' j a).2 :=
    funext (joined_congr fun a ha => congrArg Prod.snd (h.nonce a ha))
  have e₃ (s : X.R.Slot) : ∑ a ∈ (X.attempts b).toFinset with Y.slotOf a = s, ∑ c, u.weight a c * Y.emb (G.cover C' j a c + X.R.up₁ (u.first.1 a c)) =
      ∑ a ∈ (X.attempts b).toFinset with Y.slotOf a = s, ∑ c, u.weight a c * Y.emb (G'.cover C' j a c + X.R.up₁ (u.first.1 a c)) :=
    sum_congr rfl fun a ha => by rw [h.cover a (List.mem_toFinset.1 (mem_filter.1 ha).1)]
  simp only [Sight.start, e₁, e₂, e₃, h.key, h.last]
theorem Alike.folded (h : Alike C' G G' b j) (l : List ℕ) (n : ℕ) : u.folded C' G b j l n = u.folded C' G' b j l n := by
  induction n with
  | zero => exact h.start
  | succ n ih => simp only [Sight.folded, ih, h.mask]
theorem Alike.terms (h : Alike C' G G' b j) : u.terms C' G b j = u.terms C' G' b j := by
  funext x
  rcases x with x | m | s
  · refine sum_congr rfl fun a ha => ?_
    have ha := List.mem_toFinset.1 (mem_filter.1 ha).1
    simp only [Ground.form, h.key, h.nonce a ha, h.cover a ha]
  all_goals simp only [Sight.terms, h.folded, h.mask]
theorem Alike.tested (h : Alike C' G G' b j) : u.tested C' G b j = u.tested C' G' b j := by
  unfold Sight.tested
  simp only [h.folded, h.start]
theorem Alike.both (h : Alike U.1 G G' b j) : u.sending C U.1 G b j = u.sending C U.1 G' b j ∧ u.entering C G b j U = u.entering C G' b j U := by
  unfold Sight.sending Sight.entering
  rw [h.terms, h.tested, h.known, h.offer]
  exact ⟨rfl, rfl⟩
/-- The point of a named holder does not read the value. -/
theorem fill_named {H R : Type} [CommRing R] (π : SeedEngine.Points H R) (a v v' : R) {B : Finset H} (y : H → R) {l : H} (hl : l ∈ B) :
    π.fill a B v y l = π.fill a B v' y l := by
  simp only [SeedEngine.Points.fill, π.phi_mem a hl, mul_zero]

/-! ## With no holder named, the code computes on values -/
theorem mask_empty (n m : ℕ) : G.mask ∅ j n m = maskAt G.masks n m := by simp only [Ground.mask, maskAt, fill_empty]
theorem start_empty : u.start ∅ G b j = startV u G.under G.masks b := by
  simp only [Sight.start, startV, Ground.nonce, Ground.key, Ground.cover, fill_empty]
  rfl
theorem folded_empty (l : List ℕ) (n : ℕ) : u.folded ∅ G b j l n = foldedV u G.under G.masks b l n := by
  induction n with
  | zero => exact start_empty
  | succ n ih => simp only [Sight.folded, foldedV, ih, mask_empty]
theorem tested_empty : u.tested ∅ G b j = testedV u G.under G.masks b := by
  unfold Sight.tested testedV
  simp only [folded_empty, start_empty]
  rfl
end Points
open Points

theorem reads : Reads Y C U := fun G G' b j u h hs hk ho hm => Alike.both
  { key := by funext s; simp only [Ground.key, hs, hk]
    nonce := fun a ha => by simp only [Ground.nonce, (h a ha).1, (h a ha).2.2]
    cover := fun a ha => by funext c; simp only [Ground.cover, (h a ha).2.1, ho]
    mask := by funext n m; simp only [Ground.mask, hm, ho]
    last := fun s => by rw [hm, ho]
    known := hk, offer := ho }

theorem named : Named Y C U := fun G v μ b u j hj => Alike.both
  { key := funext fun s => Prod.ext (funext fun _ => fill_named _ _ _ _ _ hj) (funext fun _ => fill_named _ _ _ _ _ hj)
    nonce := fun a _ => Prod.ext (funext fun _ => fill_named _ _ _ _ _ hj) (funext fun _ => congrArg Y.twice (fill_named _ _ _ _ _ hj))
    cover := fun a _ => funext fun _ => fill_named _ _ _ _ _ hj
    mask := by
      funext n m
      unfold Ground.mask
      split_ifs
      exacts [fill_named _ _ _ _ _ hj, rfl]
    last := fun s => fill_named _ _ _ _ _ hj
    known := rfl, offer := rfl }

namespace Points
/-- The terms of round 1, under any words, decode to the values of their slots. -/
theorem decode_slot {ε : ℝ} (hR : X.R.Ok ε) (tw : Doubles Y) (lay : Lays Y b) (hf : #C' = p.f) (j₀ : p.Party) (x : Fin Y.most × Fin 256)
    (w : Sets p.Party p.f → RobustTools.Coeffs p.Party X.R.R₁) {s} (hs : s ∈ Y.zone b) :
    Y.slots₁.decode (X.crew b) (fun j => u.terms C' G b j (.inl x) + word Y.slots₁ (X.crew b) (Y.zone b) w j) s = slotted Y (reply G.under) b x s := by
  let S := {a ∈ (X.attempts b).toFinset | Y.group a = x.1}
  have := (RobustTools.Proof.wordDecodes _ _ _ _ Y.slots₁ p.f (X.crew b) w (fun t j => ∑ a ∈ S with Y.slotOf a = t, G.form C' j a x.2)
    fun t => ∑ a ∈ S with Y.slotOf a = t, G.form ∅ j₀ a x.2).1 (Y.zone b) (by omega) (fun s _ => Shares.sum _ fun a h => by
      obtain rfl := (mem_filter.1 h).2; exact hf ▸ (shares_form j₀ hR tw a x.2).of_univ _) _ hs
  refine Eq.trans (congrArg (Y.slots₁.decode _ · _) (funext fun j => congrArg (· + _) ?_)) (this.trans ?_)
  · refine (sum_fiberwise_of_maps_to (s := S) (t := Y.zone b) (g := Y.slotOf) (fun a h => (lay.2 a (List.mem_toFinset.1 (mem_filter.1 h).1)).1) _).symm.trans ?_
    exact sum_congr rfl fun t _ => (sum_congr rfl fun a h => by rw [(mem_filter.1 h).2]).trans (mul_sum ..).symm
  · rw [slotted, ← filter_filter]
    exact sum_congr rfl fun a _ => form_value j₀ tw a x.2
/-- The weighted words of an unpacked place add to zero. -/
theorem words_zero {H R S : Type} [Fintype H] [CommRing R] [Fintype S] {π : SeedEngine.Points H R} (T : Slots π S) {f : ℕ} {P : Finset H} (hP : 0 < #P)
    (r : Sets H f → RobustTools.Coeffs H R) (s₁ : S) : ∑ j ∈ P, π.weight (T.a s₁) P j * word T P {s₁} r j = 0 := by
  simpa using (RobustTools.Proof.wordDecodes _ _ _ _ T f P r 0 0).2 s₁ 0 hP fun s => Shares.zero ..
theorem frame_crew {x : Y.Pos} (h : (u.frame b x).P ≠ ∅) : (u.frame b x).P = X.crew b := by
  rcases x with x | m | s <;> simp only [Sight.frame] at h ⊢ <;> split_ifs at h ⊢ <;> first | rfl | exact absurd rfl h
/-- At an unpacked place the calls on words add to the sum of the terms. -/
theorem sum_sending {x : Fin 15 ⊕ X.R.Slot} (h : (u.frame b (.inr x)).P ≠ ∅) :
    ∑ j ∈ X.crew b, (u.sending C C' G b j).t (.inr x) = ∑ j ∈ X.crew b, u.terms C' G b j (.inr x) := by
  have e := frame_crew h
  have how : (u.frame b (.inr x)).how = .inr default := by cases x <;> rfl
  have z := words_zero Y.slotsΛ (card_pos.2 (nonempty_iff_ne_empty.2 (e ▸ h))) (only (holding p.f C)ᶜ (G.known.words u.label (.inr x))) default
  rw [← add_zero (∑ j ∈ X.crew b, u.terms C' G b j (.inr x)), ← z, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  simp only [Sight.sending, Wording.real, RobustTools.Shape.σ, e, how, if_pos hj, Sum.elim_inr]
end Points

theorem sums : Sums Y C U := by
  rintro ⟨⟨ε, fine⟩, ok, -⟩ G b u
  have big := wide fine.ok fine.card (b := b)
  obtain ⟨j₀, -⟩ := card_pos.1 (show 0 < #(X.crew b) by omega)
  refine ⟨fun x h s hs => ?_, fun m h => ?_, fun s h => ?_⟩
  · rw [← decode_slot (u := u) fine.ok.rings ok.twice (ok.layout b) fine.card j₀ x (only (holding p.f C)ᶜ (G.known.words u.label (.inl x))) hs]
    refine sum_congr rfl fun j hj => congrArg _ ?_
    have how : (u.frame b (.inl x)).how = .inl (Y.zone b) := rfl
    simp only [Sight.sending, Wording.real, RobustTools.Shape.σ, frame_crew h, how, if_pos hj, Sum.elim_inl, one_mul, id]
  · have c : 1 ≤ u.said.length ∧ u.said.length ≤ (levels Y b).length := by
      by_contra n
      exact h (if_neg fun k => n ⟨k.1, k.2.1⟩)
    have deep : (levels Y b).length ≤ Y.deep := by
      have := ok.blocks b
      unfold levels
      cases hl : Y.blocks b with
      | none => simp
      | some l => simp only [hl] at this; exact this.1
    rw [sum_sending h]
    simp only [Sight.terms, sum_sub_distrib]
    rw [sum_comm, ((shares_mask j₀ _ _).mono (by omega)).interpolate (Set.subset_univ _) big, sum_congr rfl fun s _ =>
      ((SeedEngine.Proof.levelShares _ _ _ _ _ _ _ Y.node default _ _ (shared_folded j₀ fine.ok.rings ok.twice _ _)).1 _ _ _ s).interpolate (Set.subset_univ _) big]
    simp only [folded_empty, mask_empty, maskAt, dif_pos (show u.said.length - 1 < Y.deep ∧ m.val < 15 from ⟨by omega, m.2⟩), opens, levels,
      Nat.sub_add_cancel c.1]
  · have c : s ∈ Y.zone b := by
      by_contra n
      exact h (if_neg fun k => n k.2)
    rw [sum_sending h]
    refine ((((shared_folded j₀ fine.ok.rings ok.twice _ _ s).1 0).mono (by omega)).interpolate (Set.subset_univ _) big).trans ?_
    simp only [folded_empty, opens, levels, if_pos c]

theorem tallied : Tallied Y C U := by
  rintro ⟨⟨ε, fine⟩, ok, -⟩ G b u
  obtain ⟨j₀, -⟩ := card_pos.1 (show 0 < #(X.crew b) by have := wide fine.ok fine.card (b := b); omega)
  obtain ⟨d, hd, sh⟩ := tested_shared (u := u) (G := G) (b := b) j₀ fine.ok fine.card ok
  rw [tested_empty] at sh
  have := (RobustTools.Proof.entryForm_of RobustTools.Proof.wordForm _ _ _ _ _ Y.slotsΛ p.f d default C _ U ∅ (fun i => update (G.offer.blinds i) U 0) _ _
    (only (holding p.f C)ᶜ (G.known.tally u.last))).2 hd sh
  refine ⟨fun i => (sum_congr (by congr!) fun _ _ => rfl).trans (this.1 fine.sub i), this.2 ▸ Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)⟩

end RobustTables.Run

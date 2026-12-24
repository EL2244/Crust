import LargeRobust.Proof.Wire.Board.Defs
import SeedEngine.Proof.CheckVerdict

/-! # Pads that are put right, and sums of terms -/
noncomputable section
namespace LargeRobust.Wire.Board
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped ENNReal
open LargeTables (Profile Listing)
variable {p : Profile} {W : Wires p} [Fintype W.E] {R : Rings W} {C C' : Finset p.Party} {u : Use} {v : View W} {S : Finset p.Party} {d : p.Party → p.Party → W.E}

theorem signed_add {A : Type} [AddCommGroup A] (j i : p.Party) (a b : A) : signed j i (a + b) = signed j i a + signed j i b := by unfold signed; split_ifs <;> abel
theorem signed_swap {A : Type} [AddCommGroup A] {j i : p.Party} (h : i ≠ j) (a : A) : signed i j a = -signed j i a := by
  unfold signed; rcases h.lt_or_gt with c | c <;> simp [c, c.not_gt]
theorem signed_two (j i : p.Party) (a : p.Party → W.E) (l) : signed j i (signed j i a l) = a l := by unfold signed; split_ifs <;> simp
variable (C u v) in
def padL (j : p.Party) : Pads W →+ (p.Party → W.E) := .mk' (fun π => padded C u v π 0 j) fun π κ => by
  funext l; simp only [padded, Pi.add_apply, Pi.zero_apply, signed_add, sum_add_distrib]; split_ifs <;> simp
theorem padL_apply (j π) : padL C u v j π = padded C u v π 0 j := rfl
theorem mask_pad (j π) : mask u v (padL C u v j π) = padL C u v j π := by funext l; simp only [mask, padL_apply, padded]; split_ifs <;> rfl
theorem mask_sub (a b : p.Party → W.E) : mask u v (a - b) = mask u v a - mask u v b := by funext l; simp only [mask, Pi.sub_apply]; split_ifs <;> simp
theorem mask_add (a b : p.Party → W.E) : mask u v (a + b) = mask u v a + mask u v b := by funext l; simp only [mask, Pi.add_apply]; split_ifs <;> simp
theorem mask_mask (a : p.Party → W.E) : mask u v (mask u v a) = mask u v a := by funext l; simp only [mask]; split_ifs <;> simp
theorem mask_sum (T : Finset p.Party) (a : p.Party → p.Party → W.E) : mask u v (∑ i ∈ T, a i) = ∑ i ∈ T, mask u v (a i) := by
  funext l; simp only [mask, Finset.sum_apply]; split_ifs <;> simp
theorem mask_tm (b k N x j) : mask u v (tm R C C' b k N v x u j) = tm R C C' b k N v x u j := by funext l; simp only [mask, tm, term]; split_ifs <;> rfl
theorem sum_pad (π : Pads W) : ∑ j ∈ hon C v, padL C u v j π = 0 := by
  funext l
  simp only [Finset.sum_apply, padL_apply, padded, Pi.zero_apply, zero_add]
  split_ifs
  swap; · simp
  rw [sum_sigma']
  refine sum_involution (fun x _ => ⟨x.2, x.1⟩) (fun x hx => ?_) (fun x hx _ e => ?_) (fun x hx => ?_) fun _ _ => rfl
  · rw [signed_swap (ne_of_mem_erase (mem_sigma.1 hx).2), Sym2.eq_swap (a := x.2), add_neg_cancel]
  · exact ne_of_mem_erase (mem_sigma.1 hx).2 (congrArg Sigma.fst e)
  · exact mem_sigma.2 ⟨mem_of_mem_erase (mem_sigma.1 hx).2, mem_erase.2 ⟨(ne_of_mem_erase (mem_sigma.1 hx).2).symm, (mem_sigma.1 hx).1⟩⟩
theorem adj_congr {d'} (h : ∀ j ∈ S, d j = d' j) : adj C u v S d = adj C u v S d' := by
  funext π z; unfold adj; congr 1; exact sum_congr rfl fun j hj => by rw [h j hj]
theorem adj_empty : adj C u v ∅ d = id := by funext π z; simp [adj]
theorem adj_add {d'} {π κ : Pads W} (h : ∀ j ∈ S, d' j = d j + padL C u v j κ) : adj C u v S d' (π + κ) = adj C u v S d π + κ := by
  funext z; unfold adj
  rw [Pi.add_apply, Pi.add_apply, add_right_comm]
  congr 1; congr 1
  exact sum_congr rfl fun j hj => by rw [h j hj, ← padL_apply, ← padL_apply, map_add, add_sub_add_right_eq_sub]
/-- The messages of S exceed their terms by d. -/
structure Gap (C : Finset p.Party) (u : Use) (v : View W) (S : Finset p.Party) (d : p.Party → p.Party → W.E) : Prop where
  (sub : S ⊆ hon C v) (masked : ∀ j ∈ S, mask u v (d j) = d j) (sum : hon C v ⊆ S → ∑ j ∈ S, d j = 0)
theorem adj_spec (h : Gap C u v S d) (π : Pads W) {j} (hj : j ∈ S) : padL C u v j (adj C u v S d π) = d j := by
  obtain ⟨o, ho, hm⟩ : ∃ o, (hon C v \ S).min.or (hon C v).min = some o ∧ o ∈ hon C v ∧ (o ∈ S → hon C v ⊆ S) := by
    rcases (hon C v \ S).eq_empty_or_nonempty with e | e
    · obtain ⟨o, ho⟩ := min_of_nonempty ⟨j, h.sub hj⟩
      exact ⟨o, by rw [e, ho]; rfl, mem_of_min ho, fun _ => sdiff_eq_empty_iff_subset.1 e⟩
    · obtain ⟨o, ho⟩ := min_of_nonempty e
      exact ⟨o, by rw [ho]; rfl, (mem_sdiff.1 (mem_of_min ho)).1, fun z => ((mem_sdiff.1 (mem_of_min ho)).2 z).elim⟩
  have other (k) (hk : k ∈ S) (ne : k ≠ o) : padL C u v k (adj C u v S d π) = d k := by
    have e (i) (hi : i ∈ (hon C v).erase k) : adj C u v S d π s(k, i) = π s(k, i) + if i = o then signed k o (d k - padL C u v k π) else 0 := by
      unfold adj; congr 1
      rw [sum_eq_single k, sum_eq_single o]
      · by_cases c : i = o
        · simp [c, ho, padL_apply]
        · rw [if_neg c, if_neg]; rintro ⟨-, z⟩
          rcases Sym2.eq_iff.1 z with z | z; exacts [c z.2, ne z.1]
      · exact fun b _ nb => if_neg fun z => nb (Option.some.inj (z.1.symm.trans ho))
      · exact fun z => (z (mem_erase.2 ⟨ne.symm, hm.1⟩)).elim
      · refine fun b _ nb => sum_eq_zero fun i' _ => if_neg fun z => ?_
        obtain rfl := Option.some.inj (z.1.symm.trans ho)
        rcases Sym2.eq_iff.1 z.2 with z | z; exacts [nb z.1.symm, ne z.1]
      · exact fun z => (z hk).elim
    funext l
    have m := congrFun (h.masked k hk) l
    rw [padL_apply, padded]
    rw [mask] at m
    split_ifs at m ⊢ with c
    swap; · exact m
    rw [Pi.zero_apply, zero_add, sum_congr rfl fun i hi => by rw [e i hi, Pi.add_apply, signed_add], sum_add_distrib,
      sum_eq_single (f := fun x => signed k x ((if x = o then signed k o (d k - padL C u v k π) else 0) l)) o]
    · rw [if_pos rfl, signed_two, Pi.sub_apply, padL_apply, padded, if_pos c]; simp
    · intro i _ ni; simp [ni, signed]
    · exact fun z => (z (mem_erase.2 ⟨ne.symm, hm.1⟩)).elim
  by_cases c : j = o
  swap; · exact other j hj c
  subst c
  have eS : S = hon C v := h.sub.antisymm (hm.2 hj)
  have a := sum_pad (C := C) (u := u) (v := v) (adj C u v S d π)
  have b := h.sum (hm.2 hj)
  rw [← eS, ← add_sum_erase _ _ hj, sum_congr rfl fun k hk => other k (mem_of_mem_erase hk) (ne_of_mem_erase hk)] at a
  rw [← add_sum_erase _ _ hj] at b
  exact add_right_cancel (a.trans b.symm)
variable (C u v S) in
def gapL : Pads W →+ (p.Party → p.Party → W.E) := .mk' (fun π j => if j ∈ S then padL C u v j π else 0) fun π κ => by
  funext j; simp only [Pi.add_apply, map_add]; split_ifs <;> simp
theorem gapL_adj {S'} {d'} (h : Gap C u v S' d') (sub : S ⊆ S') (e : ∀ j ∈ S, d' j = d j) (π) : gapL C u v S (adj C u v S' d' π) = fun j => if j ∈ S then d j else 0 := by
  funext j; show (if _ then _ else _) = _
  split_ifs with c; exacts [(adj_spec h π (sub c)).trans (e j c), rfl]
theorem gapL_zero {κ} (h : gapL C u v S κ = 0) {j} (hj : j ∈ S) : padL C u v j κ = 0 := (if_pos hj).symm.trans (congrFun h j)
theorem Gap.more (h : Gap C u v S d) {j} (hj : j ∈ hon C v) (open' : ¬ (hon C v).erase j ⊆ S) {m} (hm : mask u v m = m) : Gap C u v (insert j S) (update d j m) :=
  ⟨insert_subset hj h.sub, fun i hi => by
    by_cases c : i = j
    · subst c; rwa [update_self]
    · rw [update_of_ne c]; exact h.masked i ((mem_insert.1 hi).resolve_left c),
    fun z => (open' fun i hi => (mem_insert.1 (z (mem_of_mem_erase hi))).resolve_left (ne_of_mem_erase hi)).elim⟩
theorem Gap.last (h : Gap C u v S d) {j} (hj : j ∈ hon C v) (new : j ∉ S) : Gap C u v (insert j S) (update d j (-∑ i ∈ S, d i)) :=
  ⟨insert_subset hj h.sub, fun i hi => by
    by_cases c : i = j
    · subst c; rw [update_self, ← zero_sub, mask_sub, mask_sum, sum_congr rfl h.masked]; congr 1; funext l; simp [mask]
    · rw [update_of_ne c]; exact h.masked i ((mem_insert.1 hi).resolve_left c),
    fun _ => by rw [sum_insert new, update_self, sum_congr rfl fun i hi => update_of_ne (by rintro rfl; exact new hi) _ d, neg_add_cancel]⟩
theorem law_more (h : Gap C u v S d) {j} (hj : j ∈ hon C v) (new : j ∉ S) (open' : ¬ (hon C v).erase j ⊆ S) {t} (ht : mask u v t = t) (φ : Pads W → ℝ≥0∞) :
    mean (unif (Pads W)) (fun π => φ (adj C u v S d π)) =
      mean (unif (p.Party → W.E)) fun y => mean (unif (Pads W)) fun π => φ (adj C u v (insert j S) (update d j (mask u v y - t)) π) := by
  rw [← mean_unif_prod (g := fun y : (p.Party → W.E) × Pads W => φ (adj C u v (insert j S) (update d j (mask u v y.1 - t)) y.2))]
  refine fibre_law (gapL C u v S) _ (gapL_adj h Subset.rfl fun _ _ => rfl) (fun y => gapL_adj (h.more hj open' (by rw [mask_sub, mask_mask, ht])) (subset_insert ..)
    (fun i hi => update_of_ne (by rintro rfl; exact new hi) ..) _) (fun κ e => ⟨.addRight κ, fun π => adj_add (κ := κ) fun i hi => by rw [gapL_zero e hi, add_zero]⟩)
    (fun κ e => ⟨.addRight (padL C u v j κ, κ), fun y => adj_add (κ := κ) fun i hi => ?_⟩) φ
  by_cases c : i = j
  · subst c; simp only [update_self, Equiv.coe_addRight, Prod.fst_add, mask_add, mask_pad]; abel
  · rw [update_of_ne c, update_of_ne c, gapL_zero e ((mem_insert.1 hi).resolve_left c), add_zero]
theorem law_last (h : Gap C u v S d) {j} (hj : j ∈ hon C v) (new : j ∉ S) (full : (hon C v).erase j ⊆ S) (φ : Pads W → ℝ≥0∞) :
    mean (unif (Pads W)) (fun π => φ (adj C u v S d π)) = mean (unif (Pads W)) fun π => φ (adj C u v (insert j S) (update d j (-∑ i ∈ S, d i)) π) := by
  refine fibre_law (gapL C u v S) _ (gapL_adj h Subset.rfl fun _ _ => rfl) (gapL_adj (h.last hj new) (subset_insert ..)
    fun i hi => update_of_ne (by rintro rfl; exact new hi) ..) (fun κ e => ⟨.addRight κ, fun π => adj_add (κ := κ) fun i hi => by rw [gapL_zero e hi, add_zero]⟩)
    (fun κ e => ⟨.addRight κ, fun y => adj_add (κ := κ) fun i hi => ?_⟩) φ
  by_cases c : i = j
  · subst c
    have := sum_pad (C := C) (u := u) (v := v) κ
    rw [← add_sum_erase _ _ hj, sum_eq_zero fun k hk => gapL_zero e (full hk), add_zero] at this
    rw [this, add_zero]
  · rw [gapL_zero e ((mem_insert.1 hi).resolve_left c), add_zero]

end LargeRobust.Wire.Board

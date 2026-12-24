import Refine.MoulinMajority.Proof.Select.CoverMath
/-! # The scans of the search -/
namespace Refine.Moulin.Plan
open Rust moulin_core moulin_majority
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset
variable {a : Std.Array U128 129#usize}

theorem cast_party (s : U8) : (UScalar.cast .Usize s).val = s.val := by simp
theorem nb_at (a : Std.Array U128 129#usize) (s : U8) (h : s.val ≤ 128) :
    Array.index_usize a (UScalar.cast .Usize s) ⦃ x => bits x = nb a s.val ⦄ := by
  have hl : a.val.length = 129 := a.property
  refine spec_mono (Array.index_usize_spec a _ (by rw [cast_party]; simp; omega)) fun x hx => ?_
  rw [hx, nb, getElem!_pos a.val s.val (by omega)]; simp only [cast_party]
theorem nb_add (a : Std.Array U128 129#usize) (s : U8) (x : U128) (h : s.val ≤ 128) :
    Array.update a (UScalar.cast .Usize s) x ⦃ r => ∀ u, nb r u = if u = s.val then bits x else nb a u ⦄ := by
  have hl : a.val.length = 129 := a.property
  refine spec_mono (Array.update_spec a _ x (by rw [cast_party]; simp; omega)) fun r hr u => ?_
  subst hr
  simp only [nb, Std.Array.set, cast_party]
  split_ifs with e
  · subst e; simp [getElem!_pos, hl, show s.val < 129 by omega]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
theorem party_of {b : U128} {s : ℕ} (h : s ∈ bits b) : 1 ≤ s ∧ s ≤ 128 := mem_Icc.1 (bits_subset b h)
theorem bits_ne {b : U128} (h : (b != 0#u128) = true) : bits b ≠ ∅ := fun e => by simp [bits_eq_empty.1 e] at h
theorem bits_nil {b : U128} (h : ¬ (b != 0#u128) = true) : bits b = ∅ := bits_eq_empty.2 (by simpa only [bne_iff_ne, ne_eq, not_not] using h)
attribute [local irreducible] bits nb

theorem partners_of_spec (l : Slice (U8 × U8)) (h : Plain 128 l.val) : select.partners_of l ⦃ a => Partners l.val a ⦄ := by
  unfold select.partners_of select.partners_of_loop
  refine span_loop _ (fun i a => Partners (l.val.take i) a) _ _ _ _ (by simp) ?_ ?_ ?_
  · intro u w
    have : nb (Std.Array.repeat 129#usize 0#u128) u = ∅ := by
      unfold nb; rw [bits_eq_empty, List.getElem!_eq_getElem?_getD]
      simp only [Std.Array.repeat_val, List.getElem?_replicate]; split_ifs <;> rfl
    simp [this]
  · intro k it it' a _ hk e I
    simp only [select.partners_of_loop.body, e, bind_tc_ok, lift]
    have hk' : k.val < l.val.length := by simpa using hk
    step as ⟨u, w, ep⟩
    step as ⟨u', w', again⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ep.trans again.symm)
    clear again
    have hp := h _ (List.getElem_mem hk')
    rw [← ep] at hp; dsimp only at hp
    step as ⟨i, hi⟩
    step with nb_at as ⟨x, hx⟩
    step with nb_add as ⟨a1, h1⟩
    step as ⟨j, hj⟩
    step with nb_at as ⟨y, hy⟩
    step with nb_add as ⟨a2, h2⟩
    intro p q
    rw [List.take_succ_eq_append_getElem hk', ← ep]
    simp only [h2, h1, bits_or, hx, hy, hi, hj, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left,
      ← I p q]
    split_ifs <;> simp_all <;> grind
  · intro it a e I
    simp only [select.partners_of_loop.body, e, bind_tc_ok]
    simpa using I

theorem scanned_spec (hs : Simple a) (R C : U128) (hd : Disjoint (bits R) (bits C)) :
    select.scanned a R C ⦃ R' C' => Below a (bits R) (bits C) (bits R') (bits C') ∧
      (∀ m, Reach a (bits R) (bits C) m → Reach a (bits R') (bits C') m) ∧
      (R' = R → ∀ u ∈ bits R, 2 ≤ #(nb a u ∩ bits R)) ⦄ := by
  unfold select.scanned select.scanned_loop
  refine loop.spec_decr_nat (fun x => #(bits x.2.2)) (fun x => Below a (bits R) (bits C) (bits x.1) (bits x.2.1) ∧
    (∀ m, Reach a (bits R) (bits C) m → Reach a (bits x.1) (bits x.2.1) m) ∧
    (x.1 = R → ∀ u ∈ bits R, u ∉ bits x.2.2 → 2 ≤ #(nb a u ∩ bits R))) _ _ _ ?_
    (by dsimp only; exact ⟨.refl hd, fun _ h => h, fun _ u h h' => (h' h).elim⟩)
  rintro ⟨R', C', next⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  simp only [select.scanned_loop.body, bind_tc_ok, lift]
  split
  · rename_i hne
    step as ⟨s, hs'⟩
    obtain ⟨hm, -⟩ := hs'.resolve_left fun x => bits_ne hne x.1
    have := party_of hm
    rw [bits_and, mem_inter] at hm
    step as ⟨i, hi⟩
    step with nb_at as ⟨x, hx⟩
    step as ⟨c, hc⟩
    have lt : #(bits (next &&& ~~~i)) < #(bits next) := by
      rw [bits_and_not, hi]; exact card_lt_card (sdiff_ssubset (by simpa using hm.1) (by simp))
    rw [bits_and, hx] at hc
    split
    · step as ⟨j, hj⟩
      simp only [↓bits_and_not, bits_or, bits_and, hx, hj] at lt ⊢
      refine ⟨h1.trans (below_around hs h1.apart), fun m x => reach_low hm.2 (by scalar_tac) (h2 m x), fun e => ?_, lt⟩
      have := h1.rest hm.2
      rw [← e] at this; simp [hj] at this
    · refine (spec_ok _).2 ⟨h1, h2, fun e u hu hn => ?_, lt⟩
      dsimp only at e hn; subst e
      by_cases x : u = s.val
      · subst x; scalar_tac
      · rw [bits_and_not, hi] at hn; exact h3 rfl u hu (by simpa [x] using hn)
  · rename_i hne
    refine (spec_ok _).2 ⟨h1, h2, fun e u hu => h3 e u hu fun hn => ?_⟩
    have := bits_nil hne
    rw [bits_and, e] at this
    exact notMem_empty u (this ▸ mem_inter.2 ⟨hn, hu⟩)

theorem reduced_spec (hs : Simple a) (R C : U128) (hd : Disjoint (bits R) (bits C)) :
    select.reduced a R C ⦃ R' C' => Below a (bits R) (bits C) (bits R') (bits C') ∧
      (∀ m, Reach a (bits R) (bits C) m → Reach a (bits R') (bits C') m) ∧ ∀ u ∈ bits R', 2 ≤ #(nb a u ∩ bits R') ⦄ := by
  unfold select.reduced select.reduced_loop
  refine loop.spec_decr_nat (fun x => #(bits x.1)) (fun x => Below a (bits R) (bits C) (bits x.1) (bits x.2) ∧
    (∀ m, Reach a (bits R) (bits C) m → Reach a (bits x.1) (bits x.2) m)) _ _ _ ?_ (by dsimp only; exact ⟨.refl hd, fun _ h => h⟩)
  rintro ⟨R', C'⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  simp only [select.reduced_loop.body]
  step with scanned_spec hs R' C' h1.apart as ⟨R2, C2, g1, g2, g3⟩
  split
  · rename_i e
    exact (spec_ok _).2 ⟨h1, h2, g3 e⟩
  · rename_i e
    exact (spec_ok _).2 ⟨h1.trans g1, fun m x => g2 m (h2 m x),
      card_lt_card (g1.rest.ssubset_of_ne fun x => e (bits_injective x))⟩

theorem greedy_spec (hs : Simple a) (R : U128) :
    select.greedy_matching a R ⦃ g => g.val ≤ 128 ∧ (∀ W, Covers a (bits R) W → g.val ≤ #W) ∧
      (g.val = 0 → ∀ u ∈ bits R, nb a u ∩ bits R = ∅) ⦄ := by
  unfold select.greedy_matching select.greedy_matching_loop
  refine loop.spec_decr_nat (fun x => #(bits x.1)) (fun x => bits x.1 ⊆ bits R ∧ x.2.val + #(bits x.1) ≤ 128 ∧
    (∀ W, Covers a (bits R) W → x.2.val ≤ #(W \ bits x.1)) ∧
    (x.2.val = 0 → ∀ u ∈ bits R, ∀ w ∈ nb a u ∩ bits R, u ∈ bits x.1 ∧ w ∈ bits x.1)) _ _ _ ?_
    (by dsimp only; exact ⟨subset_rfl, by simpa using card_bits R, by simp, fun _ u hu w hw => ⟨hu, (mem_inter.1 hw).2⟩⟩)
  rintro ⟨free, size⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  simp only [select.greedy_matching_loop.body, bind_tc_ok, lift]
  split
  · rename_i hne
    step as ⟨s, hs'⟩
    obtain ⟨hm, -⟩ := hs'.resolve_left fun x => bits_ne hne x.1
    have := party_of hm
    step as ⟨i, hi⟩
    step with nb_at as ⟨x, hx⟩
    step as ⟨p, hp⟩
    have c1 : #(bits free \ {s.val}) + 1 = #(bits free) := by rw [sdiff_singleton_eq_erase]; exact card_erase_add_one hm
    simp only [↓bits_and_not, bits_and, hx, hi] at hp
    split
    · rename_i hp0
      obtain ⟨hpm, -⟩ := hp.resolve_left fun x => by scalar_tac
      rw [mem_inter] at hpm
      have := party_of (mem_sdiff.1 hpm.2).1
      step as ⟨j, hj⟩
      step as ⟨size1, hz⟩
      have c2 : #((bits free \ {s.val}) \ {p.val}) + 1 = #(bits free \ {s.val}) := by
        rw [sdiff_singleton_eq_erase]; exact card_erase_add_one hpm.2
      simp only [bits_and_not, hi, hj]
      refine ⟨sdiff_subset.trans (sdiff_subset.trans h1), by omega, fun W hW => ?_, by omega, by omega⟩
      have pf := (mem_sdiff.1 hpm.2).1
      have sub : W \ bits free ⊆ W \ ((bits free \ {s.val}) \ {p.val}) :=
        sdiff_subset_sdiff subset_rfl (sdiff_subset.trans sdiff_subset)
      have : W \ bits free ⊂ W \ ((bits free \ {s.val}) \ {p.val}) := by
        rcases hW _ (h1 hm) _ (mem_inter.2 ⟨hpm.1, h1 pf⟩) with y | y
        · exact (ssubset_iff_of_subset sub).2 ⟨s.val, by simp [y], by simp [hm]⟩
        · exact (ssubset_iff_of_subset sub).2 ⟨p.val, by simp [y], by simp [pf]⟩
      have := card_lt_card this
      have := h3 W hW
      omega
    · rename_i hp0
      have he : nb a s.val ∩ (bits free \ {s.val}) = ∅ := by
        rcases hp with x | x
        · exact x.1
        · have := party_of (mem_sdiff.1 (mem_inter.1 x.1).2).1; exfalso; scalar_tac
      simp only [spec_ok, bits_and_not, hi]
      refine ⟨sdiff_subset.trans h1, by omega, fun W hW => (h3 W hW).trans
        (card_le_card (sdiff_subset_sdiff subset_rfl sdiff_subset)), fun z u hu w hw => ?_, by omega⟩
      obtain ⟨mu, mw⟩ := h4 z u hu w hw
      have key : ∀ v ∈ nb a s.val, v ∉ bits free := fun v h1 h2 => notMem_empty v (he ▸ mem_inter.2 ⟨h1, mem_sdiff.2
        ⟨h2, fun e => hs.loopless s.val (mem_singleton.1 e ▸ h1)⟩⟩)
      have huw := (mem_inter.1 hw).1
      exact ⟨mem_sdiff.2 ⟨mu, fun e => key w (mem_singleton.1 e ▸ huw) mw⟩,
        mem_sdiff.2 ⟨mw, fun e => key u (mem_singleton.1 e ▸ hs.symm u w huw) mu⟩⟩
  · rename_i hne
    have e := bits_nil hne
    simp only [e, sdiff_empty, notMem_empty, and_self, imp_false] at h2 h3 h4
    exact (spec_ok _).2 ⟨by omega, h3, fun z u hu => eq_empty_of_forall_notMem (h4 z u hu)⟩

theorem busiest_spec (R : U128) : select.busiest a R ⦃ s => s.val ≤ 128 ∧ (s.val ∈ bits R ∨ bits R = ∅) ∧
    (∀ u ∈ bits R, #(nb a u ∩ bits R) ≤ #(nb a s.val ∩ bits R)) ∧
    ∀ u ∈ bits R, u < s.val → #(nb a u ∩ bits R) < #(nb a s.val ∩ bits R) ⦄ := by
  unfold select.busiest select.busiest_loop
  step as ⟨s0, h0⟩
  refine loop.spec_decr_nat (fun x => #(bits x.1)) (fun x => bits x.1 ⊆ bits R ∧ x.2.1.val ≤ 128 ∧
    (x.2.1.val ∈ bits R ∨ bits R = ∅) ∧ x.2.2.val ≤ #(nb a x.2.1.val ∩ bits R) ∧
    (∀ u ∈ bits R, u ∉ bits x.1 → #(nb a u ∩ bits R) ≤ x.2.2.val) ∧
    ∀ u ∈ bits R, u < x.2.1.val → #(nb a u ∩ bits R) < x.2.2.val) _ _ _ ?_
    (by dsimp only; exact ⟨subset_rfl, h0.elim (by omega) fun x => (party_of x.1).2, h0.symm.imp (·.1) (·.1), by simp,
      fun u h h' => (h' h).elim, fun u h h' => h0.elim (by omega) fun x => absurd (x.2 u h) (by omega)⟩)
  rintro ⟨left, most, top⟩ ⟨h1, h2, h3, h4, h5, h6⟩
  dsimp only at h1 h2 h3 h4 h5 h6
  simp only [select.busiest_loop.body, bind_tc_ok, lift]
  split
  · rename_i hne
    step as ⟨s, hs'⟩
    obtain ⟨hm, hlo⟩ := hs'.resolve_left fun x => bits_ne hne x.1
    have := party_of hm
    step as ⟨i, hi⟩
    step with nb_at as ⟨x, hx⟩
    step as ⟨d, hd⟩
    have c1 : #(bits left \ {s.val}) + 1 = #(bits left) := by rw [sdiff_singleton_eq_erase]; exact card_erase_add_one hm
    rw [bits_and, hx] at hd
    have key : ∀ u ∈ bits R, u ∉ bits left \ {s.val} → #(nb a u ∩ bits R) ≤ max d.val top.val := fun u hu hn => by
      by_cases x : u = s.val
      · subst x; omega
      · have := h5 u hu (by simpa [x] using hn); omega
    split <;> simp only [spec_ok, bits_and_not, hi]
    · exact ⟨sdiff_subset.trans h1, by omega, .inl (h1 hm), by omega, fun u hu hn => by have := key u hu hn; scalar_tac,
        fun u hu lt => by have := h5 u hu fun y => absurd (hlo u y) (by omega); scalar_tac, by omega⟩
    · exact ⟨sdiff_subset.trans h1, h2, h3, h4, fun u hu hn => by have := key u hu hn; scalar_tac, h6, by omega⟩
  · rename_i hne
    exact (spec_ok _).2 ⟨h2, h3, fun u hu => (h5 u hu (by simp [bits_nil hne])).trans h4, fun u hu lt => (h6 u hu lt).trans_le h4⟩
end Refine.Moulin.Plan

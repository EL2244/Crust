import RimeCapped.Proof.BasicsGrid
import RimeCapped.Levers.Statement.Laws
import Common.Tools.Ring
/-! # Indices of points on two coarse grids, and sets of places -/
noncomputable section
namespace RimeCapped.Levers
open Classical Finset Function Real Common MeasureTheory
open scoped ENNReal

/-! ## Indices and points -/
namespace Row
variable {ρ : Row}
theorem byRow_scored {α : Type} {a b : α} {p : Place} (h : Scored ρ.centred p.divNat) : ρ.byRow a b p = a := if_pos h
theorem byRow_cases {α : Type} (a b : α) (p : Place) : ρ.byRow a b p = a ∨ ρ.byRow a b p = b := by
  unfold byRow; split_ifs; exacts [.inl rfl, .inr rfl]
/-- Places of one row have one value. -/
theorem byRow_congr {α : Type} (a b : α) {p p' : Place} (h : p.divNat = p'.divNat) : ρ.byRow a b p = ρ.byRow a b p' := by simp only [byRow, h]
/-- The steps to a cell divide 2 γ₂ at each place. -/
abbrev Divides (ρ : Row) : Prop := ∀ p, (ρ.Ls p : ℕ) ∣ 523776
theorem divides (h : (ρ.L : ℕ) ∣ 523776) (h0 : (ρ.L0 : ℕ) ∣ 523776) : ρ.Divides := fun p => by
  rcases byRow_cases (ρ := ρ) ρ.L ρ.L0 p with e | e <;> rw [Ls, e] <;> assumption
theorem dA_mul (h : ρ.Divides) (p : Place) : ρ.dA p * ρ.Ls p = 523776 := Nat.div_mul_cancel (h p)
theorem dA_pos (h : ρ.Divides) (p : Place) : 0 < ρ.dA p := Nat.pos_of_ne_zero fun z => by simpa [z] using dA_mul h p
theorem dB_mul (h : (ρ.L * ρ.L' : ℕ) ∣ 523776) {p : Place} (hp : Scored ρ.centred p.divNat) : ρ.dB * ρ.L' = ρ.dA p := by
  rw [dA, Ls, byRow_scored hp]
  exact Nat.div_mul_cancel ((Nat.dvd_div_iff_mul_dvd ((Dvd.intro _ rfl).trans h)).2 h)
theorem dB_pos (h : (ρ.L * ρ.L' : ℕ) ∣ 523776) : 0 < ρ.dB := by
  rw [dB, Nat.div_div_eq_div_mul]; exact Nat.div_pos (Nat.le_of_dvd (by norm_num) h) (Nat.mul_pos ρ.L.pos ρ.L'.pos)
theorem card_index : Fintype.card ρ.Index = ∏ p, (16 * ρ.Ls p : ℕ) := by simp only [Index, Fintype.card_pi, ZMod.card]
theorem card_low : Fintype.card ρ.Low = ∏ p, (ρ.Ls p : ℕ) := by simp only [Low, Fintype.card_pi, ZMod.card]
theorem point_lt (h : ρ.Divides) (k : ρ.Index) (p : Place) : ρ.dA p * (k p).val < q - 1 := by
  have := (k p).val_lt; have := dA_pos h p
  calc _ < ρ.dA p * (16 * ρ.Ls p) := by gcongr
    _ = _ := by rw [mul_left_comm, dA_mul h]; rfl
theorem val_point (h : ρ.Divides) (k : ρ.Index) (p : Place) : (point k p).val = ρ.dA p * (k p).val :=
  ZMod.val_cast_of_lt ((point_lt h k p).trans_le (Nat.sub_le _ _))
theorem onGrid_point (h : ρ.Divides) (k : ρ.Index) (p : Place) : OnGrid (ρ.dA p) (point k p) := by
  rw [OnGrid, val_point h]; exact ⟨Dvd.intro _ rfl, point_lt h k p⟩
theorem index_point (h : ρ.Divides) (k : ρ.Index) : index (point k) = k := funext fun p => by
  rw [index, val_point h, Nat.mul_div_cancel_left _ (dA_pos h p), ZMod.natCast_zmod_val]
theorem point_injective (h : ρ.Divides) : Injective (point : ρ.Index → _) := LeftInverse.injective (index_point h)
theorem point_index (h : ρ.Divides) {g : Vec 6 Fq} (hg : ∀ p, OnGrid (ρ.dA p) (g p)) : point (index g : ρ.Index) = g := funext fun p => by
  obtain ⟨⟨j, hj⟩, lt⟩ := hg p
  have : j < 16 * ρ.Ls p := lt_of_mul_lt_mul_left (a := ρ.dA p) (by rw [← hj, mul_left_comm, dA_mul h]; exact lt) (Nat.zero_le _)
  rw [point, index, hj, Nat.mul_div_cancel_left _ (dA_pos h p), ZMod.val_cast_of_lt this, ← hj, ZMod.natCast_zmod_val]
/-- A vector is the point of k if and only if it lies on the grid and has the index k. -/
theorem eq_point_iff (h : ρ.Divides) {g : Vec 6 Fq} {k : ρ.Index} : g = point k ↔ (∀ p, OnGrid (ρ.dA p) (g p)) ∧ index g = k :=
  ⟨fun e => e ▸ ⟨onGrid_point h k, index_point h k⟩, fun e => e.2 ▸ (point_index h e.1).symm⟩
theorem low_apply (k : ρ.Index) (p : Place) : low k p = ZMod.castHom (Dvd.intro_left 16 rfl) (ZMod (ρ.Ls p)) (k p) := by
  rw [low, ZMod.castHom_apply, ZMod.cast_eq_val]
theorem low_add (k k' : ρ.Index) : low (k + k') = low k + low k' := funext fun p => by simp only [low_apply, Pi.add_apply, map_add]
theorem low_sub (k k' : ρ.Index) : low (k - k') = low k - low k' := funext fun p => by simp only [low_apply, Pi.sub_apply, map_sub]
theorem low_zero : low (0 : ρ.Index) = 0 := funext fun p => by simp [low]
theorem low_sum {ι : Type} (s : Finset ι) (k : ι → ρ.Index) : low (∑ l ∈ s, k l) = ∑ l ∈ s, low (k l) := funext fun p => by
  simp only [low_apply, Finset.sum_apply, map_sum]
theorem val_pad (x : ρ.Low) (x' : Top) (p : Place) : (pad x x' p).val = (x p).val + ρ.Ls p * (x' p).val := by
  have := (x p).val_lt; have := (x' p).val_lt
  exact ZMod.val_cast_of_lt (by nlinarith)
theorem low_pad (x : ρ.Low) (x' : Top) : low (pad x x') = x := funext fun p => by rw [low, val_pad]; simp
/-- The top four bits of an index. -/
def top (k : ρ.Index) : Top := fun p => ((k p).val / ρ.Ls p : ℕ)
theorem top_pad (x : ρ.Low) (x' : Top) : top (pad x x') = x' := funext fun p => by
  rw [top, val_pad, Nat.add_mul_div_left _ _ (ρ.Ls p).pos, Nat.div_eq_of_lt (x p).val_lt]; simp
theorem pad_low_top (k : ρ.Index) : pad (low k) (top k) = k := funext fun p => by
  have : (k p).val / ρ.Ls p < 16 := Nat.div_lt_of_lt_mul ((k p).val_lt.trans_eq (mul_comm _ _))
  rw [pad, low, top, ZMod.val_natCast, ZMod.val_cast_of_lt this, Nat.mod_add_div, ZMod.natCast_zmod_val]
/-- An index is a pair of its value modulo the cells and its top four bits. -/
def padEquiv (ρ : Row) : ρ.Low × Top ≃ ρ.Index :=
  ⟨fun x => pad x.1 x.2, fun k => (low k, top k), fun x => by simp [low_pad, top_pad], pad_low_top⟩
theorem low_unif : low <$> unif ρ.Index = unif ρ.Low := by
  rw [← unif_map_equiv (padEquiv ρ), unif_prod]
  refine ext_mean fun g => ?_
  simp [padEquiv, low_pad]

/-! ## Places -/
theorem card_places (I : ρ.Places) : #I.1 = ρ.nR := by
  rw [card_eq_sum_card_fiberwise (f := fun p : Place => p.divNat) (t := univ) fun _ _ => mem_univ _, sum_congr rfl fun r _ => I.2 r, nR]
  cases ρ.centred
  · simp [Scored]
  · simp [Scored, Fin.sum_univ_six]; ring
/-- A set lies on scored rows. -/
theorem scored_of_mem (I : ρ.Places) {p : Place} (hp : p ∈ I.1) : Scored ρ.centred p.divNat := by
  by_contra c
  have := I.2 p.divNat
  rw [if_neg c, card_eq_zero, filter_eq_empty_iff] at this
  exact this hp rfl
theorem places_nonempty (h : ρ.m ≤ 256) : Nonempty ρ.Places := by
  refine ⟨⟨univ.filter fun p : Place => Scored ρ.centred p.divNat ∧ p.modNat.val < ρ.m, fun r => ?_⟩⟩
  split_ifs with c
  · refine Eq.trans ?_ (card_range ρ.m)
    refine card_bij' (fun p _ => p.modNat.val) (fun i hi => finProdFinEquiv (r, ⟨i, (mem_range.1 hi).trans_le h⟩)) (fun p hp => ?_)
      (fun i hi => ?_) (fun p hp => ?_) fun i hi => ?_
    · simp only [mem_filter, mem_univ, true_and] at hp; exact mem_range.2 hp.1.2
    · simp only [mem_filter, mem_univ, true_and, Negacyclic.modNat_pair, Negacyclic.divNat_pair, and_true]; exact ⟨c, mem_range.1 hi⟩
    · simp only [mem_filter, mem_univ, true_and] at hp
      exact (congrArg (fun a => finProdFinEquiv (a, p.modNat)) hp.2.symm).trans (finProdFinEquiv.apply_symm_apply p)
    · simp only [Negacyclic.modNat_pair]
  · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun p hp e => c (e ▸ (mem_filter.1 hp).2.1))
theorem number_lt (I : ρ.Places) {p : Place} (hp : p ∈ I.1) : number I p < ρ.nR := by
  rw [← card_places I]; exact card_lt_card (filter_ssubset.2 ⟨p, hp, lt_irrefl p⟩)
theorem number_lt_number (I : ρ.Places) {p p' : Place} (hp : p ∈ I.1) (h : p < p') : number I p < number I p' :=
  card_lt_card ⟨fun x hx => by simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans h⟩, fun c => by simpa using c (mem_filter.2 ⟨hp, h⟩)⟩
theorem number_inj (I : ρ.Places) {p p' : Place} (hp : p ∈ I.1) (hp' : p' ∈ I.1) (h : number I p = number I p') : p = p' := by
  rcases lt_trichotomy p p' with c | c | c
  exacts [absurd h (number_lt_number I hp c).ne, c, absurd h (number_lt_number I hp' c).ne']
theorem exists_number (I : ρ.Places) (i : Fin (ρ.nR)) : ∃ p ∈ I.1, number I p = i := by
  have := surj_on_of_inj_on_of_card_le (s := I.1) (t := range (ρ.nR)) (fun p _ => number I p) (fun p hp => mem_range.2 (number_lt I hp))
    (fun p p' hp hp' => number_inj I hp hp') (by simp [card_places]) i (mem_range.2 i.2)
  obtain ⟨p, hp, e⟩ := this
  exact ⟨p, hp, e.symm⟩
theorem steps_number (I : ρ.Places) (r : Vec 6 ℤ) {p : Place} (hp : p ∈ I.1) :
    steps I r ⟨number I p, number_lt I hp⟩ = (((r p + ρ.dB / 2) / ρ.dB : ℤ) : ZMod ρ.L'') := by
  refine sum_eq_single_of_mem p (by simp [hp]) fun p' hp' ne => absurd ?_ ne
  exact number_inj I (mem_filter.1 hp').1 hp (mem_filter.1 hp').2
theorem steps_congr (I : ρ.Places) {r r' : Vec 6 ℤ} (h : ∀ p ∈ I.1, r p = r' p) : steps I r = steps I r' :=
  funext fun _ => sum_congr rfl fun p hp => by rw [h p (mem_filter.1 hp).1]
end Row
end RimeCapped.Levers

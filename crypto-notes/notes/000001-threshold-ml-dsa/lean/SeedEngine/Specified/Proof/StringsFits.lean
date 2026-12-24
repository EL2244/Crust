import SeedEngine.Specified.Proof.Strings
/-! Courses that fit, and limits of reading from finite streams. -/
noncomputable section
namespace SeedEngine.Specified.Proof.Strings
open Finset Function Classical Common
open scoped ENNReal
variable {Tail V : Type} (c : Course Tail)

/-- One number for each rule, under its bound. -/
abbrev Entries := (k : Fin c.parts) → (i : Fin (c.rules k).length) → Fin ((c.rules k).get i).m

variable {c}
/-- The entries of lists of values. -/
def entries (ok : ∀ k, ∀ d ∈ c.rules k, d.Ok) (v : Fin c.parts → List ℕ) : Entries c :=
  fun k i => ⟨(v k).getD i 0 % ((c.rules k).get i).m, Nat.mod_lt _ (ok k _ (List.get_mem ..)).2.2.1⟩

theorem entries_val (ok : ∀ k, ∀ d ∈ c.rules k, d.Ok) {v} (hv : c.Allowed v) (k i) : (entries ok v k i : ℕ) = (v k).getD i 0 := by
  obtain ⟨l, h⟩ := List.forall₂_iff_get.1 (hv k)
  have b : i.val < (v k).length := l ▸ i.2
  refine Nat.mod_eq_of_lt ?_
  rw [List.getD_eq_getElem _ _ b]
  exact h i i.2 b

theorem bijOn_entries (ok : ∀ k, ∀ d ∈ c.rules k, d.Ok) (φ : Entries c ≃ V) :
    Set.BijOn (fun v => φ (entries ok v)) {v | c.Allowed v} Set.univ := by
  refine ⟨fun _ _ => trivial, fun v hv v' hv' h => funext fun k => ?_, fun x _ => ?_⟩
  · have l := (hv k).length_eq
    have l' := (hv' k).length_eq
    refine List.ext_getElem (l.symm.trans l') fun i a b => ?_
    have := congrArg (fun f : Entries c => (f k ⟨i, l ▸ a⟩ : ℕ)) (φ.injective h)
    simp only [entries_val ok hv, entries_val ok hv'] at this
    rwa [List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b] at this
  · have a : c.Allowed fun k => List.ofFn fun i => (φ.symm x k i : ℕ) := fun k =>
      List.forall₂_iff_get.2 ⟨by simp, fun i _ _ => by simp⟩
    refine ⟨_, a, φ.eq_symm_apply.1 (funext₂ fun k i => Fin.ext ?_)⟩
    rw [entries_val ok a, List.getD_eq_getElem _ _ (by simp)]
    simp

/-- A map that reads the entries one to one fits. -/
theorem fits_entries (ok : ∀ k, ∀ d ∈ c.rules k, d.Ok) (φ : Entries c ≃ V) : c.Fits fun v => φ (entries ok v) :=
  fits_of_bijOn ⟨ok, bijOn_entries ok φ⟩

/-- So does the first part of a map that reads them one to one as pairs. -/
theorem fits_entries_rest {Rest : Type} [Finite Rest] [Nonempty Rest] (ok : ∀ k, ∀ d ∈ c.rules k, d.Ok) (φ : Entries c ≃ V × Rest) :
    c.Fits fun v => (φ (entries ok v)).1 :=
  ⟨ok, Rest, ‹_›, ‹_›, fun v => (φ (entries ok v)).2, bijOn_entries ok φ⟩

/-- A map of a uniform value is uniform only if the numbers of values divide. -/
theorem dvd_of_unif {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] {f : A → B} (h : (unif A).map f = unif B) :
    Fintype.card B ∣ Fintype.card A := by
  obtain ⟨b⟩ := ‹Nonempty B›
  have e := congrArg (fun p : PMF B => (p b).toReal) h
  simp only [← mean_ind_eq ((unif A).map f), mean_map, mean_ind_toReal, unif_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast] at e
  rw [inv_eq_one_div, div_eq_div_iff (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul] at e
  exact Dvd.intro_left _ (by exact_mod_cast e)

/-- A reader that succeeds has had the bytes of all rules. -/
theorem bytes_le : ∀ {n ds w v}, readOn n ds w = some v → (ds.map Rule.bytes).sum ≤ w.length
  | _, [], _, _, _ => by simp
  | 0, _ :: _, _, _, h => by cases h
  | n + 1, d :: ds, w, v, h => by
    rw [readOn] at h
    split_ifs at h with a b
    · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
      have := bytes_le hu
      simp only [List.length_drop, List.map_cons, List.sum_cons] at this ⊢
      omega
    · have := bytes_le h
      simp only [List.length_drop] at this
      omega

/-- With no spare byte each string must be taken. -/
theorem some_le {d : Rule} (ok : d.Ok) : ∀ N n : ℕ, mean (bytes (n * d.bytes)) (fun w => ind (readOn N (.replicate n d) w ≠ none)) ≤
    ((d.m : ℝ≥0∞) / (2 ^ d.bits : ℕ)) ^ n
  | _, 0 => by simpa using mean_ind_le_one _ _
  | 0, n + 1 => by simp [List.replicate_succ, readOn]
  | N + 1, n + 1 => by
    have z : (mean (bytes (n * d.bytes)) fun w => ind (readOn N (d :: .replicate n d) w ≠ none)) = 0 :=
      (mean_ind_eq_zero _ _).2 fun w hw k => by
        obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 k
        have := bytes_le e
        have := ok.1
        simp [length_bytes hw] at *
        omega
    rw [List.replicate_succ, add_mul, one_mul, add_comm, mean_step ok N _ _ fun r => ind (r ≠ none), avg_split ok.2.2.2, z, mul_zero,
      add_zero, pow_succ, ← mul_div_assoc]
    refine ENNReal.div_le_div_right ((sum_le_card_nsmul _ _ _ fun y _ =>
      le_trans (mean_ind_mono _ fun w _ k => by simpa using k) (some_le ok N n)).trans ?_) _
    rw [card_range, nsmul_eq_mul, mul_comm]

end SeedEngine.Specified.Proof.Strings

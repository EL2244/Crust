import Sylvanite.Proof.Math.Final.UnlinkTape
import Sylvanite.Proof.Math.Final.DevCount
/-! Shuffles, and the chance that the hidden place is marked. -/
open ENNReal
namespace Sylvanite.Final.Cl
open Privacy
variable {β : Type}

theorem perm_nat {a b : List β} (h : a.Perm b) : ∃ σ : Equiv.Perm ℕ, ∀ i, a[i]? = b[σ i]? := by
  induction h with
  | nil => exact ⟨1, fun _ => rfl⟩
  | cons x _ ih =>
    obtain ⟨σ, h⟩ := ih
    exact ⟨⟨fun | 0 => 0 | i + 1 => σ i + 1, fun | 0 => 0 | i + 1 => σ.symm i + 1,
      by rintro (_ | i) <;> simp, by rintro (_ | i) <;> simp⟩, by rintro (_ | i); exacts [rfl, h i]⟩
  | swap x y l =>
    refine ⟨Equiv.swap 0 1, ?_⟩
    rintro (_ | _ | i)
    · rfl
    · rfl
    · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]; rfl
  | trans _ _ ih ih' =>
    obtain ⟨σ, h⟩ := ih; obtain ⟨τ, h'⟩ := ih'
    exact ⟨σ.trans τ, fun i => (h i).trans (h' _)⟩

theorem unif_equiv {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (e : A ≃ B) :
    (PMF.uniformOfFintype A).map e = PMF.uniformOfFintype B := by
  classical
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b)] <;> simp [Fintype.card_congr e, Equiv.eq_symm_apply, eq_comm]

theorem shuffled_congr {l l' : List ℕ} (f : ℕ → β) (h : (l.map f).Perm (l'.map f)) :
    (shuffled l).map (List.map f) = (shuffled l').map (List.map f) := by
  obtain ⟨σ, hσ⟩ := perm_nat h
  have len : l.length = l'.length := by simpa using h.length_eq
  have lt : ∀ i, i < l.length ↔ σ i < l'.length := fun i => by
    have := congrArg (· = none) (hσ i)
    simp only [List.getElem?_eq_none_iff, List.length_map, eq_iff_iff] at this
    omega
  let e : Fin l.length ≃ Fin l'.length := ⟨fun i => ⟨σ i, (lt i).1 i.2⟩,
    fun i => ⟨σ.symm i, (lt _).2 (by simp)⟩, fun i => by simp, fun i => by simp⟩
  rw [shuffled, shuffled, ← unif_equiv (Equiv.equivCongr (finCongr len) e)]
  simp only [PMF.map_comp]
  congr 1; funext φ
  simp only [Function.comp, List.map_ofFn]
  refine (List.ofFn_congr len _).trans (congrArg List.ofFn (funext fun i => ?_))
  have := hσ (φ (Fin.cast len.symm i))
  simp only [List.getElem?_map, List.getElem?_eq_getElem (φ _).2,
    List.getElem?_eq_getElem ((lt _).1 (φ _).2), Option.map_some, Option.some.injEq] at this
  exact this

variable (f : ℕ → β) (one : β) [DecidableEq β]

/-- The order of the values `f` when an unmarked place of `l` is hidden. -/
noncomputable def pattern (l : List ℕ) : PMF (List β) :=
  (shuffled (l.eraseIdx (l.findIdx (f · = one)))).map fun r => one :: r.map f

/-- The true order if the hidden place is unmarked. -/
noncomputable def patOf (l : List ℕ) (p : ℕ × List ℕ) : PMF (List β) :=
  if f p.1 = one then PMF.pure ((p.1 :: p.2).map f) else pattern f one l

theorem pick_pattern (j js) : ((pick j js).bind fun p => (patOf f one (j :: js) p).map (·, p.1)) =
    (pattern f one (j :: js)).bind fun r => (pick j js).map fun p => (r, p.1) := by
  simp only [pick, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
  conv_rhs => rw [PMF.bind_comm]
  congr; funext i
  simp only [patOf]
  have c : ∀ (p : PMF (List ℕ)) (a : List β × ℕ), (p.map fun _ => a) = PMF.pure a :=
    fun _ _ => PMF.map_const ..
  simp only [c]
  split_ifs with h
  · have m : (j :: js).findIdx (f · = one) < (j :: js).length :=
      List.findIdx_lt_length_of_exists ⟨_, List.getElem_mem i.2, by simpa using h⟩
    have e : f (j :: js)[(j :: js).findIdx (f · = one)] = one := by
      simpa using List.findIdx_getElem (w := m)
    have p := (((List.getElem_cons_eraseIdx_perm (l := j :: js) i.2).trans
      (List.getElem_cons_eraseIdx_perm m).symm).map f)
    rw [List.map_cons, List.map_cons, e, show f (j :: js)[i.1] = one from h] at p
    have := congrArg (PMF.map fun r => (one :: r, (j :: js)[i])) (shuffled_congr f p.cons_inv)
    simp only [PMF.map_comp, Function.comp_def] at this
    simp only [PMF.pure_map, pattern, PMF.bind_map, Function.comp_def, List.map_cons, h]
    exact this
  · rw [PMF.bind_const]; rfl

omit [DecidableEq β] in
theorem pick_count {j js} (nd : (j :: js).Nodup) (P : ℕ → Prop) [DecidablePred P] :
    Pr (pick j js) (P ·.1) ≤ ((j :: js).filter P).length * ((js.length + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have : ∀ l : List ℕ, Pr (pick j js) (·.1 ∈ l) ≤ l.length * ((js.length + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun l => by
    induction l with
    | nil => exact (pr_eq_zero fun _ _ => by simp).le.trans zero_le
    | cons a l ih =>
      simp only [List.mem_cons]
      refine (Pr_or ..).trans ((add_le_add (pick_le nd a) ih).trans (le_of_eq ?_))
      simp only [List.length_cons]; push_cast; ring
  refine (Pr_mono _ fun p hp h => ?_).trans (this _)
  exact List.mem_filter.2 ⟨(pick_perm hp).subset (by simp), by simpa using h⟩

omit [DecidableEq β] in
theorem card_le_countP (l : List β) (p : β → Bool) :
    ((Finset.range l.length).filter fun j => l[j]?.any p).card ≤ l.countP p := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert,
      List.countP_append, Finset.filter_congr (q := fun j => l[j]?.any p)
        fun j hj => by rw [List.getElem?_append_left (Finset.mem_range.1 hj)]]
    split_ifs with c
    · have : p a := by simpa using c
      exact (Finset.card_insert_le ..).trans (by simp [this, ih])
    · exact ih.trans (Nat.le_add_right ..)

omit [DecidableEq β] in
/-- Each entry of `l` has `n` places, so distinct places at entries with `p` number at most `n` times those
entries. -/
theorem places_le {n} (hn : 0 < n) {c : List ℕ} (nd : c.Nodup) (l : List β) (p : β → Bool)
    (h : ∀ i ∈ c, ∃ a, l[i / n]? = some a ∧ p a) : c.length ≤ l.countP p * n := by
  classical
  rw [← List.toFinset_card_of_nodup nd, mul_comm]
  refine (Finset.card_le_mul_card_image (f := (· / n)) _ n fun b _ => ?_).trans
    (Nat.mul_le_mul_left _ ((Finset.card_le_card fun j hj => ?_).trans (card_le_countP l p)))
  · refine (Finset.card_le_card (t := Finset.Ico (b * n) (b * n + n)) fun i hi => ?_).trans (by simp)
    obtain rfl := (Finset.mem_filter.1 hi).2
    have := Nat.div_add_mod' i n
    have := Nat.mod_lt i hn
    exact Finset.mem_Ico.2 (by omega)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨a, e, x⟩ := h i (List.mem_toFinset.1 hi)
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.1 e).1, by simp [e, x]⟩

/-- A coin that is true with probability `min 1 r`. -/
noncomputable def flip (r : ℝ≥0∞) : PMF Bool :=
  PMF.ofFintype (fun b => if b then min 1 r else 1 - min 1 r) (by simp)

theorem pr_flip (r : ℝ≥0∞) : Pr (flip r) (· = true) = min 1 r := by rw [pr_true_eq]; rfl

end Sylvanite.Final.Cl

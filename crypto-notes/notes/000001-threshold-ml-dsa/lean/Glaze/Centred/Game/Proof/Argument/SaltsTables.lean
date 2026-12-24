import Glaze.Centred.Game.Proof.Argument.Pens
import Glaze.Finer.Game.Proof.Argument.Tape
-- A copy of `Glaze.Game.Proof.Argument.SaltsTables` for lists of rows, files and three widths.
/-! # Salted leaves that are hidden: the tables of the argument and of world one -/
noncomputable section
namespace Glaze.Game.Argument.Salted
open Common hiding Vec
open Function Classical
open scoped ENNReal
variable {Γ : Setting} {α : Type}

/-- The place of a salt: a position of a block, or an attempt in it. -/
abbrev Lab (Γ : Setting) := Name Γ × (Fin 8192 ⊕ ℕ)
def Lab.pool (c : Lab Γ) : B32 × Party Γ.ρ := (c.1.1, c.1.2.1)
def salted : Ora₃ Γ → Option (Lab Γ × B24)
  | .leaf b p _ s => some ((b, .inl p), s) | .entries b k _ s => some ((b, .inr k), s) | _ => none
def Small (Γ : Setting) : Set (Lab Γ) := {c | c.1.2.2 < 2 ^ 16 ∧ ∀ k, c.2 = .inr k → k < 2 ^ 16}
theorem small_finite (Γ : Setting) : (Small Γ).Finite := by
  refine ((Set.finite_univ.prod (Set.finite_univ.prod (Set.finite_lt_nat (2 ^ 16)))).prod
    ((Set.finite_range Sum.inl).union ((Set.finite_lt_nat (2 ^ 16)).image Sum.inr))).subset ?_
  rintro ⟨⟨a, i, b⟩, p | k⟩ h
  · exact ⟨⟨trivial, trivial, h.1⟩, .inl ⟨p, rfl⟩⟩
  · exact ⟨⟨trivial, trivial, h.1⟩, .inr ⟨k, h.2 k rfl, rfl⟩⟩
/-- One salt for each place. -/
def salts (Γ : Setting) : PMF (Lab Γ → B24) := tape B24 (small_finite Γ)
theorem salts_point {c : Lab Γ} (h : c ∈ Small Γ) (s : B24) : mean (salts Γ) (fun σ => ind (σ c = s)) = 2⁻¹ ^ 192 := by
  have : Fintype.card B24 = 256 ^ 24 := by simp [B24]
  rw [salts, tape_point _ h, this, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul, ENNReal.inv_pow]
theorem not_challenge {z : Ora₃ Γ} {y} (h : salted z = some y) : ¬ IsChallenge z := by cases z <;> simp_all [salted, IsChallenge]
/-- The hidden leaves: point and digest for each salt. -/
abbrev Cells (Γ : Setting) := Lab Γ → Option (B24 → Σ z : Ora₃ Γ, z.Ans)
/-- The table of the argument holds the hidden leaves at the salts `σ`, and else the values of the book and of the challenges. -/
structure Tabs (H : Cells Γ) (σ : Lab Γ → B24) (T : Table₃ Γ) (u : Book Γ × Table₃ Γ) : Prop where
  clean : ¬ u.1.overLeaf
  named : ∀ c f, H c = some f → ∀ s, salted (f s).1 = some (c, s)
  hid : ∀ c f, H c = some f → T (f (σ c)).1 = some (f (σ c)).2 ∧ u.1.table (f (σ c)).1 = none
  rest : ∀ z, (∀ c f, H c = some f → (f (σ c)).1 ≠ z) → T z = if IsChallenge z then u.2 z else u.1.table z
  lawful : ∀ z v, u.2 z = some v → v ∈ z.law.support
variable {H : Cells Γ} {σ σ' : Lab Γ → B24} {T : Table₃ Γ} {u : Book Γ × Table₃ Γ}

theorem tied_ro {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {z : Z} {T T' : Tab V} (e : T z = T' z) :
    Tied (fun r r' => ∃ v, r = (v, update T z (some v)) ∧ r' = (v, update T' z (some v)) ∧ (T' z = some v ∨ v ∈ (ν z).support))
      (ro ν z T) (ro ν z T') := by
  rcases h : T z with _ | v
  · rw [ro_none ν h, ro_none ν (e ▸ h)]
    refine Coupled.of_joint ((ν z).map fun v => ((v, update T z (some v)), (v, update T' z (some v)))) (PMF.map_comp ..) (PMF.map_comp ..)
      fun c hc => ?_
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hc
    exact ⟨v, rfl, rfl, .inr hv⟩
  · rw [ro_some ν h, ro_some ν (e ▸ h)]
    exact Coupled.pure ⟨v, by rw [← h, update_eq_self], by rw [← h, e, update_eq_self], .inl (e ▸ h)⟩
namespace Tabs
theorem congr (t : Tabs H σ T u) (e : ∀ c, H c ≠ none → σ c = σ' c) : Tabs H σ' T u :=
  have e' (c f) (h : H c = some f) : σ c = σ' c := e c (by simp [h])
  ⟨t.clean, t.named, fun c f h => e' c f h ▸ t.hid c f h, fun z h => t.rest z fun c f hc => e' c f hc ▸ h c f hc, t.lawful⟩
/-- A read at a point that is not hidden. -/
theorem read (t : Tabs H σ T u) {z : Ora₃ Γ} (miss : ∀ c f, H c = some f → (f (σ c)).1 ≠ z) :
    Tied (fun r r' => r.1 = r'.1 ∧ Tabs H σ r.2 r'.2 ∧ (∀ y, y ≠ z → r'.2.1.table y = u.1.table y) ∧ (IsChallenge z → r.1 ∈ z.law.support))
      (oracle Γ z T) (pen Γ (.inl z) u) := by
  obtain ⟨k, U⟩ := u
  have e := t.rest z miss
  by_cases c : IsChallenge z
  · rw [pen_challenge c]; rw [if_pos c] at e
    refine .right ((tied_ro _ e).mono ?_)
    rintro _ _ ⟨v, rfl, rfl, hv⟩
    have hv : v ∈ z.law.support := hv.elim (t.lawful z v) id
    refine ⟨rfl, ⟨t.clean, t.named, fun c f h => ?_, fun y h => ?_, fun y w h => ?_⟩, fun _ _ => rfl, fun _ => hv⟩
    · simpa [update_of_ne (miss c f h)] using t.hid c f h
    · by_cases a : y = z
      · subst a; simp [c]
      · simpa [update_of_ne a] using t.rest y h
    · by_cases a : y = z
      · subst a; obtain rfl : v = w := by simpa using h
        exact hv
      · exact t.lawful y w (by simpa [update_of_ne a] using h)
  · rw [pen_digest c]; rw [if_neg c] at e
    refine .right ((tied_ro _ e).mono ?_)
    rintro _ _ ⟨v, rfl, rfl, hv⟩
    refine ⟨rfl, ⟨t.clean, t.named, fun c f h => ?_, fun y h => ?_, t.lawful⟩, fun _ a => update_of_ne a .., fun a => absurd a c⟩
    · simpa [update_of_ne (miss c f h)] using t.hid c f h
    · by_cases a : y = z
      · subst a; simp [c]
      · simpa [update_of_ne a] using t.rest y h
/-- A program that reads no salted leaf. -/
theorem plain {k : Table₃ Γ} {p : Code₃ Γ α} (hp : p.Calls (fun z => (salted z).isSome) 0) (t : Tabs H σ T u)
    (same : ∀ y, salted y ≠ none → u.1.table y = k y) :
    Tied (fun r r' => r.1 = r'.1 ∧ Tabs H σ r.2 r'.2 ∧ ∀ y, salted y ≠ none → r'.2.1.table y = k y)
      (lawWith (oracle Γ) p T) (lawWith (pen Γ) (reading p) u) := by
  rw [lawWith_reading]
  refine Tied.run (Inv := fun T u => Tabs H σ T u ∧ ∀ y, salted y ≠ none → u.1.table y = k y) (fun z T u o t => ?_) hp ⟨t, same⟩
  have no : salted z = none := by simpa using o
  refine (t.1.read fun c f h e => ?_).mono fun r r' c => ⟨c.1, c.2.1, fun y hy => (c.2.2.1 y fun e => hy (e ▸ no)).trans (t.2 y hy)⟩
  have := t.1.named c f h (σ c); rw [e, no] at this; cases this
theorem apart (t : Tabs H σ T u) {c c' f'} {f : B24 → Σ z : Ora₃ Γ, z.Ans} (hf : ∀ s, salted (f s).1 = some (c, s)) (h : H c' = some f') (ne : c' ≠ c) :
    (f' (σ c')).1 ≠ (f (σ c)).1 := fun e => by
  have := t.named c' f' h (σ c'); rw [e, hf] at this; exact ne (congrArg Prod.fst (Option.some.inj this)).symm
/-- A new hidden leaf. -/
theorem hide (t : Tabs H σ T u) {c} {f : B24 → Σ z : Ora₃ Γ, z.Ans} (new : H c = none) (hf : ∀ s, salted (f s).1 = some (c, s))
    (free : u.1.table (f (σ c)).1 = none) :
    T (f (σ c)).1 = none ∧ Tabs (update H c (some f)) σ (update T (f (σ c)).1 (some (f (σ c)).2)) u := by
  have old {c' f'} (h : H c' = some f') : c' ≠ c := fun e => by rw [e, new] at h; cases h
  refine ⟨by rw [t.rest _ fun c' f' h => t.apart hf h (old h), if_neg (not_challenge (hf _)), free], t.clean, fun c' f' h => ?_,
    fun c' f' h => ?_, fun z h => ?_, t.lawful⟩
  · by_cases e : c' = c
    · subst e; rw [update_self] at h; cases h; exact hf
    · rw [update_of_ne e] at h; exact t.named c' f' h
  · by_cases e : c' = c
    · subst e; rw [update_self] at h; cases h; exact ⟨update_self .., free⟩
    · rw [update_of_ne e] at h; rw [update_of_ne (t.apart hf h e)]; exact t.hid c' f' h
  · rw [update_of_ne (h c f (update_self ..)).symm]
    exact t.rest z fun c' f' h' => h c' f' (by rwa [update_of_ne (old h')])
/-- A hidden leaf is written into the book. -/
theorem «show» {k U} (t : Tabs H σ T (k, U)) {c f} (h : H c = some f) : Tabs (update H c none) σ T (k.put (f (σ c)), U) := by
  have old {c' f'} (h' : update H c none c' = some f') : c' ≠ c ∧ H c' = some f' := by
    have e : c' ≠ c := fun e => by rw [e, update_self] at h'; cases h'
    exact ⟨e, by rwa [update_of_ne e] at h'⟩
  refine ⟨fun o => o.elim t.clean fun o => o.2.2 (t.hid c f h).2, fun c' f' h' => t.named c' f' (old h').2, fun c' f' h' => ?_, fun z hz => ?_,
    t.lawful⟩
  · exact ⟨(t.hid c' f' (old h').2).1, by
      simpa [Book.put, update_of_ne (t.apart (t.named c f h) (old h').2 (old h').1)] using (t.hid c' f' (old h').2).2⟩
  · by_cases e : z = (f (σ c)).1
    · subst e; rw [if_neg (not_challenge (t.named c f h _)), (t.hid c f h).1]; simp [Book.put]
    · rw [t.rest z fun c' f' h' => ?_]
      · simp [Book.put, update_of_ne e]
      · by_cases a : c' = c
        · subst a; rw [h] at h'; cases h'; exact Ne.symm e
        · exact hz c' f' (by rwa [update_of_ne a])
end Tabs
/-- A program that reads challenges alone leaves the book as it is. -/
theorem pen_only {p : Code₃ Γ α} (hp : p.Calls (fun z => decide ¬ IsChallenge z) 0) (k : Book Γ) (U : Table₃ Γ) :
    lawWith (pen Γ) (reading p) (k, U) = (lawWith (oracle Γ) p U).map fun r => (r.1, k, r.2) := by
  rw [lawWith_reading]
  induction p generalizing U with
  | ret a => simp only [lawWith, PMF.pure_map]
  | draw l f ih => simp only [lawWith, PMF.map_bind, fun b => ih b (hp b)]
  | ask z f ih =>
    have c : IsChallenge z := by have := hp.1; by_contra c; simp [c] at this
    simp only [lawWith, pen_challenge c, PMF.bind_map, PMF.map_bind, comp_def]
    exact congrArg _ (funext fun r => ih r.1 (by simpa using hp.2 r.1) r.2)

/-! ## What is already counted -/
/-- The points of the table with a salt for a pool of `S`, each at the chance that it holds the true salt. -/
def owed (k : Table₃ Γ) (S : Set (B32 × Party Γ.ρ)) : ℝ≥0∞ :=
  ∑' y, ind (k y ≠ none ∧ ∃ c s, salted y = some (c, s) ∧ c.pool ∈ S) * 2⁻¹ ^ 192
theorem owed_le {k k' : Table₃ Γ} {S} (e : ∀ y c s, salted y = some (c, s) → c.pool ∈ S → k' y = k y) : owed k' S ≤ owed k S :=
  ENNReal.tsum_le_tsum fun y => mul_le_mul_left (ind_mono fun ⟨a, c, s, h, m⟩ => ⟨e y c s h m ▸ a, c, s, h, m⟩) _
theorem owed_read {k k' : Table₃ Γ} (S) {z} (e : ∀ y, y ≠ z → k' y = k y) :
    owed k' S ≤ owed k S + ind (∃ c s, salted z = some (c, s) ∧ c.pool ∈ S) * 2⁻¹ ^ 192 := by
  rw [← tsum_ite_eq z fun _ => ind (∃ c s, salted z = some (c, s) ∧ c.pool ∈ S) * 2⁻¹ ^ 192, owed, owed, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun y => ?_
  by_cases a : y = z
  · subst a; rw [if_pos rfl]; exact (mul_le_mul_left (ind_mono And.right) _).trans le_add_self
  · rw [e y a]; exact le_self_add
theorem owed_insert (k : Table₃ Γ) {S} {x} (h : x ∉ S) : owed k (insert x S)ᶜ + owed k {x} ≤ owed k Sᶜ := by
  rw [owed, owed, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun y => ?_
  rw [← add_mul]
  refine mul_le_mul_left ?_ _
  by_cases a : k y ≠ none ∧ ∃ c s, salted y = some (c, s) ∧ c.pool ∈ ({x} : Set _)
  · obtain ⟨a, c, s, e, m⟩ := a
    rw [ind_neg, zero_add]
    · exact ind_mono fun _ => ⟨a, c, s, e, by rwa [Set.mem_singleton_iff.1 m]⟩
    · rintro ⟨-, c', s', e', m'⟩
      rw [e] at e'; cases e'; exact m' (.inl m)
  · rw [ind_neg a, add_zero]; exact ind_mono fun ⟨a, c, s, e, m⟩ => ⟨a, c, s, e, fun b => m (.inr b)⟩
theorem owed_bound (k : Table₃ Γ) (x) :
    mean (salts Γ) (fun σ => ind (∃ y c, salted y = some (c, σ c) ∧ c.pool = x ∧ c ∈ Small Γ ∧ k y ≠ none)) ≤ owed k {x} := by
  calc _ ≤ mean (salts Γ) fun σ => ∑' y, ind (∃ c, salted y = some (c, σ c) ∧ c.pool = x ∧ c ∈ Small Γ ∧ k y ≠ none) :=
        mean_mono _ fun σ _ => by
          by_cases a : ∃ y c, salted y = some (c, σ c) ∧ c.pool = x ∧ c ∈ Small Γ ∧ k y ≠ none
          · obtain ⟨y, a⟩ := a
            exact (ind_le_one _).trans (le_trans (by exact (ind_pos a).ge) (ENNReal.le_tsum y))
          · rw [ind_neg a]; exact zero_le
    _ = ∑' y, mean (salts Γ) fun σ => ind (∃ c, salted y = some (c, σ c) ∧ c.pool = x ∧ c ∈ Small Γ ∧ k y ≠ none) := by
        simp only [mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
    _ ≤ _ := ENNReal.tsum_le_tsum fun y => by
        by_cases a : ∃ c s, salted y = some (c, s) ∧ c.pool = x ∧ c ∈ Small Γ ∧ k y ≠ none
        · obtain ⟨c, s, e, m, small, a⟩ := a
          rw [ind_pos ⟨a, c, s, e, m⟩, one_mul, ← salts_point small s]
          refine mean_ind_mono _ fun σ _ ⟨c', e', _⟩ => ?_
          rw [e] at e'; cases e'; rfl
        · exact (mean_le _ fun σ _ => (ind_neg fun ⟨c, b⟩ => a ⟨c, _, b⟩).le).trans zero_le

end Glaze.Game.Argument.Salted

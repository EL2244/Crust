import ExactSeeds.Proof.LinesRank
/-! # The checker is sound

Let `φ k` be the linear form of column `k`, over a field in which `p q` vanishes. If the walk succeeds, a vector in the span of the
rows that all columns of dealers outside a small set annihilate is zero. -/
noncomputable section
namespace ExactSeeds.Proof.Rank
open Classical Finset Submodule
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

/-- The rows stand for vectors that span `S`. -/
inductive Gen (P : ℕ → V → Prop) : List ℕ → Submodule F V → Prop
  | nil : Gen P [] ⊥
  | cons {x b xs S} : P x b → Gen P xs S → Gen P (x :: xs) ((F ∙ b) ⊔ S)
theorem Gen.mono {P P' : ℕ → V → Prop} (h : ∀ x b, P x b → P' x b) {xs : List ℕ} {S : Submodule F V} (g : Gen P xs S) :
    Gen P' xs S := by
  induction g with
  | nil => exact .nil
  | cons hx _ ih => exact .cons (h _ _ hx) ih
variable (w : ℕ) (φ : ℕ → V →ₗ[F] F)
/-- The limbs of `x` are at most `B` and hold the values of `b` on the columns from `j` on. -/
def Rep (j B x : ℕ) (b : V) : Prop := ∀ k, limb w x k ≤ B ∧ (limb w x k : F) = φ (j + k) b
/-- The same after column `j`, which vanishes on `b`. -/
def Done (j B x : ℕ) (b : V) : Prop := Rep w φ (j + 1) B x b ∧ φ j b = 0
/-- The vector `u` lies in the span of the rows, and the limbs have room for one elimination for each row. -/
def Inv (j : ℕ) (xs : List ℕ) (u : V) : Prop :=
  ∃ (B : ℕ) (S : Submodule F V), Gen (Rep w φ j B) xs S ∧ B * (2 * N) ^ xs.length < 2 ^ w ∧ u ∈ S
variable {w φ} {j B B' x t : ℕ} {b u : V} {k : List ℕ → Bool}
theorem Rep.shift (h : Rep w φ j B x b) (t : ℕ) : Rep w φ (j + t) B (x / 2 ^ (t * w)) b := fun k => by
  rw [limb_shift, add_assoc]; exact h _
theorem Rep.shift₁ (h : Rep w φ j B x b) : Rep w φ (j + 1) B (x / 2 ^ w) b := by simpa using h.shift 1
theorem Rep.le (h : Rep w φ j B x b) (hB : B ≤ B') : Rep w φ j B' x b := fun k => ⟨(h k).1.trans hB, (h k).2⟩
theorem Gen.ker {xs : List ℕ} {S : Submodule F V} (g : Gen (Done w φ j B) xs S) : S ≤ LinearMap.ker (φ j) := by
  induction g with
  | nil => exact bot_le
  | cons hx _ ih => exact sup_le ((span_singleton_le_iff_mem _ _).2 hx.2) ih
variable (hN : ((N : ℕ) : F) = 0)
include hN
theorem cast_mod (v : ℕ) : ((v % N : ℕ) : F) = v := by
  conv_rhs => rw [← Nat.mod_add_div v N]
  rw [Nat.cast_add, Nat.cast_mul, hN, zero_mul, add_zero]
theorem Rep.head (h : Rep w φ j B x b) : ((x % 2 ^ w % N : ℕ) : F) = φ j b := by
  rw [cast_mod hN, ← limb_zero]; exact (h 0).2
theorem unit_ne {v : ℕ} (h : Nat.gcd v N = 1) : (v : F) ≠ 0 := fun hv => by
  have e := congrArg (Int.cast : ℤ → F) (Nat.gcd_eq_gcd_ab v N)
  rw [h] at e
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, hv, hN, zero_mul, add_zero] at e
  simp at e
theorem sweep_sound {a piv : ℕ} {b₀ : V} (ha : a ≤ N) (ha0 : (a : F) ≠ 0) (hb : φ j b₀ = a) (hp : Rep w φ (j + 1) B piv b₀)
    (hB : 2 * N * B < 2 ^ w) {xs : List ℕ} {S : Submodule F V} (g : Gen (Rep w φ j B) xs S) :
    ∀ {acc : List ℕ} {A : Submodule F V}, Gen (Done w φ j (2 * N * B)) acc A → sweep w a piv k xs acc = true →
      ∃ out O, k out = true ∧ out.length = xs.length + acc.length ∧ Gen (Done w φ j (2 * N * B)) out O ∧
        S ⊔ A ≤ (F ∙ b₀) ⊔ O := by
  have hle : B ≤ 2 * N * B := Nat.le_mul_of_pos_left _ (by norm_num [N])
  induction g with
  | nil => intro acc A gA h; exact ⟨acc, A, h, by simp, gA, by simp⟩
  | @cons x b xs S hx _ ih =>
    intro acc A gA h
    rcases sweep_cons h with ⟨h0, h⟩ | h
    · obtain ⟨out, O, h1, h2, h3, h4⟩ := ih (.cons ⟨hx.shift₁.le hle, by rw [← hx.head hN, h0]; simp⟩ gA) h
      refine ⟨out, O, h1, by simp at h2 ⊢; omega, h3, le_trans ?_ h4⟩
      rw [sup_comm (F ∙ b) S, sup_assoc]
    · set v := x % 2 ^ w % N with hv
      have hvN : v ≤ N := (Nat.mod_lt _ (by norm_num [N])).le
      have hc : ((N - v : ℕ) : F) = -φ j b := by rw [Nat.cast_sub hvN, hN, hv, hx.head hN, zero_sub]
      have hs : (a + (N - v)) * B ≤ 2 * N * B := Nat.mul_le_mul_right _ (by omega)
      have hnew : Done w φ j (2 * N * B) (a * (x / 2 ^ w) + (N - v) * piv) ((a : F) • b - φ j b • b₀) := by
        refine ⟨fun i => ?_, by simp [hb, mul_comm]⟩
        rw [limb_comb (hs.trans_lt hB) i _ _ (fun i => (hx.shift₁ i).1) (fun i => (hp i).1)]
        refine ⟨le_trans ?_ hs, ?_⟩
        · rw [add_mul]; exact add_le_add (Nat.mul_le_mul_left _ (hx.shift₁ i).1) (Nat.mul_le_mul_left _ (hp i).1)
        · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, (hx.shift₁ i).2, (hp i).2, hc]; simp; ring
      obtain ⟨out, O, h1, h2, h3, h4⟩ := ih (.cons hnew gA) h
      refine ⟨out, O, h1, by simp at h2 ⊢; omega, h3, sup_le (sup_le ?_ (le_sup_left.trans h4)) ?_⟩
      · rw [span_singleton_le_iff_mem]
        have m1 : (a : F) • b - φ j b • b₀ ∈ (F ∙ b₀) ⊔ O :=
          h4 (mem_sup_right (mem_sup_left (mem_span_singleton_self _)))
        have m2 : φ j b • b₀ ∈ (F ∙ b₀) ⊔ O := mem_sup_left (smul_mem _ _ (mem_span_singleton_self _))
        have m3 := smul_mem _ (a : F)⁻¹ (add_mem m1 m2)
        rwa [sub_add_cancel, inv_smul_smul₀ ha0] at m3
      · exact (le_sup_right.trans le_sup_right).trans h4
theorem scan_sound (hu : φ j u = 0) {xs : List ℕ} {S : Submodule F V} (g : Gen (Rep w φ j B) xs S) :
    ∀ {acc : List ℕ} {A : Submodule F V}, Gen (Done w φ j B) acc A → B * (2 * N) ^ (xs.length + acc.length) < 2 ^ w →
      u ∈ S ⊔ A → scan w k xs acc = true → ∃ out, k out = true ∧ Inv w φ (j + 1) out u := by
  induction g with
  | nil => intro acc A gA hB hm h; exact ⟨acc, h, B, A, gA.mono fun _ _ h => h.1, by simpa using hB, by simpa using hm⟩
  | @cons x b xs S hx g ih =>
    intro acc A gA hB hm h
    rcases scan_cons h with ⟨h0, h⟩ | ⟨h1, h⟩
    · refine ih (.cons ⟨hx.shift₁, by rw [← hx.head hN, h0]; simp⟩ gA) (by simpa [add_assoc, add_comm 1] using hB) ?_ h
      rwa [sup_comm (F ∙ b) S, sup_assoc] at hm
    · have hB' : 2 * N * B * (2 * N) ^ (xs.length + acc.length) < 2 ^ w := by
        rw [List.length_cons, add_right_comm, pow_succ] at hB
        calc _ = B * ((2 * N) ^ (xs.length + acc.length) * (2 * N)) := by ring
          _ < _ := hB
      have hle : B ≤ 2 * N * B := Nat.le_mul_of_pos_left _ (by norm_num [N])
      obtain ⟨out, O, h2, h3, h4, h5⟩ := sweep_sound hN (Nat.mod_lt _ (by norm_num [N])).le (unit_ne hN h1) (hx.head hN).symm
        hx.shift₁ (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) hB') g
        (gA.mono fun _ _ h => ⟨h.1.le hle, h.2⟩) h
      refine ⟨out, h2, _, O, h4.mono fun _ _ h => h.1, h3 ▸ hB', ?_⟩
      have hm' : u ∈ (F ∙ b) ⊔ O := (sup_le (sup_le le_sup_left (le_sup_left.trans h5)) (le_sup_right.trans h5)) hm
      obtain ⟨y, hy, o, ho, rfl⟩ := mem_sup.1 hm'
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 hy
      have h6 : φ j o = 0 := h4.ker ho
      have h7 : φ j b ≠ 0 := hx.head hN ▸ unit_ne hN h1
      have h8 : c = 0 := by simpa [h6, h7] using hu
      simpa [h8] using ho
theorem scans_sound : ∀ (t j : ℕ) (xs : List ℕ), Inv w φ j xs u → (∀ s < t, φ (j + s) u = 0) → scans w t k xs = true →
    ∃ out, k out = true ∧ Inv w φ (j + t) out u := by
  intro t
  induction t with
  | zero => intro j xs hi _ h; exact ⟨xs, h, hi⟩
  | succ t ih =>
    intro j xs ⟨B, S, g, hB, hm⟩ hu h
    obtain ⟨out, h1, h2⟩ := scan_sound hN (hu 0 (by omega)) g .nil (by simpa using hB) (by simpa using hm) (scans_succ ▸ h)
    have := ih (j + 1) out h2 (fun s hs => by rw [add_assoc]; exact hu _ (by omega)) h1
    rwa [add_assoc, add_comm 1] at this
omit hN in
theorem skip_sound {xs : List ℕ} (hi : Inv w φ j xs u) (h : skip (t * w) k xs [] = true) :
    ∃ out, k out = true ∧ Inv w φ (j + t) out u := by
  obtain ⟨B, S, g, hB, hm⟩ := hi
  have key : ∀ {acc : List ℕ} {A : Submodule F V}, Gen (Rep w φ (j + t) B) acc A → skip (t * w) k xs acc = true →
      ∃ out O, k out = true ∧ out.length = xs.length + acc.length ∧ Gen (Rep w φ (j + t) B) out O ∧ S ⊔ A ≤ O := by
    clear hB hm h
    induction g with
    | nil => intro acc A gA h; exact ⟨acc, A, h, by simp, gA, by simp⟩
    | @cons x b xs S hx _ ih =>
      intro acc A gA h
      obtain ⟨out, O, h1, h2, h3, h4⟩ := ih (.cons (hx.shift t) gA) (skip_cons ▸ h)
      refine ⟨out, O, h1, by simp at h2 ⊢; omega, h3, le_trans ?_ h4⟩
      rw [sup_comm (F ∙ b) S, sup_assoc]
  obtain ⟨out, O, h1, h2, h3, h4⟩ := key .nil h
  exact ⟨out, h1, B, O, h3, by simpa [h2] using hB, h4 (mem_sup_left hm)⟩
omit hN in
theorem Inv.nil (hi : Inv w φ j [] u) : u = 0 := by
  obtain ⟨B, S, g, _, hm⟩ := hi
  cases g; simpa using hm
/-- The columns of the dealers from `d` on vanish on `u`, but for those of a set of at most `f` dealers. -/
def Off (φ : ℕ → V →ₗ[F] F) (t d f : ℕ) (u : V) : Prop :=
  ∃ C : Finset ℕ, #C ≤ f ∧ ∀ e, d ≤ e → e ∉ C → ∀ s < t, φ (t * e + s) u = 0
omit hN in
theorem Off.step {d f : ℕ} (h : Off φ t d f u) :
    ((∀ s < t, φ (t * d + s) u = 0) ∧ Off φ t (d + 1) f u) ∨ ∃ f', f = f' + 1 ∧ Off φ t (d + 1) f' u := by
  obtain ⟨C, hC, h⟩ := h
  by_cases hd : d ∈ C
  · have := card_pos.2 ⟨d, hd⟩
    refine .inr ⟨f - 1, by omega, C.erase d, by rw [card_erase_of_mem hd]; omega, fun e he hc => h e (by omega) fun h' => hc ?_⟩
    exact mem_erase.2 ⟨by omega, h'⟩
  · exact .inl ⟨h d le_rfl hd, C, hC, fun e he => h e (by omega)⟩
theorem walk_sound : ∀ (n d f : ℕ) (xs : List ℕ), Inv w φ (t * d) xs u → Off φ t d f u → walk w t n f xs = true → u = 0 := by
  intro n
  induction n with
  | zero => intro d f xs hi _ h; rw [walk_zero h] at hi; exact hi.nil
  | succ n ih =>
    intro d f xs hi ho h
    rcases walk_succ h with rfl | ⟨h1, h2⟩
    · exact hi.nil
    rcases ho.step with ⟨hu, ho⟩ | ⟨f', hf, ho⟩
    · obtain ⟨out, h3, h4⟩ := scans_sound hN t _ xs hi hu h1
      exact ih (d + 1) f out (by rwa [mul_add, mul_one]) ho h3
    · obtain ⟨out, h3, h4⟩ := skip_sound hi (h2 f' hf)
      exact ih (d + 1) f' out (by rwa [mul_add, mul_one]) ho h3
end ExactSeeds.Proof.Rank

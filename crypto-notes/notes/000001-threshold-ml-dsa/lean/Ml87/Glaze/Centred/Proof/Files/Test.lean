import Ml87.Glaze.Centred.Statement.Files
import Ml87.Glaze.Centred.Proof.Files.TestTools
-- A copy of `Glaze.Centred.Proof.Files.Test` at the constants of ML-DSA-87.
/-! # The test of a file: lemma N5 (a) of proofs/glaze-centred.md -/
noncomputable section
namespace Glaze.Game.Named
open Common hiding Vec
open Common.KeyOnly Function Classical JointTest Tools
open Finset hiding image
open scoped ENNReal
attribute [local irreducible] each
abbrev Answers := Two (fun _ : Bytes => Out) Ora₇.Ans
abbrev hash₇ (y : Bytes) : Public₇ Out := call (R := Answers) (.inl y)
variable {ν : (z : Bytes ⊕ Ora₇) → PMF (Answers z)} {σ : Row} {R : Rules} {a : Rho × Mat} {β : Type}

theorem trial_eq (x : Trial) : ∃ k, ∃ f : Option Pick → Public₇ (Prop × Option Bytes), (∀ o p, (f o).Calls p 0) ∧
    trial σ R a x = steered R hash₇ k (List.ofFn x.1) x.2.1 >>= f :=
  ⟨_, _, fun o _ => by cases o <;> trivial, rfl⟩
theorem trial_calls (x : Trial) {o : Bytes ⊕ Ora₇ → Bool} {m : ℕ} (h : ∀ y, (o (.inl y)).toNat ≤ m) : (trial σ R a x).Calls o (128 * m) := by
  obtain ⟨k, f, hf, e⟩ := trial_eq (σ := σ) (R := R) (a := a) x
  have c y : (hash₇ y).Calls o m := (Prog.Calls.call _).mono (h y)
  rw [e]
  exact Prog.Calls.bind_le (Prog.Calls.bind (Prog.Calls.each fun _ => c _) fun _ =>
    Prog.Calls.bind (Prog.Calls.each fun _ => (c _).map) fun _ => Prog.Calls.pure _ 0) (hf · o) (by omega)
theorem round_calls {bd row i} {o : Bytes ⊕ Ora₇ → Bool} {m : ℕ} (h : ∀ y, (o (.inl y)).toNat ≤ m) (h' : (o (.inr (.trial bd row i))).toNat ≤ m) :
    (ora₇ (.trial bd row i) >>= trial σ R a).Calls o (129 * m) :=
  Prog.Calls.bind_le (p := ora₇ _) ((Prog.Calls.call _).mono h') (trial_calls · h) (by omega)

/-- From the empty table, a trial with a new `μ` touches a given set of points only through a commitment hash. -/
theorem hit (h₁ : ∀ y, ν (.inl y) = Common.unif Out) (B : Set (Bytes ⊕ Ora₇)) {n : ℕ} (hB : {y | .inl y ∈ B}.encard ≤ n) (x : Trial)
    (hx : ∀ w, .inl (List.ofFn x.1 ++ w) ∉ B) :
    mean (lawWith (ro ν) (trial σ R a x) fun _ => none) (fun r => ind (∃ z ∈ B, r.2 z ≠ none)) ≤ 64 * (n / 2 ^ 512) := by
  obtain ⟨k, f, hf, e⟩ := trial_eq (σ := σ) (R := R) (a := a) x
  let W : (z : Bytes ⊕ Ora₇) → Answers z → Prop | .inl _, v => .inl (take 64 v) ∈ B | .inr _, _ => False
  have c {y} (h : .inl y ∉ B) : (hash₇ y).Calls (fun z => decide (z ∈ B)) 0 := Prog.Calls.call_zero (by simpa using h) 0
  rw [e, steered, bind_assoc, mean_lawWith_seq]
  have calls : (each 64 fun j => hash₇ (List.ofFn x.1 ++ w1Encode (R.high k x.2.1 j))).Calls (fun _ => true) (64 * 1) :=
    Prog.Calls.each fun _ => Prog.Calls.call_one _
  have rare := ro_rare ν (W := W) (ε := n / 2 ^ 512) (fun z => ?_) _ calls.law fun _ => none
  refine le_trans (mean_mono _ fun r hr => mean_le _ fun s hs => ind_mono fun ⟨z, hz, ne⟩ => ?_) (rare.trans (by simp))
  · by_contra no
    have st := stored ν (P := fun (o : Out) T => ∃ y, T (.inl y) = some o) (fun _ _ _ h ⟨y, e⟩ => ⟨y, h _ _ e⟩) (fun j T r hr => ⟨_, by
      rw [lawWith_call] at hr; exact filled ν hr⟩) _ r hr
    have seed j : .inl (List.ofFn (seedOf (r.1 j))) ∉ B := fun h => let ⟨y, e⟩ := st j
      no ⟨.inl y, _, e, by rwa [show W (.inl y) (r.1 j) = (.inl (take 64 (r.1 j)) ∈ B) from rfl, take, ← Fin.ofFn_take_eq_take_ofFn (by norm_num)]⟩
    refine ne ((avoids ν (Prog.Calls.bind_le (Prog.Calls.bind (Prog.Calls.each fun j => (c (seed j)).map) fun _ => Prog.Calls.pure _ 0)
      (hf · _) le_rfl) _ s hs z hz).trans ?_)
    exact avoids ν ((Prog.Calls.each fun _ => c (hx _)).mono le_rfl) _ r hr z hz
  · cases z with
    | inl y => simpa only [h₁, W, Set.mem_setOf_eq] using mean_take_set 64 (by decide) {y | .inl y ∈ B} n hB
    | inr y => simp [W]

/-- One trial on a table of at most `n` points that does not hold its stream. -/
theorem step (h₁ : ∀ y, ν (.inl y) = Common.unif Out) (h₂ : ∀ z, ν (.inr z) = z.law) {bd row i} {T : Tab Answers} {n : ℕ} (hT : Tab.size T ≤ n)
    (new : T (.inr (.trial bd row i)) = none) (φ : Prop → ℝ≥0∞) (hφ : ∀ a, φ a ≤ 1) :
    mean (lawWith (ro ν) (ora₇ (.trial bd row i) >>= trial σ R a) T) (fun r => φ r.1.1) ≤
      mean ((Env.random ν).law do (·.1) <$> trial σ R a (← sample (Ora₇.law (.trial 0 [] 0)))) φ + 65 * (n / 2 ^ 512) := by
  let B := insert (.inr (.trial bd row i)) (Tab.dom T)
  let g (z : Bytes ⊕ Ora₇) : Dig := fun j => (z.elim id fun _ => []).getD j 0
  have mu : mean (Ora₇.law (.trial bd row i)) (fun x => ind (x.1 ∈ g '' Tab.dom T)) ≤ n / 2 ^ 512 := by
    refine (given_first (fun y : Pad 11 × Common.Vec 8 (Fin 8192) × (Fin 9 → Fin 128 → Spec.Words) => ∀ a j, 2 ^ 28 ≤ (y.2.2 a j).1.val)
      fun m : Dig => ind (m ∈ g '' Tab.dom T)).le.trans ((mean_unif_set _ n ((Set.encard_image_le ..).trans hT)).trans ?_)
    rw [card_Dig]
  have hB : {y | Sum.inl y ∈ B}.encard ≤ n :=
    (Set.encard_le_encard_of_injOn (fun y hy => by simpa [B] using hy) Sum.inl_injective.injOn).trans hT
  rw [ora₇, mean_lawWith_call_seq, ro_none ν new, mean_map, h₂, Env.law_sample_seq, mean_bind]
  calc _ ≤ mean (Ora₇.law (.trial bd row i)) fun x => mean ((Env.random ν).law ((·.1) <$> trial σ R a x)) φ +
        (ind (x.1 ∈ g '' Tab.dom T) + 64 * (n / 2 ^ 512)) := mean_mono _ fun x _ => by
        refine (apart ν B (φ := fun r : Prop × Option Bytes => φ r.1) (fun _ => hφ _) _ _ (fun _ => none) fun z hz => ?_).trans ?_
        · simp only [B, Set.mem_insert_iff, not_or, Tab.dom, Set.mem_setOf_eq, not_not] at hz
          exact (off hz.1 _).trans hz.2
        rw [mean_add]
        refine add_le_add (le_of_eq ?_) ?_
        · rw [mean_random, mean_lawWith_map]
        by_cases c : x.1 ∈ g '' Tab.dom T
        · rw [ind_pos c]; exact (mean_ind_le_one ..).trans le_self_add
        · refine (hit h₁ B hB x fun w h => c ⟨.inl (List.ofFn x.1 ++ w), by simpa [B] using h, funext fun j => ?_⟩).trans le_add_self
          simp only [g, Sum.elim_inl, id, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left (by simp), List.getElem?_ofFn]
          simp
    _ ≤ _ := by
      rw [mean_add, mean_add_const]
      exact add_le_add le_rfl ((add_le_add mu le_rfl).trans (le_of_eq (by ring)))

theorem passes_le (h₁ : ∀ y, ν (.inl y) = Common.unif Out) (h₂ : ∀ z, ν (.inr z) = z.law) (bd : Dig) {s : ℝ≥0∞} (s1 : 1 ≤ s) (s2 : s ≠ ⊤) :
    (Env.random ν).law ((· ≠ none) <$> rate σ R a bd) True ≤ (s ^ σ.bar)⁻¹ * mean ((Env.random ν).law do
      (·.1) <$> trial σ R a (← sample (Ora₇.law (.trial 0 [] 0)))) (fun p => if p then s else 1) ^ 4096 + (4096 : ℕ) * (65 * ((2 ^ 20 : ℕ) / 2 ^ 512)) := by
  let row := [87, σ.bits, σ.T', σ.dev₁, σ.dev₂, σ.dev₀]
  have key := trials ν _ (fun r : Prop × Option Bytes => r.1) (fun p => if p then s else 1) _ 4096 (fun i => ora₇ (.trial bd row i) >>= trial σ R a)
    (fun i T => Tab.size T ≤ (129 * i : ℕ) ∧ ∀ j : Fin 4096, i ≤ j → T (.inr (.trial bd row j)) = none) (fun i T hT => ⟨fun r hr => ⟨?_, fun j hj => ?_⟩,
      step (σ := σ) (R := R) (a := a) h₁ h₂ (n := 2 ^ 20) (hT.1.trans (by exact_mod_cast (by omega : 129 * i.val ≤ 2 ^ 20))) (hT.2 i le_rfl)⟩)
    (fun _ => none) ⟨by simp [Tab.size, Tab.dom], fun _ _ => rfl⟩ (s ^ σ.bar)⁻¹
  · refine le_trans ?_ (key.trans (add_le_add (min_le_right ..) le_rfl))
    rw [← mean_ind_true, mean_random, mean_lawWith_map, rate, mean_lawWith_seq]
    refine mean_mono _ fun r _ => ?_
    split_ifs with c
    · refine (mean_ind_le_one ..).trans (le_min le_rfl ?_)
      rw [prod_ite, prod_const, prod_const_one, mul_one, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le
        (.inl (pow_ne_zero _ (zero_lt_one.trans_le s1).ne')) (.inl (ENNReal.pow_ne_top s2)), one_mul]
      exact pow_le_pow_right₀ s1 c
    · simp
  · refine (ro_table_grows ν (round_calls (o := fun _ => true) (m := 1) (fun _ => le_rfl) le_rfl).law (fun _ => rfl) T r hr).trans ((add_le_add hT.1 le_rfl).trans (le_of_eq ?_))
    push_cast; ring
  · refine (avoids ν (B := {.inr (.trial bd row j)}) (round_calls (m := 0) (fun _ => by simp) ?_) T r hr _ rfl).trans (hT.2 j (by omega))
    simp [show i ≠ j by rintro rfl; omega]

theorem weighed (L : PMF Prop) {p s : ℝ} (h : (L True).toReal = p) (p0 : 0 ≤ p) (p1 : p ≤ 1) (s0 : 0 ≤ s) :
    mean L (fun p => if p then .ofReal s else 1) = .ofReal (p * s + (1 - p)) := by
  have t : L True = .ofReal p := by rw [← h, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  have u : mean L ind + mean L (fun a => ind (¬ a)) = 1 := mean_ind_add_not L id
  rw [mean_ind_true, t] at u
  rw [ENNReal.ofReal_add (by positivity) (by linarith), ENNReal.ofReal_mul p0, ENNReal.ofReal_sub _ p0, ENNReal.ofReal_one,
    ← ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top ((add_comm ..).trans u), ← t, ← mean_ind_true, ← mean_mul_const, ← mean_add]
  exact mean_congr _ fun q _ => by by_cases q <;> simp [*]
theorem testBounds : TestBounds := by
  intro σ R a bd p b p0 pb b1
  obtain ⟨s1, e⟩ := chernoff 4096 σ.bar (by simp only [b]; push_cast; ring) p0 pb b1
  generalize b * (1 - p) / (p * (1 - b)) = s at s1 e
  have s0 : 0 < s := one_pos.trans_le s1
  refine Env.pr_le_ofReal _ (add_nonneg (Real.exp_nonneg _) (pow_nonneg (by norm_num) _))
    ((passes_le (fun _ => rfl) (fun _ => rfl) bd (s := .ofReal s) (ENNReal.one_le_ofReal.2 s1) ENNReal.ofReal_ne_top).trans ?_)
  rw [ENNReal.ofReal_add (Real.exp_nonneg _) (pow_nonneg (by norm_num) _)]
  refine add_le_add (le_of_eq ?_) ?_
  · refine (congrArg (_ * · ^ 4096) (weighed _ (p := p) rfl p0.le (pb.trans b1).le s0.le)).trans ?_
    exact (ofReal_tilt s0 (add_nonneg (mul_pos p0 s0).le (sub_pos.2 (pb.trans b1)).le) _ _).trans (congrArg _ (e.trans (by rw [Nat.cast_ofNat])))
  · rw [← ENNReal.toReal_le_toReal (by finiteness) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (pow_nonneg (by norm_num) _)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
    rw [show (512 : ℕ) = 468 + 44 from rfl, pow_add, inv_pow, inv_eq_one_div, ← mul_div_assoc, ← mul_div_assoc, mul_comm (2 ^ 468 : ℝ), ← div_div]
    exact div_le_div_of_nonneg_right (by norm_num) (pow_nonneg zero_le_two _)

end Glaze.Game.Named

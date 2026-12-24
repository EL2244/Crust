import SeedEngine.Statement.Figures
/-! The figures of the bound. -/
noncomputable section
namespace SeedEngine.Proof
open Common Finset Function Classical Setting
set_option exponentiation.threshold 600

theorem fieldResidues : FieldResidues := fun H σ c h => by
  have bot : IsLocalRing.maximalIdeal c.Λ = ⊥ := (IsLocalRing.isField_iff_maximalIdeal_eq).1 h
  rw [residues, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (Equiv.ofBijective (IsLocalRing.residue c.Λ) ⟨?_, IsLocalRing.residue_surjective⟩)).symm
  rw [injective_iff_map_eq_zero]
  intro a ha
  rwa [IsLocalRing.residue_eq_zero_iff, bot, Ideal.mem_bot] at ha

theorem sum_rings {M R : Type} [Fintype M] (S : Finset (Ring3 M R)) (φ : Ring3 M R → ℝ) (pos : ∀ c, 0 ≤ φ c) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ r, .more r ∈ S → φ (.more r) ≤ b ∧ ∀ r', .more r' ∈ S → r' = r) :
    ∑ c ∈ S, φ c ≤ φ .two + ∑ m, φ (.odd m) + b := by
  have base : ∑ c ∈ insert .two (univ.image .odd), φ c = φ .two + ∑ m, φ (.odd m) := by
    rw [sum_insert (by simp), sum_image fun _ _ _ _ e => Ring3.odd.inj e]
  by_cases e : ∃ r, Ring3.more r ∈ S
  · obtain ⟨r, hr⟩ := e
    have sub : S ⊆ insert (.more r) (insert .two (univ.image .odd)) := fun c hc => by
      cases c with
      | two => simp
      | odd => simp
      | more r' => simp [(h r hr).2 r' hc]
    refine (sum_le_sum_of_subset_of_nonneg sub fun c _ _ => pos c).trans ?_
    rw [sum_insert (by simp), base]
    linarith [(h r hr).1]
  · have sub : S ⊆ insert .two (univ.image .odd) := fun c hc => by
      cases c with
      | two => simp
      | odd => simp
      | more r' => exact absurd ⟨r', hc⟩ e
    refine (sum_le_sum_of_subset_of_nonneg sub fun c _ _ => pos c).trans ?_
    rw [base]
    linarith

/-- The term for each call, from the rings of bits and of the moduli. -/
theorem perCall_le {G : Setting} (X : G.Profile) {l : ℕ} (two : residues G.K.Λ = 2 ^ l) (r : G.Rings l X.rowed) :
    X.perCall ≤ 14 * (1 / 2 ^ l + ∑ m, 1 / (residues (G.F m).Λ : ℝ) + if ∃ r, .more r ∈ X.rowed then 1 / 2 ^ l else 0) := by
  have two : (residues (G.ring .two).Λ : ℝ) = 2 ^ l := by rw [show residues (G.ring .two).Λ = 2 ^ l from two]; push_cast; rfl
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  nth_rewrite 1 [← two]
  refine sum_rings X.rowed (fun c => 1 / (residues (G.ring c).Λ : ℝ)) (fun c => by positivity) (by positivity) fun c hc => ⟨?_, (r.2 c hc).2⟩
  show 1 / (residues (G.more c).Λ : ℝ) ≤ _
  rw [if_pos ⟨c, hc⟩, (r.2 c hc).1, Nat.cast_pow, Nat.cast_ofNat]

theorem callFigure_le (G : Setting) (l : ℕ) (S : Finset G.Rg) : G.callFigure l S ≤ 142 / 2 ^ 256 := by
  unfold Setting.callFigure; split_ifs <;> norm_num

theorem univ_one {M : Type} [Fintype M] {m : M} (h : ∀ x, x = m) : (univ : Finset M) = {m} := by ext x; simp [h x]

theorem univ_two {M : Type} [Fintype M] {m m' : M} (h : ∀ x, x = m ∨ x = m') : (univ : Finset M) = {m, m'} := by
  ext x; simpa using h x

theorem large_ne {G : Setting} {m m' : G.Mod} {n n' : ℕ} (h : G.modulus m = .large n)
    (h' : G.modulus m' = .small n' ∨ G.modulus m' = .short n') : m ≠ m' := fun e => by
  rcases h' with h' | h' <;> exact absurd (congrArg Modulus.p (h.symm.trans (e ▸ h'))) (show q ≠ 1021 by decide)

theorem perCall : PerCall := fun G X l s r => by
  obtain ⟨m, ⟨-, k⟩, one⟩ := s.odd
  refine (perCall_le X s.two r).trans_lt ?_
  rw [univ_one one, sum_singleton, k, Setting.callFigure]
  by_cases e : ∃ r, .more r ∈ X.rowed <;> rcases r.1 with rfl | rfl <;> norm_num [e]

theorem linkTerm : LinkTerm := fun G m n h => by
  refine ⟨fun one => ?_, fun m' n' h' two => ?_⟩
  · rw [Setting.perLink, univ_one one, sum_singleton, sup_singleton, h]
    norm_num
  · rw [Setting.perLink, univ_two two, sum_pair (large_ne h h'), sup_insert, sup_singleton, h]
    rcases h' with h' | h' <;> rw [h'] <;> norm_num

theorem perLink : PerLink := fun G => by
  constructor <;> intro s <;> obtain ⟨m, ⟨h, -⟩, one⟩ := s.odd <;> rw [(linkTerm G m 9 h).1 one, s.star] <;> norm_num

theorem pairedTerms : PairedTerms := fun G X l s r => by
  obtain ⟨m, m', ⟨h, k⟩, ⟨h', k'⟩, two⟩ := s.odd
  refine ⟨(perCall_le X s.two r).trans_lt ?_, ?_⟩
  · rw [univ_two two, sum_pair (large_ne h h'), k, k', Setting.callFigure]
    by_cases e : ∃ r, .more r ∈ X.rowed <;> rcases r.1 with rfl | rfl <;> norm_num [e]
  · rw [(linkTerm G m 9 h).2 m' 20 h' two, s.star]
    rcases r.1 with rfl | rfl <;> norm_num

theorem perLink_le {G : Setting} {l : ℕ} {S : Finset G.Rg} (s : G.Sized l) (r : G.Rings l S) : G.perLink ≤ 1 / 2 ^ 190 := by
  rcases r.1 with rfl | rfl
  · exact (perLink G).1 s
  · exact ((perLink G).2 s).trans (by norm_num)

theorem fourTerms : FourTerms := fun G X l s r N link one => by
  have a := (perCall G X l s r).le
  have b := perLink_le s r
  have p : 0 ≤ G.perLink := by unfold Setting.perLink; positivity
  have k : (link : ℝ) ≤ 1 := by exact_mod_cast one
  have t : (1 : ℝ) / ((2 ^ 256 : ℕ) : ℝ) + 1 / ((q ^ 11 : ℕ) : ℝ) ≤ 1 / 2 ^ 252 := by norm_num
  unfold bound
  rw [s.digest, s.mac, Nat.cast_pow 2 512, Nat.cast_ofNat]
  refine add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_
  · rw [div_eq_mul_one_div (N.tests : ℝ)]; exact mul_le_mul_of_nonneg_left t (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _)
  · rw [div_eq_mul_one_div (N.names : ℝ)]
    exact mul_le_mul (mul_le_of_le_one_left (Nat.cast_nonneg _) k) b p (Nat.cast_nonneg _)

theorem capped {G : Setting} {X : G.Profile} {N : Counts} (cap : N.Capped X) :
    (N.all X : ℝ) ≤ 2 ^ 161 ∧ (N.tests : ℝ) ≤ 2 ^ 80 ∧ (N.calls G : ℝ) ≤ 2 ^ 128 ∧ (N.names : ℝ) ≤ 2 ^ 64 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := cap
  have a : N.all X ≤ 2 ^ 161 :=
    (Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_left h5 1) h1) h4).trans (by norm_num)
  exact ⟨by exact_mod_cast a, by exact_mod_cast h3, by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem wholeBound : WholeBound := fun G X l s r N link one cap => by
  obtain ⟨a', t', c', s'⟩ := capped cap
  have f := callFigure_le G l X.rowed
  have p : 0 ≤ G.callFigure l X.rowed := by unfold Setting.callFigure; positivity
  refine lt_of_le_of_lt (fourTerms G X l s r N link one) (lt_of_le_of_lt
    (b := 3 * (2 ^ 161 : ℝ) ^ 2 / 2 ^ 512 + 2 ^ 80 / 2 ^ 252 + 2 ^ 128 * (142 / 2 ^ 256) + 2 ^ 64 / 2 ^ 190) (by gcongr) ?_)
  norm_num

theorem rings_mono {G : Setting} {l : ℕ} {S S' : Finset G.Rg} (h : S ⊆ S') (r : G.Rings l S') : G.Rings l S :=
  r.imp_right fun k c hc => (k c (h hc)).imp_right fun u c' hc' => u c' (h hc')

theorem least {G : Setting} {l : ℕ} {S : Finset G.Rg} (s : G.Sized l) (r : G.Rings l S) :
    ∀ c ∈ S, q ^ 11 ≤ residues (G.ring c).Λ := fun c hc => by
  cases c with
  | two =>
    rw [show residues (G.ring .two).Λ = 2 ^ l from s.two]
    rcases r.1 with rfl | rfl <;> norm_num
  | odd m =>
    obtain ⟨m', ⟨-, k⟩, one⟩ := s.odd
    exact one m ▸ k.ge
  | more c =>
    rw [show residues (G.ring (.more c)).Λ = 2 ^ l from (r.2 c hc).1]
    rcases r.1 with rfl | rfl <;> norm_num

/-- The theorem at the sizes of the designs follows from the theorem. -/
theorem atSize_of (h : Realizes) : AtSize := fun G _ ok X M hX l s r α A N hN cap =>
  (h G ok X M hX (q ^ 11) 1 (by norm_num) (least s r) (.inl rfl) α A N hN).trans_lt
    (wholeBound G X l s (rings_mono hX.rowed r) N 1 le_rfl cap)

theorem least_paired {G : Setting} {l : ℕ} {S : Finset G.Rg} (s : G.Paired l) (r : G.Rings l S) :
    ∀ c ∈ S, q ^ 11 ≤ residues (G.ring c).Λ := fun c hc => by
  cases c with
  | two =>
    rw [show residues (G.ring .two).Λ = 2 ^ l from s.two]
    rcases r.1 with rfl | rfl <;> norm_num
  | odd x =>
    obtain ⟨m, m', ⟨-, k⟩, ⟨-, k'⟩, two⟩ := s.odd
    rcases two x with rfl | rfl
    · exact k.ge
    · exact le_trans (by norm_num) k'.ge
  | more c =>
    rw [show residues (G.ring (.more c)).Λ = 2 ^ l from (r.2 c hc).1]
    rcases r.1 with rfl | rfl <;> norm_num

theorem whole_paired {G : Setting} {X : G.Profile} {l : ℕ} (s : G.Paired l) (r : G.Rings l X.rowed) {N : Counts}
    (cap : N.Capped X) : bound X N (q ^ 11) 1 < 1 / 2 ^ 120 := by
  obtain ⟨a', t', c', s'⟩ := capped cap
  have a := (pairedTerms G X l s r).1.le.trans (add_le_add (callFigure_le G l X.rowed) le_rfl)
  have b : G.perLink ≤ 1 / 2 ^ 190 + 1 / 2 ^ 199 := (pairedTerms G X l s r).2.le.trans (by split_ifs <;> norm_num)
  have p : 0 ≤ G.perLink := by unfold Setting.perLink; positivity
  have p' : 0 ≤ X.perCall := by unfold Profile.perCall; positivity
  have t : (1 : ℝ) / ((2 ^ 256 : ℕ) : ℝ) + 1 / ((q ^ 11 : ℕ) : ℝ) ≤ 1 / 2 ^ 252 := by norm_num
  unfold bound
  rw [s.digest, s.mac, Nat.cast_pow 2 512, Nat.cast_ofNat, Nat.cast_one, one_mul]
  refine lt_of_le_of_lt (b := 3 * (2 ^ 161 : ℝ) ^ 2 / 2 ^ 512 + 2 ^ 80 * (1 / 2 ^ 252) +
    2 ^ 128 * (142 / 2 ^ 256 + 1 / 2 ^ 256) + 2 ^ 64 * (1 / 2 ^ 190 + 1 / 2 ^ 199)) (by gcongr) ?_
  norm_num

/-- The same with two moduli. -/
theorem atSizePaired_of (h : Realizes) : AtSizePaired := fun G _ ok X M hX l s r α A N hN cap =>
  (h G ok X M hX (q ^ 11) 1 (by norm_num) (least_paired s r) (.inl rfl) α A N hN).trans_lt
    (whole_paired s (rings_mono hX.rowed r) cap)

end SeedEngine.Proof

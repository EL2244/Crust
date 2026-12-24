import Aggregate.Flat3.Proof.OpenSound
import Aggregate.Inner.Proof.Machine.C3
import Aggregate.More.Statement.Scalar
open Aggregate.Iop Aggregate.Iop.Inner.Open Compressed

/-! # The opening with scalar folds is sound -/

noncomputable section
namespace Aggregate.More
open Classical Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.Front Aggregate.Iop.Inner Aggregate.Iop.Inner.Open
open Aggregate.Flat3 (bind doomed_bind sized_pt0 chance_miss check_bind)

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [CharP E 2] [Fintype E]
attribute [local irreducible] chance
set_option linter.unusedSectionVars false

/-- A multilinear function that is not zero vanishes at few points of powers. -/
theorem chance_powers {n : ℕ} {g : (ℕ → E) → E} (hg : AffOn (Set.Iio n) g) (h : ∃ p, g p ≠ 0) :
    chance {z : E | g (powers z) = 0} ≤ ((2 ^ n : ℕ) : ℚ) / Fintype.card E := by
  obtain ⟨P, hP, eP, zP⟩ := pow_point n fun y => g (bitsOf y)
  have h0 : P ≠ 0 := fun h0 => by
    obtain ⟨p, hp⟩ := h
    exact hp (by rw [hg.extends, sum_eq_zero fun y hy => by rw [zP h0 y (mem_range.1 hy), mul_zero]])
  refine le_trans (chance_mono fun z hz => ?_) (Front.chance_roots P h0 (natDegree_le_iff_degree_le.2 hP.le))
  have hz' : g (powers z) = 0 := hz
  show P.eval z = 0
  rw [eP, ← hz', hg.extends (powers z)]
  rfl

theorem chance_reversed {n : ℕ} {g : (ℕ → E) → E} (hg : AffOn (Set.Iio n) g) (h : ∃ p, g p ≠ 0) :
    chance {z : E | g (fun b => z ^ 2 ^ (n - 1 - b)) = 0} ≤ ((2 ^ n : ℕ) : ℚ) / Fintype.card E := by
  let σ (b : ℕ) := if b < n then n - 1 - b else b
  have hσ : Function.Involutive σ := fun b => by simp only [σ]; split_ifs <;> omega
  have hg' : AffOn (Set.Iio n) fun p : ℕ → E => g fun k => p (σ k) := (hg.comp hσ.injective).mono (by
    rintro _ ⟨b, hb, rfl⟩
    have : b < n := hb
    simp only [σ, if_pos this, Set.mem_Iio]; omega)
  obtain ⟨p, hp⟩ := h
  refine le_trans (chance_mono fun z hz => ?_) (chance_powers hg' ⟨fun k => p (σ k), by simpa only [hσ _] using hp⟩)
  have hz' : g (fun b => z ^ 2 ^ (n - 1 - b)) = 0 := hz
  show g _ = 0
  rw [← hz']
  exact hg.reads _ _ fun b hb => by simp only [powers, σ, if_pos (show b < n from hb)]

/-- Two tables differ at a point of their extensions. -/
theorem ext_gap {n : ℕ} {T T' : ℕ → E} {u : ℕ} (hu : u < 2 ^ n) (h : T u ≠ T' u) :
    AffOn (Set.Iio n) (fun a => Open.val n (eqPt n a) T + Open.val n (eqPt n a) T') ∧
      ∃ a, Open.val n (eqPt n a) T + Open.val n (eqPt n a) T' ≠ 0 := by
  have aff : ∀ T : ℕ → E, AffOn (Set.Iio n) fun a => Open.val n (eqPt n a) T := fun T =>
    AffOn.sum _ fun y _ => (AffOn.eqPt_left n _).mul_const _
  refine ⟨(aff T).add (aff T'), bitsOf u, ?_⟩
  simp only [Open.val, eqPt_bits, sum_eqv_bits hu]
  exact fun e => h (CharTwo.add_eq_zero.1 e)

theorem chance_pairs {ι : Type} (I : Set ι) {L : ℕ} (hI : I.encard ≤ L) (A : ι → ι → Set E) {p : ℚ} (hp0 : 0 ≤ p)
    (hp : ∀ i ∈ I, ∀ j ∈ I, chance (A i j) ≤ p) : chance {x | ∃ i ∈ I, ∃ j ∈ I, x ∈ A i j} ≤ L * (L * p) :=
  chance_family I hI (fun i => {x | ∃ j ∈ I, x ∈ A i j}) (by positivity) fun i hi =>
    chance_family I hI (A i) hp0 (hp i hi)

omit [CharP E 2] in
theorem chance_gamma (t s : ℕ) (g₀ e : E) (δ : Fin t → E) (hs : s = 1 ∨ s = 0 ∧ e = 0)
    (h : g₀ ≠ 0 ∨ e ≠ 0 ∨ ∃ i, δ i ≠ 0) :
    chance {γ : E | g₀ + ∑ i : Fin t, γ ^ (t + s - i) * δ i + γ * e = 0} ≤ (t + 1 : ℕ) / (Fintype.card E : ℚ) := by
  set p : E[X] := C g₀ + ∑ i : Fin t, monomial (t + s - i) (δ i) + monomial 1 e with hp
  have hne : p ≠ 0 := by
    intro h0
    have hco : ∀ n, p.coeff n = 0 := fun n => by rw [h0, coeff_zero]
    simp only [hp, coeff_add, finsetSum_coeff, coeff_monomial, coeff_C] at hco
    rcases h with h | h | ⟨q, h⟩
    · have := hco 0
      rw [sum_eq_zero (fun q _ => if_neg (by have := q.2; omega))] at this
      exact h (by simpa using this)
    · have := hco 1
      rw [sum_eq_zero (fun q _ => if_neg (by have := q.2; rcases hs with hs | hs; omega; exact absurd hs.2 h))] at this
      exact h (by simpa using this)
    · have := hco (t + s - q)
      have hq := q.2
      rw [sum_eq_single q (fun q' _ hne => if_neg fun e => hne (Fin.ext (by have := q'.2; omega)))
        (fun hn => absurd (mem_univ q) hn), if_neg (by omega), if_pos rfl] at this
      rcases hs with hs | hs
      · rw [if_neg (by omega)] at this
        exact h (by simpa using this)
      · exact h (by simpa [hs.2] using this)
  have hd : p.natDegree ≤ t + 1 := by
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
    · rw [natDegree_C]; omega
    · exact natDegree_sum_le_of_forall_le _ _ fun q _ => (natDegree_monomial_le _).trans (by omega)
    · exact (natDegree_monomial_le _).trans (by omega)
  refine le_trans (chance_mono fun γ hq => ?_) (Front.chance_roots p hne hd)
  have hq' : _ = (0 : E) := hq
  show eval γ p = 0
  simp only [hp, eval_add, eval_C, eval_finsetSum, eval_monomial, pow_one]
  rw [← hq', mul_comm e γ]
  congr 2
  exact sum_congr rfl fun q _ => mul_comm _ _

/-- The rows lie in the code, and miss a set of few rows but for the chance miss. -/
def Ask.Misses {c : Open.Code} (A : Ask c) : Prop := (∀ d i, A.row d i < c.N) ∧
  ∀ S : Set (Fin c.N), S.ncard < c.agree → chance {d | ∀ i, ∃ x ∈ S, (x : ℕ) = A.row d i} ≤ c.miss

theorem uniform_misses (c : Open.Code) : (uniform c).Misses := by
  refine ⟨fun d i => (d i).2, fun S hS => le_trans (chance_mono ?_) (chance_miss c rfl S hS)⟩
  intro d hd i
  obtain ⟨x, hx, e⟩ := hd i
  exact (Fin.ext e : x = d i) ▸ hx
theorem families_misses {c : Open.Code} (hc : c.Ok) : (families c).Misses := by
  refine ⟨fun d i => pos_lt hc i.2 _, fun S hS =>
    le_trans (chance_mono ?_) (strata_miss hc (t := c.queries) (q₀ := 0) (by omega) S hS)⟩
  intro d hd i hi
  simp only [zero_add, dif_pos hi]
  exact hd ⟨i, hi⟩

variable {cm : ℕ → K}
omit [CharP E 2] [Fintype E] in
theorem aff_queried (n t s : ℕ) (xs : Fin t → ℕ) (y : ℕ → E) (γ : E) :
    AffOn (Set.Iio n) (queried cm n t s xs y γ).2 := by
  unfold queried
  exact AffOn.sum univ fun (i : Fin t) _ => (AffOn.prod_range n fun b => ((AffOn.const {b} 1).add (AffOn.coord b)).add
    ((AffOn.coord b).mul_const (algebraMap K E (cm (xs i >>> b))))).const_mul (γ ^ (t + s - i))

omit [Fintype E] in
theorem val_queried (hcm : Cantor cm) (n t s : ℕ) {xs : Fin t → ℕ} (hx : ∀ i, xs i < 2 ^ 32) (y : ℕ → E) (γ : E)
    (T : ℕ → E) : Open.val n (queried cm n t s xs y γ).2 T + (queried cm n t s xs y γ).1 =
      ∑ i : Fin t, γ ^ (t + s - i) * (enc n T (Open.pts E cm (xs i)) + y (xs i)) := by
  have e : Open.val n (queried cm n t s xs y γ).2 T = ∑ i : Fin t, γ ^ (t + s - i) * enc n T (Open.pts E cm (xs i)) := by
    simp only [Open.val, queried, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← val_row hcm (hx i), Open.val, mul_sum]
    exact sum_congr rfl fun u _ => mul_assoc _ _ _
  rw [e]
  simp only [queried, mul_add, sum_add_distrib]

omit [CharP E 2] [Fintype E] [Algebra (ZMod 2) K] in
/-- A table outside the list agrees with the word on all queried rows with the chance miss at most. -/
theorem chance_agree {c : Open.Code} {A : Ask c} (hA : A.Misses) {y T : ℕ → E} (h0 : ∀ u, 2 ^ c.n ≤ u → T u = 0)
    (hT : ¬ InL (Open.pts E cm) c 0 (fun x _ => y x) T) :
    chance {d | ∀ i, enc c.n T (Open.pts E cm (A.row d i)) = y (A.row d i)} ≤ c.miss := by
  refine le_trans (chance_mono ?_) (hA.2 {x | enc c.n T (Open.pts E cm x) = y x} ?_)
  · exact fun d hd i => ⟨⟨_, hA.1 d i⟩, hd i, rfl⟩
  by_contra hn
  refine hT ⟨fun u hu => h0 u (by simpa using hu), (not_lt.1 hn).trans (le_of_eq ?_)⟩
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, pow_zero, Nat.lt_one_iff, forall_eq, Nat.mul_zero, Nat.add_zero]

/-- The round of the rows and their coin, for a family of tables of which one at most has e = 0. -/
theorem chance_queried (hcm : Cantor cm) {c : Open.Code} (hd : c.n + c.rate ≤ 32) {A : Ask c} (hA : A.Misses) (s : ℕ)
    (w : (ℕ → E) → E) (y : ℕ → E) (h : E) (hD : Dead (Open.pts E cm) c 0 (fun x _ => y x) h w)
    (I : Set (ℕ → E)) {L : ℕ} (hI : I.encard ≤ L) (hI0 : ∀ T ∈ I, ∀ u, 2 ^ c.n ≤ u → T u = 0)
    (e : (ℕ → E) → E) (hs : s = 1 ∨ s = 0 ∧ e = 0) (he : ∀ T ∈ I, ∀ T' ∈ I, e T = 0 → e T' = 0 → T = T') :
    chance {d : A.Ω × E | ∃ T ∈ I, Open.val c.n w T + h + (Open.val c.n (queried cm c.n _ s (A.row d.1) y d.2).2 T +
      (queried cm c.n _ s (A.row d.1) y d.2).1) + d.2 * e T = 0} ≤
      c.miss + (L * (c.queries + 1) : ℕ) / (Fintype.card E : ℚ) := by
  have hx : ∀ d i, A.row d i < 2 ^ 32 := fun d i => (hA.1 d i).trans_le (Nat.pow_le_pow_right (by norm_num) hd)
  have hU : chance {d : A.Ω | ∃ T ∈ I, e T = 0 ∧ Open.val c.n w T + h = 0 ∧
      ∀ i, enc c.n T (Open.pts E cm (A.row d i)) + y (A.row d i) = 0} ≤ c.miss := by
    by_cases hex : ∃ T ∈ I, e T = 0 ∧ Open.val c.n w T + h = 0
    · obtain ⟨T, hT, h1, h2⟩ := hex
      refine le_trans (chance_mono ?_) (chance_agree (cm := cm) hA (hI0 T hT) fun hin =>
        hD T hin (by simpa using CharTwo.add_eq_zero.mp h2))
      rintro xs ⟨T', hT', h1', -, h3⟩ i
      obtain rfl := he T hT T' hT' h1 h1'
      exact CharTwo.add_eq_zero.mp (h3 i)
    · refine le_trans (chance_mono (B := ∅) ?_) (by rw [chance_empty]; unfold Open.Code.miss; positivity)
      rintro xs ⟨T', hT', h1', h2', _⟩
      exact absurd ⟨T', hT', h1', h2'⟩ hex
  refine le_trans (chance_mono ?_) (chance_fst_or_snd_le _ (fun d => {γ : E | ∃ T ∈ I, γ ∈ {γ : E | Open.val c.n w T + h +
      ∑ i : Fin c.queries, γ ^ (c.queries + s - i) * (enc c.n T (Open.pts E cm (A.row d i)) + y (A.row d i)) + γ * e T = 0}})
    hU (by positivity) fun d hd => ?_)
  · rintro ⟨d, γ⟩ ⟨T, hT, hz⟩
    rw [val_queried hcm _ _ _ (hx d)] at hz
    exact Or.inr ⟨T, hT, hz⟩
  · refine (chance_family I hI _ (p := (c.queries + 1 : ℕ) / (Fintype.card E : ℚ)) (by positivity) fun T hT =>
      chance_gamma _ s _ _ _ (hs.imp_right fun h => ⟨h.1, congrFun h.2 T⟩) ?_).trans (le_of_eq (by push_cast; ring))
    by_contra hn
    push Not at hn
    exact hd ⟨T, hT, hn.2.1, hn.1, hn.2.2⟩

variable {κ : ℚ}
omit [Algebra K E] in
theorem last_doomed (h2 : 2 / (Fintype.card E : ℚ) ≤ κ) {n : ℕ} {T : ℕ → E} {c : Linear E}
    (hw : AffOn (Set.Iio n) c.2) (hc : Open.val n c.2 T ≠ c.1) : Doomed (ENNReal.ofReal κ) (fun _ => True) (last n T c) :=
  doomed_bind (le_trans (by positivity) h2) 0 _ _ 0 0 (rounds_plain (Set.univ : Set Unit) (L := 1) (by simp) hw
    (by simpa using h2) n (fun _ => T) _ 0 0 (fun _ _ e => hc (by rwa [val_mix hw] at e))
    fun _ _ _ _ hne => doomed_check.2 fun hc' => absurd hc' (hne () trivial))

/-- The tests and lines of the opening. -/
def Plan.Ok (P : Plan) (Q : ℕ) (κ : ℚ) : Prop :=
  Open.Code.Ok { P.c₀ with queries := 0 } ∧ Open.Code.Ok { P.c₁ with queries := 0 } ∧ P.c₁.n + P.k₁ = P.c₀.n ∧ 1 ≤ P.k₀ ∧ 1 ≤ P.k₁ ∧
  P.g₀ % 64 ≤ 56 ∧ P.g₁ % 64 ≤ 56 ∧ P.c₀.fold Q ≤ κ ∧ P.c₁.fold Q ≤ κ ∧
  P.c₁.L * (P.c₁.L * (((2 ^ P.c₀.n : ℕ) : ℚ) / Q)) ≤ κ ∧
  (P.c₀.miss + (P.c₁.L * (P.c₀.queries + 1) : ℕ) / (Q : ℚ)) * Iop.pass P.g₀ ≤ κ ∧
  (P.c₁.miss + (1 * (P.c₁.queries + 1) : ℕ) / (Q : ℚ)) * Iop.pass P.g₁ ≤ κ ∧ 2 / (Q : ℚ) ≤ κ

theorem opening_doomed (hcm : Cantor cm) {P : Plan} (hP : P.Ok (Fintype.card E) κ) {A₀ : Ask P.c₀} {A₁ : Ask P.c₁}
    (h₀ : A₀.Misses) (h₁ : A₁.Misses) (W : ℕ → ℕ → E) {c : Linear E} (hw : AffOn (Set.Iio (P.c₀.n + P.k₀)) c.2)
    (hD : Dead (Open.pts E cm) P.c₀ P.k₀ W c.1 c.2) :
    Doomed (ENNReal.ofReal κ) (fun _ => True) (opening cm P A₀ A₁ W c) := by
  obtain ⟨c0, c1, hn, k0, k1, g0, g1, f0, f1, hz, q0, q1, h2⟩ := hP
  have hκ : 0 ≤ κ := le_trans (by positivity) h2
  have two : (2 : E) = 0 := CharTwo.two_eq_zero
  refine doomed_bind hκ _ _ _ 0 0 ((rounds_fold hcm c0 hw le_rfl ((add_zero _).trans_le f0) P.k₀ W _ 0
    (fun T hT e => hD T hT (by rw [← val_mix hw]; exact e))
    fun h pt _ hD₀ => chance_le_of_none le_rfl fun _ => ?_).2 k0 0)
  intro next
  change Dead (Open.pts E cm) P.c₀ 0 (fun x _ => Open.ext P.k₀ (W x) (drop P.c₀.n pt)) h (fun r => c.2 (Open.mix P.c₀.n r pt)) at hD₀
  have hL : {T | InL (Open.pts E cm) P.c₁ P.k₁ next T}.encard ≤ P.c₁.L := inL_encard (E := E) hcm c1 P.k₁ next
  have h0 : ∀ T ∈ {T | InL (Open.pts E cm) P.c₁ P.k₁ next T}, ∀ u, 2 ^ P.c₀.n ≤ u → T u = 0 :=
    fun T hT u hu => hT.1 u (by rwa [hn])
  let at' (z : E) (T : ℕ → E) := Open.val P.c₀.n (eqPt P.c₀.n fun b => z ^ 2 ^ (P.c₀.n - 1 - b)) T
  refine doomed_draw_of _ ((chance_pairs _ hL (fun T T' => {z | T ≠ T' ∧ at' z T + at' z T' = 0}) (by positivity)
    fun T hT T' hT' => ?_).trans hz) fun z hz' v => ?_
  · by_cases e : T = T'
    · exact le_trans (chance_mono (B := ∅) fun z h => h.1 e) (by rw [chance_empty]; positivity)
    · obtain ⟨u, hu⟩ := Function.ne_iff.1 e
      have hu' : u < 2 ^ P.c₀.n := by
        by_contra hn'
        exact hu ((h0 T hT u (not_lt.1 hn')).trans (h0 T' hT' u (not_lt.1 hn')).symm)
      exact le_trans (chance_mono fun z h => h.2) (chance_reversed (ext_gap hu' hu).1 (ext_gap hu' hu).2)
  have hq := chance_queried hcm (c := P.c₀) c0.2.2.2.2.2.1 h₀ 1 _ (fun x => Open.ext P.k₀ (W x) (drop P.c₀.n pt)) h hD₀ _ hL h0 (fun T => at' z T + v) (.inl rfl)
    fun T hT T' hT' e e' => by
      by_contra hne
      exact hz' ⟨T, hT, T', hT', hne, by linear_combination e + e' - v * two⟩
  refine doomed_ground_of g0 _ hq q0 fun d hd => ?_
  have haff := ((aff_mix hw P.c₀.n pt).add (aff_queried (cm := cm) P.c₀.n _ 1 (A₀.row d.1)
    (fun x => Open.ext P.k₀ (W x) (drop P.c₀.n pt)) d.2)).add
    ((AffOn.eqPt_right P.c₀.n fun b => z ^ 2 ^ (P.c₀.n - 1 - b)).const_mul d.2)
  refine doomed_bind hκ _ _ _ 0 0 ((rounds_fold hcm c1 haff le_rfl ((add_zero _).trans_le f1) P.k₁ next _ 0 ?_
    fun h' pt' _ hD₁ => chance_le_of_none le_rfl fun _ => ?_).2 k1 0)
  · intro T hT e
    dsimp only at e
    rw [hn, val_mix haff, val_add, val_add, val_smul] at e
    refine hd ⟨T, hT, ?_⟩
    linear_combination e + (h + d.2 * v + (queried cm P.c₀.n _ 1 (A₀.row d.1)
      (fun x => Open.ext P.k₀ (W x) (drop P.c₀.n pt)) d.2).1) * two
  intro fin
  have haff' := aff_mix haff P.c₁.n pt'
  change Dead (Open.pts E cm) P.c₁ 0 (fun x _ => Open.ext P.k₁ (next x) (drop P.c₁.n pt')) h' _ at hD₁
  dsimp only
  split_ifs
  · by_cases hin : InL (Open.pts E cm) P.c₁ 0 (fun x _ => Open.ext P.k₁ (next x) (drop P.c₁.n pt')) (pt0 fin)
    · exact doomed_ground_of g1 ∅ (x := 0) (by rw [chance_empty]) (by rwa [zero_mul]) fun _ _ =>
        doomed_check.2 fun _ => last_doomed h2 haff' (hD₁ _ hin)
    · refine doomed_ground_of g1 _ (chance_agree (cm := cm) h₁ (sized_pt0 fin) hin) (le_trans ?_ q1) fun d' hd' =>
        doomed_check.2 fun hc => absurd (fun i => (hc i).symm) hd'
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by unfold Iop.pass; positivity)
  · have hq' := chance_queried hcm (c := P.c₁) c1.2.2.2.2.2.1 h₁ 0 _ (fun x => Open.ext P.k₁ (next x) (drop P.c₁.n pt')) h' hD₁ {pt0 fin} (L := 1) (by simp)
      (fun T hT => by rw [Set.mem_singleton_iff.1 hT]; exact sized_pt0 fin) 0 (.inr ⟨rfl, rfl⟩)
      fun a ha b hb _ _ => (Set.mem_singleton_iff.1 ha).trans (Set.mem_singleton_iff.1 hb).symm
    refine doomed_ground_of g1 _ hq' q1 fun d' hd' => last_doomed h2 (haff'.add (aff_queried _ _ _ _ _ _)) fun e =>
      hd' ⟨_, rfl, ?_⟩
    dsimp only at e
    rw [val_add] at e
    simp only [Pi.zero_apply, mul_zero, add_zero]
    linear_combination e + (h' + (queried cm P.c₁.n _ 0 (A₁.row d'.1)
      (fun x => Open.ext P.k₁ (next x) (drop P.c₁.n pt')) d'.2).1) * two

end Aggregate.More

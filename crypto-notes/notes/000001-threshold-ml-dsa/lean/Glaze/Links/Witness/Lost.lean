import Glaze.Links.Proof.Stored

/-! # Plays that meet the bounds for lost marks on rows, and controls

One list of digits is enough. A prover that tries the digits 0, 1, 2, … on one column after another reads verdicts alone, and it
comes to know its columns if their digits sum to `F` at most. This meets the count of lists and the factor `ψ_F`. -/

noncomputable section

namespace Glaze.Links.Witness.Lost

open Finset Glaze.Lasting
open scoped Classical

variable {n b g : ℕ}

/-- The event of `LostKnownClaim`. -/
def Reads {V f q : ℕ} (F g : ℕ) (σ : Plan V f q n b) (Δ : Digits V f q n b) : Prop :=
  ∃ t p, let s := Book.play F σ Δ Book.start t
    s.fails p ≤ F ∧ g ≤ (s.known p).card

/-- The event of `Choice`. -/
def Picks {V f q : ℕ} {Fresh : Type} (R : Finset (Fin n) → Finset (Fin n) → Prop) (F : ℕ) (σ : Plan V f q n b) (t₀ : ℕ)
    (v : List (Shown n) → Fin V) (S : List (Shown n) → Finset (Fin f)) (pin : List (Shown n) → Fin f → Fin q)
    (B : List (Shown n) → (Fin f → Finset (Fin n)) → Fresh → Prop) (τ : Fresh → Plan V f q n b)
    (ω : Digits V f q n b × Fresh) : Prop :=
  let s₀ := Book.play F σ ω.1 Book.start t₀
  let h := s₀.view
  ∃ t J, let s := Book.play F (τ ω.2) ω.1 s₀ t
    (∀ j ∈ S h, s.fails (v h, j, pin h j) ≤ F ∧ R (J j) (s.known (v h, j, pin h j))) ∧ (∀ j ∉ S h, J j = ∅) ∧ B h J ω.2

/-- The one list. -/
def only : Link 1 1 1 := (0, 0, 0)

/-- The number of passes, and of failures since the last pass. -/
def pos : List (Shown n) → ℕ × ℕ
  | [] => (0, 0)
  | r :: h => if r = some ⊤ then ((pos h).1 + 1, 0) else ((pos h).1, (pos h).2 + 1)

/-- The digits with a given number. -/
def numbered (b m : ℕ) : Finset (Fin (2 ^ b)) := univ.filter fun d => d.val = m

theorem card_numbered (b m : ℕ) : (numbered b m).card ≤ 1 :=
  card_le_one.2 fun _ h _ h' => Fin.ext ((mem_filter.1 h).2.trans (mem_filter.1 h').2.symm)

theorem narrow_univ {D : Type} [Fintype D] {G A : Fin n → Finset D} (r : WithTop (Fin n)) {c : Fin n} (h : G c = univ)
    (h' : A c = univ) : narrow G A r c = univ := by simp [narrow, h, h']

theorem top_subset {P D : Type} [Fintype D] (F : ℕ) (s : Book P D n) (t : Probe P D n) (c : Fin n) :
    (s.next F t ⊤).fits t.pair c ⊆ t.pass c := by
  rw [Book.fits_self, narrow, if_pos (WithTop.coe_lt_top _)]
  exact inter_subset_right

instance : Unique (Link 1 1 1) := ⟨⟨only⟩, fun _ => Subsingleton.elim _ _⟩

/-- Late tests that try the digits in turn, on the columns of `J` in turn. -/
def tryAll (J : Finset (Fin n)) : Plan 1 1 1 n b := fun h =>
  ⟨only, True, fun c => if ∃ hk : (pos h).1 < J.card, J.orderEmbOfFin rfl ⟨_, hk⟩ = c then numbered b (pos h).2 else univ,
    fun _ c => by split_ifs; exacts [.inr (card_numbered _ _), .inl rfl]⟩

theorem tryAll_finds (F : ℕ) (J : Finset (Fin n)) (Δ : Digits 1 1 1 n b) (hΔ : ∑ c ∈ J, (Δ only c).val ≤ F) :
    let s := Book.play F (tryAll J) Δ Book.start (J.card + F)
    s.fails only ≤ F ∧ J ⊆ s.known only ∧ (1 ≤ b → s.known only = J) := by
  let d := fun i => if h : i < J.card then (Δ only (J.orderEmbOfFin rfl ⟨i, h⟩)).val else 0
  have top : ∀ k, ∑ i ∈ range k, d i ≤ F := fun k => by
    refine (sum_le_sum_of_ne_zero (t := range J.card) fun i _ hi => mem_range.2 (by_contra fun e => hi (dif_neg e))).trans
      (le_trans (le_of_eq ?_) hΔ)
    refine (sum_fin_eq_sum_range fun i => (Δ only (J.orderEmbOfFin rfl i)).val).symm.trans ?_
    conv_rhs => rw [← J.map_orderEmbOfFin_univ rfl, sum_map]
    rfl
  have inv : ∀ t, let s := Book.play F (tryAll J) Δ Book.start t
      t = (pos s.view).1 + s.fails only ∧ s.fails only = ∑ i ∈ range (pos s.view).1, d i + (pos s.view).2 ∧
      (pos s.view).2 ≤ d (pos s.view).1 ∧ (∀ i : Fin J.card, i.val < (pos s.view).1 → J.orderEmbOfFin rfl i ∈ s.known only) ∧
      ∀ c ∉ J, s.fits only c = univ := fun t => by
    induction t with
    | zero => exact ⟨rfl, rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
    | succ t ih =>
      have fit := ((Book.fits_start Δ).play (F := F) (tryAll J) t).1
      rw [Book.play_succ]
      generalize Book.play F (tryAll J) Δ Book.start t = s at ih fit
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih
      have live : ¬ s.Refuses F (tryAll J s.view) := fun h => h.elim (fun h => by
        have := top ((pos s.view).1 + 1)
        rw [sum_range_succ] at this
        change F < s.fails only at h
        omega) fun h => h.2 trivial
      have grow := (fit.step (F := F) (tryAll J)).2.1 only
      have fit' := (fit.step (F := F) (tryAll J)).1
      rw [Book.step_taken _ _ live] at grow fit' ⊢
      have out : ∀ r, ∀ c ∉ J, (s.next F (tryAll J s.view) r).fits only c = univ := fun r c hc => by
        have e : (tryAll (b := b) J s.view).pass c = univ := if_neg fun ⟨_, e⟩ => hc (e ▸ orderEmbOfFin_mem ..)
        exact (congrFun (Book.fits_self (tryAll J s.view) r) c).trans (narrow_univ r (h5 c hc) e)
      by_cases hit : d (pos s.view).1 = (pos s.view).2
      · have e : firstMiss (tryAll (b := b) J s.view).pass (Δ (tryAll (b := b) J s.view).pair) = ⊤ := firstMiss_eq (fun c _ => by
          change Δ only c ∈ if _ then _ else _
          split_ifs with h
          · obtain ⟨hk, rfl⟩ := h
            exact mem_filter.2 ⟨mem_univ _, (dif_pos hk).symm.trans hit⟩
          · exact mem_univ _) fun c e => by simp at e
        rw [e] at grow fit' ⊢
        have ev : pos (s.next F (tryAll J s.view) ⊤).view = ((pos s.view).1 + 1, 0) := if_pos rfl
        have ef : (s.next F (tryAll J s.view) ⊤).fails only = s.fails only := (Book.fails_self _ _).trans (if_pos rfl)
        refine ⟨by rw [ev, ef]; omega, by rw [ev, ef, sum_range_succ]; omega, by rw [ev]; exact Nat.zero_le _, fun i hi => ?_, out _⟩
        rw [ev] at hi
        by_cases e' : i.val < (pos s.view).1
        · exact grow (h4 i e')
        · have ei : (pos s.view).1 = i.val := by omega
          refine mem_filter.2 ⟨mem_univ _, card_eq_one_of_subset (fit' only _) ?_ (card_numbered b (pos s.view).2)⟩
          exact (top_subset F s (tryAll J s.view) _).trans (Eq.subset (if_pos ⟨ei ▸ i.isLt, congrArg _ (Fin.ext ei)⟩))
      · have hk : (pos s.view).1 < J.card := by_contra fun e => hit (by have : d (pos s.view).1 = 0 := dif_neg e
                                                                        omega)
        have e : firstMiss (tryAll (b := b) J s.view).pass (Δ (tryAll (b := b) J s.view).pair) ≠ ⊤ := fun e => by
          have : Δ only _ ∈ if _ then _ else _ :=
            mem_of_lt_firstMiss (c := J.orderEmbOfFin rfl ⟨_, hk⟩) (e ▸ WithTop.coe_lt_top _)
          rw [if_pos ⟨hk, rfl⟩] at this
          exact hit ((dif_pos hk).trans (mem_filter.1 this).2)
        generalize firstMiss (tryAll (b := b) J s.view).pass (Δ (tryAll (b := b) J s.view).pair) = r at e grow
        have ev : pos (s.next F (tryAll J s.view) r).view = ((pos s.view).1, (pos s.view).2 + 1) := if_neg (by simpa using e)
        have ef : (s.next F (tryAll J s.view) r).fails only = s.fails only + 1 :=
          (Book.fails_self _ _).trans ((if_neg e).trans (if_pos trivial))
        exact ⟨by rw [ev, ef]; omega, by rw [ev, ef]; dsimp only; omega, by rw [ev]; dsimp only; omega,
          fun i hi => grow (h4 i (by rwa [ev] at hi)), out _⟩
  intro s
  obtain ⟨h1, h2, h3, h4, h5⟩ := inv (J.card + F)
  have live : s.fails only ≤ F := by
    have := top ((pos s.view).1 + 1)
    rw [sum_range_succ] at this
    change s.fails only = _ at h2
    change (pos s.view).2 ≤ d (pos s.view).1 at h3
    change _ = ∑ i ∈ range (pos s.view).1, d i + (pos s.view).2 at h2
    omega
  have sub : J ⊆ s.known only := fun c hc => by
    obtain ⟨i, rfl⟩ : c ∈ Set.range (J.orderEmbOfFin rfl) := by rwa [range_orderEmbOfFin]
    refine h4 i ?_
    change _ = (pos s.view).1 + s.fails only at h1
    change _ < (pos s.view).1
    omega
  refine ⟨live, sub, fun hb => Subset.antisymm (fun c hc => by_contra fun e => ?_) sub⟩
  have := (mem_filter.1 hc).2
  rw [h5 c e] at this
  have : b = 0 := by simpa using this
  omega

theorem sum_update {D : Type} [Fintype D] (c : Fin n) (f : (Fin n → D) → ℝ) :
    ∑ x, ∑ d, f (Function.update x c d) = Fintype.card D * ∑ x, f x := by
  have inv : Function.Involutive fun z : (Fin n → D) × D => (Function.update z.1 c z.2, z.1 c) := fun z => by simp
  rw [← Fintype.sum_prod_type', Fintype.sum_equiv inv.toPerm (fun z => f (Function.update z.1 c z.2)) (fun z => f z.1) fun _ => rfl,
    Fintype.sum_prod_type]
  simp [mul_sum]

theorem count_sum (J : Finset (Fin n)) : ∀ F, F < 2 ^ b → ∑ x : Fin n → Fin (2 ^ b), ind (∑ c ∈ J, (x c).val ≤ F) =
    Fintype.card (Fin n → Fin (2 ^ b)) * ((1 / 2 ^ b) ^ J.card * (F + J.card).choose J.card) := by
  induction J using Finset.induction_on with
  | empty => intro F _; simp [ind]
  | insert c J hc ih =>
    intro F hF
    have K0 : (0 : ℝ) < 2 ^ b := by positivity
    have e1 : ∀ (x : Fin n → Fin (2 ^ b)) d, ∑ i ∈ insert c J, (Function.update x c d i).val = d.val + ∑ i ∈ J, (x i).val :=
      fun x d => by
        rw [sum_insert hc, Function.update_self]
        exact congrArg _ (sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hc)])
    have e2 : ∀ d : ℕ, ∑ x : Fin n → Fin (2 ^ b), ind (d + ∑ i ∈ J, (x i).val ≤ F) = if d < F + 1 then
        Fintype.card (Fin n → Fin (2 ^ b)) * ((1 / 2 ^ b : ℝ) ^ J.card * (F - d + J.card).choose J.card) else 0 := fun d => by
      split_ifs with h
      · rw [← ih (F - d) (by omega)]
        exact sum_congr rfl fun x _ => congrArg ind (propext (by omega))
      · exact sum_eq_zero fun x _ => ind_neg (by omega)
    have e3 := sum_update c fun x : Fin n → Fin (2 ^ b) => ind (∑ i ∈ insert c J, (x i).val ≤ F)
    simp only [e1] at e3
    rw [sum_comm, sum_congr rfl fun d _ => e2 _, Fin.sum_univ_eq_sum_range (fun d => if d < F + 1 then
      Fintype.card (Fin n → Fin (2 ^ b)) * ((1 / 2 ^ b : ℝ) ^ J.card * (F - d + J.card).choose J.card) else 0), ← sum_filter,
      show (range (2 ^ b)).filter (· < F + 1) = range (F + 1) from by ext; simp; omega, ← mul_sum, ← mul_sum, ← Nat.cast_sum,
      ← sum_range_reflect, sum_congr rfl (g := fun i => (i + J.card).choose J.card) fun i hi => by
        rw [show F - (F + 1 - 1 - i) = i by have := mem_range.1 hi; omega], Nat.sum_range_add_choose, card_digit] at e3
    rw [card_insert_of_notMem hc, ← add_assoc, pow_succ, ← mul_right_inj' K0.ne', ← e3]
    field_simp

theorem count_only (J : Finset (Fin n)) {F : ℕ} (hF : F < 2 ^ b) : ∑ Δ : Digits 1 1 1 n b, ind (∑ c ∈ J, (Δ only c).val ≤ F) =
    Fintype.card (Digits 1 1 1 n b) * ((1 / 2 ^ b) ^ J.card * (F + J.card).choose J.card) := by
  rw [Fintype.card_congr (Equiv.funUnique (Link 1 1 1) _), ← count_sum J F hF]
  exact Fintype.sum_equiv (Equiv.funUnique (Link 1 1 1) _) _ _ fun _ => rfl

/-- For one list and `F < 2^b` the count of lists is met. -/
theorem known_met {F : ℕ} (hg : g ≤ n) (hF : F < 2 ^ b) :
    ∃ σ : Plan 1 1 1 n b, chance (Reads F g σ) = (F + g).choose g / 2 ^ (g * b) := by
  obtain ⟨J, -, hJ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := g) (by simpa using hg)
  refine ⟨tryAll J, le_antisymm ((lostKnownClaim 1 1 1 n b F g (tryAll J)).trans (by simp)) ?_⟩
  have hC : (0 : ℝ) < Fintype.card (Digits 1 1 1 n b) := by exact_mod_cast Fintype.card_pos
  rw [chance_eq, le_div_iff₀ hC, mul_comm g, pow_mul, div_eq_mul_one_div, ← one_div_pow, mul_comm, mul_comm ((F + g).choose g : ℝ),
    ← hJ, ← count_only J hF]
  exact sum_le_sum fun Δ _ => ind_mono fun h =>
    ⟨_, only, (tryAll_finds F J Δ h).1, card_le_card (tryAll_finds F J Δ h).2.1⟩

/-- With 31 columns of 11 bits and two lost marks a prover makes nine columns known with chance `55 · 2^-99`. -/
theorem nine_known : ∃ σ : Plan 1 1 1 31 11, chance (Reads 2 9 σ) = 55 / 2 ^ 99 := by
  simpa [Nat.choose] using known_met (n := 31) (b := 11) (g := 9) (F := 2) (by norm_num) (by norm_num)

/-- Control: from `9 · 2047` lost marks on, nine of 31 columns of 11 bits become known at all digits. -/
theorem cap_needed : ∃ σ : Plan 1 1 1 31 11, ∀ F, 9 * 2047 ≤ F → ∀ Δ, Reads F 9 σ Δ := by
  obtain ⟨J, -, hJ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 31))) (n := 9) (by simp)
  refine ⟨tryAll J, fun F hF Δ => ?_⟩
  have h : ∑ c ∈ J, (Δ only c).val ≤ F :=
    (sum_le_card_nsmul J _ 2047 fun c _ => by have := (Δ only c).isLt; omega).trans (by rwa [hJ, smul_eq_mul])
  exact ⟨_, only, (tryAll_finds F J Δ h).1, hJ.ge.trans (card_le_card (tryAll_finds F J Δ h).2.1)⟩

theorem picks (F : ℕ) (hb : 1 ≤ b) (x : Finset (Fin n)) (Δ : Digits 1 1 1 n b) (h : ∑ c ∈ x, (Δ only c).val ≤ F) :
    Picks (· = ·) F (tryAll ∅) 0 (fun _ => 0) (fun _ => univ) (fun _ _ => 0) (fun _ J x => J 0 = x) tryAll (Δ, x) :=
  ⟨_, fun _ => x, fun j _ => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact ⟨(tryAll_finds F x Δ h).1, ((tryAll_finds F x Δ h).2.2 hb).symm⟩, fun j hj => absurd (mem_univ j) hj, rfl⟩

/-- The factor `ψ_F` is met for one list. The fresh value is a uniform set of columns, the event of a family is that it equals
this set, with chance `ε = 2^-n`, and the prover tries the digits of the set that shows. It wins with chance `ψ_F ε`, in both readings
of the family. -/
theorem choice_met {F : ℕ} (hb : 1 ≤ b) (hF : F < 2 ^ b) :
    let B := fun (_ : List (Shown n)) (J : Fin 1 → Finset (Fin n)) (x : Finset (Fin n)) => J 0 = x
    let E := fun R => Picks (b := b) (q := 1) R F (tryAll ∅) 0 (fun _ => 0) (fun _ => univ) (fun _ _ => 0) B tryAll
    (∀ h J, chance (B h J) ≤ 1 / 2 ^ n) ∧ chance (E (· ⊆ ·)) = psi n b F * (1 / 2 ^ n) ∧ chance (E (· = ·)) = psi n b F * (1 / 2 ^ n) := by
  intro B E
  have hB : ∀ h J, chance (B h J) ≤ 1 / 2 ^ n := fun h J => by
    rw [chance_eq, sum_eq_single (J 0) (fun x _ e => ind_neg e.symm) fun e => absurd (mem_univ _) e, ind_pos rfl]
    simp
  have up : chance (E (· ⊆ ·)) ≤ psi n b F * (1 / 2 ^ n) :=
    (lostRowsClaim 1 1 1 n b F _ _ (tryAll ∅) 0 (fun _ => 0) (fun _ => univ) (fun _ _ => 0) B tryAll hB).trans_eq (by simp)
  have mid : chance (E (· = ·)) ≤ chance (E (· ⊆ ·)) :=
    chance_mono' fun ω ⟨t, J, h1, h2⟩ => ⟨t, J, fun j hj => ⟨(h1 j hj).1, (h1 j hj).2.le⟩, h2⟩
  have low : psi n b F * (1 / 2 ^ n) ≤ chance (E (· = ·)) := by
    have hC : (0 : ℝ) < Fintype.card (Digits 1 1 1 n b) := by exact_mod_cast Fintype.card_pos
    have : ∑ x : Finset (Fin n), ∑ Δ : Digits 1 1 1 n b, ind (∑ c ∈ x, (Δ only c).val ≤ F) ≤ ∑ x, ∑ Δ, ind (E (· = ·) (Δ, x)) :=
      sum_le_sum fun x _ => sum_le_sum fun Δ _ => ind_mono (picks F hb x Δ)
    rw [sum_congr rfl fun x _ => count_only x hF, ← mul_sum, sum_families] at this
    rw [chance_eq, Fintype.sum_prod_type_right, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin,
      le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) this
    push_cast
    field_simp
  exact ⟨hB, le_antisymm up (low.trans mid), le_antisymm (mid.trans up) low⟩

/-- Control: with 31 columns of 11 bits and 16 lost marks the play of `choice_met` wins with over `1.25 ε`, over the factor `ϑ` of kept marks. -/
theorem factor_grows : theta 31 11 < 1.25 ∧ 1.25 < psi 31 11 16 := by
  refine ⟨by norm_num [theta], ?_⟩
  refine lt_of_lt_of_le ?_ (sum_le_sum_of_subset_of_nonneg (s := range 2) (range_subset_range.2 (by norm_num))
    fun _ _ _ => by positivity)
  norm_num [sum_range_succ]

/-- Control: the formula for links needs some condition on `F`. With one column of one bit and `F = 2` it divides by zero and reads 1
in Lean, and the play of `choice_met` wins at all digits and values, against `ε = 1/2`. -/
theorem base_needed : phiLost 1 1 1 1 1 2 = 1 ∧ ∀ ω, Picks (n := 1) (b := 1) (q := 1) (· = ·) 2 (tryAll ∅) 0 (fun _ => 0) (fun _ => univ)
    (fun _ _ => 0) (fun _ J x => J 0 = x) tryAll ω := by
  refine ⟨by norm_num [phiLost, thetaLost, hull], fun ⟨Δ, x⟩ => picks 2 le_rfl x Δ ?_⟩
  refine (sum_le_card_nsmul x _ 1 fun c _ => by have := (Δ only c).isLt; omega).trans ?_
  have := card_le_univ x
  simp only [Fintype.card_fin, smul_eq_mul] at this ⊢
  omega

/-- On one list with `F = 0`, a prover that alters nothing passes each late test and learns nothing. -/
theorem idle (hb : 1 ≤ b) (Δ : Digits 1 1 1 n b) (t : ℕ) :
    (Book.play 0 (tryAll ∅) Δ Book.start (t + 1)).view.head? = some (some ⊤) ∧
      (Book.play 0 (tryAll ∅) Δ Book.start t).known only = ∅ := by
  have all : ∀ h c, (tryAll (b := b) (∅ : Finset (Fin n)) h).pass c = univ := fun h c => by simp [tryAll]
  have top : ∀ h, firstMiss (tryAll ∅ h).pass (Δ (tryAll (b := b) (∅ : Finset (Fin n)) h).pair) = ⊤ := fun h =>
    firstMiss_eq (fun c _ => all h c ▸ mem_univ _) fun c e => by simp at e
  have inv : ∀ t, (Book.play 0 (tryAll ∅) Δ Book.start t).fails only = 0 ∧
      ∀ c, (Book.play 0 (tryAll ∅) Δ Book.start t).fits only c = univ := fun t => by
    induction t with
    | zero => exact ⟨rfl, fun _ => rfl⟩
    | succ t ih =>
      rw [Book.play_succ, Book.step_taken _ _ fun h => h.elim (fun h => ih.1.not_gt h) fun h => h.2 trivial, top]
      exact ⟨(Book.fails_self _ _).trans ((if_pos rfl).trans ih.1),
        fun c => (congrFun (Book.fits_self _ _) c).trans (narrow_univ _ (ih.2 c) (all _ c))⟩
  refine ⟨?_, eq_empty_of_forall_notMem fun c hc => ?_⟩
  · rw [Book.play_succ, Book.step_taken _ _ fun h => h.elim (fun h => (inv t).1.not_gt h) fun h => h.2 trivial, top]
    rfl
  · have := (mem_filter.1 hc).2
    rw [(inv t).2] at this
    have : b = 0 := by simpa using this
    omega

/-- A test after which a failure counts one, be the test early or late. -/
def loose (F : ℕ) (σ : Plan 1 1 1 n b) (Δ : Digits 1 1 1 n b) (s : Book (Link 1 1 1) (Fin (2 ^ b)) n) :
    Book (Link 1 1 1) (Fin (2 ^ b)) n :=
  { Book.step F σ Δ s with fails := fun p => min ((Book.step F σ Δ s).fails p) (s.fails p + 1) }

/-- Early tests that raise a threshold by one after each pass, and name one digit after a failure. -/
def threshold : Plan 1 1 1 1 b := fun h =>
  ⟨only, False, fun _ => if (pos h).2 = 0 then univ.filter fun d => (pos h).1 < d.val else numbered b (pos h).1, False.elim⟩

/-- Control: if a failed test on free sets may be lost too, one lost mark gives a whole digit for sure, where the bound for
column tests is `2 · 2^-b`. -/
theorem plain_needed (Δ : Digits 1 1 1 1 b) :
    ∃ t, let s := (loose 1 threshold Δ)^[t] Book.start
      s.fails only ≤ 1 ∧ s.known only = univ := by
  have taken : ∀ s : Book (Link 1 1 1) (Fin (2 ^ b)) 1, s.fails only ≤ 1 → s.stored = ∅ → Book.step 1 threshold Δ s =
      s.next 1 (threshold s.view) (firstMiss (threshold s.view).pass (Δ only)) := fun s h1 h2 =>
    Book.step_taken _ _ fun h => h.elim h1.not_gt fun h => by simp [h2] at h
  have top : ∀ h, Δ only 0 ∈ (threshold h).pass 0 → firstMiss (threshold (b := b) h).pass (Δ only) = ⊤ := fun h e =>
    firstMiss_eq (fun c _ => Subsingleton.elim 0 c ▸ e) fun c e => by simp at e
  have inv : ∀ t ≤ (Δ only 0).val, let s := (loose 1 threshold Δ)^[t] Book.start
      pos s.view = (t, 0) ∧ s.fails only = 0 ∧ s.stored = ∅ ∧ s.Fits Δ := fun t => by
    induction t with
    | zero => exact fun _ => ⟨rfl, rfl, rfl, Book.fits_start Δ⟩
    | succ t ih =>
      intro ht
      rw [Function.iterate_succ_apply']
      obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
      generalize (loose 1 threshold Δ)^[t] Book.start = s at h1 h2 h3 h4
      have fit := (h4.step (F := 1) threshold).1
      unfold loose
      rw [taken s (by omega) h3, top _ (by simp [threshold, h1]; omega)] at fit ⊢
      refine ⟨(if_pos rfl).trans (by rw [h1]), ?_, (if_neg id).trans h3, fit⟩
      exact Nat.min_eq_zero_iff.2 (.inl ((Book.fails_self (threshold s.view) ⊤).trans ((if_pos rfl).trans h2)))
  refine ⟨(Δ only 0).val + 1 + 1, ?_⟩
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  obtain ⟨h1, h2, h3, h4⟩ := inv _ le_rfl
  generalize (loose 1 threshold Δ)^[(Δ only 0).val] Book.start = s at h1 h2 h3 h4
  have miss : firstMiss (threshold s.view).pass (Δ only) ≠ ⊤ := fun e => by
    have := mem_of_lt_firstMiss (c := 0) (e ▸ WithTop.coe_lt_top _)
    simp [threshold, h1] at this
  have : pos (loose 1 threshold Δ s).view = ((Δ only 0).val, 1) ∧ (loose 1 threshold Δ s).fails only ≤ 1 ∧
      (loose 1 threshold Δ s).stored = ∅ ∧ (loose 1 threshold Δ s).Fits Δ := by
    refine ⟨?_, (min_le_right _ _).trans (by omega), ?_, (h4.step (F := 1) threshold).1⟩ <;> unfold loose <;> rw [taken s (by omega) h3]
    · exact (if_neg (by simpa using miss)).trans (by rw [h1])
    · exact (if_neg id).trans h3
  generalize loose 1 threshold Δ s = s' at this
  obtain ⟨g1, g2, g3, g4⟩ := this
  have fit := (g4.step (F := 1) threshold).1
  have e : (threshold s'.view).pass 0 = numbered b (Δ only 0).val := by simp [threshold, g1]
  unfold loose
  rw [taken s' g2 g3, top _ (e ▸ mem_filter.2 ⟨mem_univ _, rfl⟩)] at fit ⊢
  refine ⟨(min_le_left _ _).trans (((Book.fails_self (threshold s'.view) ⊤).trans (if_pos rfl)).trans_le g2),
    eq_univ_of_forall fun c => mem_filter.2 ⟨mem_univ _, ?_⟩⟩
  obtain rfl : c = 0 := Subsingleton.elim _ _
  exact card_eq_one_of_subset (fit only 0) ((top_subset 1 s' (threshold s'.view) 0).trans e.subset) (card_numbered b _)

end Glaze.Links.Witness.Lost

end

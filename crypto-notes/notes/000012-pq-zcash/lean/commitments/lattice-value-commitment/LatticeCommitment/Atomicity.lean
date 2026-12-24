import LatticeCommitment.Leftover

/-! The combinatorial core of atomicity (Theorem 3), for parts that are created and shown adaptively in one run. -/
open Finset BigOperators FiniteLaw Function

namespace LatticeCommitment

/-- The honest commitments: the part of each, which are opened, and which parts are shown. -/
structure Parts (I P : Type*) where
  part : I → P
  opened : I → Prop
  shown : P → Prop

/-- What the experiment extracts for one close: how often each honest commitment is an input, the set J of the honest
close that it reuses, the randomness r' of the other inputs, and the vector S₀. -/
structure Attempt (I ι : Type*) where
  μ : I → ℕ
  J : Finset I
  others : List (ι → ℤ)
  S₀ : ι → ℤ

/-- An attacker once it holds every K r_i. It asks for sums of the honest r_i over sets of its choice, one after another.
At the end it reports the parts that it requested and its attempt. -/
inductive Strategy (I P ι : Type*)
  | ask (T : Finset I) (next : (ι → ℤ) → Strategy I P ι)
  | done (s : Parts I P) (a : Attempt I ι)

/-- The sets that were asked for, the parts and the attempt. -/
structure Outcome (I P ι : Type*) where
  asked : List (Finset I)
  parts : Parts I P
  attempt : Attempt I ι

variable {I P ι V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] {q : ℕ}
  (K : (ι → ℤ) →+ Out V q) (s : Parts I P)

namespace Attempt
variable (a : Attempt I ι) (r : I → ι → Fin 2)

def S : ι → ℤ := ∑ i ∈ a.J, bits (r i) + a.S₀
def ν (i : I) : ℤ := a.μ i - if i ∈ a.J then 1 else 0
def y : ι → ℤ := ∑ i, a.μ i • bits (r i) + a.others.sum - a.S r

/-- The close has at most N inputs, and S is in range with AS = top(C). -/
def Accepted (N : ℕ) : Prop :=
  ∑ i, a.μ i + a.others.length ≤ N ∧ (∀ r' ∈ a.others, InRange 1 r') ∧ InRange N (a.S r) ∧
    (K (a.S r)).1 = ∑ i, a.μ i • (K (bits (r i))).1 + (a.others.map fun r' => (K r').1).sum

/-- Events (a) and (b) of the atomicity game. -/
def Wins : Prop :=
  (∃ i, ¬ s.opened i ∧ ¬ s.shown (s.part i) ∧ a.ν i ≠ 0) ∨
    ∃ i j, ¬ s.opened i ∧ ¬ s.opened j ∧ s.part i = s.part j ∧ a.ν i ≠ a.ν j

variable {K a r}

theorem inputs_range {N : ℕ} {μ : I → ℕ} {l : List (ι → ℤ)} (h1 : ∑ i, μ i + l.length ≤ N) (h2 : ∀ r' ∈ l, InRange 1 r') :
    InRange N (∑ i, μ i • bits (r i) + l.sum) := fun c => by
  have b1 : InRange l.length l.sum := by
    clear h1
    induction l with
    | nil => simp [InRange]
    | cons x l ih =>
      intro c
      have := ih (fun _ m => h2 _ (List.mem_cons_of_mem _ m)) c
      have := h2 x List.mem_cons_self c
      simp only [List.sum_cons, List.length_cons, Pi.add_apply]; omega
  have b2 : (0 : ℤ) ≤ ∑ i, μ i * bits (r i) c := sum_nonneg fun i _ => by unfold bits; positivity
  have b3 : ∑ i, μ i * bits (r i) c ≤ ∑ i, (μ i : ℤ) := sum_le_sum fun i _ =>
    mul_le_of_le_one_right (by positivity) (by have := (r i c).2; unfold bits; omega)
  have := b1 c
  have h1' : ∑ i, (μ i : ℤ) + l.length ≤ N := by exact_mod_cast h1
  simp only [Pi.add_apply, Finset.sum_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
  constructor <;> linarith

theorem inputs_top {μ : I → ℕ} {l : List (ι → ℤ)} : (K (∑ i, μ i • bits (r i) + l.sum)).1
    = ∑ i, μ i • (K (bits (r i))).1 + (l.map fun r' => (K r').1).sum := by
  rw [map_add, map_sum, map_list_sum, Prod.fst_add, Prod.fst_sum]
  simp only [map_nsmul, Prod.smul_fst, add_right_inj]
  induction l <;> simp [*]

theorem y_short {N : ℕ} (h : a.Accepted K r N) : (K (a.y r)).1 = 0 ∧ Bdd N (a.y r) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by rw [y, map_sub, Prod.fst_sub, h4, inputs_top, sub_self], fun c => ?_⟩
  have := inputs_range (r := r) h1 h2 c; have := h3 c
  rw [y, Pi.sub_apply, abs_le]
  constructor <;> linarith

theorem y_eq (a : Attempt I ι) (r : I → ι → Fin 2) : a.y r = ∑ i, a.ν i • bits (r i) - (a.S₀ - a.others.sum) := by
  simp only [y, S, ν, sub_smul, sum_sub_distrib, ite_smul, one_smul, zero_smul, sum_ite_mem, univ_inter, natCast_zsmul]
  abel
end Attempt

def Strategy.run (r : I → ι → Fin 2) : Strategy I P ι → Outcome I P ι
  | .ask T next => let o := (next (∑ i ∈ T, bits (r i))).run r; { o with asked := T :: o.asked }
  | .done s a => ⟨[], s, a⟩

/-- The outcome of an attacker that starts from the values K r_i. -/
def play (𝒜 : (I → Out V q) → Strategy I P ι) (r : I → ι → Fin 2) : Outcome I P ι := (𝒜 fun i => K (bits (r i))).run r

/-- The rules of the game. Each sum asked for is one opened r_i or the sum of a shown part, and the unopened commitments
of a part are numbered consecutively. -/
structure Outcome.Legal {h : ℕ} (o : Outcome (Fin h) P ι) : Prop where
  allowed : ∀ T ∈ o.asked, (∃ i, o.parts.opened i ∧ T = {i}) ∨ ∃ t, o.parts.shown t ∧ ∀ i, i ∈ T ↔ o.parts.part i = t
  consecutive : ∀ i j k, i ≤ j → j ≤ k → ¬ o.parts.opened i → ¬ o.parts.opened k → o.parts.part i = o.parts.part k →
    ¬ o.parts.opened j ∧ o.parts.part j = o.parts.part i

/-- The run is legal, and the close is accepted and wins, while y = Σ μ_i r_i + Σ r' - S does not solve SIS. -/
def Outcome.Breaks {h : ℕ} (N : ℕ) (r : Fin h → ι → Fin 2) (o : Outcome (Fin h) P ι) : Prop :=
  o.Legal ∧ o.attempt.Accepted K r N ∧ o.attempt.Wins o.parts ∧ ¬ SolvesSIS K N (o.attempt.y r)

omit [Fintype I] [DecidableEq I] in
theorem Strategy.run_congr {r r' : I → ι → Fin 2} (t : Strategy I P ι)
    (h : ∀ T ∈ (t.run r).asked, ∑ i ∈ T, bits (r i) = ∑ i ∈ T, bits (r' i)) : t.run r = t.run r' := by
  induction t with
  | done => rfl
  | ask T next ih =>
    simp only [run, List.forall_mem_cons] at h ⊢
    rw [← h.1, ih _ h.2]

omit [Fintype I] [DecidableEq I] in
theorem play_congr (𝒜 : (I → Out V q) → Strategy I P ι) {r r' : I → ι → Fin 2} (h1 : ∀ i, K (bits (r i)) = K (bits (r' i)))
    (h2 : ∀ T ∈ (play K 𝒜 r).asked, ∑ i ∈ T, bits (r i) = ∑ i ∈ T, bits (r' i)) : play K 𝒜 r = play K 𝒜 r' := by
  rw [play, Strategy.run_congr _ h2, play, funext h1]

variable [Fintype ι] [DecidableEq ι]

theorem expect_update (i : I) (G : (I → ι → Fin 2) → ℝ) : 𝔼 r, G r = 𝔼 r, 𝔼 u, G (update r i u) := by
  have hb : Function.Involutive fun p : (I → ι → Fin 2) × (ι → Fin 2) => (update p.1 i p.2, p.1 i) := fun p => by simp
  have := ((IsUnif.of_bijective hb.bijective).comp isUnif_fst) G
  rw [← univ_product_univ, expect_product] at this
  exact this.symm

theorem prob_update {P : (I → ι → Fin 2) → Prop} (i : I) : prob P = 𝔼 r, prob fun u => P (update r i u) :=
  expect_update i _

theorem expect_le_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] {F : Ω → ℝ} {c : ℝ} (h : ∀ ω, F ω ≤ c) : 𝔼 ω, F ω ≤ c := by
  simpa using expect_le_expect (s := univ) fun ω _ => h ω

theorem bits_inj {n : ℤ} (hn : n ≠ 0) {u u' : ι → Fin 2} (h : n • bits u = n • bits u') : u = u' := by
  by_contra e
  exact (bits_sub e).1 (sub_eq_zero.2 (smul_right_injective _ hn h))

theorem bits_add_eq {ρ σ : (ι → Fin 2) × (ι → Fin 2)} (h : addBits ρ = addBits σ) :
    bits ρ.1 + bits ρ.2 = bits σ.1 + bits σ.2 := funext fun c => by
  have := congrArg Fin.val (congrFun h c)
  simp only [addBits] at this
  simp only [bits, Pi.add_apply]; omega

theorem g_nonneg (L : ℝ) (m : ℕ) : 0 ≤ g L m := by
  unfold g binomialMean; positivity

/-- The chance that another bit vector fits both r + r' and the hash of r. -/
theorem cube_collision {Ky W : Type*} [Fintype Ky] [Nonempty Ky] [Fintype W] {f : Ky → (ι → Fin 2) → W} (hu : Universal f) :
    prob (fun x : Ky × (ι → Fin 2) × (ι → Fin 2) => ∃ σ, addBits σ = addBits x.2 ∧ σ.1 ≠ x.2.1 ∧ f x.1 σ.1 = f x.1 x.2.1)
      ≤ (3 / 2) ^ Fintype.card ι / Fintype.card W := by
  classical
  rw [prob, ← univ_product_univ, expect_product, expect_comm, ← mean_two_pow, ← expect_freeCount, expect_div]
  refine expect_le_expect fun ρ _ => le_trans ?_ ((prob_exists_le (fiber addBits (addBits ρ))
    fun σ k => σ.1 ≠ ρ.1 ∧ f k σ.1 = f k ρ.1).trans ((sum_le_card_nsmul _ _ (1 / (Fintype.card W : ℝ)) fun σ _ => ?_).trans ?_))
  · exact le_of_eq (by simp [prob, fiber])
  · by_cases e : σ.1 = ρ.1
    · simp [prob, e]
    · exact (prob_mono fun k h => h.2).trans (hu _ _ e)
  · simp [card_cube, div_eq_mul_inv]

variable [Fintype (Out V q)] {L : ℝ}

theorem case_a (hL : (Fintype.card (Out V q) : ℝ) = 2 ^ L) (𝒜 : _ → Strategy I P ι) (i : I) :
    prob (fun r => ((∀ T ∈ (play K 𝒜 r).asked, i ∉ T) ∧ (play K 𝒜 r).attempt.ν i ≠ 0) ∧ (play K 𝒜 r).attempt.y r = 0)
      ≤ 2 ^ (L - Fintype.card ι) := by
  classical
  rw [prob_update i]
  refine expect_le_const fun r => ?_
  set Ev : (ι → Fin 2) → Prop := fun u => _ ∧ _
  refine (prob_mono fun u hu => ?_).trans (guess_outsider hL (fun u => K (bits u))
    fun z => if h : ∃ u, Ev u ∧ K (bits u) = z then h.choose else 0)
  have h : ∃ u', Ev u' ∧ K (bits u') = K (bits u) := ⟨u, hu, rfl⟩
  rw [dif_pos h]
  obtain ⟨⟨⟨h1, h3⟩, h4⟩, h5⟩ := h.choose_spec
  generalize h.choose = u' at *
  have hv : play K 𝒜 (update r i u') = play K 𝒜 (update r i u) := by
    refine play_congr K 𝒜 (fun j => ?_) fun T m => sum_congr rfl fun j hj => ?_
    · by_cases e : j = i <;> simp [e, h5]
    · simp [show j ≠ i from fun e => h1 T m (e ▸ hj)]
  have h6 := hu.2
  rw [hv] at h3 h4
  rw [Attempt.y_eq, sub_eq_zero, ← add_sum_erase _ _ (mem_univ i)] at h4 h6
  refine bits_inj h3 ?_
  rw [← h6, update_self, update_self, sum_congr rfl fun j hj => by
    rw [update_of_ne (ne_of_mem_erase hj), ← update_of_ne (ne_of_mem_erase hj) u r]] at h4
  exact add_right_cancel h4

theorem case_b (hL : (Fintype.card (Out V q) : ℝ) = 2 ^ L) (𝒜 : _ → Strategy I P ι) (i j : I) :
    prob (fun r => ((∀ T ∈ (play K 𝒜 r).asked, i ∈ T ↔ j ∈ T) ∧ (play K 𝒜 r).attempt.ν i ≠ (play K 𝒜 r).attempt.ν j) ∧
      (play K 𝒜 r).attempt.y r = 0) ≤ g L (Fintype.card ι) := by
  classical
  by_cases hij : i = j
  · refine le_trans (prob_mono (Q := fun _ => False) fun r h => h.1.2 (by rw [hij])) ?_
    simp only [prob, if_false, Fintype.expect_const]
    exact g_nonneg ..
  rw [prob_update j, expect_update i]
  refine expect_le_const fun r => ?_
  let up (ρ : (ι → Fin 2) × (ι → Fin 2)) := update (update r i ρ.1) j ρ.2
  let Ev (ρ) : Prop := ((∀ T ∈ (play K 𝒜 (up ρ)).asked, i ∈ T ↔ j ∈ T) ∧
    (play K 𝒜 (up ρ)).attempt.ν i ≠ (play K 𝒜 (up ρ)).attempt.ν j) ∧ (play K 𝒜 (up ρ)).attempt.y (up ρ) = 0
  have : prob Ev ≤ g L (Fintype.card ι) := by
    refine (prob_mono fun ρ hρ => ?_).trans (guess_closer hL (fun u => K (bits u))
      fun ς z => if h : ∃ σ, Ev σ ∧ addBits σ = ς ∧ K (bits σ.1) = z then h.choose.1 else 0)
    have h : ∃ σ, Ev σ ∧ addBits σ = addBits ρ ∧ K (bits σ.1) = K (bits ρ.1) := ⟨ρ, hρ, rfl, rfl⟩
    rw [dif_pos h]
    obtain ⟨⟨⟨h1, h3⟩, h4⟩, h5, h6⟩ := h.choose_spec
    generalize h.choose = σ at *
    have hs := bits_add_eq h5
    have ui : ∀ τ, up τ i = τ.1 := fun τ => by simp [up, hij]
    have uj : ∀ τ, up τ j = τ.2 := fun τ => by simp [up]
    have ul : ∀ l, l ≠ i → l ≠ j → up σ l = up ρ l := fun l a b => by simp [up, a, b]
    have split : ∀ (T : Finset I) (F : I → ι → ℤ), i ∈ T → j ∈ T →
        ∑ l ∈ T, F l = F i + F j + ∑ l ∈ (T.erase i).erase j, F l := fun T F a b => by
      rw [add_assoc, add_sum_erase _ _ (mem_erase.2 ⟨Ne.symm hij, b⟩), add_sum_erase _ _ a]
    have rest : ∀ (T : Finset I) (F : I → (ι → Fin 2) → ι → ℤ),
        ∑ l ∈ (T.erase i).erase j, F l (up σ l) = ∑ l ∈ (T.erase i).erase j, F l (up ρ l) := fun T F =>
      sum_congr rfl fun l hl => by rw [ul l (ne_of_mem_erase (mem_of_mem_erase hl)) (ne_of_mem_erase hl)]
    have hv : play K 𝒜 (up σ) = play K 𝒜 (up ρ) := by
      refine play_congr K 𝒜 (fun l => ?_) fun T m => ?_
      · by_cases a : l = i
        · rw [a, ui, ui, h6]
        by_cases b : l = j
        · have := congrArg K hs
          rw [map_add, map_add, h6, add_right_inj] at this
          rw [b, uj, uj, this]
        · rw [ul l a b]
      · by_cases e : i ∈ T
        · rw [split _ _ e ((h1 T m).1 e), split _ (fun l => bits (up ρ l)) e ((h1 T m).1 e),
            rest _ fun _ => bits, ui, ui, uj, uj, hs]
        · exact sum_congr rfl fun l hl => by rw [ul l (fun a => e (a ▸ hl)) fun a => e ((h1 T m).2 (a ▸ hl))]
    have h7 := hρ.2
    rw [hv] at h3 h4
    rw [Attempt.y_eq, sub_eq_zero, split _ _ (mem_univ _) (mem_univ _), ui, uj] at h4 h7
    rw [← h7, rest _ fun l u => (play K 𝒜 (up ρ)).attempt.ν l • bits u, add_left_inj, eq_sub_of_add_eq' hs] at h4
    refine bits_inj (sub_ne_zero.2 h3) ?_
    rw [smul_sub, smul_add] at h4
    rw [sub_smul, sub_smul]
    linear_combination (exp := 1) h4
  rwa [prob, ← univ_product_univ, expect_product] at this

theorem exists_step {h : ℕ} {f : Fin h → ℤ} {i j : Fin h} (hij : i ≤ j) (hf : f i ≠ f j) :
    ∃ k l : Fin h, (l : ℕ) = k + 1 ∧ i ≤ k ∧ l ≤ j ∧ f k ≠ f l := by
  obtain ⟨j, hj⟩ := j
  induction j, (show i.1 ≤ j from hij) using Nat.le_induction with
  | base => exact (hf rfl).elim
  | succ j le ih =>
    by_cases e : f i = f ⟨j, by omega⟩
    · exact ⟨⟨j, by omega⟩, ⟨j + 1, hj⟩, rfl, le, le_rfl, e ▸ hf⟩
    · obtain ⟨k, l, a, b, c, d⟩ := ih _ le e
      exact ⟨k, l, a, b, c.trans (Nat.le_succ j), d⟩

/-- **Theorem 3, combinatorial core.** Fix the key, and let the h honest r_i be uniform. Every attacker breaks atomicity
without y solving SIS with probability at most h (2^(L-m) + g). -/
theorem atomicity (hL : (Fintype.card (Out V q) : ℝ) = 2 ^ L) (N : ℕ) {h : ℕ} (𝒜 : _ → Strategy (Fin h) P ι) :
    prob (fun r => (play K 𝒜 r).Breaks K N r) ≤ h * (2 ^ (L - Fintype.card ι) + g L (Fintype.card ι)) := by
  classical
  let next (i : Fin h) : Fin h := if c : i + 1 < h then ⟨i + 1, c⟩ else i
  refine (prob_mono ?_).trans ((prob_exists_le univ _).trans ((sum_le_card_nsmul _ _ _ fun i _ =>
    (prob_or_le _ _).trans (add_le_add (case_a K hL 𝒜 i) (case_b K hL 𝒜 i (next i)))).trans (by simp [mul_add])))
  rintro r ⟨⟨h0, hc⟩, h1, h2, h3⟩
  have hy : (play K 𝒜 r).attempt.y r = 0 := by by_contra e; exact h3 ⟨e, Attempt.y_short h1⟩
  generalize play K 𝒜 r = o at *
  rcases h2 with ⟨i, a, b, c⟩ | ⟨i, j, hi, hj, hp, hne⟩
  · refine ⟨i, mem_univ _, Or.inl ⟨⟨fun T m e => ?_, c⟩, hy⟩⟩
    rcases h0 T m with ⟨j, o, rfl⟩ | ⟨t, o, w⟩
    exacts [a (mem_singleton.1 e ▸ o), b ((w i).1 e ▸ o)]
  · wlog le : i ≤ j generalizing i j
    · exact this j i hj hi hp.symm hne.symm (not_le.1 le).le
    obtain ⟨k, l, e, ik, lj, d⟩ := exists_step le hne
    have kl : k ≤ l := by show k.1 ≤ l.1; omega
    obtain ⟨k1, k2⟩ := hc i k j ik (kl.trans lj) hi hj hp
    obtain ⟨l1, l2⟩ := hc i l j (ik.trans kl) lj hi hj hp
    have : next k = l := by simp only [next, ← e, l.2, dite_true]
    refine ⟨k, mem_univ _, Or.inr ⟨⟨fun T m => ?_, this ▸ d⟩, hy⟩⟩
    rcases h0 T m with ⟨n, o, rfl⟩ | ⟨t, -, w⟩
    · simp only [this, mem_singleton]
      exact iff_of_false (fun e => k1 (e ▸ o)) fun e => l1 (e ▸ o)
    · rw [this, w, w, k2, l2]

omit [Fintype ι] [DecidableEq ι] [Fintype (Out V q)] in
/-- Whoever knows the honest randomness makes any attempt with at most N inputs accepted, with y = 0. -/
theorem known_randomness {N : ℕ} (r : I → ι → Fin 2) (μ : I → ℕ) (J : Finset I) (others : List (ι → ℤ))
    (hN : ∑ i, μ i + others.length ≤ N) (ho : ∀ r' ∈ others, InRange 1 r') :
    let a : Attempt I ι := ⟨μ, J, others, ∑ i, μ i • bits (r i) + others.sum - ∑ i ∈ J, bits (r i)⟩
    a.Accepted K r N ∧ a.y r = 0 := by
  refine ⟨⟨hN, ho, ?_, ?_⟩, by simp [Attempt.y, Attempt.S]⟩ <;> simp only [Attempt.S, add_sub_cancel]
  · exact Attempt.inputs_range hN ho
  · exact Attempt.inputs_top

omit [Fintype ι] [DecidableEq ι] [Fintype (Out V q)] in
/-- So after any legal run, such an attempt breaks atomicity as soon as it wins. -/
theorem known_randomness_breaks {N h : ℕ} (r : Fin h → ι → Fin 2) (o : Outcome (Fin h) P ι) (hl : o.Legal)
    (hN : ∑ i, o.attempt.μ i + o.attempt.others.length ≤ N) (ho : ∀ r' ∈ o.attempt.others, InRange 1 r')
    (hS : o.attempt.S₀ = ∑ i, o.attempt.μ i • bits (r i) + o.attempt.others.sum - ∑ i ∈ o.attempt.J, bits (r i))
    (hw : o.attempt.Wins o.parts) : o.Breaks K N r := by
  obtain ⟨T, s, μ, J, others, _⟩ := o
  dsimp only at hS
  subst hS
  exact ⟨hl, (known_randomness K r μ J others hN ho).1, hw, fun e => e.1 (known_randomness K r μ J others hN ho).2⟩

omit [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι] [Fintype (Out V q)] in
/-- The second set may depend on the values K r_i and on the first sum, and the report on both sums. -/
theorem play_two (T : (I → Out V q) → Finset I) (T' : (I → Out V q) → (ι → ℤ) → Finset I)
    (s : (ι → ℤ) → (ι → ℤ) → Parts I P) (a : (ι → ℤ) → (ι → ℤ) → Attempt I ι) (r : I → ι → Fin 2) :
    let c i := K (bits (r i)); let S := ∑ i ∈ T c, bits (r i); let S' := ∑ i ∈ T' c S, bits (r i)
    play K (fun c => .ask (T c) fun S => .ask (T' c S) fun S' => .done (s S S') (a S S')) r
      = ⟨[T c, T' c S], s S S', a S S'⟩ := rfl

omit [Fintype I] [Fintype ι] [DecidableEq ι] [Fintype (Out V q)] in
/-- An attempt wins if an unopened commitment of a part that is not shown is added, repeated or dropped, or if two unopened
commitments of one part are treated differently. An honest close, used as it was proved, does not win. -/
theorem wins_iff (a : Attempt I ι) : a.Wins s ↔
    (∃ i, ¬ s.opened i ∧ ¬ s.shown (s.part i) ∧ a.μ i ≠ if i ∈ a.J then 1 else 0) ∨
    ∃ i j, ¬ s.opened i ∧ ¬ s.opened j ∧ s.part i = s.part j ∧
      (a.μ i + if j ∈ a.J then 1 else 0) ≠ a.μ j + if i ∈ a.J then 1 else 0 := by
  refine or_congr (exists_congr fun i => ?_) (exists₂_congr fun i j => ?_) <;>
    simp only [Attempt.ν, and_congr_right_iff] <;> intros <;> split_ifs <;> omega

omit [Fintype ι] [DecidableEq ι] [Fintype (Out V q)] in
/-- The exceptions in events (a) and (b) are needed. An opened commitment, or a whole shown part, can be closed afresh by
a legal attacker, always, and the reduction's vector is zero. -/
theorem shown_part_moves {N h : ℕ} (s : Parts (Fin h) P) (hs : (Outcome.mk (ι := ι) [] s ⟨0, ∅, [], 0⟩).Legal)
    {T : Finset (Fin h)} (hT : (∃ i, s.opened i ∧ T = {i}) ∨ ∃ t, s.shown t ∧ ∀ i, i ∈ T ↔ s.part i = t) (hN : T.card ≤ N)
    (r : Fin h → ι → Fin 2) :
    let o := play K (fun _ => .ask T fun S => .done s ⟨fun i => if i ∈ T then 1 else 0, ∅, [], S⟩) r
    o.Legal ∧ o.attempt.Accepted K r N ∧ (∀ i ∈ T, o.attempt.ν i = 1) ∧ o.attempt.y r = 0 := by
  have := known_randomness K r (fun i => if i ∈ T then 1 else 0) ∅ [] (N := N) (by simpa using hN) (by simp)
  simp only [ite_smul, one_smul, zero_smul, sum_ite_mem, univ_inter, List.sum_nil, add_zero, sum_empty, sub_zero] at this
  exact ⟨⟨by simpa [play, Strategy.run] using hT, hs.2⟩, this.1, by simp +contextual [play, Strategy.run, Attempt.ν], this.2⟩

/-- The numbering rule admits several parts with opened leaves: here parts of three and two, each with one opened. -/
theorem two_parts_legal : (Outcome.mk (ι := ι) [{0}, {3, 4}, {4}] ⟨![0, 0, 0, 1, 1], (· ∈ ({0, 4} : Finset (Fin 5))), (· = 1)⟩
    ⟨0, ∅, [], 0⟩).Legal := ⟨by simp only [exists_eq_left]; decide, by simp only; decide⟩

/-- An attacker of unbounded time against a shown part of two: it asks for the part sum, looks for r_0 that fits it and the
first commitment, and closes that commitment alone. -/
noncomputable def splitter (c : Fin 2 → Out V q) : Strategy (Fin 2) Unit ι :=
  .ask univ fun S => .done ⟨fun _ => (), fun _ => False, fun _ => True⟩ ⟨![1, 0], ∅, [],
    bits (Classical.epsilon fun u => (∃ u', bits u + bits u' = S) ∧ K (bits u) = c 0)⟩

/-- The term g is needed. Over a universal family of keys, the splitter fails with probability at most (3/2)^m / 2^L. -/
theorem splitter_wins {Ky : Type*} [Fintype Ky] [Nonempty Ky] (K : Ky → (ι → ℤ) →+ Out V q)
    (hu : Universal fun k r => K k (bits r)) {N : ℕ} (hN : 1 ≤ N) :
    prob (fun x : Ky × (ι → Fin 2) × (ι → Fin 2) =>
      ¬ (play (K x.1) (splitter (K x.1)) ![x.2.1, x.2.2]).Breaks (K x.1) N ![x.2.1, x.2.2])
      ≤ (3 / 2) ^ Fintype.card ι / Fintype.card (Out V q) := by
  classical
  refine (prob_mono ?_).trans (cube_collision hu)
  rintro ⟨k, r, r'⟩ hx
  obtain ⟨⟨u', h1⟩, h2⟩ := Classical.epsilon_spec
    (p := fun u => (∃ u', bits u + bits u' = bits r + bits r') ∧ K k (bits u) = K k (bits r)) ⟨r, ⟨r', rfl⟩, rfl⟩
  simp only [play, splitter, Strategy.run, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hx
  generalize Classical.epsilon (α := ι → Fin 2) _ = u at *
  refine ⟨(u, u'), funext fun c => Fin.ext ?_, fun e => hx ?_, h2⟩
  · have := congrFun h1 c
    simp only [bits, Pi.add_apply] at this
    simp only [addBits]; omega
  · obtain rfl : u = r := e
    exact known_randomness_breaks _ _ _ ⟨by simp, by simp⟩ (by simpa using hN) (by simp) (by simp)
      (Or.inr ⟨0, 1, by simp [Attempt.ν]⟩)

#print axioms atomicity
#print axioms known_randomness
#print axioms known_randomness_breaks
#print axioms play_two
#print axioms wins_iff
#print axioms shown_part_moves
#print axioms two_parts_legal
#print axioms splitter_wins
end LatticeCommitment

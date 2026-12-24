import LatticeCommitment.RandomLimbs
import LatticeCommitment.Leftover

/-! What the closer sees (Lemma 5), and the statistical step of hiding (Theorem 2). -/
open ENNReal FiniteLaw PMF

namespace LatticeCommitment
variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] {q : ℕ} [Fintype (Out V q)] [DecidableEq (Out V q)]
  (K : (ι → ℤ) →+ Out V q)

/-- A part sum (Σ r_i, Σ x_i). -/
abbrev PartSum (ι : Type*) := (ι → ℤ) × (Fin 4 → ℤ)

/-- The law of (cv_1, …, cv_u, Σ r_i, Σ x_i) for independent uniform r_i and limbs x_i with the given laws. -/
noncomputable def partLaw : List (PMF (Fin 4 → ℤ)) → PMF (List (Out V q) × PartSum ι)
  | [] => .pure ([], 0)
  | p :: ps => (uniformOfFintype (ι → Fin 2)).bind fun r => p.bind fun x => (partLaw ps).map fun t =>
      ((K (bits r) + limbs V q x) :: t.1, (bits r, x) + t.2)

/-- The law of u independent uniform commitments. -/
noncomputable def uniformList (W : Type*) [Fintype W] [Nonempty W] : ℕ → PMF (List W)
  | 0 => .pure []
  | u + 1 => (uniformOfFintype W).bind fun z => (uniformList W u).map (z :: ·)

/-- Draw the first component from p, and the second from κ given the first. -/
noncomputable def attach {A B : Type*} (p : PMF A) (κ : A → PMF B) : PMF (A × B) := p.bind fun a => (κ a).map (a, ·)

/-- κ is a conditional law of the second component of J given the first. It is arbitrary where the first has
probability zero. -/
def IsConditional {A B : Type*} (J : PMF (A × B)) (κ : A → PMF B) : Prop := attach (J.map Prod.fst) κ = J

theorem exists_conditional {A B : Type*} [Nonempty B] (J : PMF (A × B)) : ∃ κ, IsConditional J κ := by
  classical
  have e : ∀ a, (J.map Prod.fst) a = ∑' b, J (a, b) := fun a => by
    rw [map_apply, ENNReal.tsum_prod', tsum_eq_single a fun a' h => by simp [h.symm]]; simp
  have fin : ∀ a, ∑' b, J (a, b) ≠ ⊤ := fun a => e a ▸ apply_ne_top _ a
  refine ⟨fun a => if h : ∑' b, J (a, b) = 0 then .pure (Classical.arbitrary B) else
    normalize (fun b => J (a, b)) h (fin a), PMF.ext fun ⟨a, b⟩ => ?_⟩
  rw [attach, bind_apply, tsum_eq_single a fun a' h => by simp [h.symm], e]
  have m : ∀ p : PMF B, (p.map (a, ·)) (a, b) = p b := fun p => by
    rw [map_apply, tsum_eq_single b fun b' h => by simp [h.symm], if_pos rfl]
  rw [m]
  split_ifs with h
  · rw [h, zero_mul, ENNReal.tsum_eq_zero.1 h b]
  · rw [normalize_apply, mul_left_comm, ENNReal.mul_inv_cancel h (fin a), mul_one]

variable (σ : ℝ) [Fact (0 < σ)]

/-- J_{u,V}: the first leaf holds the whole net. -/
noncomputable def netLaw : ℕ → ℤ → PMF (List (Out V q) × PartSum ι)
  | 0, _ => partLaw K []
  | u + 1, v => partLaw K (P σ v :: List.replicate u (P σ 0))

variable {σ}

theorem near_eps1 : Near (eps1 fun r => K (bits r)) ((uniformOfFintype (ι → Fin 2)).map fun r => K (bits r))
    (uniformOfFintype _) := by
  rw [eps1, near_iff_SD _ _ (SD_nonneg ..), toReal_map_uniform]
  exact le_of_eq (by congr 1; funext z; simp [unif])

theorem near_eps2 : Near (eps2 fun r => K (bits r)) ((uniformOfFintype _).map fun ρ => (addBits ρ, K (bits ρ.1)))
    ((uniformOfFintype _).map fun s : _ × Out V q => (addBits (ι := ι) s.1, s.2)) := by
  rw [eps2, near_iff_SD _ _ (SD_nonneg ..), toReal_map_uniform, toReal_map_uniform]

theorem mean_uniform_prod {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (g : A × B → ℝ≥0∞) :
    mean (uniformOfFintype _) g = mean (uniformOfFintype A) fun a => mean (uniformOfFintype B) fun b => g (a, b) := by
  simp only [mean, uniformOfFintype_apply, ENNReal.tsum_prod', ← ENNReal.tsum_mul_left, Fintype.card_prod, Nat.cast_mul]
  rw [ENNReal.mul_inv (by simp) (by simp)]; simp only [mul_assoc]

theorem mean_shift {W : Type*} [Fintype W] [AddCommGroup W] (c : W) (g : W → ℝ≥0∞) :
    mean (uniformOfFintype W) (fun z => g (z + c)) = mean (uniformOfFintype W) g := by
  simp only [mean, uniformOfFintype_apply]
  exact (Equiv.addRight c).tsum_eq fun z => _ * g z

/-- The commitments alone are within u ε₁ of uniform, for independent limbs with any laws. -/
theorem commitments_near (ps : List (PMF (Fin 4 → ℤ))) :
    Near (ps.length * eps1 fun r => K (bits r)) ((partLaw K ps).map Prod.fst) (uniformList _ ps.length) := by
  induction ps with
  | nil => simpa [partLaw, uniformList, pure_map] using Near.refl _
  | cons p ps ih =>
    have e0 : 0 ≤ eps1 fun r => K (bits r) := SD_nonneg ..
    intro g hg
    have step := near_eps1 K (fun z => mean p fun x => mean (uniformList _ ps.length) fun l => g ((z + limbs V q x) :: l))
      fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => hg _
    rw [mean_map, mean_comm (uniformOfFintype (Out V q))] at step
    simp only [mean_shift _ fun z => mean (uniformList _ ps.length) fun l => g (z :: l), mean_const] at step
    simp only [partLaw, uniformList, mean_map, mean_bind, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    rw [ofReal_add (by positivity) e0, add_comm (ENNReal.ofReal _), ← add_assoc]
    refine le_trans ?_ (add_le_add step le_rfl)
    rw [← mean_const (uniformOfFintype (ι → Fin 2)) (.ofReal _), ← mean_add]
    refine mean_mono fun r _ => ?_
    rw [← mean_const p (.ofReal _), ← mean_add]
    refine mean_mono fun x _ => ?_
    simpa only [mean_map] using ih (fun l => g (_ :: l)) fun _ => hg _

/-- **Lemma 5, last claim.** The same for any joint law of the limbs that is independent of the r_i. -/
theorem commitments_near_joint (u : ℕ) (μ : PMF (List (Fin 4 → ℤ))) (hμ : ∀ xs ∈ μ.support, xs.length = u) :
    Near (u * eps1 fun r => K (bits r)) (μ.bind fun xs => (partLaw K (xs.map .pure)).map Prod.fst) (uniformList _ u) := by
  rw [← bind_const μ (uniformList _ u)]
  exact Near.bind_right _ fun xs m => by simpa [hμ xs m] using commitments_near K (xs.map .pure)

theorem partLaw_cons {ε ε' : ℝ} {p p' : PMF (Fin 4 → ℤ)} {ps ps'} (h : Near ε p p') (h' : Near ε' (partLaw K ps) (partLaw K ps'))
    (h0 : 0 ≤ ε) (h0' : 0 ≤ ε') : Near (ε + ε') (partLaw K (p :: ps)) (partLaw K (p' :: ps')) :=
  Near.bind_right _ fun _ _ => (h.bind_left _).trans (Near.bind_right _ fun _ _ => h'.map _) h0 h0'

/-- One move: the values of two neighbouring leaves change, and their sum stays. -/
theorem one_move {ε : ℝ} (h0 : 0 ≤ ε) {p₁ p₂ p₁' p₂' : PMF (Fin 4 → ℤ)} (h : Near ε (conv p₁ p₂) (conv p₁' p₂')) (ps) :
    Near (2 * (eps2 fun r => K (bits r)) + ε) (partLaw K (p₁ :: p₂ :: ps)) (partLaw K (p₁' :: p₂' :: ps)) := by
  let up (ς : ι → Fin 3) : ι → ℤ := fun c => (ς c : ℕ)
  let out (ς : ι → Fin 3) (z : Out V q) (y : Fin 4 → ℤ) := (partLaw K ps).map fun t =>
    (z :: (K (up ς) + limbs V q y - z) :: t.1, (up ς, y) + t.2)
  let rest (a b : PMF (Fin 4 → ℤ)) (s : (ι → Fin 3) × Out V q) :=
    a.bind fun x => b.bind fun x' => out s.1 (s.2 + limbs V q x) (x + x')
  let mid (a b : PMF (Fin 4 → ℤ)) := (conv a b).bind fun y => (uniformOfFintype _).bind fun ρ =>
    (uniformOfFintype _).bind fun z => out (addBits ρ) z y
  have e0 : 0 ≤ eps2 fun r => K (bits r) := SD_nonneg ..
  have hop : ∀ a b, Near (eps2 fun r => K (bits r)) (partLaw K (a :: b :: ps)) (mid a b) := fun a b g hg => by
    have := (near_eps2 K).bind_left (rest a b) g hg
    simp only [mean_bind, mean_map, mean_uniform_prod, rest] at this
    convert this using 1
    · simp only [partLaw, mean_bind, mean_map, out]
      congr 1; funext r; rw [mean_comm]
      congr 1; funext r'; congr 1; funext x; congr 1; funext x'; congr 1; funext t
      have : up (addBits (r, r')) = bits r + bits r' := funext fun c => by simp [up, addBits, bits]
      have e : K (bits r) + K (bits r') + (limbs V q x + limbs V q x') - (K (bits r) + limbs V q x)
          = K (bits r') + limbs V q x' := by abel
      rw [this, map_add, map_add, e, ← add_assoc]; rfl
    · simp only [mid, conv, mean_bind, mean_map, mean_uniform_prod]
      congr 1
      symm
      simp only [mean_comm (uniformOfFintype (Out V q)) a, mean_comm (uniformOfFintype (Out V q)) b,
        mean_comm (uniformOfFintype (ι → Fin 2)) a, mean_comm (uniformOfFintype (ι → Fin 2)) b]
      congr 1; funext x; congr 1; funext x'; congr 1; funext r; congr 1; funext r'
      exact mean_shift _ fun z => mean (out _ z _) g
  exact (((hop p₁ p₂).trans (h.bind_left _) e0 h0).trans (hop p₁' p₂').symm (by positivity) e0).mono (by linarith)

/-- δ(K) = ε₁ + 2ε₂ + γ. -/
noncomputable def δ (σ : ℝ) : ℝ := (eps1 fun r => K (bits r)) + 2 * (eps2 fun r => K (bits r)) + γ σ

theorem γ_nonneg (σ : ℝ) : 0 ≤ γ σ := by have := η_nonneg σ; have := η_nonneg (σ / √2); unfold γ; positivity

theorem pour (h : η (σ / √2) < 1) (v : ℤ) (vs : List ℤ) :
    Near (vs.length * (2 * (eps2 fun r => K (bits r)) + γ σ)) (partLaw K ((v :: vs).map (P σ)))
      (netLaw K σ (vs.length + 1) (v :: vs).sum) := by
  induction vs generalizing v with
  | nil => simpa [netLaw] using Near.refl _
  | cons w vs ih =>
    have e0 : 0 ≤ eps2 fun r => K (bits r) := SD_nonneg ..
    have := γ_nonneg σ
    refine ((partLaw_cons K (.refl (P σ v)) (ih w) le_rfl (by positivity)).trans
      (one_move K this (limbs_sum h (v₂' := 0) (add_zero _).symm) _) (by positivity) (by positivity)).mono (le_of_eq ?_)
    simp; ring

variable {τ : ℝ} {samp : ℤ → PMF (Fin 4 → ℤ)}

theorem samp_near (hs : IsSampler σ τ samp) (h0 : 0 ≤ τ) {vs : List ℤ} (hv : ∀ v ∈ vs, |v| ≤ 2 ^ 67) :
    Near (vs.length * τ) (partLaw K (vs.map samp)) (partLaw K (vs.map (P σ))) := by
  induction vs with
  | nil => simpa using Near.refl _
  | cons v vs ih =>
    exact (partLaw_cons K (hs v (hv v List.mem_cons_self)).2 (ih fun w m => hv w (List.mem_cons_of_mem _ m)) h0
      (by positivity)).mono (le_of_eq (by simp; ring))

/-- A part as committed is close to J_{u,V}, which depends on the values only through their number and net. -/
theorem part_near_net (h : η (σ / √2) < 1) (hs : IsSampler σ τ samp) (h0 : 0 ≤ τ) {vs : List ℤ}
    (hv : ∀ v ∈ vs, |v| ≤ 2 ^ 67) :
    Near (vs.length * τ + (vs.length - 1 : ℕ) * (2 * (eps2 fun r => K (bits r)) + γ σ))
      (partLaw K (vs.map samp)) (netLaw K σ vs.length vs.sum) := by
  have e0 : 0 ≤ eps2 fun r => K (bits r) := SD_nonneg ..
  have := γ_nonneg σ
  refine (samp_near K hs h0 hv).trans ?_ (by positivity) (by positivity)
  cases vs with
  | nil => simpa [netLaw] using Near.refl _
  | cons v vs => exact pour K h v vs

/-- The efficient simulation of a shown part: commit honestly to the net and to zeros. -/
theorem part_near_simulated (h : η (σ / √2) < 1) (hs : IsSampler σ τ samp) (h0 : 0 ≤ τ) {v : ℤ} {vs : List ℤ}
    (hv : ∀ w ∈ v :: vs, |w| ≤ 2 ^ 67) (hV : |(v :: vs).sum| ≤ 2 ^ 67) :
    Near (2 * (vs.length + 1) * τ + vs.length * (2 * (eps2 fun r => K (bits r)) + γ σ))
      (partLaw K ((v :: vs).map samp)) (partLaw K (((v :: vs).sum :: List.replicate vs.length 0).map samp)) := by
  have e0 : 0 ≤ eps2 fun r => K (bits r) := SD_nonneg ..
  have := γ_nonneg σ
  have a := (samp_near K hs h0 (vs := (v :: vs).sum :: List.replicate vs.length 0) (by
    simp only [List.forall_mem_cons]
    exact ⟨hV, fun w m => by simp [List.eq_of_mem_replicate m]⟩)).symm
  rw [List.map_cons, List.map_replicate] at a
  exact ((part_near_net K h hs h0 hv).trans a (by positivity) (by positivity)).mono (le_of_eq (by simp; ring))

/-- **Lemma 5.** The ideal law draws uniform commitments, and the sum from J_{u,V} conditioned on them. -/
theorem one_part (h : η (σ / √2) < 1) (hs : IsSampler σ τ samp) (h0 : 0 ≤ τ) {vs : List ℤ} (hv : ∀ v ∈ vs, |v| ≤ 2 ^ 67)
    {κ} (hκ : IsConditional (netLaw K σ vs.length vs.sum) κ) :
    Near (vs.length * τ + (vs.length - 1 : ℕ) * (2 * (eps2 fun r => K (bits r)) + γ σ)
        + vs.length * eps1 fun r => K (bits r))
      (partLaw K (vs.map samp)) (attach (uniformList _ vs.length) κ) := by
  have e0 : 0 ≤ eps2 fun r => K (bits r) := SD_nonneg ..
  have e1 : 0 ≤ eps1 fun r => K (bits r) := SD_nonneg ..
  have := γ_nonneg σ
  refine (part_near_net K h hs h0 hv).trans ?_ (by positivity) (by positivity)
  rw [← hκ]
  refine Near.bind_left ?_ _
  cases vs with
  | nil => simpa [netLaw] using commitments_near K []
  | cons v vs => simpa [netLaw] using commitments_near K (P σ (v :: vs).sum :: List.replicate vs.length (P σ 0))

/-- Two parts with as many leaves and the same net look alike to a closer who sees the commitments and the part sum. -/
theorem same_net (h : η (σ / √2) < 1) (hs : IsSampler σ τ samp) (h0 : 0 ≤ τ) {vs vs' : List ℤ}
    (hv : ∀ v ∈ vs, |v| ≤ 2 ^ 67) (hv' : ∀ v ∈ vs', |v| ≤ 2 ^ 67) (hl : vs.length = vs'.length) (hn : vs.sum = vs'.sum) :
    Near (2 * (vs.length * (δ K σ + τ))) (partLaw K (vs.map samp)) (partLaw K (vs'.map samp)) := by
  have e0 : 0 ≤ eps2 fun r => K (bits r) := SD_nonneg ..
  have e1 : 0 ≤ eps1 fun r => K (bits r) := SD_nonneg ..
  have := γ_nonneg σ
  have a := part_near_net K h hs h0 hv'
  rw [← hl, ← hn] at a
  refine ((part_near_net K h hs h0 hv).trans a.symm (by positivity) (by positivity)).mono ?_
  have : ((vs.length - 1 : ℕ) : ℝ) ≤ vs.length := by exact_mod_cast Nat.sub_le _ _
  unfold δ
  nlinarith [mul_le_mul_of_nonneg_right this (show 0 ≤ 2 * (eps2 fun r => K (bits r)) + γ σ by positivity),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) vs.length) e1]

/-- The attacker together with the rest of the game, once proofs are simulated. In each round it names the values of the
unopened leaves of a new part, and moves to a new state on receiving the commitments and the part sum. At most
budget s further commitments are made from state s. -/
structure Process (St T : Type*) where
  request : St → List ℤ
  update : St → T → PMF St
  budget : St → ℕ
  range : ∀ s, ∀ v ∈ request s, |v| ≤ 2 ^ 67
  spend : ∀ s t, ∀ s' ∈ (update s t).support, budget s' + (request s).length ≤ budget s

/-- The state after n rounds, when requests are answered from the given laws. -/
noncomputable def Process.run {St T : Type*} (G : Process St T) (answer : List ℤ → PMF T) : ℕ → St → PMF St
  | 0, s => .pure s
  | n + 1, s => ((answer (G.request s)).bind (G.update s)).bind (G.run answer n)

/-- The process that keeps all answers and asks for the values next(answers so far), as long as its budget allows. -/
noncomputable def Process.ofRule {T : Type*} (next : List T → List ℤ) (hr : ∀ l, ∀ v ∈ next l, |v| ≤ 2 ^ 67) :
    Process (ℕ × List T) T where
  request s := if (next s.2).length ≤ s.1 then next s.2 else []
  update s t := .pure (s.1 - (next s.2).length, t :: s.2)
  budget s := s.1
  range s := by split_ifs; exacts [hr _, by simp]
  spend s t s' m := by rw [(mem_support_pure_iff ..).1 m]; split_ifs <;> simp <;> omega

/-- A process sees every answer whole, and its second request may be any function of the first answer. -/
theorem Process.ofRule_two {T : Type*} {next : List T → List ℤ} (hr) (answer : List ℤ → PMF T) {h : ℕ}
    (hh : ∀ t, (next []).length + (next [t]).length ≤ h) :
    ((Process.ofRule next hr).run answer 2 (h, [])).map Prod.snd
      = (answer (next [])).bind fun t => (answer (next [t])).map fun t' => [t', t] := by
  obtain ⟨t, -⟩ := (answer []).support_nonempty
  have h1 : (next []).length ≤ h := by have := hh t; omega
  have h2 : ∀ t, (next [t]).length ≤ h - (next []).length := fun t => by have := hh t; omega
  simp [Process.run, Process.ofRule, PMF.map, Function.comp_def, h1, h2]

theorem Process.hybrid {St T : Type*} (G : Process St T) {real ideal : List ℤ → PMF T} {c : ℝ} (h0 : 0 ≤ c)
    (h : ∀ s, Near ((G.request s).length * c) (real (G.request s)) (ideal (G.request s))) (n : ℕ) (s : St) :
    Near (G.budget s * c) (G.run real n s) (G.run ideal n s) := by
  induction n generalizing s with
  | zero => exact (Near.refl _).mono (by positivity)
  | succ n ih =>
    obtain ⟨t, -⟩ := (ideal (G.request s)).support_nonempty
    obtain ⟨s₀, m₀⟩ := (G.update s t).support_nonempty
    have le : (G.request s).length ≤ G.budget s := by have := G.spend s t s₀ m₀; omega
    refine ((((h s).bind_left _).bind_left _).trans
      (Near.bind_right (ε := (G.budget s - (G.request s).length : ℕ) * c) _ fun s' m => (ih s').mono ?_)
      (by positivity) (by positivity)).mono (le_of_eq ?_)
    · obtain ⟨t, -, m⟩ := (mem_support_bind_iff ..).1 m
      gcongr; have := G.spend s t s' m; omega
    · rw [Nat.cast_sub le]; ring

/-- **Theorem 2, statistical step.** With at most h honest commitments, chosen adaptively, the real answers and the
ideal ones lead to states within h (δ(K) + τ). The ideal answer depends only on the number of values and their net. -/
theorem hiding_parts (h : η (σ / √2) < 1) (hs : IsSampler σ τ samp) (h0 : 0 ≤ τ)
    {κ : ℕ → ℤ → List (Out V q) → PMF (PartSum ι)} (hκ : ∀ u v, IsConditional (netLaw K σ u v) (κ u v))
    {St : Type*} (G : Process St (List (Out V q) × PartSum ι)) (n : ℕ) (s : St) :
    Near (G.budget s * (δ K σ + τ)) (G.run (fun vs => partLaw K (vs.map samp)) n s)
      (G.run (fun vs => attach (uniformList _ vs.length) (κ vs.length vs.sum)) n s) := by
  have e0 : 0 ≤ eps2 fun r => K (bits r) := SD_nonneg ..
  have e1 : 0 ≤ eps1 fun r => K (bits r) := SD_nonneg ..
  have := γ_nonneg σ
  refine G.hybrid (by unfold δ; positivity) (fun s => (one_part K h hs h0 (G.range s) (hκ ..)).mono ?_) n s
  generalize G.request s = vs
  have : ((vs.length - 1 : ℕ) : ℝ) ≤ vs.length := by exact_mod_cast Nat.sub_le _ _
  unfold δ
  nlinarith [mul_le_mul_of_nonneg_right this (show 0 ≤ 2 * (eps2 fun r => K (bits r)) + γ σ by positivity)]

/-- The values to which the efficient simulator commits: the net, and zeros. -/
def netAndZeros : ℕ → ℤ → List ℤ
  | 0, _ => []
  | u + 1, v => v :: List.replicate u 0

/-- The same with the efficient simulator, which runs the honest algorithm on the net and zeros. -/
theorem hiding_simulated (h : η (σ / √2) < 1) (hs : IsSampler σ τ samp) (h0 : 0 ≤ τ)
    {St : Type*} (G : Process St (List (Out V q) × PartSum ι)) (hV : ∀ s, |(G.request s).sum| ≤ 2 ^ 67) (n : ℕ) (s : St) :
    Near (G.budget s * (δ K σ + 2 * τ)) (G.run (fun vs => partLaw K (vs.map samp)) n s)
      (G.run (fun vs => partLaw K ((netAndZeros vs.length vs.sum).map samp)) n s) := by
  have e0 : 0 ≤ eps2 fun r => K (bits r) := SD_nonneg ..
  have e1 : 0 ≤ eps1 fun r => K (bits r) := SD_nonneg ..
  have := γ_nonneg σ
  refine G.hybrid (by unfold δ; positivity) (fun s => ?_) n s
  have a := G.range s; have b := hV s
  generalize G.request s = vs at *
  cases vs with
  | nil => simpa [netAndZeros] using Near.refl _
  | cons v vs =>
    refine (part_near_simulated K h hs h0 a b).mono ?_
    unfold δ; push_cast [List.length_cons]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) vs.length) e1]

/-- The same when no part sum is shown: the answers are the commitments alone, and the bound is h ε₁(K). -/
theorem hiding_no_show (samp : ℤ → PMF (Fin 4 → ℤ)) {St : Type*} (G : Process St (List (Out V q))) (n : ℕ) (s : St) :
    Near (G.budget s * eps1 fun r => K (bits r)) (G.run (fun vs => (partLaw K (vs.map samp)).map Prod.fst) n s)
      (G.run (fun vs => uniformList _ vs.length) n s) :=
  G.hybrid (c := eps1 _) (SD_nonneg ..) (fun s => by simpa using commitments_near K ((G.request s).map samp)) n s

/-- Fixed limbs do not hide from the closer. With x = lim(v), the parts (65535, 1) and (65536, 0) have the same net
and are told apart with certainty, by the carry in the sum of the limbs. -/
theorem fixed_limbs_leak {ε : ℝ} (h : Near ε (partLaw K ([65535, 1].map fun v => .pure (lim v)))
    (partLaw K ([65536, 0].map fun v => .pure (lim v)))) : 1 ≤ ε := by
  have := h (fun t => if t.2.2 0 = 65536 then 1 else 0) fun _ => by split_ifs <;> simp
  have a : lim 65535 0 + lim 1 0 = 65536 := by decide
  have b : ¬ lim 65536 0 + lim 0 0 = 65536 := by decide
  simpa [partLaw, mean_bind, mean_map, mean_pure, mean_const, a, b] using this

/-- Under the zero key a single commitment is far from uniform. -/
theorem zero_key_leaks {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] [NeZero q] (p : PMF (Fin 4 → ℤ)) {ε : ℝ}
    (h : Near ε ((partLaw (0 : (ι → ℤ) →+ Out V q) [p]).map Prod.fst) (uniformList _ 1)) :
    1 ≤ (Fintype.card V : ℝ≥0∞)⁻¹ + .ofReal ε := by
  have := h (fun l => if l.map Prod.fst = [0] then 1 else 0) fun _ => by split_ifs <;> simp
  simp only [partLaw, uniformList, mean_bind, mean_map, mean_pure, mean_uniform_prod] at this
  simp only [List.map, AddMonoidHom.zero_apply, zero_add, limbs, AddMonoidHom.coe_mk, ZeroHom.coe_mk, if_true,
    mean_const, List.cons.injEq, and_true] at this
  simpa [mean] using this

#print axioms Process.ofRule_two
#print axioms hiding_simulated
#print axioms zero_key_leaks
#print axioms exists_conditional
#print axioms commitments_near_joint
#print axioms one_part
#print axioms part_near_simulated
#print axioms same_net
#print axioms hiding_parts
#print axioms hiding_no_show
#print axioms fixed_limbs_leak
end LatticeCommitment

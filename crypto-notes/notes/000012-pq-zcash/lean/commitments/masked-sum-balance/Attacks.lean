import Hiding
/-! What fails when a rule or a hypothesis is dropped (parts of Proposition 5). -/
namespace MaskedSum
open Finset BigOperators

section
variable {A K M Γ : Type*} [AddCommGroup K] [AddCommGroup M] (C : Code A K M Γ)

/-- Item 5: ε ≥ 1/|K|, for every code in which each w is λ_γ of one mask for all γ, such as (w, 0). -/
theorem length_bound [Fintype K] [Fintype Γ] [Nonempty Γ] (ι : K → M) (hι : ∀ γ w, C.lam γ (ι w) = w) {Δ}
    (hΔ : Δ ∈ C.B) (h0 : Δ ≠ 0) {ε : ℝ} (h : C.Sound ε) : 1 / Fintype.card K ≤ ε := by
  classical
  refine le_trans (le_of_eq ?_) (ex_le fun w => h Δ hΔ h0 (ι w))
  simp only [pr_eq, hι]
  rw [ex_comm]
  refine ((ex_const (α := Γ) _).symm.trans (congrArg _ (funext fun γ => ?_)))
  rw [← pr_eq, pr, show univ.filter _ = {-C.phi γ Δ} by ext; simp [add_eq_zero_iff_eq_neg]]
  simp
end

/-- Without the range checks, the imbalance 2^k passes every challenge of the ring code. -/
theorem ring_wraps (k b : ℕ) (γ : ZMod (2 ^ k)) :
    (ringCode k b).lam γ 0 + (ringCode k b).phi γ (Finsupp.single () (2 ^ k)) = 0 := by
  rw [Code.phi_one, Finsupp.single_eq_same, map_zero, zero_add,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by simp), zero_mul]

/-- One unbound output in the reciprocal code: the amount β in the asset γ - β/x cancels the error x. -/
theorem unbound_output {π : ℕ} [Fact π.Prime] {A : Set (ZMod π)} {Γ : Finset (ZMod π)} {N : ℕ} (γ : Γ) (x : ZMod π)
    (hx : x ≠ 0) (β : ℤ) (hβ : (β : ZMod π) ≠ 0) (ha : (γ : ZMod π) - (β : ZMod π) / x ∈ A) :
    x + (recipCode π A Γ N).phi γ (Finsupp.single ⟨_, ha⟩ (-β)) = 0 := by
  simp only [Code.phi, recipCode, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single, sub_sub_cancel,
    zsmul_eq_mul]
  push_cast; field_simp; ring

variable {F : Type*} [Field F]

/-- Item 1: two answers under one mask give the value. -/
theorem reuse_one (w v γ γ' : F) (h : γ ≠ γ') : v = ((w + γ * v) - (w + γ' * v)) / (γ - γ') := by
  have := sub_ne_zero.2 h; field_simp; ring

/-- Item 3: two answers of part 1 and one of part 2 fix v₁, given the total V. -/
theorem reuse_two {w u v w' u' v' V a b c : F} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : w + a * u + a ^ 2 * v = w' + a * u' + a ^ 2 * v') (hb : w + b * u + b ^ 2 * v = w' + b * u' + b ^ 2 * v')
    (hc : -w + c * -u + c ^ 2 * (V - v) = -w' + c * -u' + c ^ 2 * (V - v')) : v = v' := by
  have : (v - v') * ((a - b) * (a - c) * (b - c)) = 0 := by
    linear_combination (b - c) * ha - (a - c) * hb - (a - b) * hc
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 ab) (sub_ne_zero.2 ac)) (sub_ne_zero.2 bc)))

section Carol
variable {A K M Γ : Type*} [AddCommGroup K] [AddCommGroup M]

/-- Carol asks two honest parties, with values v₀ and v₁, under the challenges γ₀ and γ₁, and outputs both replies. -/
def carol {R : Type*} (γ₀ γ₁ : Γ) (v₀ v₁ : A →₀ ℤ) : Alg (Query (Fin 2) Γ K A) R (R × R) :=
  .ask (⟨0, γ₀, 0⟩, v₀) fun z₀ => .ask (⟨1, γ₁, 0⟩, v₁) fun z₁ => .out (z₀, z₁)

theorem carol_once {R : Type*} (γ₀ γ₁ : Γ) (v₀ v₁ : A →₀ ℤ) : Once (·.1.i) (carol (K := K) (R := R) γ₀ γ₁ v₀ v₁) ∅ :=
  ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩

/-- Item 2: with one mask and no lock, the replies always sum to φ_{γ₀}(v₀) + φ_{γ₁}(v₁). -/
theorem carol_sum (C : Code A K K Γ) (hC : C.lam = oneMask) (γ₀ γ₁ : Γ) (v₀ v₁ : A →₀ ℤ) (r : pads K ⊤) :
    let z := play (·.1.i) (real (fun _ => ()) C id r.1) (fun _ _ z => z) (carol γ₀ γ₁ v₀ v₁) fun _ => none
    z.1 + z.2 = C.phi γ₀ v₀ + C.phi γ₁ v₁ := by
  have := r.2 0 1 (by simp)
  simp [play, carol, real, hC, maskOf, sum_filter, this]
  abel

theorem carol_ne {π l : ℕ} {γ₀ γ₁ : Fin l → ZMod π} (h : γ₀ ≠ γ₁) (v₀ v₁ : Unit →₀ ℤ) :
    (vectorCode π l).phi γ₀ v₀ + (vectorCode π l).phi γ₁ v₁ ≠
    (vectorCode π l).phi γ₀ (v₀ + .single () 1) + (vectorCode π l).phi γ₁ (v₁ - .single () 1) := fun e => h (by
  simp only [Code.phi_one, vectorCode, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_eq_same] at e
  push_cast at e
  linear_combination -e)

/-- So in the vector code she tells the values (v₀, v₁) from (v₀ + 1, v₁ - 1), which have the same total: the replies
sum to c with probability 1 in the first case and 0 in the second. -/
theorem carol_wins {π l : ℕ} [NeZero π] {γ₀ γ₁ : Fin l → ZMod π} (h : γ₀ ≠ γ₁) (v₀ v₁ : Unit →₀ ℤ) :
    let c := (vectorCode π l).phi γ₀ v₀ + (vectorCode π l).phi γ₁ v₁
    let z := fun a b (r : pads (Fin l → ZMod π) ⊤) =>
      play (·.1.i) (real (fun _ => ()) (vectorCode π l) id r.1) (fun _ _ z => z) (carol γ₀ γ₁ a b) fun _ => none
    pr (fun r => (z v₀ v₁ r).1 + (z v₀ v₁ r).2 = c) = 1 ∧
    pr (fun r => (z (v₀ + .single () 1) (v₁ - .single () 1) r).1 + (z (v₀ + .single () 1) (v₁ - .single () 1) r).2 = c)
      = 0 := by
  intro c z
  rw [pr_eq, pr_eq]
  exact ⟨(expect_congr rfl fun r _ => ind_pos (carol_sum _ rfl _ _ _ _ r)).trans (ex_const _),
    (expect_congr rfl fun r _ => ind_neg fun e =>
      carol_ne h v₀ v₁ (e.symm.trans (carol_sum _ rfl _ _ _ _ r))).trans (ex_const _)⟩

/-- With the lock and different digests γ₀ ≠ γ₁, the second reply is withheld. -/
theorem carol_locked (C : Code A K K Γ) {γ₀ γ₁ : Γ} (h : γ₀ ≠ γ₁) (v₀ v₁ : A →₀ ℤ) (r : Fin 2 → Fin 2 → K) :
    (play (·.1.i) (real (fun _ => ()) C id r) (lock (fun _ => ()) ⊤) (carol γ₀ γ₁ v₀ v₁) fun _ => none).2 = none :=
  if_pos ⟨⟨fun _ _ _ _ h => h, fun j _ n => by fin_cases j <;> simp_all⟩,
    fun s => h (s (.inr ⟨0, _, _, rfl, by simp, Function.update_self .., rfl⟩) (.inl rfl))⟩

/-- Under one digest the lock withholds nothing. -/
theorem carol_opened (C : Code A K K Γ) (γ : Γ) (v₀ v₁ : A →₀ ℤ) (r : Fin 2 → Fin 2 → K) :
    play (·.1.i) (real (fun _ => ()) C id r) (lock (fun _ => ()) ⊤) (carol γ γ v₀ v₁) (fun _ => none) =
    (play (·.1.i) (real (fun _ => ()) C id r) (fun _ _ z => z) (carol γ γ v₀ v₁) fun _ => none).map some some := by
  simp [play, carol, lock, Last, challenges, real, Function.update_apply, Fin.forall_fin_two, Fin.exists_fin_two]

omit [AddCommGroup K] in
theorem second {Q : Type*} (who : Q → Fin 2) (c : Q → Γ) {q q' : Q} (a : who q' = 1) (z : K) (tied : Unit → Prop) :
    let h : History (Fin 2) Q K := Function.update (fun _ => none) 0 (some (q, z))
    (Last (fun _ => ()) tied who h q' ↔ tied ()) ∧ challenges (fun _ => ()) who c h q' = {c q', c q} := by
  refine ⟨and_iff_left fun j _ n => by fin_cases j <;> simp_all, Set.ext fun γ => or_congr_right ?_⟩
  simp [Fin.exists_fin_two, a, Prod.ext_iff]

open Classical in
/-- What the simulator answers Carol. The values enter only as their total, in the second answer, and only if the views
agree and the pair is matched. -/
theorem carol_ideal (matched : SimpleGraph (Fin 2)) (C : Code A K M Γ) (agree : Set Γ → Prop)
    (close : Set Γ → K → K → K) (u : Fin 2 → K) (γ₀ γ₁ : Γ) (v₀ v₁ : A →₀ ℤ) :
    ideal (fun _ => ()) matched C id agree close u (fun _ => none) (⟨0, γ₀, 0⟩, v₀) = u 0 ∧
    ideal (fun _ => ()) matched C id agree close u
      (Function.update (fun _ => none) 0 (some ((⟨0, γ₀, 0⟩, v₀), u 0))) (⟨1, γ₁, 0⟩, v₁) =
      if agree {γ₁, γ₀} ∧ matched.Adj 0 1 then close {γ₁, γ₀} (C.phi γ₁ (v₀ + v₁) - u 0) (u 1) else u 1 := by
  have m : AllMatched (fun _ => ()) matched () ↔ matched.Adj 0 1 := by
    simp [AllMatched, Fin.forall_fin_two, matched.adj_comm 1 0]
  refine ⟨by simp [ideal, leak, Last, Fin.forall_fin_two, simulator], ?_⟩
  have s := second (Q := Query (Fin 2) Γ M A) (·.1.i) (·.1.y) (q := (⟨0, γ₀, 0⟩, v₀)) (q' := (⟨1, γ₁, 0⟩, v₁)) rfl (u 0)
    fun _ => True
  have c := challenges_map (fun _ => ()) id (fun q : Query (Fin 2) Γ M A => q.1.i) Prod.fst (·.i) (fun _ => rfl) (·.y)
    (Function.update (fun _ => none) 0 (some ((⟨0, γ₀, 0⟩, v₀), u 0))) (⟨1, γ₁, 0⟩, v₁)
  simp only [ideal, leak, s.1, s.2, true_and]
  by_cases a : agree {γ₁, γ₀}
  · simp only [a, if_true, simulator, m, true_and]
    rw [c.trans s.2]
    simp [earlier, sum_filter, add_comm]
  · simp [a, simulator]

/-- With the lock, she cannot tell (v₀, v₁) from (v₀', v₁') if the totals are equal, and cannot tell any two pairs of
values apart if the digests differ or the pair is split. -/
theorem carol_hidden [Fintype K] (matched : SimpleGraph (Fin 2)) (C : Code A K K Γ) (hC : C.lam = oneMask) {γ₀ γ₁ : Γ}
    {v₀ v₁ v₀' v₁' : A →₀ ℤ} (h : v₀ + v₁ = v₀' + v₁' ∨ γ₀ ≠ γ₁ ∨ ¬ matched.Adj 0 1) (p : Option K × Option K → Prop) :
    let view := fun a b (r : pads K matched) =>
      play (·.1.i) (real (fun _ => ()) C id r.1) (lock (fun _ => ()) matched) (carol γ₀ γ₁ a b) fun _ => none
    pr (fun r => p (view v₀ v₁ r)) = pr fun r => p (view v₀' v₁' r) := by
  intro view
  rw [hiding_lock _ _ _ C hC _ (carol_once ..), hiding_lock _ _ _ C hC _ (carol_once ..)]
  refine congrArg _ (funext fun u => congrArg p ?_)
  have s := fun v v' => second (Q := Query (Fin 2) Γ K A) (·.1.i) (·.1.y) (q := (⟨0, γ₀, 0⟩, v))
    (q' := (⟨1, γ₁, 0⟩, v')) rfl (u 0) (AllMatched (fun _ => ()) matched)
  have i := carol_ideal matched C Set.Subsingleton close₁ u γ₀ γ₁
  simp only [play, carol, (i _ 0).1, (i _ _).2]
  unfold lock
  rw [(s v₀ v₁).1, (s v₀ v₁).2, (s v₀' v₁').1, (s v₀' v₁').2]
  rcases h.imp_right (Or.imp_left fun h => (Set.nontrivial_pair h.symm).not_subsingleton) with h | h | h <;>
    simp [h, Last, Fin.forall_fin_two]

/-- The same with two masks over a field and no lock. -/
theorem carol_hidden₂ {F : Type*} [Field F] [Fintype F] (matched : SimpleGraph (Fin 2)) (C : Code A F (F × F) Γ)
    (val : Γ → F) (hv : val.Injective) (hC : C.lam = twoMasks val) {γ₀ γ₁ : Γ}
    {v₀ v₁ v₀' v₁' : A →₀ ℤ} (h : v₀ + v₁ = v₀' + v₁' ∨ γ₀ ≠ γ₁ ∨ ¬ matched.Adj 0 1) (p : F × F → Prop) :
    let view := fun a b (r : pads (F × F) matched) =>
      play (·.1.i) (real (fun _ => ()) C id r.1) (fun _ _ z => z) (carol γ₀ γ₁ a b) fun _ => none
    pr (fun r => p (view v₀ v₁ r)) = pr fun r => p (view v₀' v₁' r) := by
  intro view
  rw [hiding_two _ _ _ C val hv hC _ (carol_once ..), hiding_two _ _ _ C val hv hC _ (carol_once ..)]
  refine congrArg _ (funext fun u => congrArg p ?_)
  have i := carol_ideal matched C (fun D => (id '' D).Subsingleton) close₂ u γ₀ γ₁
  simp only [play, carol, (i _ 0).1, (i _ _).2]
  rcases h.imp_right (Or.imp_left fun h => (Set.nontrivial_pair h.symm).not_subsingleton) with h | h | h <;> simp [h]

/-- Item 1 in the same game: a party that is asked twice shows φ_γ(v) - φ_γ'(v), and Once excludes this adversary. -/
theorem asked_twice (C : Code A K K Γ) (hC : C.lam = oneMask) (γ γ' : Γ) (v : A →₀ ℤ) (r : Fin 2 → Fin 2 → K) :
    let t : Alg (Query (Fin 2) Γ K A) K K := .ask (⟨0, γ, 0⟩, v) fun z => .ask (⟨0, γ', 0⟩, v) fun z' => .out (z - z')
    play (·.1.i) (real (fun _ => ()) C id r) (fun _ _ z => z) t (fun _ => none) = C.phi γ v - C.phi γ' v ∧
      ¬ Once (·.1.i) t ∅ :=
  ⟨by simp [play, real, hC], fun h => (h.2 0).1 (by simp)⟩
end Carol

/-- Lemma 4 needs a field for two masks: modulo 4, under the challenges 0 and 2, the answers never sum to 1. -/
theorem two_masks_need_field (μ : zeroSum (ZMod 4 × ZMod 4) (fun _ : Fin 2 => ()) fun _ => True) :
    ((μ.1 0).1 + 0 * (μ.1 0).2) + ((μ.1 1).1 + 2 * (μ.1 1).2) ≠ 1 := by
  have := congrArg Prod.fst (μ.2 () trivial)
  simp only [filter_true, Fin.sum_univ_two, Prod.fst_add, Prod.fst_zero] at this
  rw [zero_mul, add_zero, ← add_assoc, this, zero_add]
  generalize (μ.1 1).2 = x
  revert x; decide

#print axioms length_bound
#print axioms ring_wraps
#print axioms unbound_output
#print axioms reuse_one
#print axioms reuse_two
#print axioms carol_once
#print axioms carol_sum
#print axioms carol_wins
#print axioms carol_locked
#print axioms carol_opened
#print axioms carol_ideal
#print axioms carol_hidden
#print axioms carol_hidden₂
#print axioms asked_twice
#print axioms two_masks_need_field
end MaskedSum

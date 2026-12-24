import Mathlib
/-! # Theorem 4: leaving digests unhashed costs at most a factor 2^(sum sigma_k) in soundness. -/
open Finset BigOperators
namespace UnhashedDigestGuess

/-- G' = G ∘ e is a uniform oracle when e is injective and G is uniform. -/
theorem expect_comp_inj {Y Y' Z : Type} [Fintype Y] [Fintype Y'] [Fintype Z] [Nonempty Z]
    [DecidableEq Y] [DecidableEq Y'] (e : Y' → Y) (he : Function.Injective e) (f : (Y' → Z) → ℝ) :
    𝔼 G : Y → Z, f (G ∘ e) = 𝔼 G' : Y' → Z, f G' := by
  classical
  let E : (Y → Z) ≃ (Y' → Z) × ({y // y ∉ Set.range e} → Z) :=
    (Equiv.piEquivPiSubtypeProd (· ∈ Set.range e) (fun _ => Z)).trans
      (Equiv.prodCongr (Equiv.arrowCongr (Equiv.ofInjective e he).symm (Equiv.refl Z)) (Equiv.refl _))
  have h : ∀ G : Y → Z, f (G ∘ e) = (fun x : (Y' → Z) × ({y // y ∉ Set.range e} → Z) => f x.1) (E G) :=
    fun G => rfl
  rw [Fintype.expect_equiv E _ (fun x => f x.1) h, ← univ_product_univ, expect_product]
  simp

/-- Abstract form. Pi is the game won by 'win', Pi' the game won by 'win''. 'p G' o' is the probability that the Pi'-adversary outputs o when the oracle
is G' (ANY nonnegative function of the oracle table: deterministic, randomised or quantum
adversaries). 'dig o' are the unhashed digests inside o. If winning Pi' under G with dig(o) inserted
implies winning Pi under G, then the adversary that guesses d and runs on G ∘ ins d wins Pi with
probability at least eps'/|D|, where eps' is the winning probability of the Pi'-adversary. -/
theorem guess_ineq {Y Y' Z D O : Type} [Fintype Y] [Fintype Y'] [Fintype Z] [Nonempty Z]
    [DecidableEq Y] [DecidableEq Y'] [Fintype D] [Nonempty D] [Fintype O]
    (ins : D → Y' → Y) (hins : ∀ d, Function.Injective (ins d)) (dig : O → D)
    (win : (Y → Z) → O → Prop) (win' : (Y' → Z) → O → Prop)
    [∀ G o, Decidable (win G o)] [∀ G o, Decidable (win' G o)]
    (hwin : ∀ G o, win' (G ∘ ins (dig o)) o → win G o)
    (p : (Y' → Z) → O → ℝ) (hp : ∀ G o, 0 ≤ p G o) :
    (𝔼 G' : Y' → Z, ∑ o, if win' G' o then p G' o else 0)
      ≤ Fintype.card D * 𝔼 d : D, 𝔼 G : Y → Z, ∑ o, if win G o then p (G ∘ ins d) o else 0 := by
  classical
  rw [Fintype.card_mul_expect]
  have h1 : ∀ G' : Y' → Z, (∑ o, if win' G' o then p G' o else 0)
      = ∑ d : D, ∑ o, if dig o = d ∧ win' G' o then p G' o else 0 := by
    intro G'
    rw [sum_comm]
    refine sum_congr rfl fun o _ => ?_
    by_cases h : win' G' o <;> simp [h]
  simp_rw [h1]
  rw [expect_sum_comm]
  refine sum_le_sum fun d _ => ?_
  rw [← expect_comp_inj (ins d) (hins d)]
  refine expect_le_expect fun G _ => sum_le_sum fun o _ => ?_
  by_cases h : dig o = d ∧ win' (G ∘ ins d) o
  · obtain ⟨rfl, h2⟩ := h
    simp [h2, hwin G o h2]
  · simp only [h, ite_false]; split_ifs
    exacts [hp _ _, le_rfl]

/-- classical query algorithms (decision trees) -/
inductive Alg (Y Z O : Type) where
  | ret : O → Alg Y Z O
  | ask : Y → (Z → Alg Y Z O) → Alg Y Z O
def Alg.run {Y Z O : Type} : Alg Y Z O → (Y → Z) → O
  | .ret o, _ => o
  | .ask y k, G => (k (G y)).run G
/-- at most Q queries on every path -/
def Alg.Bd {Y Z O : Type} : Alg Y Z O → ℕ → Prop
  | .ret _, _ => True
  | .ask _ _, 0 => False
  | .ask _ k, Q + 1 => ∀ z, (k z).Bd Q
def Alg.map {Y Y' Z O : Type} (e : Y' → Y) : Alg Y' Z O → Alg Y Z O
  | .ret o => .ret o
  | .ask y k => .ask (e y) fun z => (k z).map e
theorem Alg.run_map {Y Y' Z O : Type} (e : Y' → Y) (A : Alg Y' Z O) (G : Y → Z) :
    (A.map e).run G = A.run (G ∘ e) := by
  induction A with
  | ret o => rfl
  | ask y k ih => exact ih _
theorem Alg.bd_map {Y Y' Z O : Type} (e : Y' → Y) (A : Alg Y' Z O) (Q : ℕ) (h : A.Bd Q) :
    (A.map e).Bd Q := by
  induction A generalizing Q with
  | ret o => trivial
  | ask y k ih => cases Q with
    | zero => exact h
    | succ Q => exact fun z => ih z Q (h z)

/-- The reduction, for one attacker A' against Pi'. It draws d and runs A' with d inserted into each query, so it makes
the same number of queries, and it wins Pi with probability at least 1/|D| times that with which A' wins Pi'. -/
theorem digest_guess_query {Y Y' Z D O : Type} [Fintype Y] [Fintype Y'] [Fintype Z] [Nonempty Z]
    [DecidableEq Y] [DecidableEq Y'] [Fintype D] [Nonempty D] [Fintype O]
    (ins : D → Y' → Y) (hins : ∀ d, Function.Injective (ins d)) (dig : O → D)
    (win : (Y → Z) → O → Prop) (win' : (Y' → Z) → O → Prop)
    [∀ G o, Decidable (win G o)] [∀ G o, Decidable (win' G o)]
    (hwin : ∀ G o, win' (G ∘ ins (dig o)) o → win G o) (A' : Alg Y' Z O) :
    (∀ d Q, A'.Bd Q → (A'.map (ins d)).Bd Q) ∧
    (𝔼 G', if win' G' (A'.run G') then (1:ℝ) else 0)
      ≤ Fintype.card D * 𝔼 d, 𝔼 G, if win G ((A'.map (ins d)).run G) then (1:ℝ) else 0 := by
  classical
  refine ⟨fun d Q => Alg.bd_map _ _ _, ?_⟩
  have key := guess_ineq ins hins dig win win' hwin (fun G o => if A'.run G = o then 1 else 0)
    (fun G o => by positivity)
  have hs : ∀ (w : O → Prop) [DecidablePred w] (o0 : O),
      (∑ o, if w o then (if o0 = o then (1:ℝ) else 0) else 0) = if w o0 then 1 else 0 := by
    intro w _ o0
    rw [sum_eq_single o0] <;> simp +contextual [eq_comm]
  simpa only [hs, Alg.run_map] using key

/-! ## The chained proof system: y_j = (j, x, d_1..d_j); Pi' drops d_k, k in I, from every y_j -/
section chained
variable {r : ℕ} {X Body Z : Type} (Dg : Fin r → Type) (I : Finset (Fin r))

abbrev Pt (X : Type) := Fin r × X × (∀ i, Option (Dg i))
abbrev Pt' (X : Type) := Fin r × X × (∀ i : {i // i ∉ I}, Option (Dg i))
def pt (j : Fin r) (x : X) (d : ∀ i, Dg i) : Pt Dg X :=
  (j, x, fun i => if i ≤ j then some (d i) else none)
def pt' (j : Fin r) (x : X) (d : ∀ i, Dg i) : Pt' Dg I X :=
  (j, x, fun i => if i.1 ≤ j then some (d i) else none)
def ins (g : ∀ i : I, Dg i) (y : Pt' Dg I X) : Pt Dg X :=
  (y.1, y.2.1, fun i => if h : i ∈ I then (if i ≤ y.1 then some (g ⟨i, h⟩) else none)
    else y.2.2 ⟨i, h⟩)
theorem ins_inj (g : ∀ i : I, Dg i) : Function.Injective (ins (X := X) Dg I g) := by
  rintro ⟨j, x, f⟩ ⟨j', x', f'⟩ h
  simp only [ins, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, h⟩ := h
  congr 2
  funext i
  have := congrFun h i.1
  simpa [i.2] using this
theorem ins_pt (j : Fin r) (x : X) (d : ∀ i, Dg i) :
    ins Dg I (fun i => d i) (pt' Dg I j x d) = pt Dg j x d := by
  simp only [ins, pt, pt', Prod.mk.injEq, true_and]
  funext i
  by_cases h : i ∈ I <;> by_cases h2 : i ≤ j <;> simp [h, h2]

variable [Fintype X] [DecidableEq X] [Fintype Body] [Fintype Z] [Nonempty Z]
  [∀ i, Fintype (Dg i)] [∀ i, DecidableEq (Dg i)] [∀ i, Nonempty (Dg i)]
  (Chk : X → (∀ i, Dg i) → (Fin r → Z) → Body → Bool)

/-- The probability that A wins the chained system Pi. 'Chk x d rho body' is any oracle-free predicate of the output
and of the oracle's answers rho at the chain points. -/
noncomputable def wins (A : Alg (Pt Dg X) Z (X × (∀ i, Dg i) × Body)) : ℝ :=
  𝔼 G, if Chk (A.run G).1 (A.run G).2.1 (fun j => G (pt Dg j (A.run G).1 (A.run G).2.1)) (A.run G).2.2 then 1 else 0
/-- The probability that A wins Pi', whose points leave out the digests in I. -/
noncomputable def wins' (A : Alg (Pt' Dg I X) Z (X × (∀ i, Dg i) × Body)) : ℝ :=
  𝔼 G, if Chk (A.run G).1 (A.run G).2.1 (fun j => G (pt' Dg I j (A.run G).1 (A.run G).2.1)) (A.run G).2.2 then 1 else 0

/-- Theorem 4, for one attacker A against Pi'. With a uniform guess g inserted into its queries, A makes the same number
of queries, and wins Pi with probability at least 2^(-sum_I sigma_k) times that with which it wins Pi'. -/
theorem digest_guess_chained (sigma : Fin r → ℕ) (hs : ∀ i, Fintype.card (Dg i) = 2 ^ sigma i)
    (A : Alg (Pt' Dg I X) Z (X × (∀ i, Dg i) × Body)) :
    (∀ g Q, A.Bd Q → (A.map (ins Dg I g)).Bd Q) ∧
    wins' Dg I Chk A ≤ 2 ^ (∑ i ∈ I, sigma i) * 𝔼 g, wins Dg Chk (A.map (ins Dg I g)) := by
  have h := digest_guess_query (ins (X := X) Dg I) (ins_inj Dg I)
    (fun o : X × (∀ i, Dg i) × Body => fun i : I => o.2.1 i)
    (fun G o => Chk o.1 o.2.1 (fun j => G (pt Dg j o.1 o.2.1)) o.2.2 = true)
    (fun G o => Chk o.1 o.2.1 (fun j => G (pt' Dg I j o.1 o.2.1)) o.2.2 = true)
    (fun G o h => by simpa only [Function.comp, ins_pt] using h) A
  have hc : (Fintype.card (∀ i : I, Dg i) : ℝ) = 2 ^ (∑ i ∈ I, sigma i) := by
    rw [Fintype.card_pi]; simp only [hs]
    rw [prod_coe_sort I (fun i => 2 ^ sigma i), prod_pow_eq_pow_sum]; push_cast; rfl
  rwa [hc] at h
end chained

/-! ## An instance in which the factor is nearly attained -/

/-- the indicator that A names a point y with G y = val y -/
def aim {Y Z O : Type} [DecidableEq Z] (pt : O → Y) (val : Y → Z) (A : Alg Y Z O) (G : Y → Z) : ℝ :=
  if G (pt (A.run G)) = val (pt (A.run G)) then 1 else 0

/-- Q queries name a point y with G y = val y with probability at most (Q + 1) / |Z|.
T holds the points already answered, by H, none of them well. -/
theorem aim_le {Y Z O : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (pt : O → Y) (val : Y → Z) (A : Alg Y Z O) : ∀ (Q : ℕ) (T : Finset Y) (H : Y → Z), A.Bd Q →
    (∀ y ∈ T, H y ≠ val y) →
    (𝔼 G : Y → Z, aim pt val A (T.piecewise H G)) ≤ (Q + 1) / Fintype.card Z := by
  have step : ∀ y k G, aim pt val (.ask y k) G = aim pt val (k (G y)) G := fun _ _ _ => rfl
  have le1 : ∀ B G, aim pt val B G ≤ 1 := fun B G => by unfold aim; split_ifs <;> norm_num
  have split : ∀ (y : Y) (f : (Y → Z) → ℝ), 𝔼 G, f G = 𝔼 z : Z, 𝔼 G, f (Function.update G y z) := by
    intro y f
    let g : Z × (Y → Z) → Z × (Y → Z) := fun x => (x.2 y, Function.update x.2 y x.1)
    have hg : Function.Involutive g := fun x => by simp [g]
    rw [← expect_product', univ_product_univ,
      Fintype.expect_equiv hg.toPerm (fun x => f (Function.update x.2 y x.1)) (fun x => f x.2) fun _ => rfl,
      ← univ_product_univ, expect_product]
    simp
  have one : ∀ z0 : Z, (𝔼 z : Z, if z = z0 then (1:ℝ) else 0) = 1 / Fintype.card Z := fun z0 => by
    rw [Fintype.expect_eq_sum_div_card]; simp
  have hZ : (0 : ℝ) < Fintype.card Z := by positivity
  induction A with
  | ret o =>
    intro Q T H _ hH
    have : ∀ G, aim pt val (.ret o) G = (fun z => if z = val (pt o) then (1:ℝ) else 0) (G (pt o)) :=
      fun _ => rfl
    simp only [this]
    by_cases h : pt o ∈ T
    · simp only [piecewise_eq_of_mem _ _ _ h, hH _ h, if_false, expect_const_zero]; positivity
    · rw [split (pt o)]
      simp only [piecewise_eq_of_notMem _ _ _ h, Function.update_self, Fintype.expect_const, one]
      gcongr; linarith [Nat.cast_nonneg (α := ℝ) Q]
  | ask y k ih =>
    intro Q T H hQ hH
    obtain _ | Q := Q
    · exact hQ.elim
    simp only [step]
    by_cases h : y ∈ T
    · simp only [piecewise_eq_of_mem _ _ _ h]
      refine (ih _ Q T H (hQ _) hH).trans ?_
      gcongr; omega
    · rw [split y]
      calc _ ≤ 𝔼 z : Z, ((if z = val y then (1:ℝ) else 0) + (Q + 1) / Fintype.card Z) := by
            refine expect_le_expect fun z _ => ?_
            by_cases hz : z = val y
            · refine expect_le univ_nonempty fun G _ => ?_
              have : (0 : ℝ) ≤ (Q + 1) / Fintype.card Z := by positivity
              rw [if_pos hz]; exact (le1 _ _).trans (by linarith)
            · have e : ∀ G : Y → Z, T.piecewise H (Function.update G y z)
                  = (insert y T).piecewise (Function.update H y z) G := fun G => by
                funext x
                by_cases hx : x = y
                · subst hx; simp [h]
                · by_cases hT : x ∈ T <;> simp [piecewise, hx, hT]
              have e2 : ∀ G : Y → Z, (insert y T).piecewise (Function.update H y z) G y = z := fun G => by simp
              simp only [e, e2, if_neg hz, zero_add]
              refine ih z Q _ _ (hQ z) fun x hx => ?_
              by_cases hxy : x = y
              · subst hxy; simpa using hz
              · rw [Function.update_of_ne hxy]; exact hH x ((mem_insert.1 hx).resolve_left hxy)
        _ = _ := by rw [expect_add_distrib, one, Fintype.expect_const]; push_cast; ring

/-- One round, with challenge and digest in one set D, and the check ρ = d. With the digest hashed, Q queries win
with probability at most (Q + 1) / |D|. With the digest left out, one query always wins. So at Q = 1 the factor |D| of
Theorem 4 is attained up to 2. -/
theorem factor_nearly_attained (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] :
    (∀ (Q : ℕ) (A : Alg (Pt (fun _ : Fin 1 => D) Unit) D (Unit × (Fin 1 → D) × Unit)), A.Bd Q →
      (𝔼 G, if decide (G (pt (fun _ => D) 0 (A.run G).1 (A.run G).2.1) = (A.run G).2.1 0) then (1:ℝ) else 0)
        ≤ (Q + 1) / Fintype.card D) ∧
    ∃ A : Alg (Pt' (fun _ : Fin 1 => D) univ Unit) D (Unit × (Fin 1 → D) × Unit), A.Bd 1 ∧
      ∀ G, G (pt' (fun _ => D) univ 0 (A.run G).1 (A.run G).2.1) = (A.run G).2.1 0 := by
  constructor
  · intro Q A hA
    have := aim_le (fun o : Unit × (Fin 1 → D) × Unit => pt (fun _ => D) 0 o.1 o.2.1)
      (fun y => (y.2.2 0).getD (Classical.arbitrary D)) A Q ∅ (fun _ => Classical.arbitrary D) hA (by simp)
    simpa [pt, aim] using this
  · refine ⟨.ask (0, (), fun _ => none) fun z => .ret ((), fun _ => z, ()), fun _ => trivial, fun G => ?_⟩
    exact congrArg G (Prod.ext rfl (Prod.ext rfl (funext fun i => absurd (mem_univ _) i.2)))

/-! ## A digest that is the hash of a longer first move -/
section hashed
variable {D Z R : Type} [Fintype D] [DecidableEq D] [Nonempty D] [Fintype Z] [DecidableEq Z] [Nonempty Z] [Fintype R]
  (h : Z × R → D)

/-- One round. The body is a guess at the challenge with a random string, the digest is its hash under h, and the check
asks that the guess be right. -/
def hashChk (_ : Unit) (d : Fin 1 → D) (ρ : Fin 1 → Z) (b : Z × R) : Bool := h b = d 0 ∧ b.1 = ρ 0

/-- If each guess has a string with the digest d, as one expects when strings are much longer than digests, a tree with
one query always wins Pi: it searches for that string. So no bound below 1 holds for all trees, and Theorem 4 is stated for one attacker at a time. -/
theorem search_wins (d : D) (onto : ∀ z, ∃ s, h (z, s) = d) :
    ∃ A : Alg (Pt (fun _ : Fin 1 => D) Unit) Z (Unit × (Fin 1 → D) × Z × R), A.Bd 1 ∧
      wins (fun _ => D) (hashChk h) A = 1 := by
  choose s hs using onto
  refine ⟨.ask (pt (fun _ => D) 0 () fun _ => d) fun z => .ret ((), fun _ => d, z, s z), fun _ => trivial, ?_⟩
  have : ∀ j : Fin 1, j = 0 := fun j => Subsingleton.elim _ _
  simp [wins, hashChk, Alg.run, hs]

/-- the attacker that asks for the challenge first, and hashes it with a fixed string s -/
def askFirst (s : R) : Alg (Pt' (fun _ : Fin 1 => D) univ Unit) Z (Unit × (Fin 1 → D) × Z × R) :=
  .ask (0, (), fun _ => none) fun z => .ret ((), fun _ => h (z, s), z, s)

/-- With the digest left out, one query and one call of h always win. By Theorem 4 the same attacker, with a guess at
the digest, wins Pi with probability at least 2^(-sigma), for every h. -/
theorem short_digest_loses (sigma : ℕ) (hD : Fintype.card D = 2 ^ sigma) (s : R) :
    wins' (fun _ => D) univ (hashChk h) (askFirst h s) = 1 ∧
    1 / 2 ^ sigma ≤ 𝔼 g, wins (fun _ => D) (hashChk h) ((askFirst h s).map (ins (fun _ => D) univ g)) := by
  have e : ∀ d : Fin 1 → D, pt' (fun _ : Fin 1 => D) univ 0 () d = (0, (), fun _ => none) := fun d =>
    Prod.ext rfl (Prod.ext rfl (funext fun i => absurd (mem_univ _) i.2))
  have w : wins' (fun _ => D) univ (hashChk h) (askFirst h s) = 1 := by
    simp [wins', hashChk, askFirst, Alg.run, e]
  refine ⟨w, ?_⟩
  have := (digest_guess_chained (fun _ : Fin 1 => D) univ (hashChk h) (fun _ => sigma) (fun _ => hD) (askFirst h s)).2
  rw [w, Fin.sum_univ_one] at this
  rw [div_le_iff₀ (by positivity), mul_comm]; exact this
end hashed

#print axioms guess_ineq
#print axioms digest_guess_query
#print axioms digest_guess_chained
#print axioms factor_nearly_attained
#print axioms search_wins
#print axioms short_digest_loses
end UnhashedDigestGuess

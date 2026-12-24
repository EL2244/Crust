import Openings
/-! The puzzle with H concrete and G a random oracle (Theorem 1(d)). -/
namespace MaskedSum
open Finset BigOperators

section
variable {Q R Out : Type*} [DecidableEq Q] (pt : Out → Q) (Good : Out → R → Prop)

/-- The oracle of the second run. The first run, under G, outputs o. The second oracle agrees with G on the queries
made before pt o, and answers from G' everywhere else. -/
def rewound (t : Alg Q R Out) (G G' : Q → R) : Q → R :=
  fun z => if z ∈ (t.asked G).takeWhile (· ≠ pt (t.run G)) then G z else G' z

def Win (t : Alg Q R Out) (D : Q → Option R) (G : Q → R) : Prop :=
  D (pt (t.run G)) = none ∧ pt (t.run G) ∈ t.asked G ∧ Good (t.run G) (G (pt (t.run G)))

def Other (o o' : Out) : Prop := pt o' = pt o ∧ o' ≠ o ∧ ∃ r, Good o' r

def Fork (t : Alg Q R Out) (D : Q → Option R) (G G' : Q → R) : Prop :=
  Win pt Good t D G ∧ Other pt Good (t.run G) (t.run (layer D (rewound pt t G G')))

theorem win_ask (z : Q) (k : R → Alg Q R Out) (D : Q → Option R) (G : Q → R) (h : pt ((k (G z)).run G) ≠ z) :
    Win pt Good (.ask z k) D G ↔ Win pt Good (k (G z)) (Function.update D z (some (G z))) G := by
  simp [Win, Alg.run, Alg.asked, h]

theorem fork_ask (z : Q) (k : R → Alg Q R Out) (D : Q → Option R) (G G' : Q → R) (h : pt ((k (G z)).run G) ≠ z)
    (hD : D z = none ∨ D z = some (G z)) :
    Fork pt Good (.ask z k) D G G' ↔ Fork pt Good (k (G z)) (Function.update D z (some (G z))) G G' := by
  have e : layer D (rewound pt (.ask z k) G G') =
      layer (Function.update D z (some (G z))) (rewound pt (k (G z)) G G') := by
    funext w
    by_cases hw : w = z
    · subst hw; rcases hD with hD | hD <;> simp [layer, rewound, Alg.asked, Alg.run, hD, h.symm]
    · simp only [layer, rewound, Alg.asked, Alg.run, Function.update_of_ne hw]
      refine congrArg _ (if_congr ?_ rfl rfl)
      have : ∀ (p : Q) (l : List Q), p ≠ z → (w ∈ (z :: l).takeWhile (· ≠ p) ↔ w ∈ l.takeWhile (· ≠ p)) :=
        fun p l hp => by simp [hp.symm, hw]
      exact this _ _ h
  have e2 : layer (Function.update D z (some (G z))) (rewound pt (k (G z)) G G') z = G z := by simp [layer]
  rw [Fork, Fork, win_ask pt Good z k D G h, e]
  simp only [Alg.run, e2]

variable [Fintype Q] [Fintype R] [Nonempty R]

theorem two_steps {a b u v n : ℝ} (hn : 0 ≤ n) (hu : a ^ 2 ≤ u) (hv : b ^ 2 ≤ n * v) (hv0 : 0 ≤ v) :
    (a + b) ^ 2 ≤ (n + 1) * (u + v) := by
  have hu0 : 0 ≤ u := (sq_nonneg a).trans hu
  have : 2 * a * b ≤ n * u + v := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have := mul_le_mul hu hv (sq_nonneg b) hu0
    nlinarith [sq_nonneg (n * u - v)]
  nlinarith

theorem sq_ex_le {α : Type*} [Fintype α] {x c : α → ℝ} {n ε : ℝ} (h : ∀ a, x a ^ 2 ≤ n * (c a + ε * x a)) :
    (𝔼 a, x a) ^ 2 ≤ n * (𝔼 a, c a + ε * 𝔼 a, x a) := by
  refine (ex_sq_le x).trans ((ex_mono h).trans (le_of_eq ?_))
  rw [← mul_expect, expect_add_distrib, ← mul_expect]

theorem forking {ε : ℝ} (h0 : 0 ≤ ε) (hε : ∀ o, pr (Good o) ≤ ε) (t : Alg Q R Out) : ∀ n D, t.AtMost n →
    (𝔼 O, ind (Win pt Good t D (layer D O))) ^ 2 ≤
      n * (𝔼 O, 𝔼 O', ind (Fork pt Good t D (layer D O) O') + ε * 𝔼 O, ind (Win pt Good t D (layer D O))) := by
  have nn : ∀ (t : Alg Q R Out) D, 0 ≤ 𝔼 O, 𝔼 O', ind (Fork pt Good t D (layer D O) O') +
      ε * 𝔼 O, ind (Win pt Good t D (layer D O)) := fun t D =>
    add_nonneg (ex_nonneg fun _ => ex_nonneg fun _ => ind_nonneg _) (mul_nonneg h0 (ex_nonneg fun _ => ind_nonneg _))
  induction t with
  | out o =>
    intro n D _
    refine le_trans (le_of_eq ?_) (mul_nonneg (Nat.cast_nonneg n) (nn _ D))
    simp [Win, Alg.asked, ind]
  | ask z k ih =>
    intro n D hn
    cases n with
    | zero => exact hn.elim
    | succ n =>
      cases hz : D z with
      | some r =>
        have hG : ∀ O, layer D O z = r := fun O => by simp [layer, hz]
        have hD : Function.update D z (some r) = D := by rw [← hz, Function.update_eq_self]
        have ne : ∀ O, D (pt ((k r).run (layer D O))) = none → pt ((k (layer D O z)).run (layer D O)) ≠ z :=
          fun O h e => by rw [hG] at e; rw [e, hz] at h; cases h
        have e1 : ∀ O, Win pt Good (.ask z k) D (layer D O) ↔ Win pt Good (k r) D (layer D O) := fun O =>
          ⟨fun h => by have := (win_ask pt Good z k D _ (ne O (hG O ▸ h.1))).1 h; rwa [hG, hD] at this,
            fun h => (win_ask pt Good z k D _ (ne O h.1)).2 (by rwa [hG, hD])⟩
        have e2 : ∀ O O', Fork pt Good (k r) D (layer D O) O' → Fork pt Good (.ask z k) D (layer D O) O' :=
          fun O O' h => (fork_ask pt Good z k D _ O' (ne O h.1.1) (.inr (by rw [hG, hz]))).2 (by rwa [hG, hD])
        simp only [e1]
        refine (ih r n D (hn r)).trans (mul_le_mul (by simp) (add_le_add_left
          (ex_mono fun O => ex_mono fun O' => ind_mono (e2 O O')) _) (nn _ D) (by positivity))
      | none =>
        have hG : ∀ O, layer D O z = O z := fun O => by simp [layer, hz]
        let o := fun O => (Alg.ask z k).run (layer D O)
        let a := fun O => pt (o O) = z ∧ Good (o O) (O z)
        let b := fun G => Win pt Good (k (G z)) (Function.update D z (some (G z))) G
        let cb := fun G O' => Fork pt Good (k (G z)) (Function.update D z (some (G z))) G O'
        have bne : ∀ G, b G → pt ((k (G z)).run G) ≠ z := fun G h e => by
          have := h.1; rw [e] at this; simp at this
        have e1 : ∀ O, ind (Win pt Good (.ask z k) D (layer D O)) = ind (a O) + ind (b (layer D O)) := fun O => by
          by_cases e : pt (o O) = z
          · rw [ind_neg fun h => bne _ h e, add_zero]
            refine ind_congr ⟨fun h => ⟨e, ?_⟩, fun h => ⟨(congrArg D e).trans hz, List.mem_cons.2 (.inl e), ?_⟩⟩
            · have := h.2.2; rwa [show pt (Alg.run _ _) = z from e, hG] at this
            · rw [show pt (Alg.run _ _) = z from e, hG]; exact h.2
          · rw [ind_neg fun h : a O => e h.1, zero_add, ind_congr (win_ask pt Good z k D _ e)]
        have e2 : ∀ O O', ind (a O ∧ Other pt Good (o O) (o O')) + ind (cb (layer D O) O') ≤
            ind (Fork pt Good (.ask z k) D (layer D O) O') := fun O O' => by
          by_cases e : pt (o O) = z
          · rw [ind_neg fun h : cb _ _ => bne _ h.1 e, add_zero]
            refine ind_mono fun h => ⟨⟨(congrArg D e).trans hz, List.mem_cons.2 (.inl e), ?_⟩, ?_⟩
            · rw [show pt (Alg.run _ _) = z from e, hG]; exact h.1.2
            · have : rewound pt (.ask z k) (layer D O) O' = O' := by
                funext w; simp [rewound, Alg.asked, show pt (Alg.run _ _) = z from e]
              rw [this]; exact h.2
          · rw [ind_neg fun h => e h.1.1, zero_add, ind_congr (fork_ask pt Good z k D _ O' e (.inl hz))]
        have ha : (𝔼 O, ind (a O)) ^ 2 ≤
            𝔼 O, 𝔼 O', ind (a O ∧ Other pt Good (o O) (o O')) + ε * 𝔼 O, ind (a O) := by
          rw [sq, expect_mul_expect, mul_expect, ← expect_add_distrib]
          refine ex_mono fun O => ?_
          have hp : 𝔼 O' : Q → R, ind (Good (o O) (O' z)) ≤ ε := by
            rw [ex_resample z]; simpa [ex_const, ← pr_eq] using hε (o O)
          calc _ ≤ 𝔼 O', (ind (a O ∧ Other pt Good (o O) (o O')) + ind (a O) * ind (Good (o O) (O' z))) :=
                ex_mono fun O' => by
                  rw [← ind_and, ← ind_and]
                  refine ind_or_le fun h => ?_
                  by_cases e : o O' = o O
                  · exact .inr ⟨h.1, e ▸ h.2.2⟩
                  · exact .inl ⟨h.1, h.2.1.trans h.1.1.symm, e, _, h.2.2⟩
            _ ≤ _ := by
              rw [expect_add_distrib, ← mul_expect, mul_comm ε]
              exact add_le_add_right (mul_le_mul_of_nonneg_left hp (ind_nonneg _)) _
        have hr : ∀ r O, layer (Function.update D z (some r)) O z = r := fun r O => by simp [layer]
        have hb : (𝔼 O, ind (b (layer D O))) ^ 2 ≤
            n * (𝔼 O, 𝔼 O', ind (cb (layer D O) O') + ε * 𝔼 O, ind (b (layer D O))) := by
          rw [ex_resample z fun O => ind (b (layer D O)), ex_resample z fun O => 𝔼 O', ind (cb (layer D O) O')]
          simp only [layer_update _ _ _ _ hz, b, cb, hr]
          exact sq_ex_le fun r => ih r n _ (hn r)
        simp only [e1, expect_add_distrib]
        refine (two_steps (Nat.cast_nonneg n) ha hb (add_nonneg (ex_nonneg fun _ => ex_nonneg fun _ => ind_nonneg _)
          (mul_nonneg h0 (ex_nonneg fun _ => ind_nonneg _)))).trans ?_
        have : 𝔼 O, 𝔼 O', ind (a O ∧ Other pt Good (o O) (o O')) + 𝔼 O, 𝔼 O', ind (cb (layer D O) O') ≤
            𝔼 O, 𝔼 O', ind (Fork pt Good (.ask z k) D (layer D O) O') := by
          rw [← expect_add_distrib]
          exact ex_mono fun O => by rw [← expect_add_distrib]; exact ex_mono (e2 O)
        push_cast
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
end

variable {X Dig Tag Γ : Type*} {f : ℕ} (P : Parse X Dig Tag f) (τ₀ : Tag) (Lucky : Forest X → Γ → Prop)
  [Fintype Dig] [Fintype Γ] [Nonempty Γ] [DecidableEq Dig]

/-- The collision finder succeeds: it runs the solver under G, runs it again under the rewound oracle, and the inputs
of the two openings hold a collision of H. -/
def Finds (H : X → Dig) (S : Alg Dig Γ (Dig × Forest X)) (G G' : Dig → Γ) : Prop :=
  Collide (fun x => some (H x)) (S.run G).2.inputs (S.run (rewound (·.1) S G G')).2.inputs

omit [Fintype Dig] [Fintype Γ] [Nonempty Γ] in
/-- The finder's pair is among the inputs that the two runs output. -/
theorem Finds.collision {H : X → Dig} {S : Alg Dig Γ (Dig × Forest X)} {G G' : Dig → Γ} (h : Finds H S G G') :
    ∃ x ∈ (S.run G).2.inputs, ∃ x' ∈ (S.run (rewound (·.1) S G G')).2.inputs, x ≠ x' ∧ H x = H x' :=
  let ⟨x, m, x', m', n, _, a, b⟩ := h
  ⟨x, m, x', m', n, Option.some.inj (a.trans b.symm)⟩

/-- Theorem 1(d). H is any function and G is uniform. A solver with coins ω makes at most q queries, among them one to
the digest that it outputs. -/
theorem puzzle_rewinding {Ω : Type*} [Fintype Ω] [Nonempty Ω] {ε : ℝ} (hε : ∀ T, pr (Lucky T) ≤ ε) (H : X → Dig)
    (q : ℕ) (S : Ω → Alg Dig Γ (Dig × Forest X)) (hq : ∀ ω, (S ω).AtMost q)
    (hask : ∀ ω G, ((S ω).run G).1 ∈ (S ω).asked G) :
    pr (fun ((ω, G) : Ω × (Dig → Γ)) =>
        Solution P τ₀ Lucky (fun x => some (H x)) (fun y => some (G y)) ((S ω).run G).1 ((S ω).run G).2)
      ≤ q * ε + √(q * pr fun ((ω, G, G') : Ω × (Dig → Γ) × (Dig → Γ)) => Finds H (S ω) G G') := by
  have h0 : 0 ≤ ε := (pr_nonneg _).trans (hε .nil)
  let Good : Dig × Forest X → Γ → Prop := fun o γ => P.Opens (fun x => some (H x)) o.2 [(o.1, τ₀)] ∧ Lucky o.2 γ
  have key := sq_ex_le fun ω => forking (·.1) Good h0 (fun o => (pr_mono fun _ h => h.2).trans (hε o.2)) (S ω) q
    (fun _ => none) (hq ω)
  have e : ∀ O : Dig → Γ, layer (fun _ => none) O = O := fun _ => rfl
  simp only [e] at key
  set x := 𝔼 ω, 𝔼 G, ind (Win (·.1) Good (S ω) (fun _ => none) G)
  set c := pr fun ((ω, G, G') : Ω × (Dig → Γ) × (Dig → Γ)) => Finds H (S ω) G G' with hc
  have hc' : 𝔼 ω, 𝔼 G, 𝔼 G', ind (Fork (·.1) Good (S ω) (fun _ => none) G G') ≤ c := by
    rw [hc, pr_eq, ex_prod]
    refine ex_mono fun ω => ?_
    rw [ex_prod]
    refine ex_mono fun G => ex_mono fun G' => ind_mono ?_
    rintro ⟨⟨_, _, h1, _⟩, h2, h3, _, h4, _⟩
    exact unique_openings P _ _ _ _ _ (by simpa [e] using h2.symm) h1 h4 fun h => h3 (Prod.ext h2 h.symm)
  refine le_trans (b := x) ?_ ?_
  · rw [pr_eq, ex_prod]
    refine ex_mono fun ω => ex_mono fun G => ind_mono ?_
    rintro ⟨h1, γ, h2, h3⟩
    cases h2
    exact ⟨rfl, hask ω G, h1, h3⟩
  · have key' : x ^ 2 ≤ q * (c + ε * x) := key.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    rcases le_or_gt x (q * ε) with h | h
    · exact h.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    · have : 0 ≤ (q : ℝ) * ε := by positivity
      have := Real.le_sqrt_of_sq_le (x := x - q * ε) (y := q * c) (by nlinarith)
      linarith

#print axioms Finds.collision
#print axioms puzzle_rewinding
end MaskedSum

import Pingo.Robust.Proof.Owner.Blinds
import Common.OracleGames.Proof.CountLaw

/-! # The protocol on polynomials, and tests that read a summary with no showing -/
noncomputable section
namespace Pingo.Robust.Proof.Owner
open Finset Function Classical Common Common.Subgaussian Seeds Robust.Owner
open scoped Polynomial ENNReal
variable {W M F B α : Type} {n d : ℕ} [Field F] (S : Setting W M F n d) (π : Places n F)

/-- The check value of a scene for the polynomial `g` of its mask. -/
def checkOf (g : F[X]) (s : Scene M F) : F[X] := s.rest + Polynomial.C s.weight * (g - Polynomial.C (g.eval 0))
/-- One owner's term in a test, for the polynomials `P` of all blinds and masks. -/
def termOf (P : W ⊕ M → F[X]) (r : W → Option (Scene M F)) (j : Fin n) (i : Item W M F) : F :=
  i.γ * (i.χ * (r i.sm).elim (i.rest + i.weight * (P (.inr i.mask)).eval (π.x j))
    (fun s => (checkOf (P (.inr s.mask)) s).eval (π.x j)) + (P (.inl i.sm)).eval (π.x j) - i.g)
/-- The answer of the protocol, as a function of these polynomials. -/
def stepOf (P : W ⊕ M → F[X]) : (x : Call W M F n) → (W → Option (Scene M F)) × Prop → x.Ans d × (W → Option (Scene M F)) × Prop
  | .value m, r => ((P (.inr m)).eval 0, r)
  | .show w s χ, r => if S.Shows (fun w => (r.1 w).map (·.mask)) w s then
      (some ((P (.inl w)).eval 0, upper d (Polynomial.C (χ ((P (.inl w)).eval 0)) * checkOf (P (.inr s.mask)) s + P (.inl w))),
        update r.1 w (some s), r.2)
    else (none, r)
  | .test j x y, r => (S.Tests j x ∧ y = ∑ p, (x p).elim 0 (termOf π P r.1 j), r.1,
      r.2 ∨ (S.Tests j x ∧ y = ∑ p, (x p).elim 0 (termOf π P r.1 j)) ∧ ∃ p, ∃ i ∈ x p, r.1 i.sm = none)

lemma step_eq (t : W ⊕ M → Sets n d → F) (x : Call W M F n) (r) : S.step π t x r = stepOf S π (S.poly π t) x r := by
  cases x <;> rfl

variable [Fintype B] [Nonempty B] (fe : B → F)
/-- The distribution of the polynomial of one blind or mask. -/
def first (u : W ⊕ M) : PMF F[X] :=
  (unif (Sets n d → B)).map fun a => Seeds.poly π (without (S.owner u) (mixSets S.corrupt (S.known u) (fe ∘ a)))

/-- A host that reads the strings through the polynomials alone runs on independent polynomials. -/
lemma tape_run [Fintype W] [Fintype M] {ρ β : Type} (h : (W ⊕ M → F[X]) → (x : Call W M F n) → ρ → x.Ans d × ρ) (r₀ : ρ)
    (A : Prog (Call W M F n) (Call.Ans d) α) (out : α → ρ → β) :
    (((unif (W ⊕ M → Sets n d → B)).map fun t => (fun u => fe ∘ t u, r₀)).bind fun u =>
      (lawWith (fun x u => .pure ((h (S.poly π u.1) x u.2).1, u.1, (h (S.poly π u.1) x u.2).2)) A u).map fun z => out z.1 z.2.2) =
      (Subgaussian.pi (first S π fe)).bind fun P => (lawWith (fun x r => .pure (h P x r)) A r₀).map fun z => out z.1 z.2 := by
  unfold first
  rw [pi_map, ← unif_eq_pi, PMF.bind_map, PMF.bind_map]
  congr 1
  funext t
  refine (congrArg (PMF.map _) (lawWith_abs (h := fun x r => .pure (h (S.poly π fun u => fe ∘ t u) x r))
    (fun r => ((fun u => fe ∘ t u), r)) (fun x s => PMF.pure_map _ _) A _).symm).trans ?_
  exact PMF.map_comp _ _ _

lemma real_run [Fintype W] [Fintype M] {β : Type} (A : Prog (Call W M F n) (Call.Ans d) α)
    (out : α → (W → Option (Scene M F)) × Prop → β) :
    ((S.real π fe).start.bind fun u => (lawWith (S.real π fe).answer A u).map fun z => out z.1 z.2.2) =
      (Subgaussian.pi (first S π fe)).bind fun P =>
        (lawWith (fun x r => .pure (stepOf S π P x r)) A (fun _ => none, False)).map fun z => out z.1 z.2 := by
  rw [← tape_run S π fe (stepOf S π)]
  simp only [← step_eq]
  rfl

variable {S} {γ : ℝ≥0∞}
/-- Some hidden set misses the owner and the testing place, so the point takes no value with a chance above `γ`. -/
lemma point_le (hC : #S.corrupt ≤ d) (hn : d + 2 ≤ n) (hγ : ∀ x, piece fe x ≤ γ) {u : W ⊕ M} (hu : S.owner u ∉ S.corrupt)
    {j : Fin n} (hj : j ∉ S.corrupt) {c : F} (hc : c ≠ 0) (b : F) :
    mean (first S π fe u) (fun g => ind (c * g.eval (π.x j) + b = 0)) ≤ γ := by
  obtain ⟨U, a, k, e⟩ := exists_subsuperset_card_eq (s := S.corrupt) (t := univ \ {S.owner u, j}) (n := d)
    (fun i hi => by
      simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and]
      rintro (rfl | rfl)
      exacts [hu hi, hj hi]) hC (by have := card_le_two (a := S.owner u) (b := j); rw [card_univ_sdiff, Fintype.card_fin]; omega)
  have hp : S.owner u ∉ U := fun m => by simpa using k m
  have hU : j ∉ U := fun m => by simpa using k m
  let G := fun t => Seeds.poly π (without (S.owner u) (mixSets S.corrupt (S.known u) t))
  rw [show first S π fe u = ((unif (Sets n d → B)).map (fe ∘ ·)).map G from (PMF.map_comp (fe ∘ ·) _ G).symm, strings_eq_pi,
    mean_map, mean_pi_last _ ⟨U, e⟩]
  refine mean_le _ fun t _ => (mean_ind_mono _ fun z _ q => ?_).trans (root_le hγ (mul_ne_zero hc (phi_ne π hU))
    (c * ∑ U' ∈ univ.erase ⟨U, e⟩, π.phi U'.1 (π.x j) * without (S.owner u) (mixSets S.corrupt (S.known u) t) U' + b))
  rw [Seeds.Proof.eval_poly, ← add_sum_erase _ _ (mem_univ ⟨U, e⟩), sum_congr rfl fun U' h =>
    show _ = π.phi U'.1 (π.x j) * without (S.owner u) (mixSets S.corrupt (S.known u) t) U' by
      simp only [without, mixSets, update_of_ne (ne_of_mem_erase h)]] at q
  simp only [without, mixSets, Hidden, if_neg hp, if_pos a, update_self] at q ⊢
  linear_combination q

variable [Fintype W] [Fintype M]
/-- A test that reads a blind which nothing has read passes with chance at most `γ`. -/
lemma guess_le (hC : #S.corrupt ≤ d) (hn : d + 2 ≤ n) (hγ : ∀ x, piece fe x ≤ γ) {l : W ⊕ M → PMF F[X]}
    {r : W → Option (Scene M F)} (hl : ∀ w, r w = none → l (.inl w) = first S π fe (.inl w)) {j : Fin n}
    {x : Fin n → Option (Item W M F)} (y : F) (ex : ∃ p, ∃ i ∈ x p, r i.sm = none) :
    mean (Subgaussian.pi l) (fun P => ind (S.Tests j x ∧ y = ∑ p, (x p).elim 0 (termOf π P r j))) ≤ γ := by
  by_cases ht : S.Tests j x
  swap
  · simp [ht]
  obtain ⟨p, i, hi, hr⟩ := ex
  obtain ⟨h₁, h₂, -, h₃⟩ := ht.2 p i hi
  rw [mean_pi_last _ (.inl i.sm), hl _ hr]
  refine mean_le _ fun P _ => (mean_ind_mono _ fun g _ q => ?_).trans (point_le π fe hC hn hγ (h₂ ▸ h₁) ht.1 h₃
    (i.γ * (i.χ * (i.rest + i.weight * (P (.inr i.mask)).eval (π.x j)) - i.g) +
      ∑ p ∈ univ.erase p, (x p).elim 0 (termOf π P r j) - y))
  have e := q.2
  rw [← add_sum_erase _ _ (mem_univ p), Option.mem_def.1 hi, sum_congr rfl fun p' h =>
    show _ = (x p').elim 0 (termOf π P r j) by
      cases hx : x p' with
      | none => exact (rfl : (0 : F) = 0)
      | some i' =>
        have : i'.sm ≠ i.sm := fun c => ne_of_mem_erase h ((ht.2 p' i' hx).2.1.symm.trans (c ▸ h₂))
        simp [termOf, this]] at e
  simp only [Option.elim_some, termOf, hr, Option.elim_none, update_self, ne_eq, reduceCtorEq, not_false_eq_true,
    update_of_ne] at e ⊢
  linear_combination -e

/-- The chance that the flag is up at the end of a run on the polynomials `P`. -/
def flag (S : Setting W M F n d) (A : Prog (Call W M F n) (Call.Ans d) α) (u : (W → Option (Scene M F)) × Prop)
    (P : W ⊕ M → F[X]) : ℝ≥0∞ := mean (lawWith (fun x u => .pure (stepOf S π P x u)) A u) fun z => ind z.2.2

omit [Fintype W] [Fintype M] in
lemma flag_ask (x : Call W M F n) (k : x.Ans d → Prog (Call W M F n) (Call.Ans d) α) (u) :
    flag π S (.ask x k) u = fun P => flag π S (k (stepOf S π P x u).1) (stepOf S π P x u).2 P :=
  funext fun P => by simp only [flag, lawWith, PMF.pure_bind]

omit [Fintype W] [Fintype M] in
lemma flag_draw {β : Type} (p : PMF β) (k : β → Prog (Call W M F n) (Call.Ans d) α) (u) :
    flag π S (.draw p k) u = fun P => mean p fun b => flag π S (k b) u P :=
  funext fun P => by simp only [flag, lawWith, mean_bind]

omit [Fintype W] [Fintype M] in
lemma flag_le_one (A : Prog (Call W M F n) (Call.Ans d) α) (u P) : flag π S A u P ≤ 1 := mean_ind_le_one _ _

/-- A call whose answer reads no blind of a summary that is still unshown. -/
lemma quiet {β : Type} {l : W ⊕ M → PMF F[X]} {r' : W → Option (Scene M F)} (hl : ∀ w, r' w = none → l (.inl w) = first S π fe (.inl w))
    (a : (W ⊕ M → F[X]) → β) (G : β → (W ⊕ M → F[X]) → ℝ≥0∞) {ε : ℝ≥0∞}
    (ha : ∀ P P', (∀ m, P (.inr m) = P' (.inr m)) → (∀ w, r' w ≠ none → P (.inl w) = P' (.inl w)) → a P = a P')
    (ih : ∀ b l, (∀ w, r' w = none → l (.inl w) = first S π fe (.inl w)) → mean (Subgaussian.pi l) (G b) ≤ ε) :
    mean (Subgaussian.pi l) (fun P => G (a P) P) ≤ ε := by
  rw [pi_split l fun u => ∀ w, u = .inl w → r' w ≠ none, mean_bind]
  refine mean_le _ fun P' _ => (mean_congr _ fun P hP => ?_).le.trans
    (ih (a P') _ fun w c => (if_neg fun z => z w rfl c).trans (hl w c))
  have same (u) (c : ∀ w, u = .inl w → r' w ≠ none) : P u = P' u := by
    have := mem_pi hP u
    rwa [if_pos c, PMF.mem_support_pure_iff] at this
  rw [ha P P' (fun m => same _ nofun) fun w c => same _ fun _ z => Sum.inl_injective z ▸ c]

omit [Fintype W] [Fintype M] in
lemma terms_congr {P P' : W ⊕ M → F[X]} {r : W → Option (Scene M F)} {j : Fin n} {x : Fin n → Option (Item W M F)}
    (a : ∀ m, P (.inr m) = P' (.inr m)) (b : ∀ w, r w ≠ none → P (.inl w) = P' (.inl w)) (c : ¬ ∃ p, ∃ i ∈ x p, r i.sm = none) :
    ∑ p, (x p).elim 0 (termOf π P r j) = ∑ p, (x p).elim 0 (termOf π P' r j) := by
  refine sum_congr rfl fun p _ => ?_
  cases hx : x p with
  | none => exact (rfl : (0 : F) = 0)
  | some i => simp only [Option.elim_some, termOf, a, b i.sm fun z => c ⟨p, i, hx, z⟩]

lemma unshown_run (hC : #S.corrupt ≤ d) (hn : d + 2 ≤ n) (hγ : ∀ x, piece fe x ≤ γ) (A : Prog (Call W M F n) (Call.Ans d) α) :
    ∀ m : ℕ, Law.Calls Call.tests A m → ∀ r l, (∀ w, r w = none → l (.inl w) = first S π fe (.inl w)) →
      mean (Subgaussian.pi l) (flag π S A (r, False)) ≤ m * γ := by
  induction A with
  | ret a => exact fun m _ r l _ => mean_le _ fun P _ => by simp [flag, lawWith]
  | draw p k ih =>
    intro m hm r l hl
    rw [flag_draw, mean_comm]
    exact mean_le _ fun b hb => ih b m (hm b hb) r l hl
  | ask x k ih =>
    intro m hm r l hl
    rw [flag_ask]
    have ih' a := ih a m (Law.calls_mono (hm.2 a) (Nat.sub_le ..))
    cases x with
    | value v =>
      exact quiet π fe hl (fun P => (P (.inr v)).eval 0) (fun a => flag π S (k a) (r, False)) (fun P P' a _ => by rw [a])
        fun a => ih' a r
    | «show» w s χ =>
      by_cases c : S.Shows (fun w => (r w).map (·.mask)) w s
      · simp only [stepOf, if_pos c]
        refine quiet π fe (r' := update r w (some s)) (fun w' z => hl w' ?_) _ (fun a => flag π S (k a) (update r w (some s), False))
          (fun P P' a b => by rw [a, b w (by simp)]) fun a => ih' a _
        rwa [update_of_ne (by rintro rfl; simp at z)] at z
      · simp only [stepOf, if_neg c]
        exact ih' none r l hl
    | test j x y =>
      by_cases c : ∃ p, ∃ i ∈ x p, r i.sm = none
      · refine (mean_le_add_bad _ (fun P => flag_le_one π _ _ P) fun P _ z => ?_).trans
          ((add_le_add (ih False _ (hm.2 _) r l hl) (guess_le π fe hC hn hγ hl (j := j) y c)).trans (le_of_eq ?_))
        · simp only [stepOf, eq_false z, false_and, or_self, le_refl]
        · rw [← add_one_mul, ← Nat.cast_succ]
          exact congrArg (fun k : ℕ => (k : ℝ≥0∞) * γ) (Nat.sub_add_cancel hm.1)
      · have e (P) : stepOf S π P (.test j x y) (r, False) = (S.Tests j x ∧ y = ∑ p, (x p).elim 0 (termOf π P r j), r, False) := by
          simp only [stepOf, eq_false c, and_false, or_self]
        refine (mean_congr _ fun P _ => by rw [e]).le.trans (quiet π fe hl
          (fun P => S.Tests j x ∧ y = ∑ p, (x p).elim 0 (termOf π P r j)) (fun a => flag π S (k a) (r, False))
          (fun P P' a b => ?_) fun a => ih' a r)
        rw [terms_congr π a b c]

theorem unshown : Unshown := by
  intro n d W M F B α _ _ _ _ _ π S fe γ A m hC hn hγ hm
  rw [real_run S π fe A fun _ r => r.2, ← mean_ind_true, mean_bind]
  simp only [mean_map]
  exact unshown_run π fe hC hn hγ A m hm _ _ fun _ _ => rfl

end Pingo.Robust.Proof.Owner

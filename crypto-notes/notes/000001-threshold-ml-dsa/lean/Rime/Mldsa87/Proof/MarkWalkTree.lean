import Quantum.Proof.RangeDepthWalkNode
import Rime.Mldsa87.Proof.MarkPlan
import Rime.Mldsa87.Proof.MarkWalkBoth
open Quantum Quantum.Range
noncomputable section
namespace Rime.Lemmas.OneRound.Mark.Walk
open Classical Finset Matrix Common Quantum
variable {E O β : Type} [Fintype E] [Fintype O] {S : Regs}

abbrev Marks (E : Type) : E → Type := fun _ => Bool
def pair (t : _root_.Quantum.Tree S E (Marks E) Bool) (Ψ' Ψ : Joint S.Basis E) : ℂ :=
  ∑ b : E → Bool, both (R := Marks E) b (eval b) (· = true) t (fun i => Ψ' i b) fun i => Ψ i b
theorem pair_draw (p : PMF β) (k : β → _root_.Quantum.Tree S E (Marks E) Bool) {o ok q d n} (c : ∀ b ∈ p.support, (k b).Caps o ok q d n)
    (Ψ' Ψ : Joint S.Basis E) : pair (.draw p k) Ψ' Ψ = ∑' b, ((p b).toReal : ℂ) * pair (k b) Ψ' Ψ := by
  simp only [pair, both, mul_sum]
  exact (Summable.tsum_finsetSum fun w _ => (draw_le p _ fun b hb => both_le _ _ _ (c b hb) _ _).1).symm
theorem pair_act (m op) (k : Fin (m + 1) → _root_.Quantum.Tree S E (Marks E) Bool) (Ψ' Ψ : Joint S.Basis E) :
    pair (.act m op k) Ψ' Ψ = ∑ o, pair (k o) (act (fun _ => op o) Ψ') (act (fun _ => op o) Ψ) := by
  simp only [pair, both]; rw [sum_comm]; rfl
theorem local_act {m : ℕ} {op : Fin (m + 1) → Matrix S.Basis S.Basis ℂ} (h : ∑ i, (op i)ᴴ * op i = 1) :
    Local (E := E) (fun _ => ∅) fun o _ => op o :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ v => (sum_mass_op h v).le⟩

def test (x : E) (r : Bool) (b : E → Bool) : Matrix S.Basis S.Basis ℂ := if b x = r then 1 else 0
omit [Fintype E] in
theorem test_vec (x : E) (r : Bool) (b : E → Bool) (v : S.Basis → ℂ) : test x r b *ᵥ v = if b x = r then v else 0 := by
  unfold test; split <;> simp
theorem pair_ask (x : E) (k : Bool → _root_.Quantum.Tree S E (Marks E) Bool) (Ψ' Ψ : Joint S.Basis E) :
    pair (.ask x k) Ψ' Ψ = ∑ r, pair (k r) (act (test x r) Ψ') (act (test x r) Ψ) := by
  simp only [pair, both]; rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  have e (r : Bool) (Φ : Joint S.Basis E) : (fun i => act (test x r) Φ i b) = if b x = r then fun i => Φ i b else 0 :=
    test_vec x r b _
  simp only [e]
  rw [sum_eq_single (b x)]
  · simp only [if_true]
  · intro r _ hr; simp only [if_neg hr.symm, both_zero]
  · simp
theorem local_test (x : E) : Local (fun _ : S.Basis => {x}) (test (S := S) x) :=
  ⟨fun _ _ _ _ _ => rfl, fun r b b' i i' h => by unfold test; rw [h x (mem_singleton_self x)], fun b v => by
    simp only [test_vec]; cases h : b x <;> simp⟩

def cell : Prog E (Marks E) β → Finset E | .ask x _ => {x} | _ => ∅
omit [Fintype E] in
theorem card_cell (f : Prog E (Marks E) β) : #(cell f) ≤ 1 := by cases f <;> simp [cell]
omit [Fintype E] in
theorem eval_congr [Zero β] {o} {f : Prog E (Marks E) β} (h : Law.Plain o f 1) {b b' : E → Bool}
    (e : ∀ x ∈ cell f, b x = b' x) : eval (R := Marks E) b f = eval (R := Marks E) b' f := by
  cases f with
  | ret a => rfl
  | draw p k => rfl
  | ask x k =>
    have u := h.2.2 (b x)
    rw [eval, eval, ← e x (mem_singleton_self x)]
    generalize k (b x) = r at u
    cases r with
    | ret a => rfl
    | draw p k => rfl
    | ask y k => exact absurd u.2.1 (by simp)
variable (l : Finset (Fin S.K)) (f : S.X → Prog E (Marks E) S.V)
def move (b : E → Bool) : Matrix S.Basis S.Basis ℂ :=
  fun i i' => if i' = shiftPerm l (fun x => eval (R := Marks E) b (f x)) i then 1 else 0
def cells (i : S.Basis) : Finset E := l.biUnion fun j => cell (f (i.1 j))
omit [Fintype E] in
theorem move_vec (b : E → Bool) (v : S.Basis → ℂ) :
    move l f b *ᵥ v = shift l (fun x => eval (R := Marks E) b (f x)) v := by
  funext i; simp [move, mulVec, dotProduct, shift_eq]
omit [Fintype E] in
theorem card_cells (i : S.Basis) : #(cells l f i) ≤ #l :=
  card_biUnion_le.trans ((sum_le_sum fun j _ => card_cell _).trans (by simp))
theorem pair_layer (k : _root_.Quantum.Tree S E (Marks E) Bool) (Ψ' Ψ : Joint S.Basis E) :
    pair (.layer l f k) Ψ' Ψ = ∑ _o : Unit, pair k (act (move l f) Ψ') (act (move l f) Ψ) := by
  rw [Fintype.sum_unique]
  refine sum_congr rfl fun b _ => ?_
  rw [both, ← move_vec, ← move_vec]; rfl
theorem local_move {o} (hf : ∀ x, Law.Plain o (f x) 1) : Local (cells l f) fun _ : Unit => move l f :=
  ⟨fun _ b i i' h => by
    have : i' = shiftPerm l (fun x => eval (R := Marks E) b (f x)) i := by by_contra e; exact h (if_neg e)
    rw [this]; rfl,
  fun _ b b' i i' h => by
    have : shiftPerm l (fun x => eval (R := Marks E) b (f x)) i =
        shiftPerm l (fun x => eval (R := Marks E) b' (f x)) i := by
      refine Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl)
      show (if j ∈ l then _ else _) = if j ∈ l then _ else _
      split
      · rename_i hj
        dsimp only
        rw [eval_congr (hf _) fun x hx => h x (mem_biUnion.2 ⟨j, hj, hx⟩)]
      · rfl
    unfold move; rw [this],
  fun b v => by rw [Fintype.sum_unique, move_vec]; exact (mass_shift l _ v).le⟩

theorem size_nonneg {B : Type} [Fintype B] (U : Finset E) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) (Φ : Joint B E) :
    0 ≤ size U s Φ := by
  have : 0 ≤ price s := sub_nonneg.2 (one_le_one_div h0 h1)
  refine sum_nonneg fun i _ => sum_nonneg fun b _ => mul_nonneg (prod_nonneg fun x _ => ?_) (sq_nonneg _)
  dsimp only
  split_ifs
  exacts [this, zero_le_one, zero_le_one]
def Takes (κ : O → (E → Bool) → Matrix S.Basis S.Basis ℂ) (U U₁ : Finset E) (s s₁ c : ℝ) (Θ : Turn)
    (Φ : Joint S.Basis E) : Prop := ∃ Φ₁ : O → Joint S.Basis E,
  (∀ o, act (κ o) (lift U Θ Φ) = lift U₁ Θ (Φ₁ o)) ∧ ∑ o, size U₁ s₁ (Φ₁ o) ≤ c * size U s Φ
theorem join (k : O → _root_.Quantum.Tree S E (Marks E) Bool) {κ : O → (E → Bool) → Matrix S.Basis S.Basis ℂ} {U U₁ : Finset E}
    {s s₁ c F G : ℝ} {Θ Θ' : Turn} {Φ Φ' : Joint S.Basis E} (hF : 0 ≤ F) (hc : 0 ≤ c) (hG : F * c ≤ G) (h0 : 0 < s₁)
    (h1 : s₁ ≤ 1) (ih : ∀ o Φ' Φ, ‖pair (k o) (lift U₁ Θ' Φ') (lift U₁ Θ Φ)‖ ≤ F * (√(size U₁ s₁ Φ') * √(size U₁ s₁ Φ)))
    (h' : Takes κ U U₁ s s₁ c Θ' Φ') (h : Takes κ U U₁ s s₁ c Θ Φ) :
    ‖∑ o, pair (k o) (act (κ o) (lift U Θ' Φ')) (act (κ o) (lift U Θ Φ))‖ ≤ G * (√(size U s Φ') * √(size U s Φ)) := by
  obtain ⟨A', e', n'⟩ := h'
  obtain ⟨A, e, n⟩ := h
  simp only [e, e']
  exact (outcomes _ _ _ hF hc (fun o => size_nonneg _ h0 h1 _) (fun o => size_nonneg _ h0 h1 _) (fun o => ih o _ _) n' n).trans
    (mul_le_mul_of_nonneg_right hG (by positivity))
theorem takes_quiet (hQ : Quiet) {T : S.Basis → Finset E} {κ : O → (E → Bool) → Matrix S.Basis S.Basis ℂ} (h : Local T κ)
    {U : Finset E} (hU : ∀ i, Disjoint (T i) U) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) (Θ Φ) : Takes κ U U s s 1 Θ Φ :=
  let ⟨a, b⟩ := hQ _ _ _ T κ U Θ s Φ h hU h0 h1
  ⟨_, a, b.trans_eq (one_mul _).symm⟩
structure Runs (ε : ℝ) (Θ' Θ : Turn) : Prop where
  (pos : 0 ≤ ε) (mild : Mild ε Θ) (mild' : Mild ε Θ') (back : ∃ N, Mild ε N ∧ Θ * N = 1)
  (back' : ∃ N, Mild ε N ∧ Θ' * N = 1) (leaf : Θ'ᴴ * Θ = 1)

theorem walk (hL : Layer) (hQ : Quiet) (hR : Read) (hF : Leaf) {ε κ g : ℝ} {Θ' Θ : Turn} (r : Runs ε Θ' Θ) (hκ : 0 < κ)
    (hg : 0 < g) (t : _root_.Quantum.Tree S E (Marks E) Bool) {q d n : ℕ}
    (c : t.Caps (fun _ => true) (Law.Plain (fun _ => true) · 1) q d n) (U : Finset E) {s : ℝ} (h0 : 0 < s)
    (h1 : s + 2 * κ * √(d * q) + g ≤ 1 / 2) (Φ' Φ : Joint S.Basis E) :
    ‖pair t (lift U Θ' Φ') (lift U Θ Φ)‖ ≤
      Real.exp (ε * (2 * √(d * q) / κ + n / g)) * (√(size U s Φ') * √(size U s Φ)) := by
  have hε := r.pos
  induction t generalizing q d n U s Φ' Φ with
  | ret a =>
    have hs : s ≤ 1 / 2 := by have : 0 ≤ 2 * κ * √(d * q) := by positivity
                              linarith
    have one : 1 ≤ Real.exp (ε * (2 * √(d * q) / κ + n / g)) := Real.one_le_exp (by positivity)
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) one)
    cases a
    · simp only [pair, both, Bool.false_eq_true, if_false, sum_const_zero, norm_zero]; positivity
    · simp only [pair, both, if_true]; exact hF _ _ U Θ Θ' s Φ Φ' r.leaf h0 hs
  | draw p k ih => rw [pair_draw p k c]; exact (draw_le p _ fun b hb => ih b (c b hb) U h0 h1 Φ' Φ).2
  | ask x k ih =>
    have hn : 1 ≤ n := c.1
    have gap : g ≤ 1 / 2 - s := by have : 0 ≤ 2 * κ * √(d * q) := by positivity
                                   linarith
    have e : Real.exp (ε * (2 * √(d * q) / κ + (n - 1 : ℕ) / g)) * Real.exp (ε / g) =
        Real.exp (ε * (2 * √(d * q) / κ + n / g)) := by
      rw [← Real.exp_add, Nat.cast_sub hn]; congr 1; push_cast; ring
    rw [pair_ask, ← e]
    by_cases hx : x ∈ U
    · have k1 : 1 + ε / (1 / 2 - s) ≤ Real.exp (ε / g) := by
        have := div_le_div_of_nonneg_left hε hg gap
        linarith [Real.add_one_le_exp (ε / g)]
      have k0 : 0 ≤ 1 + ε / (1 / 2 - s) := by have := div_nonneg hε (hg.le.trans gap); linarith
      exact join k (Real.exp_pos _).le k0 (mul_le_mul_of_nonneg_left k1 (Real.exp_pos _).le) h0 (by linarith)
        (fun o Φ' Φ => ih o (c.2 o) (U.erase x) h0 h1 Φ' Φ)
        (hR _ _ _ x _ U Θ' ε s Φ' hε r.mild' (local_test x) hx h0 (by linarith))
        (hR _ _ _ x _ U Θ ε s Φ hε r.mild (local_test x) hx h0 (by linarith))
    · have dis (_ : S.Basis) : Disjoint {x} U := disjoint_singleton_left.2 hx
      exact join k (Real.exp_pos _).le zero_le_one
        (mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) (Real.exp_pos _).le) h0 (by linarith)
        (fun o Φ' Φ => ih o (c.2 o) U h0 h1 Φ' Φ) (takes_quiet hQ (local_test x) dis h0 (by linarith) _ _)
        (takes_quiet hQ (local_test x) dis h0 (by linarith) _ _)
  | act m op k ih =>
    have hs : s ≤ 1 := by have : 0 ≤ 2 * κ * √(d * q) := by positivity
                          linarith
    rw [pair_act]
    exact join k (Real.exp_pos _).le zero_le_one (mul_one _).le h0 hs (fun o Φ' Φ => ih o (c.2 o) U h0 h1 Φ' Φ)
      (takes_quiet hQ (local_act c.1) (fun _ => disjoint_empty_left _) h0 hs _ _)
      (takes_quiet hQ (local_act c.1) (fun _ => disjoint_empty_left _) h0 hs _ _)
  | layer l f k ih =>
    have root := Deep.Walk.roots c.2.1 c.2.2.1
    have loc := local_move l f c.1
    have p1 := mul_le_mul_of_nonneg_left root hκ.le
    have p2 : 0 ≤ κ * √((d - 1 : ℕ) * (q - #l : ℕ)) := by positivity
    have p3 : 0 ≤ κ * √(#l) := by positivity
    have e : Real.exp (ε * (2 * √((d - 1 : ℕ) * (q - #l : ℕ)) / κ + n / g)) * Real.exp (ε * (2 * √(#l) / κ)) ≤
        Real.exp (ε * (2 * √(d * q) / κ + n / g)) := by
      rw [← Real.exp_add, ← mul_add]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hε)
      have := div_le_div_of_nonneg_right root hκ.le
      rw [add_div] at this
      simp only [mul_div_assoc]
      linarith
    rw [pair_layer]
    rcases Nat.eq_zero_or_pos #l with h | h
    · have dis (i : S.Basis) : Disjoint (cells l f i) U := by
        have : cells l f i = ∅ := card_eq_zero.1 (Nat.le_zero.1 ((card_cells l f i).trans h.le))
        rw [this]; exact disjoint_empty_left _
      exact join (fun _ => k) (Real.exp_pos _).le zero_le_one
        ((mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) (Real.exp_pos _).le).trans e) h0 (by linarith)
        (fun _ Φ' Φ => ih c.2.2.2 U h0 (by linarith) Φ' Φ) (takes_quiet hQ loc dis h0 (by linarith) _ _)
        (takes_quiet hQ loc dis h0 (by linarith) _ _)
    · have w : (0 : ℝ) < √(#l) := Real.sqrt_pos.2 (by exact_mod_cast h)
      have hδ : 0 < κ * √(#l) := mul_pos hκ w
      have k1 : (1 + ε / (κ * √(#l))) ^ (2 * #l) ≤ Real.exp (ε * (2 * √(#l) / κ)) := by
        refine (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp _)) _).trans_eq ?_
        rw [← Real.exp_nat_mul]
        congr 1
        have := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) #l)
        push_cast
        generalize √(#l : ℝ) = u at *
        rw [← this]; field_simp
      obtain ⟨N, mN, eN⟩ := r.back
      obtain ⟨N', mN', eN'⟩ := r.back'
      exact join (s₁ := s + 2 * (κ * √(#l))) (fun _ => k) (Real.exp_pos _).le (by positivity)
        ((mul_le_mul_of_nonneg_left k1 (Real.exp_pos _).le).trans e) (by linarith) (by linarith)
        (fun _ Φ' Φ => ih c.2.2.2 U (by linarith) (by linarith) Φ' Φ)
        (hL _ _ _ _ _ #l U Θ' N' ε s _ Φ' hε r.mild' mN' eN' loc (card_cells l f) h0 hδ (by linarith))
        (hL _ _ _ _ _ #l U Θ N ε s _ Φ hε r.mild mN eN loc (card_cells l f) h0 hδ (by linarith))
end Rime.Lemmas.OneRound.Mark.Walk

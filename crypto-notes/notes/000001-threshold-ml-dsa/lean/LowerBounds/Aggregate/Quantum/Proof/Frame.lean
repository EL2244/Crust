import LowerBounds.Aggregate.Quantum.Proof.Three
import LowerBounds.Aggregate.Proof.Count
/-! # After a change of the oracle at a signer's point, the verifier seldom accepts

Draw one more table `k` of answers. The turn moves the answers at `(μ, x)` to `(μ*, x)`, and those of `k` to `(μ, x)`, for each value
`x` of the signer's attempts. It is a bijection of the coins, and it leads to the framing game. The oracles of that game
differ from those of the run with one changed answer only at points that this run does not know. -/
noncomputable section
namespace LowerBounds.Aggregate.Quantum
open Classical Function Finset

section Means
variable {U T : Type} [Fintype U] [Fintype T]
/-- A random set that holds each point with chance at most `μ` has mean weight at most `μ` times the whole weight. -/
theorem Ex_hit (B : U → T → Prop) {f : T → ℝ} (hf : ∀ t, 0 ≤ f t) {μ : ℝ} (hμ : ∀ t, (Pr fun y => B y t) ≤ μ) :
    (Ex fun y => within (B y) f) ≤ μ * ∑ t, f t := by
  unfold within
  rw [Ex_sum, mul_sum]
  refine sum_le_sum fun t _ => le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hμ t) (hf t))
  rw [Pr_eq_Ex, ← Ex_mul_const]
  exact congrArg Ex (funext fun y => by split_ifs <;> simp)
theorem Ex_prod (g : U × T → ℝ) : Ex g = Ex fun u => Ex fun t => g (u, t) := by
  unfold Ex; rw [Fintype.sum_prod_type, Fintype.card_prod, ← sum_div, div_div, Nat.cast_mul, mul_comm]
theorem Ex_invol {Φ : U → U} (hΦ : Involutive Φ) (g : U → ℝ) : (Ex fun u => g (Φ u)) = Ex g :=
  congrArg (· / (Fintype.card U : ℝ)) (Equiv.sum_comp hΦ.toPerm g)
/-- The best `r`. -/
theorem le_root {a b μ : ℝ} {Q : ℕ} (ha : a ≤ 1) (hb : 0 ≤ b) (hμ : 0 ≤ μ) (h : ∀ r, 0 < r → r ≤ 1 → a ≤ b + (Q * r + 1 / r * (μ * Q))) :
    a ≤ b + 2 * Q * √μ := by
  have q0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  rcases hμ.eq_or_lt with rfl | hμ
  · refine le_of_forall_pos_le_add fun η hη => ?_
    have := h (min 1 (η / (Q + 1))) (by positivity) (min_le_left ..)
    have e : Q * min 1 (η / (Q + 1)) ≤ η := (mul_le_mul_of_nonneg_left (min_le_right ..) q0).trans (by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith)
    simp only [zero_mul, mul_zero, add_zero, Real.sqrt_zero] at this ⊢
    linarith
  have s0 := Real.sqrt_pos.2 hμ
  by_cases h1 : √μ ≤ 1
  · refine (h _ s0 h1).trans (le_of_eq ?_)
    have : 1 / √μ * (μ * Q) = √μ * Q := by
      field_simp; rw [Real.sq_sqrt hμ.le]
    rw [this]; ring
  · rcases Nat.eq_zero_or_pos Q with rfl | hQ
    · simpa using h 1 one_pos le_rfl
    · have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
      nlinarith
end Means

variable {K Pk Y W C S M D F : Type} {N L : ℕ} [Nonempty Y] (G : Signer K Pk Y W C S) (A : Scheme K W C S M D N)
  (P : Parties (D × W) (fun _ => C) A.Ω (Fin N → Option S) N) (pick : F → M)

/-- The point of a signature of signer `j`. -/
def spot (ω : A.Ω) (j : Fin N) (o : Option S) : D × W :=
  (A.mu ω j, o.elim (G.commit (A.key ω j) (Classical.arbitrary Y)) (G.point (G.pub (A.key ω j))))
/-- The oracle with the answer of `k` at the point of `j`. -/
def moved (z : Coins A.Ω (D × W) C A.R Y F N L) (k : W → C) (j : Fin N) (σ : Fin N → Option S) : D × W → C :=
  update z.H (spot G A z.ω j (σ j)) (k (spot G A z.ω j (σ j)).2)
/-- The exchange of the answers at `(μ, x)` with those of `k`. -/
def trade (j : Fin N) (p : Coins A.Ω (D × W) C A.R Y F N L × (W → C)) : Coins A.Ω (D × W) C A.R Y F N L × (W → C) :=
  ({ p.1 with H := fun x => if x.1 = A.mu p.1.ω j ∧ ∃ i, x.2 = A.xs G p.1 j i then p.2 x.2 else p.1.H x },
    fun w => if ∃ i, w = A.xs G p.1 j i then p.1.H (A.mu p.1.ω j, w) else p.2 w)
omit [Nonempty Y] in
theorem trade_invol (j : Fin N) : Involutive (trade (F := F) (L := L) G A j) := by
  rintro ⟨z, k⟩
  have hx : ∀ H, A.xs G { z with H := H } j = A.xs G z j := fun _ => rfl
  simp only [trade, hx, Prod.mk.injEq]
  refine ⟨congrArg (fun H => ({ z with H := H } : Coins A.Ω (D × W) C A.R Y F N L)) (funext fun x => ?_), funext fun w => ?_⟩
  · split_ifs with a b
    exacts [by rw [← a.1], (b a.2).elim, rfl]
  · by_cases a : ∃ i, w = A.xs G z j i <;> simp [a]
/-- The limits on the aggregate. -/
def Lim (T len : ℕ) (σ : Fin N → Option S) (a : List Bool) (s : Finset (Fin N)) : Prop :=
  (∀ j ∈ s, (σ j).isSome) ∧ a.length ≤ len ∧ T ≤ s.card
/-- The chance that the verifier accepts and names `j` after the change at the point of `j`. -/
def accepts (T len : ℕ) (j : Fin N) (z : Coins A.Ω (D × W) C A.R Y F N L) (k : W → C) : ℝ :=
  P.chance z.H z.H (moved G A z k j (A.sigs G z)) z.ω (A.sigs G z) fun o =>
    o.accepted = true ∧ j ∈ o.named ∧ Lim T len (A.sigs G z) o.a o.named

omit [Nonempty Y] in
theorem frames_nonneg (j : Fin N) (z : Coins A.Ω (D × W) C A.R Y F N L) : 0 ≤ frames G A P pick j z := by
  unfold frames; split
  exacts [le_rfl, ENNReal.toReal_nonneg]

variable [Fintype W] [Fintype D] {P} {n n' q d h : ℕ} (c : P.Limits n n' q d h)
variable (P) in
/-- The weight of all three parties at a point, in the run on the signatures `σ` with the changed oracle. -/
def load (z : Coins A.Ω (D × W) C A.R Y F N L) (k : W → C) (j : Fin N) (σ : Fin N → Option S) (x : D × W) : ℝ :=
  P.w₁ z.H z.ω x + P.w₂ z.H z.H (moved G A z k j σ) z.ω σ x
omit [Fintype W] [Fintype D] in
theorem load_nonneg (z : Coins A.Ω (D × W) C A.R Y F N L) (k j σ x) : 0 ≤ load G A P z k j σ x :=
  add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
include c
theorem load_total (z : Coins A.Ω (D × W) C A.R Y F N L) (k j σ) : ∑ x, load G A P z k j σ x ≤ (n + n' + (q + h) : ℕ) := by
  simp only [load, sum_add_distrib]
  refine (add_le_add (Parties.w₁_total c _ _) (Parties.w₂_total c _ _ _ _ _)).trans (le_of_eq ?_)
  push_cast; ring

/-- The step to the framing game, on fixed coins. -/
theorem accepts_le (T len : ℕ) (j : Fin N) (z : Coins A.Ω (D × W) C A.R Y F N L) (k : W → C) (hI : Injective (A.mu z.ω))
    (hS : ∀ l, A.mu z.ω l ≠ A.star pick z j) {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) :
    accepts G A P T len j z k ≤ frames G A P pick j (trade G A j (A.swapped G pick z j, k)).1 + ((n + n' + (q + h) : ℕ) * r + 1 / r *
      (within (·.1 = A.star pick z j) (load G A P z k j (A.sigs G z)) +
        ∑ i, within (· = (A.mu z.ω j, A.xs G z j i)) (load G A P z k j (A.skip G z j i)))) := by
  have nn (B : Prop) {_ : Decidable B} (σ x) : 0 ≤ if B then load G A P z k j σ x else 0 := by
    split_ifs
    exacts [load_nonneg .., le_rfl]
  cases hs : A.sigs G z j with
  | none =>
    rw [accepts, Parties.chance_never c _ _ _ _ _ fun o ho => by simpa [hs] using ho.2.2.1 j ho.2.1]
    exact add_nonneg (frames_nonneg ..) (add_nonneg (by positivity) (mul_nonneg (by positivity)
      (add_nonneg (within_nonneg _ (load_nonneg G A z k j _)) (sum_nonneg fun _ _ => within_nonneg _ (load_nonneg G A z k j _)))))
  | some s =>
  set z' := (trade G A j (A.swapped G pick z j, k)).1 with hz'
  have hH (x) : z'.H x = if x.1 = A.mu z.ω j ∧ ∃ i, x.2 = A.xs G z j i then k x.2 else z.H (A.swapPt G pick z j x) := rfl
  obtain ⟨θ, -, hp, hh⟩ := G.sign_some hs
  have own : spot G A z.ω j (A.sigs G z j) = (A.mu z.ω j, G.point (G.pub (A.key z.ω j)) s) := by rw [hs]; rfl
  have s1 : A.sigOn G z' j (A.digest z'.ω j (pick z'.f)) = some s := by
    rw [← hs]
    refine G.sign_congr _ _ fun i => ?_
    show z'.H (A.star pick z j, A.xs G z j i) = z.H (A.mu z.ω j, A.xs G z j i)
    rw [hH, if_neg fun e => hS j e.1.symm, Scheme.swapPt, if_pos ⟨i, rfl⟩, Equiv.swap_apply_right]
  have s2 : update (A.sigs G z') j (some s) = A.sigs G z := by
    funext l
    by_cases hl : l = j
    · subst hl; rw [update_self, hs]
    · rw [update_of_ne hl]
      refine G.sign_congr _ _ fun i => ?_
      show z'.H (A.mu z.ω l, _) = z.H (A.mu z.ω l, _)
      rw [hH, if_neg fun e => hl (hI e.1), Scheme.swapPt]
      split_ifs
      · rw [Equiv.swap_apply_of_ne_of_ne (fun e => hl (hI e)) (hS l)]
      · rfl
  let B : Set (D × W) := {x | x.1 = A.star pick z j ∨ ∃ i, x = (A.mu z.ω j, A.xs G z j i)}
  let B' : Set (D × W) := {x | x.1 = A.star pick z j ∨ ∃ i, x = (A.mu z.ω j, A.xs G z j i) ∧ A.skip G z j i = A.sigs G z}
  have e1 (x) (hx : x ∉ B) : z'.H x = z.H x := by
    have a : ¬ (x.1 = A.mu z.ω j ∧ ∃ i, x.2 = A.xs G z j i) := fun ⟨a, i, b⟩ => hx (.inr ⟨i, Prod.ext a b⟩)
    rw [hH, if_neg a, Scheme.swapPt]
    split_ifs with b
    · rw [Equiv.swap_apply_of_ne_of_ne (fun e => a ⟨e, b⟩) fun e => hx (.inl e)]
    · rfl
  have off (x) (hx : x ∉ B') (ne : x ≠ (A.mu z.ω j, G.point (G.pub (A.key z.ω j)) s)) : x ∉ B := by
    rintro (a | ⟨i, a⟩)
    · exact hx (.inl a)
    rcases first_drop (A.att G z j) i with hd | hd
    · exact hx (.inr ⟨i, a, by rw [Scheme.skip, hd, ← Scheme.sigs_eq, update_eq_self]⟩)
    · rw [← Scheme.sigs_eq, hs] at hd
      exact ne (a.trans (by rw [(G.correct _ _ _ _ hd).1]; rfl))
  have e2 (x) (hx : x ∉ B') : update z'.H (A.mu z.ω j, G.point (G.pub (A.key z.ω j)) s) (G.hash s) x = z.H x := by
    by_cases e : x = (A.mu z.ω j, G.point (G.pub (A.key z.ω j)) s)
    · rw [e, update_self, hh, hp]
    · rw [update_of_ne e, e1 x (off x hx e)]
  have e3 (x) (hx : x ∉ B') : z'.H x = moved G A z k j (A.sigs G z) x := by
    rw [moved, own]
    by_cases e : x = (A.mu z.ω j, G.point (G.pub (A.key z.ω j)) s)
    · rw [e, update_self, hH, if_pos ⟨rfl, θ, hp⟩]
    · rw [update_of_ne e, e1 x (off x hx e)]
  refine (Parties.chance_change c e1 e2 e3 z.ω _ _ h0 h1).trans (add_le_add ?_ (add_le_add_right
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) _))
  · have ne : pick z.f ≠ A.msg z.ω j := fun e => hS j (by rw [Scheme.star, e]; rfl)
    unfold frames
    rw [s1]
    show _ ≤ _root_.Quantum.Textbook.pr (P.run z'.H (update z'.H (A.mu z.ω j, _) _) z.ω (update (A.sigs G z') j (some s))) _
    rw [s2, Parties.pr_run c]
    exact Parties.chance_mono c _ _ _ _ _ fun o ho => ⟨ne, ho.1, ho.2.1⟩
  · unfold within
    rw [sum_comm, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have w1 : 0 ≤ P.w₁ z.H z.ω x := ENNReal.toReal_nonneg
    have w2 (σ) : 0 ≤ P.w₂ z.H z.H (moved G A z k j σ) z.ω σ x := ENNReal.toReal_nonneg
    by_cases a : x.1 = A.star pick z j
    · rw [if_pos (show x ∈ B from .inl a), if_pos (show x ∈ B' from .inl a), if_pos a]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => nn ..)
    rw [if_neg a, zero_add]
    have one (i) (e : x = (A.mu z.ω j, A.xs G z j i)) : load G A P z k j (A.skip G z j i) x ≤
        ∑ i, @ite _ (x = (A.mu z.ω j, A.xs G z j i)) (propDecidable _) (load G A P z k j (A.skip G z j i) x) 0 :=
      le_trans (if_pos e).ge (single_le_sum (f := fun i => @ite _ (x = (A.mu z.ω j, A.xs G z j i)) (propDecidable _)
        (load G A P z k j (A.skip G z j i) x) 0) (fun i _ => nn ..) (mem_univ i))
    by_cases b : x ∈ B'
    · obtain ⟨i, e, e'⟩ := b.resolve_left a
      rw [if_pos (show x ∈ B from .inr ⟨i, e⟩), if_pos b]
      exact le_trans (by rw [e']; rfl) (one i e)
    rw [if_neg b, add_zero]
    by_cases b : x ∈ B
    · obtain ⟨i, e⟩ := b.resolve_left a
      rw [if_pos b]
      exact le_trans (le_add_of_nonneg_right (w2 _)) (one i e)
    · rw [if_neg b]; exact sum_nonneg fun _ _ => nn ..

variable [Fintype Y] [Fintype C] [Fintype F] [Nonempty C] [Nonempty F]
/-- The mean weight under the fresh digest. -/
theorem Ex_star {κ ν : ℝ} (hD : A.Digests pick κ ν) (j : Fin N) (k : W → C) :
    (Ex fun z : Coins A.Ω (D × W) C A.R Y F N L => within (·.1 = A.star pick z j) (load G A P z k j (A.sigs G z))) ≤
      ν * (n + n' + (q + h) : ℕ) := by
  have best (ω : A.Ω) : ∃ g : D, ∀ e : D, (Pr fun f => A.digest ω j (pick f) = e) ≤ Pr fun f => A.digest ω j (pick f) = g :=
    @Finite.exists_max _ _ _ ⟨A.mu ω j⟩ _ _
  choose g hg using best
  let l : Lens (Coins A.Ω (D × W) C A.R Y F N L) F := ⟨fun z => z.f, fun z f => { z with f := f }, by simp, by simp, by simp⟩
  have mean : (Ex fun ω : A.Ω => Pr fun f => A.digest ω j (pick f) = g ω) ≤ ν := by
    refine le_trans (le_of_eq ?_) (hD.fresh j g)
    simp only [Pr_eq_Ex]; rw [Ex_prod]
  rw [l.Ex_set]
  refine (Ex_mono (h := fun z => (Pr fun f => A.digest z.ω j (pick f) = g z.ω) * (n + n' + (q + h) : ℕ)) fun z => ?_).trans ?_
  · exact (Ex_hit (fun f (x : D × W) => x.1 = A.digest z.ω j (pick f)) (load_nonneg G A z k j (A.sigs G z))
      fun x => (Pr_mono fun f e => e.symm).trans (hg z.ω x.1)).trans
        (mul_le_mul_of_nonneg_left (load_total G A c z k j _) (Pr_nonneg _))
  · rw [Ex_mul_const]
    exact mul_le_mul_of_nonneg_right ((Coins.world.Ex_get fun ω => Pr fun f => A.digest ω j (pick f) = g ω).trans_le mean)
      (Nat.cast_nonneg _)
/-- The mean weight at the light value of an attempt, in the run that leaves this attempt out. -/
theorem Ex_skip {m : ℝ} (hm : 0 ≤ m) (j : Fin N) (i : Fin L) (k : W → C) :
    (Ex fun z : Coins A.Ω (D × W) C A.R Y F N L => within (fun x => G.mass (A.key z.ω j) (A.xs G z j i) ≤ m ∧
      x = (A.mu z.ω j, A.xs G z j i)) (load G A P z k j (A.skip G z j i))) ≤ m * (n + n' + (q + h) : ℕ) := by
  rw [(Coins.nonce j i).Ex_set]
  refine Ex_le_of_le fun z => le_trans (le_of_eq ?_) ((Ex_hit (fun y (x : D × W) =>
    G.mass (A.key z.ω j) (G.commit (A.key z.ω j) y) ≤ m ∧ x = (A.mu z.ω j, G.commit (A.key z.ω j) y))
    (load_nonneg G A z k j (A.skip G z j i)) (μ := m) fun x => ?_).trans (mul_le_mul_of_nonneg_left (load_total G A c z k j _) hm))
  · refine congrArg Ex (funext fun y => ?_)
    have hx : A.xs G ((Coins.nonce j i).set z y) j i = G.commit (A.key z.ω j) y := by simp [Scheme.xs, Coins.nonce]
    rw [A.skip_set, hx]; rfl
  · by_cases a : G.mass (A.key z.ω j) x.2 ≤ m
    · refine le_trans ?_ a
      exact Pr_mono fun y hy => by rw [hy.2]
    · refine le_trans ?_ ((Pr_false (Z := Y)).trans_le hm)
      exact Pr_mono fun y hy => a (by rw [hy.2]; exact hy.1)

/-- **After the change the verifier seldom accepts.** -/
theorem Ex_accepts {T len : ℕ} {ε κ ν m : ℝ} (hm : 0 ≤ m) (hD : A.Digests pick κ ν) (j : Fin N)
    (hε : (Mean fun z : Coins A.Ω (D × W) C A.R Y F N L => frames G A P pick j z) ≤ ε)
    (Ok : Coins A.Ω (D × W) C A.R Y F N L → Prop) (hOk : ∀ z, Ok z → Injective (A.mu z.ω) ∧ (∀ l, A.mu z.ω l ≠ A.star pick z j) ∧
      ∀ i, G.mass (A.key z.ω j) (A.xs G z j i) ≤ m) :
    (Ex fun z => Ex fun k => if Ok z then accepts G A P T len j z k else 0) ≤ ε + 2 * (n + n' + (q + h) : ℕ) * √(L * m + ν) := by
  have ν0 : 0 ≤ ν := (Pr_nonneg _).trans (hD.fresh j fun ω => A.mu ω j)
  have fr : (Ex fun z : Coins A.Ω (D × W) C A.R Y F N L => Ex fun k : W → C =>
      frames G A P pick j (trade G A j (A.swapped G pick z j, k)).1) ≤ ε := by
    rw [Ex_invol (A.swapped_invol G pick j) fun z => Ex fun k : W → C => frames G A P pick j (trade G A j (z, k)).1,
      ← Ex_prod fun p => frames G A P pick j (trade G A j p).1, Ex_invol (trade_invol G A j) fun p => frames G A P pick j p.1, Ex_prod]
    simp only [Ex_const]; exact hε
  refine le_root (Ex_le_of_le fun z => Ex_le_of_le fun k => ?_) ((Ex_nonneg fun z => frames_nonneg G A P pick j z).trans hε)
    (by positivity) fun r h0 h1 => ?_
  · split_ifs
    exacts [Parties.chance_le_one c .., zero_le_one]
  refine (Ex_mono fun z => Ex_mono (h := fun k => frames G A P pick j (trade G A j (A.swapped G pick z j, k)).1 +
    ((n + n' + (q + h) : ℕ) * r + 1 / r * (within (·.1 = A.star pick z j) (load G A P z k j (A.sigs G z)) +
      ∑ i, within (fun x => G.mass (A.key z.ω j) (A.xs G z j i) ≤ m ∧ x = (A.mu z.ω j, A.xs G z j i))
        (load G A P z k j (A.skip G z j i))))) fun k => ?_).trans ?_
  · split_ifs with a
    · obtain ⟨a1, a2, a3⟩ := hOk z a
      simpa only [a3, true_and] using accepts_le G A pick c T len j z k a1 a2 h0 h1
    · exact add_nonneg (frames_nonneg ..) (add_nonneg (by positivity) (mul_nonneg (by positivity)
        (add_nonneg (within_nonneg _ (load_nonneg G A z k j _)) (sum_nonneg fun _ _ => within_nonneg _ (load_nonneg G A z k j _)))))
  · simp only [Ex_add, Ex_const, Ex_const_mul]
    refine add_le_add fr (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
    rw [Ex_comm, add_mul, add_comm (L * m * _), mul_assoc]
    refine add_le_add (Ex_le_of_le fun k => Ex_star G A pick c hD j k) ?_
    rw [Ex_comm]
    refine Ex_le_of_le fun k => ?_
    rw [Ex_sum]
    exact (sum_le_sum fun i _ => Ex_skip G A c hm j i k).trans (by simp)
end LowerBounds.Aggregate.Quantum

import Seed.Whole.Proof.Bounds
/-! # In the world with fresh values, a view that was not tested has a uniform seed -/
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
noncomputable section
namespace Seed.Session.Whole
open Classical Finset Common Seed.Session.Frame Seed.Session.Real
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Sd Cn EK DK Ct VK : Type} {k : ℕ} {Y α : Type}
  [Fintype VK] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} {Dg : Type}
  {Ss SK X O Rn Sg Dp Gs Lg : Type} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K]
  [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd]
  [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype Ss] [Nonempty Ss] [Fintype Gs] [Nonempty Gs] [Fintype Lg]
  [Nonempty Lg]
section Fresh
variable (sig : Option (Pr ⊕ P) → Sig Ss VK SK (Msg w Dg O) Rn Sg) (kem : Kem Sd Cn EK DK Ct K)

/-- The draws with other values in the place of seeds. -/
def refresh (d : XDraws w Dg Y Ss Gs Lg) (f : w.τ.Run → U → Y) : XDraws w Dg Y Ss Gs Lg :=
  (((d.1.1.1, { d.1.1.2 with freshSeed := f }), d.1.2), d.2)
theorem state_refresh (d : XDraws w Dg Y Ss Gs Lg) (f) (xs : List (SCall w Dg O Rn Sg)) :
    sState sig kem (expand (refresh d f)) xs = sState sig kem (expand d) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold sState at ih ⊢
    rw [List.foldr_cons, List.foldr_cons]
    refine (congrArg (sStep _ _ _ _ · x) ih).trans ?_
    rcases x with (x | _ | _ | _ | _) | _ | _ | _ | _ | _ | _
    · cases x <;> rfl
    all_goals rfl
def isTest : XCall w Dg O Rn Sg Gs Lg → Bool := (· matches .signed (.kem (.game (.testSeed ..))))
theorem answer_refresh (d : XDraws w Dg Y Ss Gs Lg) (f) (xs) {x : XCall w Dg O Rn Sg Gs Lg} (h : isTest x = false) :
    xAnswer sig false kem (refresh d f) xs x = xAnswer sig false kem d xs x := by
  have e := state_refresh sig kem d f (xs.filterMap XCall.signed?)
  rcases x with x | _ | _ | _ | _ | _ | _
  · simp only [xAnswer, sAnswer]
    rw [e]
    rcases x with (x | _ | _ | _ | _) | _ | _ | _ | _ | _ | _
    · cases x <;> first | rfl | cases h
    all_goals rfl
  all_goals rfl
theorem test_refresh (d : XDraws w Dg Y Ss Gs Lg) (f) (xs) (r : w.τ.Run) (u : U) {s : Y} (h : s ∈
    Option.join (xAnswer (O := O) (Rn := Rn) (Sg := Sg) sig false kem (refresh d f) xs
      (.signed (.kem (.game (.testSeed r u)))))) : s = f r u := by
  simp only [xAnswer, sAnswer, sReply, KCall.Bare, if_false, answerAt, Call.to, Call.back, Real.reply, Option.join,
    Option.mem_def, Option.bind_eq_some_iff, id] at h
  obtain ⟨_, a, rfl⟩ := h
  obtain ⟨D, -, h⟩ := Option.bind_eq_some_iff.1 (Option.some.inj a)
  split_ifs at h
  all_goals first | exact (Option.some.inj h).symm | contradiction

variable {m : ℕ}
/-- The test that follows ℬ. -/
def tail (o : w.τ.Run × U × {A : Finset Y // #A ≤ m}) : XAdversary w Dg Y Ss O Rn Sg Gs Lg Bool :=
  .ask (.signed (.kem (.game (.testSeed o.1 o.2.1)))) fun y : Option (Option Y) => .ret (decide (∃ s ∈ y.join, s ∈ o.2.2.1))
def tail' (o : w.τ.Run × U × {A : Finset Y // #A ≤ m}) : XAdversary w Dg Y Ss O Rn Sg Gs Lg Bool :=
  .ask (.signed (.kem (.game (.testSeed o.1 o.2.1)))) fun y : Option (Option Y) => .ret y.join.isSome
theorem answered_refresh (d : XDraws w Dg Y Ss Gs Lg) (f f') (xs) (r : w.τ.Run) (u : U) :
    (Option.join (xAnswer (O := O) (Rn := Rn) (Sg := Sg) sig false kem (refresh d f) xs
      (.signed (.kem (.game (.testSeed r u)))))).isSome = (Option.join (xAnswer (O := O) (Rn := Rn) (Sg := Sg) sig false kem
        (refresh d f') xs (.signed (.kem (.game (.testSeed r u)))))).isSome := by
  have e := (state_refresh sig kem d f (xs.filterMap XCall.signed?)).trans
    (state_refresh sig kem d f' (xs.filterMap XCall.signed?)).symm
  simp only [xAnswer, sAnswer, sReply, KCall.Bare, if_false, answerAt, Call.to, Call.back, Real.reply, Option.join,
    Option.bind_some, id, Real.step]
  rw [e]
  cases (sState sig kem (expand (refresh d f')) (xs.filterMap XCall.signed?)).record r with
  | none => rfl
  | some D =>
    simp only [Option.bind_some, apply_ite Option.isSome, Option.isSome_some, Option.isSome_none]
    rfl
theorem sum_fresh (d : XDraws w Dg Y Ss Gs Lg)
    (ℬ : XAdversary w Dg Y Ss O Rn Sg Gs Lg (w.τ.Run × U × {A : Finset Y // #A ≤ m})) (h : ℬ.Calls isTest 0) (xs) :
    (∑ f : w.τ.Run → U → Y, Tree.val (xAnswer sig false kem (refresh d f)) (fun b _ => if b = true then 1 else 0)
      (ℬ.bind tail) xs) * Fintype.card Y ≤ m * ∑ f : w.τ.Run → U → Y,
        Tree.val (xAnswer sig false kem (refresh d f)) (fun b _ => if b = true then 1 else 0) (ℬ.bind tail') xs := by
  induction ℬ generalizing xs with
  | ret o =>
    refine le_trans ?_ ((Tree.card_meets_le (fun f : w.τ.Run → U → Y => f o.1 o.2.1)
      (fun f y => Function.update f o.1 (Function.update (f o.1) o.2.1 y)) (by simp) (by simp) (by simp)
      {f | (Option.join (xAnswer (O := O) (Rn := Rn) (Sg := Sg) sig false kem (refresh d f) xs
        (.signed (.kem (.game (.testSeed o.1 o.2.1)))))).isSome = true}
      (fun f a _ => mem_filter.2 ⟨mem_univ _, (answered_refresh sig kem d _ f ..).trans (mem_filter.1 a).2⟩)
      (fun _ => o.2.2.1) (fun _ _ _ => rfl) m fun _ _ => o.2.2.2).trans_eq ?_)
    · gcongr
      rw [filter_filter, card_filter, Nat.cast_sum]
      refine sum_le_sum fun f _ => ?_
      simp only [Prog.bind, tail, Tree.val]
      split_ifs with a b
      · simp
      · obtain ⟨s, c, e⟩ := of_decide_eq_true a
        exact absurd ⟨Option.isSome_of_mem c, test_refresh sig kem d f xs _ _ c ▸ e⟩ b
      all_goals simp
    · rw [card_filter, Nat.cast_sum]
      refine congrArg _ (sum_congr rfl fun f _ => ?_)
      simp only [Prog.bind, tail', Tree.val]
      split_ifs <;> simp
  | draw q g ih =>
    simp only [Prog.bind, Tree.val]
    rw [Tree.sum_draw, Tree.sum_draw, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun b => ?_
    rw [mul_assoc, mul_left_comm (m : ℝ≥0∞)]
    exact mul_le_mul_right (ih b (h b) xs) _
  | ask x g ih =>
    have hx : isTest x = false := by cases a : isTest x; rfl; have := h.1; simp [a] at this
    simp only [Prog.bind, Tree.val, answer_refresh sig kem d _ xs hx]
    exact ih _ (by simpa using h.2 _) _
theorem fresh_le (ℬ : XAdversary w Dg Y Ss O Rn Sg Gs Lg (w.τ.Run × U × {A : Finset Y // #A ≤ m}))
    (h : ℬ.Calls isTest 0) : xPlay sig false kem (ℬ.bind tail) (fun b _ _ _ => b = true) ≤
      m / Fintype.card Y * xPlay sig false kem (ℬ.bind tail') (fun b _ _ _ => b = true) := by
  rw [xPlay, xPlay, Tree.chance_list (xAnswer sig false kem), Tree.chance_list (xAnswer sig false kem), Tree.prob, Tree.prob]
  let swap : XDraws w Dg Y Ss Gs Lg × (w.τ.Run → U → Y) ≃ XDraws w Dg Y Ss Gs Lg × (w.τ.Run → U → Y) :=
    Function.Involutive.toPerm (fun a => (refresh a.1 a.2, a.1.1.1.2.freshSeed)) fun _ => rfl
  have e : ∀ v : XDraws w Dg Y Ss Gs Lg → ℝ≥0∞,
      (∑ d, v d) * Fintype.card (w.τ.Run → U → Y) = ∑ d, ∑ f, v (refresh d f) := fun v => by
    rw [← Fintype.sum_prod_type', ← swap.sum_comp, Fintype.sum_prod_type, sum_mul]
    exact sum_congr rfl fun d _ => by
      rw [mul_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]; rfl
  have c : ∀ (T : Type) [Fintype T] [Nonempty T], (Fintype.card T : ℝ≥0∞) ≠ 0 := fun _ _ _ => by
    exact_mod_cast Fintype.card_ne_zero
  set v := fun d : XDraws w Dg Y Ss Gs Lg => Tree.val (xAnswer sig false kem d)
    (fun b _ => if b = true then (1 : ℝ≥0∞) else 0) (ℬ.bind tail) []
  set v' := fun d : XDraws w Dg Y Ss Gs Lg => Tree.val (xAnswer sig false kem d)
    (fun b _ => if b = true then (1 : ℝ≥0∞) else 0) (ℬ.bind tail') []
  have b : (∑ d, v d) * Fintype.card Y ≤ m * ∑ d, v' d := by
    refine (ENNReal.mul_le_mul_iff_left (c (w.τ.Run → U → Y)) (ENNReal.natCast_ne_top _)).1 ?_
    rw [mul_right_comm, e, mul_assoc, e, sum_mul, mul_sum]
    exact sum_le_sum fun d _ => sum_fresh sig kem d ℬ h []
  have : (∑ d, v d) / Fintype.card (XDraws w Dg Y Ss Gs Lg) ≤
      m / Fintype.card Y * ((∑ d, v' d) / Fintype.card (XDraws w Dg Y Ss Gs Lg)) := by
    rw [← mul_div_assoc, ← ENNReal.mul_div_right_comm]
    exact ENNReal.div_le_div_right ((ENNReal.le_div_iff_mul_le (.inl (c _)) (.inl (ENNReal.natCast_ne_top _))).2 b) _
  have top : (∑ d, v' d) / Fintype.card (XDraws w Dg Y Ss Gs Lg) ≠ ∞ := by
    convert Tree.prob_ne_top (xAnswer sig false kem) (ℬ.bind tail') fun b _ _ => b = true
    rw [Tree.prob]
    congr!
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (c _)) top) this
  rw [ENNReal.toReal_mul, ENNReal.toReal_div (m : ℝ≥0∞), ENNReal.toReal_natCast, ENNReal.toReal_natCast] at this
  convert this
end Fresh

variable [Fintype Dp] [Nonempty Dp] [Fintype X] (sig : Option (Pr ⊕ P) → Sig Ss VK SK (Dp ⊕ O) Rn Sg)
  (kem : Kem Sd Cn EK DK Ct K)
theorem unbiased : Unbiased Y w Dg X Gs Lg sig kem := fun h m ℬ q ht hq => by
  have a := (abs_le.1 ((bounds sig kem h).2.2 (named ℬ) q hq)).2
  have b : play sig false kem (named ℬ) (fun b _ _ _ => b = true) ≤
      m / Fintype.card Y * play sig false kem (closed ℬ) (fun b _ _ _ => b = true) := by
    simp only [play, meanH]
    rw [← mul_div_assoc, mul_sum]
    refine div_le_div_of_nonneg_right (sum_le_sum fun H _ => ?_) (Nat.cast_nonneg _)
    rw [show withHash H (named ℬ) = (withHash H ℬ).bind tail from via_bind ..,
      show withHash H (closed ℬ) = (withHash H ℬ).bind tail' from via_bind ..]
    exact fresh_le (hashing sig H) kem _ (calls_hash ht (by
      rintro (((x | _ | _ | _ | _) | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _) a <;>
        first | cases a | (cases x <;> simp_all [isTest])) H)
  linarith
end Seed.Session.Whole

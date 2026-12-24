import ExactSeeds.Proof.Detach
import ExactSeeds.Proof.MiddlePass
import ExactSeeds.Proof.Kept
import Common.Tools.Ring
/-! # Controls for carried parts

The bound on carried parts needs its term, and it needs the rule that a kept part is spent at the step on the nonce. -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Online Proof Proof.Detach
open Common hiding law
open Finset hiding image
open LowerBounds.Exact (law Plain fixedHash law_bind law_pure law_sample law_ret)
open scoped BigOperators ENNReal

/-- An order of steps, in place of `host`. -/
abbrev Rules := (S : Setting) → Core Empty (fun _ => Unit) Online.Truth → (x : Empty ⊕ Ask) → State Online.Truth →
  Plain (Answer x × State Online.Truth)
/-- The game's own order of steps. -/
def ownRules : Rules := fun S core => host S (fun y => call y) core
/-- The result and the last state of a driver under an order of steps. -/
def outcome {α : Type} (rules : Rules) (S : Setting) (core : Core Empty (fun _ => Unit) Online.Truth) (P : Driver α) :
    PMF (α × State Online.Truth) := law (P.serve (rules S core) ⟨[], []⟩)
/-- The claim that carried parts may be drawn afresh at `2 ε_k` for each attempt, under an order of steps. -/
def Detaches (rules : Rules) : Prop := ∀ (H : Bytes → Out) (S : Setting) (a : Rho × Mat) (s : Pair) (α : Type) (P : Driver α)
    (N : ℕ) (g : α → Log → ℝ≥0∞), P.Starts N → (∀ x l, g x l ≤ 1) →
  mean (outcome rules S (real (fixedHash H) S a s) P) (onLog g) ≤
    mean (outcome rules S (detached H S a s) P) (onLog g) + .ofReal (N * if S.carry then 2 * kept a.2 else 0)
/-- Under the game's own order of steps this claim holds. -/
theorem detaches_own : Detaches ownRules := detach

section Tools
variable (H : Bytes → Out) (S : Setting) (a : Rho × Mat) (s : Pair) (mk : ℕ → Option Online.Truth → Plain Online.Truth)
theorem mean_ask {Q α σ : Type} {R : Q → Type} (h : (x : Q) → σ → Plain (R x × σ)) (x : Q) (k : R x → Prog Q R α) (t : σ)
    (φ : α × σ → ℝ≥0∞) :
    mean (law ((Prog.ask x k).serve h t)) φ = mean (law (h x t)) fun r => mean (law ((k r.1).serve h r.2)) φ :=
  (congrArg (mean · φ) (law_bind (h x t) fun r => (k r.1).serve h r.2)).trans (mean_bind _ _ _)
theorem mean_end {Q α σ : Type} {R : Q → Type} (h : (x : Q) → σ → Plain (R x × σ)) (x : α) (t : σ) (φ : α × σ → ℝ≥0∞) :
    mean (law ((Prog.ret x).serve h t)) φ = φ (x, t) := (congrArg (mean · φ) (law_ret _)).trans (mean_pure _ _)
theorem put_one (r r' : Rec Online.Truth) (l more : Log) : (⟨[r], l⟩ : State Online.Truth).put 0 r' more = ⟨[r'], more ++ l⟩ := rfl
theorem put_two (r₀ r r' : Rec Online.Truth) (l more : Log) :
    (⟨[r₀, r], l⟩ : State Online.Truth).put 1 r' more = ⟨[r₀, r'], more ++ l⟩ := rfl
theorem remake_make : (remake H S a s mk).make = mk := rfl
theorem remake_spoil (h : Online.Truth) : (remake H S a s mk).spoil h = pure h.y := rfl
theorem remake_top (h : Online.Truth) (msg : Bytes) : (remake H S a s mk).top h msg =
    pure (tops (a.2.app (modq h.y)), ⟨h.y, (challenge H a s msg (tops (a.2.app (modq h.y)))).1,
      (challenge H a s msg (tops (a.2.app (modq h.y)))).2⟩) := by
  simp only [remake, real, digest, challengeOf, fixedHash, challenge, LowerBounds.Exact.prog_pure_bind]
theorem remake_low (h : Online.Truth) : (remake H S a s mk).low h none =
    pure (if S.σ.low.Clear (leakW (a.2.app (modq h.y)) (scale h.c s.2)) then none
      else some (leakW (a.2.app (modq h.y)) (scale h.c s.2))) := by
  simp only [remake, real, true_and, Option.getD_none]
theorem remake_nonce (h : Online.Truth) (b : Bool) (c : Chal) :
    (remake H S a s mk).nonce h b (some c) = pure (some (leakY h.y (scale c s.1))) := by
  simp only [remake, real, reduceCtorEq, false_and, and_false, if_false, Option.getD_some]
theorem mean_make (j : ℕ) (old : Option Online.Truth) (φ : Online.Truth → ℝ≥0∞) :
    mean (law ((real (fixedHash H) S a s).make j old)) φ =
      mean (old.elim (nonce 3) fun h => .pure (keptOf h.y)) fun k => mean (nonce 2) fun f => φ ⟨join k f, [], 0⟩ := by
  simp only [law_real_make, made, mean_bind, mean_map]
theorem mean_lt_one {β : Type} {p : PMF β} {g : β → ℝ≥0∞} (h : ∀ b, g b ≤ 1) {b : β} (hb : b ∈ p.support) (hg : g b < 1) :
    mean p g < 1 := by
  refine (ENNReal.tsum_lt_tsum (mean_ne_top p h) (fun x => mul_le_of_le_one_right' (h x)) (i := b) ?_).trans_eq p.tsum_coe
  simpa using ENNReal.mul_lt_mul_right hb (p.apply_ne_top b) hg
theorem const_mem {n : ℕ} (x : ℤ) (h : -524287 ≤ x ∧ x ≤ 524288) : (fun _ => x) ∈ (nonce n).support := by
  rw [PMF.mem_support_iff, nonce_apply, if_pos fun _ => h]
  exact pow_ne_zero _ (ENNReal.inv_ne_zero.2 (by norm_num))
end Tools

/-! ## The term is needed -/

/-- The driver takes the high bits of one attempt, carries its kept part into a second attempt and spoils that. -/
def peek : Driver (Option Tops × Option (Vec 5 ℤ)) :=
  .ask (.inr (.attempt none)) fun _ => .ask (.inr (.top 0 [])) fun w1 => .ask (.inr (.attempt (some 0))) fun _ =>
    .ask (.inr (.spoil 1)) fun y => .ret (w1, y)
/-- The matrix whose first column is all ones and whose other columns are zero. -/
def column : Mat := fun _ j => if j = 0 then Pi.single 0 1 else 0
theorem column_app (v : Vec 5 Fq) : column.app v ⟨0, by norm_num⟩ = v ⟨0, by norm_num⟩ := by
  rw [Mat.app, Fintype.sum_eq_single 0 fun j hj => by simp [column, hj, ringMul], ringMul,
    Fintype.sum_eq_single 0 fun e he => ?_]
  · exact (congrArg (· * _) (show _ = (1 : Fq) from rfl)).trans (one_mul _)
  · have : ¬ e ≤ 0 := fun h => he (Fin.le_zero_iff.1 h)
    have h2 : (0 : Fin 256) - e ≠ 0 := fun h => he (sub_eq_zero.1 h).symm
    change (if e ≤ 0 then _ else -(Pi.single (0 : Fin 256) (1 : Fq) : Fin 256 → Fq) (0 - e)) * _ = 0
    rw [if_neg this, Pi.single_eq_of_ne h2, neg_zero, zero_mul]
theorem mean_peek (H : Bytes → Out) {S : Setting} (hc : S.carry) (a : Rho × Mat) (s : Pair) (mk) (φ : _ → ℝ≥0∞) :
    mean (outcome ownRules S (remake H S a s mk) peek) (fun r => φ r.1) = mean (law (mk 0 none)) fun h =>
      mean (law (mk 1 (some ⟨h.y, (challenge H a s [] (tops (a.2.app (modq h.y)))).1,
        (challenge H a s [] (tops (a.2.app (modq h.y)))).2⟩))) fun h' => φ (some (tops (a.2.app (modq h.y))), some h'.y) := by
  simp only [outcome, peek, mean_ask, mean_end, ownRules, host, law_bind, law_pure, mean_bind, mean_pure, List.nil_append,
    List.getElem?_cons_zero, put_one, remake_top, remake_make, remake_spoil, hc, Stage.Free, and_self, if_true, List.set_cons_zero,
    List.cons_append, List.getElem?_cons_succ, List.length_nil, List.length_cons, zero_add]
/-- Control: the bound fails without its term. At a matrix that copies a kept coefficient, a driver with two attempts tells
the true game from the game with nonces of their own. So parts are carried in the true game. -/
theorem term_needed (H : Bytes → Out) (S : Setting) (hc : S.carry) (rho : Rho) (s : Pair) : peek.Starts 2 ∧
    ∃ g : _ → Log → ℝ≥0∞, (∀ x l, g x l ≤ 1) ∧
      value S (detached H S (rho, column) s) peek g < value S (real (fixedHash H) S (rho, column) s) peek g := by
  let E (x : Option Tops × Option (Vec 5 ℤ)) : Prop :=
    ∃ w1 y, x = (some w1, some y) ∧ w1 ⟨0, by norm_num⟩ = top (keptOf y ⟨0, by norm_num⟩ : ℤ)
  refine ⟨by simp [Driver.Starts, peek, Prog.Calls, Ask.isAttempt], fun x _ => ind (E x), fun _ _ => ind_le_one _, ?_⟩
  have t (k : Vec 3 ℤ) (f : Vec 2 ℤ) : tops (column.app (modq (join k f))) ⟨0, by norm_num⟩ = top (k ⟨0, by norm_num⟩ : ℤ) :=
    congrArg top (column_app _)
  have e (k k' : Vec 3 ℤ) (f f' : Vec 2 ℤ) : E (some (tops (column.app (modq (join k f)))), some (join k' f')) ↔
      top (k ⟨0, by norm_num⟩ : ℤ) = top (k' ⟨0, by norm_num⟩ : ℤ) := by
    refine ⟨fun ⟨_, _, e1, e2⟩ => ?_, fun h => ⟨_, _, rfl, by rwa [t, keptOf_join]⟩⟩
    rwa [← Option.some.inj (Prod.mk.inj e1).1, ← Option.some.inj (Prod.mk.inj e1).2, t, keptOf_join] at e2
  have r := mean_peek H hc (rho, column) s (real (fixedHash H) S (rho, column) s).make fun x => ind (E x)
  have d := mean_peek H hc (rho, column) s (fun j _ => (real (fixedHash H) S (rho, column) s).make j none) fun x => ind (E x)
  rw [← real_eq] at r
  rw [← detached_eq] at d
  simp only [mean_make, Option.elim, mean_pure, keptOf_join, e, ind_true, mean_const] at r d
  refine (d.trans_lt ?_).trans_eq r.symm
  refine mean_lt_one (fun _ => mean_ind_le_one _ _) (const_mem 0 (by norm_num))
    (mean_lt_one (fun _ => ind_le_one _) (const_mem 524288 (by norm_num)) ((ind_neg fun h => ?_).trans_lt one_pos))
  have h0 := top_point (α := 0) (k := 261888) (.inl (by norm_num))
  have h1 := top_point (α := 1) (k := 261376) (.inl (by norm_num))
  rw [show point 0 261888 = ((0 : ℤ) : Fq) from congrArg Int.cast (by decide)] at h0
  rw [show point 1 261376 = ((524288 : ℤ) : Fq) from congrArg Int.cast (by decide)] at h1
  exact absurd (h0.symm.trans (h.trans h1)) (by decide)

/-! ## A kept part is spent at the step on the nonce -/

/-- The order of steps with one rule dropped: a kept part may also be carried after step 3. -/
def lateCarry : Rules := fun S core x st => match x with
  | .inr (.attempt (some a)) => match st.attempts[a]? with
    | some ⟨h, .nonce .., m⟩ => do
      let h' ← core.make st.attempts.length (some h)
      pure (some (), ⟨st.attempts.set a ⟨h, .closed, m⟩ ++ [⟨h', .ready, []⟩], st.log⟩)
    | _ => ownRules S core (.inr (.attempt (some a))) st
  | x => ownRules S core x st
/-- The driver lies with `c₀` at step 3 of one attempt, asks to carry its kept part, and lies with `c₁` at step 3 of the next. -/
def twice (c₀ c₁ : Chal) : Driver (Option (Option (Leak 5)) × Option (Option (Leak 5))) :=
  .ask (.inr (.attempt none)) fun _ => .ask (.inr (.top 0 [])) fun _ => .ask (.inr (.low 0 none)) fun _ =>
    .ask (.inr (.nonce 0 (some c₀))) fun l₀ => .ask (.inr (.attempt (some 0))) fun _ => .ask (.inr (.top 1 [])) fun _ =>
      .ask (.inr (.low 1 none)) fun _ => .ask (.inr (.nonce 1 (some c₁))) fun l₁ => .ret (l₀, l₁)
theorem mean_twice (H : Bytes → Out) (S : Setting) (a : Rho × Mat) (s : Pair) (mk) (c₀ c₁ : Chal) (φ : _ → ℝ≥0∞) :
    mean (outcome lateCarry S (remake H S a s mk) (twice c₀ c₁)) (fun r => φ r.1) = mean (law (mk 0 none)) fun h =>
      mean (law (mk 1 (some ⟨h.y, (challenge H a s [] (tops (a.2.app (modq h.y)))).1,
        (challenge H a s [] (tops (a.2.app (modq h.y)))).2⟩))) fun h' =>
        φ (some (some (leakY h.y (scale c₀ s.1))), some (some (leakY h'.y (scale c₁ s.1)))) := by
  simp only [outcome, twice, mean_ask, mean_end, lateCarry, ownRules, host, law_bind, law_pure, mean_bind, mean_pure,
    List.nil_append, List.getElem?_cons_zero, put_one, put_two, remake_top, remake_make, remake_low, remake_nonce,
    List.set_cons_zero, List.cons_append, List.getElem?_cons_succ, List.length_nil, List.length_cons, zero_add]
set_option exponentiation.threshold 1000 in
/-- No place of a kept part is refused, under no shift, with a chance between 0.7 and 0.8. -/
theorem kept_passes : .ofReal 0.7 ≤ mean (nonce 3) (fun k => ind (∀ i, ¬ Refused (leakY k 0 i))) ∧
    .ofReal 0.2 ≤ mean (nonce 3) fun k => ind (¬ ∀ i, ¬ Refused (leakY k 0 i)) := by
  have e : mean (nonce 3) (fun k => ind (∀ i, ¬ Refused (leakY k 0 i))) = .ofReal ((1048183 / 1048576) ^ (3 * 256)) := by
    rw [mean_ind, nonce_pass fun _ => by simp, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  refine ⟨e ▸ ENNReal.ofReal_le_ofReal (by norm_num), (ENNReal.add_le_add_iff_left (mean_ind_ne_top _ _)).1
    (le_trans ?_ (mean_ind_add_not (nonce 3) fun k => ∀ i, ¬ Refused (leakY k 0 i)).ge)⟩
  rw [e, ← ENNReal.ofReal_add (by positivity) (by norm_num)]
  exact ENNReal.ofReal_le_one.2 (by norm_num)

/-- Control: if a kept part may be carried after step 3, two attempts show the key. With the lies 0 and 1, the two leaks at
a live place of the kept part differ by the coefficient of `s₁` at this place, and some place is live with a chance of at
least 0.2. This holds for every hash, matrix and key. -/
theorem late_shows_key (H : Bytes → Out) (S : Setting) (a : Rho × Mat) (s : Pair) :
    .ofReal 0.2 ≤ mean (outcome lateCarry S (real (fixedHash H) S a s) (twice 0 (Pi.single 0 1))) fun r =>
      ind (∃ l₀ l₁, r.1 = (some (some l₀), some (some l₁)) ∧ (∃ i, (keptOf l₀ i).1 = .live) ∧
        ∀ i, (keptOf l₀ i).1 = .live → (keptOf l₁ i).2 - (keptOf l₀ i).2 = (keptOf s.1 i : ℤ)) := by
  rw [real_eq]
  refine le_trans ?_ (mean_twice H S a s _ _ _ fun x => ind (∃ l₀ l₁, x = (some (some l₀), some (some l₁)) ∧
    (∃ i, (keptOf l₀ i).1 = .live) ∧ ∀ i, (keptOf l₀ i).1 = .live → (keptOf l₁ i).2 - (keptOf l₀ i).2 = (keptOf s.1 i : ℤ))).ge
  simp only [mean_make, Option.elim, mean_pure, keptOf_join, zero_scale, one_scale]
  refine kept_passes.2.trans (mean_mono _ fun k _ => le_mean _ fun f _ => le_mean _ fun f' _ => ind_mono fun h => ?_)
  refine ⟨_, _, rfl, ?_, fun i hi => ?_⟩ <;> simp only [keptOf_leakY, keptOf_join] at *
  · obtain ⟨i, hi⟩ := not_forall.1 h
    exact ⟨i, ((not_not.1 hi).resolve_left (kindY_ne_lone _)).1⟩
  · have : kindY (k i) = .live := hi
    simp [leakY, leakAt, this, keptOf]
/-- Under the game's own order of steps the same driver gets no second leak, since the kept part is spent. -/
theorem own_refuses (H : Bytes → Out) (S : Setting) (a : Rho × Mat) (s : Pair) (c₀ c₁ : Chal) :
    ∀ r ∈ (run S (real (fixedHash H) S a s) (twice c₀ c₁)).support, r.1.2 = none := by
  have : mean (outcome ownRules S (remake H S a s (real (fixedHash H) S a s).make) (twice c₀ c₁))
      (fun r => ind (¬ r.1.2 = none)) = 0 := by
    simp only [outcome, twice, mean_ask, mean_end, ownRules, host, law_bind, law_pure, mean_bind, mean_pure,
      List.nil_append, List.getElem?_cons_zero, put_one, remake_top, remake_low, remake_nonce, Stage.Free, and_false, if_false,
      List.getElem?_cons_succ, List.getElem?_nil, not_true, ind_false, mean_const]
  rw [← real_eq, mean_ind_eq_zero] at this
  exact fun r hr => not_not.1 (this r hr)

theorem kept_mean : 𝔼 A, kept A ≤ 1 / 2 ^ 175 := meanKept.trans (by norm_num)
/-- Control: if a kept part may be carried after step 3, the bound on carried parts fails. The proof takes a matrix with a
small `ε_k`. -/
theorem late_fails : ¬ Detaches lateCarry := by
  intro h
  obtain ⟨A, -, hA⟩ := exists_le_of_expect_le univ_nonempty kept_mean
  let E (x : Option (Option (Leak 5)) × Option (Option (Leak 5))) : Prop :=
    ∃ l₀ l₁, x = (some (some l₀), some (some l₁)) ∧ keptOf l₀ = keptOf l₁
  let S : Setting := ⟨design, 0, true⟩
  have b := h (fun _ => 0) S (0, A) 0 _ (twice 0 0) 2 (fun x _ => ind (E x))
    (by simp [Driver.Starts, twice, Prog.Calls, Ask.isAttempt]) fun _ _ => ind_le_one _
  have e (k k' : Vec 3 ℤ) (f f' : Vec 2 ℤ) : E (some (some (leakY (join k f) 0)), some (some (leakY (join k' f') 0))) ↔
      leakY k 0 = leakY k' 0 := by
    refine ⟨fun ⟨_, _, e1, e2⟩ => ?_, fun h => ⟨_, _, rfl, by rwa [keptOf_leakY, keptOf_leakY, keptOf_join, keptOf_join]⟩⟩
    rwa [← Option.some.inj (Option.some.inj (Prod.mk.inj e1).1), ← Option.some.inj (Option.some.inj (Prod.mk.inj e1).2),
      keptOf_leakY, keptOf_leakY, keptOf_join, keptOf_join] at e2
  have r := mean_twice (fun _ => 0) S (0, A) 0 (real (fixedHash fun _ => 0) S (0, A) 0).make 0 0 fun x => ind (E x)
  have d := mean_twice (fun _ => 0) S (0, A) 0 (fun j _ => (real (fixedHash fun _ => 0) S (0, A) 0).make j none) 0 0
    fun x => ind (E x)
  rw [← real_eq] at r
  rw [← detached_eq] at d
  simp only [mean_make, Option.elim, mean_pure, keptOf_join, zero_scale, e, ind_true, mean_const] at r d
  have gap : (mean (nonce 3) fun k => mean (nonce 3) fun k' => ind (leakY k 0 = leakY k' 0)) + .ofReal 0.7 * .ofReal 0.2 ≤ 1 := by
    refine (add_le_add_right (mul_le_mul' kept_passes.1 kept_passes.2) _).trans ?_
    rw [← mean_mul_const, ← mean_add]
    refine mean_le_one _ fun k => ?_
    rw [← mean_mul, ← mean_add]
    refine mean_le_one _ fun k' => ?_
    rw [← ind_and, ← ind_add_ind_not (leakY k 0 = leakY k' 0)]
    exact add_le_add_right (ind_mono fun ⟨x, y⟩ z => y (z ▸ x)) _
  replace b := r.ge.trans (b.trans (add_le_add_left d.le _))
  have := (ENNReal.add_le_add_iff_left (mean_ne_top _ fun _ => mean_ind_le_one _ _)).1 (gap.trans b)
  have k0 : 0 ≤ kept A := statDist_nonneg _ _
  rw [← ENNReal.ofReal_mul (by norm_num), if_pos rfl,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two k0))] at this
  have small : (1 : ℝ) / 2 ^ 175 ≤ 0.01 := by norm_num
  change _ ≤ ((2 : ℕ) : ℝ) * (2 * kept A) at this
  push_cast at this
  linarith
end ExactSeeds.Witness

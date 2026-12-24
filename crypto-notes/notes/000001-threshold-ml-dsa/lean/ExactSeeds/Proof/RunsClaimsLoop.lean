import ExactSeeds.Proof.RunsClaimsZero
import ExactSeeds.Statement.Completes
import Common.Tools.Law
/-! # Attempts in turn are the standard's loop -/
noncomputable section
namespace ExactSeeds.Proof.Loop
open Classical Finset Common Completes
open LowerBounds.Exact (law fixedHash)
open scoped ENNReal
variable {α β : Type}

/-! ## Programs with no calls -/

abbrev Closed := Prog Empty fun _ => Unit
theorem law_pure (a : α) : law (pure a : Closed α) = PMF.pure a := Env.law_pure _ a
theorem law_sample_seq (p : PMF α) (f : α → Closed β) : law (sample p >>= f) = p.bind fun a => law (f a) :=
  Env.law_sample_seq _ p f
theorem law_map (f : α → β) (p : Closed α) : law (f <$> p) = (law p).map f := Env.law_map _ f p
theorem law_bind (p : Closed α) (f : α → Closed β) : law (p >>= f) = (law p).bind fun a => law (f a) := by
  induction p using Prog.induction_do with
  | hp a => rw [pure_bind, law_pure, PMF.pure_bind]
  | hs _ l k ih => simp only [bind_assoc, law_sample_seq, ih, PMF.bind_bind]
  | hc x => exact x.elim

/-- The distribution of `n` independent draws. -/
def many (n : ℕ) (p : PMF α) (d : α) : PMF (ℕ → α) := law (several n p d)
/-- A first value before a sequence. -/
def cons (a : α) (v : ℕ → α) : ℕ → α | 0 => a | i + 1 => v i
theorem several_succ (n : ℕ) (p : PMF α) (d : α) :
    (several (n + 1) p d : Closed (ℕ → α)) = sample p >>= fun a => cons a <$> several n p d := by
  simp only [several, each_succ, map_bind, Functor.map_map, bind_pure_comp]
  refine congrArg _ (funext fun a => congrArg (· <$> _) (funext fun v => funext fun i => ?_))
  cases i <;> simp [cons]
  split_ifs <;> rfl
theorem many_succ (n : ℕ) (p : PMF α) (d : α) : many (n + 1) p d = p.bind fun a => (many n p d).map (cons a) := by
  simp only [many, several_succ, law_sample_seq, law_map]
theorem many_zero (p : PMF α) (d : α) : many 0 p d = PMF.pure fun _ => d := by
  simp only [many, several, each_zero, map_pure, law_pure, Nat.not_lt_zero, dif_neg, not_false_eq_true]
theorem mem_many {p : PMF α} {d : α} : ∀ {n : ℕ} {v : ℕ → α}, v ∈ (many n p d).support → ∀ i < n, v i ∈ p.support
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, v, hv, i, h => by
    rw [many_succ, PMF.mem_support_bind_iff] at hv
    obtain ⟨a, ha, hv⟩ := hv
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hv
    cases i with
    | zero => exact ha
    | succ i => exact mem_many hu i (Nat.lt_of_succ_lt_succ h)
theorem exists_many {p : PMF α} {a : α} (h : a ∈ p.support) (n : ℕ) (d : α) :
    ∃ u, cons a u ∈ (many (n + 1) p d).support := by
  obtain ⟨u, hu⟩ := (many n p d).support_nonempty
  exact ⟨u, by rw [many_succ, PMF.mem_support_bind_iff]; exact ⟨a, h, (PMF.mem_support_map_iff _ _ _).2 ⟨u, hu, rfl⟩⟩⟩
theorem map_range_succ (f : ℕ → α) (n : ℕ) : (List.range (n + 1)).map f = f 0 :: (List.range n).map fun i => f (i + 1) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
/-- The first value among nonces that are drawn ahead, by parts, is the value of a loop that draws each nonce in its pass. -/
theorem ahead_eq_loop (c : Vec 5 ℤ → Option α) (g : Option α → ℝ≥0∞) (k : ℕ) :
    (mean (many k (nonce 3) 0) fun kept => mean (many k (nonce 2) 0) fun fresh =>
      g (((List.range k).map fun i => join (kept i) (fresh i)).findSome? c)) =
    mean (law (firstSome (sample (nonce 5) >>= fun y => pure (c y) : Closed (Option α)) k)) g := by
  induction k with
  | zero => simp only [List.range_zero, List.map_nil, List.findSome?_nil, mean_const, firstSome_zero, law_pure, mean_pure]
  | succ k ih =>
    simp only [many_succ, mean_bind, mean_map, map_range_succ, cons, List.findSome?_cons, firstSome_succ, bind_assoc,
      pure_bind, law_sample_seq, mean_nonce_join]
    refine congrArg _ (funext fun a => ?_)
    rw [mean_comm]
    refine congrArg _ (funext fun b => ?_)
    cases c (join a b) with
    | none => exact ih
    | some x => simp only [mean_const, Option.elim_some, law_pure, mean_pure]

/-! ## Values under a fixed hash -/

variable (H : Bytes → Out) (σ : Slots) (B : ℤ) (A : Mat) (s : Pair) (mu : Bytes)
/-- The challenge of the nonce `y`. -/
abbrev chal (y : Vec 5 ℤ) : Chal := sampleInBall (H (take 48 (H (mu ++ w1Encode (tops (A.app (modq y)))))))
/-- The low part of the attempt on `y` has no mark. -/
abbrev LowClear (y : Vec 5 ℤ) : Prop := σ.low.Clear (leakW (A.app (modq y)) (scale (chal H A mu y) s.2))
/-- No part of the attempt on `y` has a mark. -/
def AllClear (y : Vec 5 ℤ) : Prop := LowClear H σ A s mu y ∧ σ.ClearY (leakY y (scale (chal H A mu y) s.1))
theorem pass_pure (y : Vec 5 ℤ) : ∃ o, pass (fixedHash H) A s mu y = pure o := ⟨_, rfl⟩
/-- The standard's pass on `y`, or none if a part overflows. -/
def capped (y : Vec 5 ℤ) : Option Sig :=
  if σ.Over (leakW (A.app (modq y)) 0) (leakY y 0) then none else (pass_pure H A s mu y).choose
theorem capped_eq (y : Vec 5 ℤ) : (if σ.Over (leakW (A.app (modq y)) 0) (leakY y 0) then pure none
    else pass (fixedHash H) A s mu y) = pure (capped H σ A s mu y) := by
  unfold capped
  split_ifs
  exacts [rfl, (pass_pure H A s mu y).choose_spec]
theorem cappedPass_eq : cappedPass (fixedHash H) σ A s mu = sample (nonce 5) >>= fun y => pure (capped H σ A s mu y) :=
  congrArg _ (funext (capped_eq H σ A s mu))
theorem inTurn_cons (y : Vec 5 ℤ) (ys : List (Vec 5 ℤ)) (m : Vec 6 ℤ) (ms : List (Vec 6 ℤ)) :
    inTurn (fixedHash H) σ B A s mu (y :: ys) (m :: ms) = if AllClear H σ A s mu y then
      honest (fixedHash H) σ B A s mu y m >>= fun o => o.elim (inTurn (fixedHash H) σ B A s mu ys ms) fun x => pure (some x)
    else inTurn (fixedHash H) σ B A s mu ys (m :: ms) := by
  rw [inTurn, challengeOf_fixed, pure_bind]
  exact if_congr Iff.rfl rfl rfl
theorem inTurn_nil (ms : List (Vec 6 ℤ)) : inTurn (fixedHash H) σ B A s mu [] ms = pure none := by rw [inTurn]; simp
theorem inTurn_no_gate (ys : List (Vec 5 ℤ)) : inTurn (fixedHash H) σ B A s mu ys [] = pure none := by rw [inTurn]; simp
variable {H σ B A s mu}
theorem honest_marked {y : Vec 5 ℤ} (h : ¬ AllClear H σ A s mu y) (m : Vec 6 ℤ) :
    honest (fixedHash H) σ B A s mu y m = pure none :=
  congrArg Prog.ret (if_neg fun c => h ⟨c.1, c.2.1⟩)
theorem honest_capped (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) {y : Vec 5 ℤ} {m : Vec 6 ℤ}
    (hy : ∀ i, -524287 ≤ y i ∧ y i ≤ 524288) (hm : ∀ k, 0 ≤ m k ∧ m k ≤ B) :
    honest (fixedHash H) σ B A s mu y m = pure (capped H σ A s mu y) :=
  (exact H σ B A s mu y m h1 h2 hy hm).trans (capped_eq ..)
theorem pass_of_capped {y : Vec 5 ℤ} {x : Sig} (h : capped H σ A s mu y = some x) :
    pass (fixedHash H) A s mu y = pure (some x) := by
  unfold capped at h
  split_ifs at h
  rw [← h]; exact (pass_pure H A s mu y).choose_spec
/-- One attempt and one gate. -/
theorem inTurn_one (y : Vec 5 ℤ) (m : Vec 6 ℤ) :
    inTurn (fixedHash H) σ B A s mu [y] [m] = honest (fixedHash H) σ B A s mu y m := by
  rw [inTurn_cons, inTurn_nil, inTurn_nil]
  split_ifs with c
  · refine Eq.trans (congrArg _ (funext fun o => ?_)) (bind_pure _)
    cases o <;> rfl
  · exact (honest_marked c m).symm
/-- With a gate for each attempt, the result is the first signature among the passes. -/
theorem inTurn_first (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) : ∀ (ys : List (Vec 5 ℤ)) (ms : List (Vec 6 ℤ)),
    (∀ y ∈ ys, ∀ i, -524287 ≤ y i ∧ y i ≤ 524288) → (∀ m ∈ ms, ∀ k, 0 ≤ m k ∧ m k ≤ B) → ys.length ≤ ms.length →
    inTurn (fixedHash H) σ B A s mu ys ms = pure (ys.findSome? (capped H σ A s mu))
  | [], _, _, _, _ => inTurn_nil ..
  | _ :: _, [], _, _, h => absurd h (by simp)
  | y :: ys, m :: ms, hy, hm, h => by
    have e := honest_capped (H := H) (σ := σ) (A := A) (mu := mu) h1 h2 (hy y (.head _)) (hm m (.head _))
    have hy' := fun z hz => hy z (.tail _ hz)
    rw [inTurn_cons, List.findSome?_cons]
    split_ifs with c
    · rw [e, pure_bind]
      cases capped H σ A s mu y with
      | none => exact inTurn_first h1 h2 ys ms hy' (fun z hz => hm z (.tail _ hz)) (by simpa using h)
      | some x => rfl
    · rw [honest_marked c] at e
      rw [← Prog.ret.inj e]
      exact inTurn_first h1 h2 ys (m :: ms) hy' hm (by simp at h ⊢; omega)
/-- With any number of gates, a signature is that of the standard's pass on one of the nonces. -/
theorem inTurn_pass (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) : ∀ (ys : List (Vec 5 ℤ)) (ms : List (Vec 6 ℤ)),
    (∀ y ∈ ys, ∀ i, -524287 ≤ y i ∧ y i ≤ 524288) → (∀ m ∈ ms, ∀ k, 0 ≤ m k ∧ m k ≤ B) →
    ∃ o, inTurn (fixedHash H) σ B A s mu ys ms = pure o ∧ ∀ x, o = some x → ∃ y ∈ ys, pass (fixedHash H) A s mu y = pure (some x)
  | [], _, _, _ => ⟨none, inTurn_nil .., nofun⟩
  | _ :: _, [], _, _ => ⟨none, inTurn_no_gate .., nofun⟩
  | y :: ys, m :: ms, hy, hm => by
    have hy' := fun z hz => hy z (.tail _ hz)
    have more {o : Option Sig} (h : ∀ x, o = some x → ∃ z ∈ ys, pass (fixedHash H) A s mu z = pure (some x)) (x) (e : o = some x) :
        ∃ z ∈ y :: ys, pass (fixedHash H) A s mu z = pure (some x) := let ⟨z, a, b⟩ := h x e; ⟨z, .tail _ a, b⟩
    rw [inTurn_cons]
    split_ifs with c
    · rw [honest_capped h1 h2 (hy y (.head _)) (hm m (.head _)), pure_bind]
      cases e : capped H σ A s mu y with
      | none =>
        obtain ⟨o, a, b⟩ := inTurn_pass h1 h2 ys ms hy' fun z hz => hm z (.tail _ hz)
        exact ⟨o, a, more b⟩
      | some x => exact ⟨some x, rfl, fun x' e' => ⟨y, .head _, pass_of_capped (e.trans e')⟩⟩
    · obtain ⟨o, a, b⟩ := inTurn_pass h1 h2 ys (m :: ms) hy' hm
      exact ⟨o, a, more b⟩
/-- If the first attempt signs under the first gate, this is the result. -/
theorem inTurn_head {y : Vec 5 ℤ} {m : Vec 6 ℤ} {x : Sig} (h : honest (fixedHash H) σ B A s mu y m = pure (some x)) (ys ms) :
    inTurn (fixedHash H) σ B A s mu (y :: ys) (m :: ms) = pure (some x) := by
  rw [inTurn_cons, if_pos (not_not.1 fun c => by rw [honest_marked c] at h; cases h), h]; rfl
end ExactSeeds.Proof.Loop

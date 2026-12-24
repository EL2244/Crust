import LowerBounds.Exact.Proof.Step
import Common.Tools.Prog
/-! # The game: one hybrid for each message the forger gives

The forger runs once against the attempts, and once against the reduction's answers served by the stock signer. A hybrid
over the forger's messages, with a relation between the two logs, bounds the gap by the number of messages times the gap
of one message. -/
noncomputable section
namespace LowerBounds.Exact
open Classical Finset Common Common.Regularity
open scoped BigOperators ENNReal

variable {α β σ1 σ2 : Type} {Q : Type} {R : Q → Type}

theorem prob_bind_le_add {p : Plain β} {F1 F2 : β → Plain Bool} {c : ℝ≥0∞} (h : ∀ b, prob (F1 b) ≤ prob (F2 b) + c) :
    prob (p >>= F1) ≤ prob (p >>= F2) + c := by
  rw [prob_bind, prob_bind]
  calc ∑' b, law p b * prob (F1 b) ≤ ∑' b, law p b * (prob (F2 b) + c) :=
        ENNReal.tsum_le_tsum fun b => mul_le_mul_right (h b) _
    _ = (∑' b, law p b * prob (F2 b)) + c := by
        simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem prob_draw_le {q : PMF β} {F1 F2 : β → Plain Bool} {c : ℝ≥0∞} (h : ∀ b, prob (F1 b) ≤ prob (F2 b) + c) :
    prob (.draw q F1) ≤ prob (.draw q F2) + c := prob_bind_le_add (p := sample q) h

/-- The hybrid over calls: if each marked call of the two hosts keeps a relation between their states and costs at most
`δ`, a program with at most `n` marked calls costs at most `n δ`. -/
theorem serve_le (mark : Q → Bool) (h1 : (x : Q) → σ1 → Plain (R x × σ1)) (h2 : (x : Q) → σ2 → Plain (R x × σ2))
    (Rel : σ1 → σ2 → Prop) (δ : ℝ≥0∞)
    (step : ∀ x s1 s2, Rel s1 s2 → ∀ (D1 : R x × σ1 → Plain Bool) (D2 : R x × σ2 → Plain Bool) (c : ℝ≥0∞),
      (∀ r t1 t2, Rel t1 t2 → prob (D1 (r, t1)) ≤ prob (D2 (r, t2)) + c) →
      prob (h1 x s1 >>= D1) ≤ prob (h2 x s2 >>= D2) + c + (if mark x then δ else 0)) :
    ∀ (p : Prog Q R α) (n : ℕ), p.Calls mark n → ∀ s1 s2, Rel s1 s2 →
      ∀ (W1 : α × σ1 → Plain Bool) (W2 : α × σ2 → Plain Bool) (c : ℝ≥0∞),
        (∀ a t1 t2, Rel t1 t2 → prob (W1 (a, t1)) ≤ prob (W2 (a, t2)) + c) →
        prob (p.serve h1 s1 >>= W1) ≤ prob (p.serve h2 s2 >>= W2) + c + n * δ := by
  intro p
  induction p with
  | ret a =>
    intro n _ s1 s2 hs W1 W2 c hW
    exact (hW a s1 s2 hs).trans le_self_add
  | draw q k ih =>
    intro n hn s1 s2 hs W1 W2 c hW
    show prob (.draw q fun b => (k b).serve h1 s1 >>= W1) ≤ prob (.draw q fun b => (k b).serve h2 s2 >>= W2) + c + n * δ
    rw [add_assoc]
    exact prob_draw_le fun b => (ih b n (hn b) s1 s2 hs W1 W2 c hW).trans_eq (add_assoc _ _ _)
  | ask x k ih =>
    intro n hn s1 s2 hs W1 W2 c hW
    obtain ⟨hm, hk⟩ := hn
    show prob ((h1 x s1 >>= fun r => (k r.1).serve h1 r.2) >>= W1) ≤
      prob ((h2 x s2 >>= fun r => (k r.1).serve h2 r.2) >>= W2) + c + n * δ
    rw [prog_bind_assoc, prog_bind_assoc]
    have := step x s1 s2 hs (fun r => (k r.1).serve h1 r.2 >>= W1) (fun r => (k r.1).serve h2 r.2 >>= W2)
      (c + ((n - (mark x).toNat : ℕ) : ℝ≥0∞) * δ) fun r t1 t2 ht => (ih r _ (hk r) t1 t2 ht W1 W2 c hW).trans_eq (add_assoc _ _ _)
    have key : ((n - (mark x).toNat : ℕ) : ℝ≥0∞) * δ + (if mark x then δ else 0) = n * δ := by
      cases h : mark x
      · simp
      · simp only [h, Bool.toNat_true, if_true] at hm ⊢
        have : ((n - 1 : ℕ) : ℝ≥0∞) + 1 = n := by norm_cast; omega
        rw [← this, add_mul, one_mul]
    refine this.trans (le_of_eq ?_)
    rw [add_assoc, add_assoc, add_assoc, key]

theorem serve_empty {σ : Type} (p : Plain α) (h : (x : Empty) → σ → Plain (Unit × σ)) (s : σ) :
    p.serve h s = (·, s) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b)
  | ask x k _ => exact x.elim

section Game
variable (H : Bytes → Out) (e : Rho → Mat)

/-- The reduction's answer to one message, served by the stock signer with its log. -/
def tunedLogged (L : ℕ) (a : Rho × Mat) (t : Vec 6 Fq) (s : Pair) (m : Bytes) (log : List (Bytes × Option Sig)) :
    Plain (Shown × List (Bytes × Option Sig)) := do
  let zero ← firstSome (round (fixedHash H) L t (muOf H a t m)) 300
  let al ← if zero = some true then (fun x => (x, (m, x) :: log)) <$> Stock.sign (fixedHash H) 55 (L + 1) a s m
    else pure (none, log)
  let r ← al.1.elim ((·, none) <$> failing (fixedHash H) t (muOf H a t m)) (shownOf (fixedHash H) a.2 t)
  pure (r, al.2)

/-- The stock signer's oracle, with its type written out. -/
def stockOracle (L : ℕ) (a : Rho × Mat) (s : Pair) : (x : Empty ⊕ Bytes) → List (Bytes × Option Sig) →
    Plain (Two (fun _ : Empty => Unit) (fun _ => Option Sig) x × List (Bytes × Option Sig)) :=
  (stock (plainWorld H e) true (L + 1)).oracle (a, s)

theorem tuned_served (L : ℕ) (a : Rho × Mat) (t : Vec 6 Fq) (s : Pair) (m : Bytes) (log : List (Bytes × Option Sig)) :
    (tuned (plainWorld H e) L a t m).serve (stockOracle H e L a s) log = tunedLogged H L a t s m log := by
  let O := stockOracle H e L a s
  show (tuned (plainWorld H e) L a t m).serve O log = _
  simp only [tuned, up, Common.serve_seq, Common.serve_via, serve_empty, Common.serve_ite, Common.serve_call]
  rw [show digest (fixedHash H) (PK.of a t) m = pure (muOf H a t m) from rfl]
  simp only [tunedLogged, prog_map_eq, prog_bind_assoc, prog_pure_bind]
  refine congrArg _ (funext fun zero => ?_)
  by_cases hz : zero = some true
  · simp only [if_pos hz]
    show (((fun x => (x, (m, x) :: log)) <$> Stock.sign (fixedHash H) 55 (L + 1) a s m) >>= _) = _
    simp only [prog_map_eq, prog_bind_assoc, prog_pure_bind]
  · simp only [if_neg hz]
    rfl

/-- The two logs agree: each message that the stock signer saw was given to an attempt, and each signature that it gave
an attempt gave too. -/
def Rel (l1 l2 : List (Bytes × Option Sig)) : Prop :=
  (∀ m, m ∈ l2.map Prod.fst → m ∈ l1.map Prod.fst) ∧ ∀ m sg, (m, some sg) ∈ l2 → (m, some sg) ∈ l1

theorem rel_nil : Rel [] [] := ⟨fun _ h => h, fun _ _ h => h⟩
theorem rel_left {l1 l2 : List (Bytes × Option Sig)} (h : Rel l1 l2) (x : Bytes × Option Sig) : Rel (x :: l1) l2 :=
  ⟨fun m hm => List.mem_cons_of_mem _ (h.1 m hm), fun m sg hm => List.mem_cons_of_mem _ (h.2 m sg hm)⟩
theorem rel_cons {l1 l2 : List (Bytes × Option Sig)} (h : Rel l1 l2) (x : Bytes × Option Sig) : Rel (x :: l1) (x :: l2) := by
  refine ⟨fun m hm => ?_, fun m sg hm => ?_⟩
  · simp only [List.map_cons, List.mem_cons] at hm ⊢
    exact hm.imp id (h.1 m)
  · simp only [List.mem_cons] at hm ⊢
    exact hm.imp id (h.2 m sg)

theorem shownOf_fixed (A : Mat) (t : Vec 6 Fq) (f : Sig) :
    (shownOf (fixedHash H) A t f : Plain Shown) =
      pure ((highBits (A.app f.z - scale (sampleInBall (H f.ct)) t), f.ct, fun _ => true, fun k => some (f.h k)), some f) :=
  rfl

/-- One message: the attempt against the reduction's answer served by the stock signer. -/
theorem message_le (L : ℕ) (a : Rho × Mat) (s : Pair) (m : Bytes) (k1 : size s.1 ≤ 4) (k2 : size s.2 ≤ 4)
    {l1 l2 : List (Bytes × Option Sig)} (hl : Rel l1 l2) (D1 : Shown × List (Bytes × Option Sig) → Plain Bool)
    (D2 : Shown × List (Bytes × Option Sig) → Plain Bool) (c : ℝ≥0∞)
    (hD : ∀ r t1 t2, Rel t1 t2 → prob (D1 (r, t1)) ≤ prob (D2 (r, t2)) + c) :
    prob (attempt (fixedHash H) a.2 s (muOf H a (image a.2 s) m) >>= fun r => D1 (r, (m, r.2) :: l1)) ≤
      prob (tunedLogged H L a (image a.2 s) s m l2 >>= D2) + c + ENNReal.ofReal (fine a.2 / 2 + 1 / 2 ^ 299) := by
  refine (step_le H L a s m k1 k2 _).trans (add_le_add ?_ le_rfl)
  rw [inline_bind]
  simp only [tunedLogged, prog_bind_assoc]
  refine prob_bind_le_add fun z => ?_
  by_cases hz : z = some true
  · simp only [if_pos hz, prog_map_eq, prog_bind_assoc, prog_pure_bind]
    refine prob_bind_le_add fun x => ?_
    cases x with
    | none =>
      simp only [Option.elim_none, prog_bind_assoc, prog_pure_bind]
      refine prob_bind_le_add fun v => ?_
      exact hD _ _ _ (rel_cons hl _)
    | some f =>
      simp only [Option.elim_some, shownOf_fixed, prog_pure_bind]
      exact hD _ _ _ (rel_cons hl _)
  · simp only [if_neg hz, prog_map_eq, prog_bind_assoc, prog_pure_bind, Option.elim_none]
    refine prob_bind_le_add fun v => ?_
    exact hD _ _ _ (rel_left hl _)

end Game
end LowerBounds.Exact

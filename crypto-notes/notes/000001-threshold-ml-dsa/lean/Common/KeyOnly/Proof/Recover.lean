import Common.KeyOnly.Statement.Recovery
import Common.KeyOnly.Proof.Swap
import Common.Ladder.Proof.StockLaw
import Common.Tools.Verify
/-! # A recovered key forges: proof -/
noncomputable section
namespace Common.KeyOnly
open Classical Function Ladder
open scoped ENNReal
variable {Z α : Type} {V : Z → Type} {g : (z : Z) → V z} {h : Bytes → Prog Z V Out} {f : Bytes → Out}

def seedAt (f : Bytes → Out) (mu : Bytes) (w : High) : Out := f (take 48 (f (mu ++ w1Encode w)))
def passing (f : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes) (w : High) (y : Vec 5 Fq) : Prop :=
  Accepted (y + scale (sampleInBall (seedAt f mu w)) (modq s.1)) (A.app y - scale (sampleInBall (seedAt f mu w)) (modq s.2))
    (scale (sampleInBall (seedAt f mu w)) (modq (low (image A s))))
theorem attempt_same (e : ∀ x, fixed g (h x) = .pure (f x)) (A : Mat) (s : Pair) (mu : Bytes) :
    fixed g (Stock.attempt h 55 A s mu) = fixed g (Stock.attempt (fun x => pure (f x)) 55 A s mu) := by
  simp only [Stock.attempt, challengeOf, fixed_bind, e, fixed_pure]
theorem attempt_none (A : Mat) (s : Pair) (mu : Bytes) :
    mean (fixed g (Stock.attempt (fun x => pure (f x)) 55 A s mu)) (fun r => ind (r = none)) =
      mean nonce fun y => ind (¬ passing f A s mu (highBits (A.app y)) y) := by
  simp only [Stock.attempt, challengeOf, fixed_bind, fixed_pure, fixed_sample, PMF.pure_bind, mean_bind, mean_pure, nonce]
  refine Eq.trans ?_ (KeyOnly.mean_map' ..).symm
  exact mean_congr _ fun y _ => ind_congr (ite_eq_right_iff.trans ⟨fun a b => Option.some_ne_none _ (a b), fun a b => absurd b a⟩)
theorem pass_eq (A : Mat) {s s' : Pair} (hs : size s.1 ≤ 4 ∧ size s.2 ≤ 4) (hs' : size s'.1 ≤ 4 ∧ size s'.2 ≤ 4)
    (e : image A s' = image A s) (mu : Bytes) : mean nonce (fun y => ind (passing f A s' mu (highBits (A.app y)) y)) =
      mean nonce fun y => ind (passing f A s mu (highBits (A.app y)) y) := by
  have split (s : Pair) (y) : ind (passing f A s mu (highBits (A.app y)) y) =
      ∑ w, ind (passing f A s mu w y) * ind (highBits (A.app y) = w) := by
    rw [Finset.sum_eq_single (highBits (A.app y)) (fun w _ n => by rw [ind_neg n.symm, mul_zero]) (by simp), ind_pos rfl, mul_one]
  simp only [split, mean_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold passing
  rw [accepted_law A hs' _ _ fun _ x => ind (x = w), accepted_law A hs _ _ fun _ x => ind (x = w), e]
theorem miss_eq (A : Mat) {s s' : Pair} (hs : size s.1 ≤ 4 ∧ size s.2 ≤ 4) (hs' : size s'.1 ≤ 4 ∧ size s'.2 ≤ 4)
    (e : image A s' = image A s) (mu : Bytes) : mean nonce (fun y => ind (¬ passing f A s' mu (highBits (A.app y)) y)) =
      mean nonce fun y => ind (¬ passing f A s mu (highBits (A.app y)) y) := by
  have a := mean_ind_add_not nonce fun y => passing f A s' mu (highBits (A.app y)) y
  rw [pass_eq A hs hs' e, ← mean_ind_add_not nonce fun y => passing f A s mu (highBits (A.app y)) y] at a
  exact (ENNReal.add_right_inj (mean_ind_ne_top _ _)).1 a
theorem loop_none (p : Prog Z V (Option α)) (L : ℕ) : mean (fixed g (firstSome p L)) (fun r => ind (r = none)) =
    mean (fixed g p) (fun r => ind (r = none)) ^ L := by
  induction L with
  | zero => rw [firstSome, fixed_pure, mean_pure, ind_pos rfl, pow_zero]
  | succ L ih =>
    rw [firstSome, fixed_bind, mean_bind, pow_succ', ← mean_mul_const]
    refine mean_congr _ fun r _ => ?_
    cases r with
    | none => rw [ind_pos rfl, one_mul]; exact ih
    | some a => rw [ind_neg (Option.some_ne_none a), zero_mul]; exact (mean_pure ..).trans (ind_neg (Option.some_ne_none a))
theorem loop_some (p : Prog Z V (Option α)) {a : α} (L : ℕ) (ha : some a ∈ (fixed g (firstSome p L)).support) :
    some a ∈ (fixed g p).support := by
  induction L with
  | zero => exact nomatch (PMF.mem_support_pure_iff ..).1 ha
  | succ L ih =>
    rw [firstSome, fixed_bind, PMF.mem_support_bind_iff] at ha
    obtain ⟨r, hr, ha⟩ := ha
    cases r with
    | none => exact ih ha
    | some b => exact (PMF.mem_support_pure_iff ..).1 ha ▸ hr
variable (e : ∀ x, fixed g (h x) = .pure (f x))
include e
theorem fixed_sign (L : ℕ) (a : Rho × Mat) (s : Pair) (m : Bytes) : fixed g (Stock.sign h 55 L a s m) =
    fixed g (firstSome (Stock.attempt h 55 a.2 s (muOf f (.of a (image a.2 s)) m)) L) := by
  simp only [Stock.sign, digest, fixed_bind, e, PMF.pure_bind, fixed_pure, muOf]
theorem fixed_accepts' (pk : PK) (msg : Bytes) (s : Sig) : fixed g (accepts h 55 pk msg s) = .pure (acc f pk msg s) := by
  simp only [accepts, verify, recompute, digest, fixed_bind, e, PMF.pure_bind, fixed_pure, acc, muOf]
/-- With a short preimage of `t`, the signer answers with a valid signature, or fails as often as under the true key. -/
theorem signs (L : ℕ) (a : Rho × Mat) {s s' : Pair} (hs : size s.1 ≤ 4 ∧ size s.2 ≤ 4) (hs' : size s'.1 ≤ 4 ∧ size s'.2 ≤ 4)
    (eq : image a.2 s' = image a.2 s) (m : Bytes) (d : Sig) :
    1 ≤ mean (fixed g (Stock.sign h 55 L a s' m)) (fun r => ind (acc f (.of a (image a.2 s)) m (r.getD d))) +
      mean (fixed g (Stock.sign h 55 L a s m)) fun r => ind (r = none) := by
  rw [fixed_sign e, fixed_sign e, loop_none, attempt_same e, attempt_none, ← miss_eq a.2 hs hs' eq, ← attempt_none (g := g),
    ← attempt_same e, ← loop_none, eq, ← mean_add]
  refine le_mean _ fun r hr => ?_
  cases r with
  | none => rw [ind_pos rfl]; exact le_add_self
  | some σ =>
    have := Stock.attempt_passes f g 55 a hs'.2 _ (attempt_same e .. ▸ loop_some _ L hr)
    rw [eq] at this
    rw [ind_pos ⟨⟨this.1, this.2.2⟩, this.2.1⟩]; exact le_self_add
theorem fixed_recovery (μ : PMF (Rho × Mat)) (χ : PMF Pair) (pre L) (B : Public → Prog Z V Pair) (short : LowBits.Short χ) :
    fixed g (do let a ← sample μ; let t := image a.2 (← sample χ); let s ← B (a, t)
                pure (size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ image a.2 s = t)) True ≤
    fixed g (do let a ← sample μ; let t := image a.2 (← sample χ); let s ← B (a, t); let m ← sample (LowBits.message pre)
                accepts h 55 (.of a t) m ((← Stock.sign h 55 L a s m).getD ⟨[], 0, fun _ => false⟩)) True +
    fixed g (do let a ← sample μ; let s ← sample χ; let m ← sample (LowBits.message pre)
                (← Stock.sign h 55 L a s m).elim (pure True) fun σ => do pure (sampleInBall (← h σ.ct) = 0)) True := by
  simp only [fixed_bind, fixed_sample, fixed_pure, fixed_accepts' e, bind_true, pure_true, ← mean_add]
  refine mean_mono _ fun a _ => mean_mono _ fun s hs => ?_
  rw [← mean_add_const]
  refine mean_mono _ fun s' _ => ?_
  by_cases ok : size s'.1 ≤ 4 ∧ size s'.2 ≤ 4 ∧ image a.2 s' = image a.2 s
  · rw [ind_pos ok, ← mean_add]
    refine le_mean _ fun m _ => (signs e L a (short s hs) ⟨ok.1, ok.2.1⟩ ok.2.2 m ⟨[], 0, fun _ => false⟩).trans ?_
    gcongr
    refine mean_mono _ fun r _ => ?_
    cases r with
    | none => exact (ind_le_one _).trans (le_of_eq ((pure_true True).trans (ind_pos trivial)).symm)
    | some σ => rw [ind_neg (Option.some_ne_none σ)]; exact zero_le
  · rw [ind_neg ok]; exact zero_le
omit e
theorem nma_signWith (W : World) (χ pre L B) : W.nma true χ 55 (signWith W pre L B) = W.Pr (do
    let a ← W.matrix
    let t := image a.2 (← sample χ)
    let s ← B (a, t)
    let m ← sample (LowBits.message pre)
    accepts W.hash 55 (.of a t) m ((← Stock.sign W.hash 55 L a s m).getD ⟨[], 0, fun _ => false⟩)) := by
  rw [nma_eq]; simp only [toMlwe, signWith, bind_assoc, pure_bind, shown, if_true]; rfl
theorem recovers : Recovery := by
  refine ⟨fun χ pre L B short => ?_, fun H expandA χ pre L B short => ?_⟩
  · rw [nma_signWith]
    have := Whole.lift (fun _ : Bytes => unif Out) _ _ _ (pure False) 1 0 fun g => by
      simpa only [one_mul, add_zero, fixed_pure, pure_true, ind_neg not_false] using
        fixed_recovery (fixed_call g) (unif _) χ pre L B short
    rw [one_mul, add_zero, show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero] at this
    simp only [← law_random] at this
    exact toReal_le_add (law_ne_top _ _) (law_ne_top _ _) this
  · rw [nma_signWith]
    have := fixed_recovery (g := fun _ : Empty => ()) (h := fun x => pure (H x)) (f := H) (fun _ => rfl)
      ((unif Rho).map fun rho => (rho, expandA rho)) χ pre L B short
    simp only [← law_fixed] at this
    have key (k : Rho × Mat → (World.plain H expandA).Prog Prop) : (World.plain H expandA).Pr ((World.plain H expandA).matrix >>= k) =
        ((Env.fixed fun _ : Empty => ()).law (sample ((unif Rho).map fun rho => (rho, expandA rho)) >>= k) True).toReal :=
      Same.pr (Same.symm (Same.sample_map (unif Rho) (fun rho => (rho, expandA rho)) k)) _
    rw [recovery, LowBits.fail, key, key, key]
    exact toReal_le_add (law_ne_top _ _) (law_ne_top _ _) this
end Common.KeyOnly

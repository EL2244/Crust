import Sylvanite.Spec.Math.Quantum.PrfFirst
import Sylvanite.Proof.Math.Quantum.PrfIter
import Sylvanite.Proof.Math.Quantum.OmuAt
import Sylvanite.Proof.Math.Quantum.Closure
/-! Experiments on one of several keys, as one experiment that follows the making of its key. -/
open ENNReal
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
variable {Q Y β : Type} {R : Q → Type} {RY : Y → Type} {M : Reg Q} {u : ℕ}

/-- The calls `Y` answered by `g`. -/
def ansY (g : ∀ y, RY y) : ∀ x : Q ⊕ Y, Comp Q R (SumR R RY x)
  | .inl q => ask q
  | .inr y => pure (g y)

def Exp.with (c : Exp R M Y RY) (g : ∀ y, RY y) : Prog R M Q R Bool := c.subst (underS (ansY g))

theorem among_cost {mk : Comp Q R β} {F : List β → Fin (u + 1) → Exp R M Y RY} {a c T : ℕ}
    {w : Q → ℕ} {v : Y → ℕ} (h : mk.Cost w c) (hF : ∀ ks n, (F ks n).Cost (weight a (Sum.elim w v)) T)
    (k : β) : (among mk F k).Cost (weight a (Sum.elim w v)) (u * c + T) :=
  .sample _ _ _ fun _ => (iter_cost h u).liftL.liftR.bind fun _ => hF _ _

theorem with_among (mk : Comp Q R β) (F : List β → Fin (u + 1) → Exp R M Y RY) (k g) :
    (among mk F k).with g = coin (PMF.uniformOfFintype (Fin (u + 1))) >>= fun n =>
      liftR (iter mk u) >>= fun ks => (F (ks.insertIdx n k) n).with g := by
  have e : ∀ {α} (c : Comp Q R α), (liftR (liftL c) : Prog R M (Q ⊕ Y) (SumR R RY) α).subst
      (underS (ansY g)) = liftR c := fun c => by
    simp only [liftR, liftL, subst_subst, subst_ask]; rfl
  simp only [among, Exp.with, subst_bind, e]; rfl

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

/-- The success probability from the table `L`. -/
noncomputable def Exp.pr (c : Exp R M Y RY) (g : ∀ y, RY y) (L : Log Q R) : ℝ≥0∞ :=
  Pr (Sylvanite.out (unif R) (den ask (c.with g)) L) (· = true)

omit [∀ q, Fintype (R q)] in
theorem evalAt_among (mk : Comp Q R β) (F : List β → Fin (u + 1) → Exp R M Y RY) (k g H) :
    evalAt ((among mk F k).with g) H = (PMF.uniformOfFintype (Fin (u + 1))).bind fun n =>
      ((iter mk u).eval H).bind fun ks => evalAt ((F (ks.insertIdx n k) n).with g) H := by
  have : den ask ((among mk F k).with g) = coin (PMF.uniformOfFintype (Fin (u + 1))) >>= fun n =>
      iter mk u >>= fun ks => den ask ((F (ks.insertIdx n k) n).with g) := by
    rw [with_among]
    simp only [← den_liftR_bind]
    rfl
  simp only [← eval_den, this, eval_bind, eval_coin]

/-- `sym k` answers the calls about key `k`, and `blank k` is all that the experiment sees of it. -/
theorem sum_eq_among (mk : Comp Q R β) (F : List β → Fin (u + 1) → Exp R M Y RY)
    (sym : β → Option (∀ y, RY y)) (blank : β → β)
    (hb : ∀ (ks : List β) (n : Fin (u + 1)) k H, ks.length = u → k ∈ (mk.eval H).support →
      (sym k).isSome →
      F (ks.insertIdx n k) n = F (ks.insertIdx n (blank k)) n) :
    (Ex ((iter mk (u + 1)).run (ro (unif R)) []) fun o =>
      ∑ n : Fin (u + 1), (o.1[n.1]?.bind sym).elim 0 fun g => (F o.1 n).pr g o.2) =
    (u + 1 : ℕ) * Pr (Sylvanite.out (unif R) (mk >>= fun k =>
      (sym k).elim (pure false) fun g => den ask ((among mk F (blank k)).with g)) []) (· = true) := by
  let K : Fin (u + 1) → List β → Comp Q R Bool := fun n ks =>
    (ks[n.1]?.bind sym).elim (pure false) fun g => den ask ((F ks n).with g)
  have e₁ : Sylvanite.out (unif R) (mk >>= fun k =>
      (sym k).elim (pure false) fun g => den ask ((among mk F (blank k)).with g)) [] =
      Sylvanite.out (unif R) (coin (PMF.uniformOfFintype (Fin (u + 1))) >>= fun n =>
        iter mk (u + 1) >>= K n) [] := out_congr_eval fun H => by
    simp only [Log.overlay_nil, eval_bind, eval_coin]
    have : ∀ n : Fin (u + 1), ((iter mk (u + 1)).eval H).bind (fun ks => (K n ks).eval H) = _ :=
      fun n => by rw [eval_iter_insert mk H (Nat.lt_succ_iff.1 n.2), PMF.bind_bind]
    simp only [this]
    rw [PMF.bind_comm]
    refine bind_congr_support _ fun k hmk => ?_
    have hk : ∀ n : Fin (u + 1), ∀ ks ∈ ((iter mk u).eval H).support,
        (ks.insertIdx n k)[n.1]? = some k := fun n ks h => by
      rw [List.getElem?_insertIdx_self, if_pos (by rw [iter_length h]; omega)]
    simp only [PMF.bind_map, Function.comp_def]
    cases e : sym k with
    | none =>
      rw [show (fun n : Fin (u + 1) => _) = fun _ => PMF.pure false from funext fun n =>
        (bind_congr_support _ fun ks h => by simp [K, hk n ks h, e]).trans (PMF.bind_const _ _)]
      simp
    | some g =>
      simp only [Option.elim, eval_den, evalAt_among]
      refine congrArg _ (funext fun n => bind_congr_support _ fun ks h => ?_)
      simp only [K, hk n ks h, e, Option.bind_some, Option.elim, eval_den,
        hb ks n k H (iter_length h) hmk (by simp [e])]
  have e₂ : ∀ n o, Pr (Sylvanite.out (unif R) (K n o.1) o.2) (· = true) =
      ((o : List β × Log Q R).1[n.1]?.bind sym).elim 0 fun g => (F o.1 n).pr g o.2 := fun n o => by
    simp only [K]
    cases o.1[n.1]?.bind sym with
    | none => exact pr_eq_zero (by simp)
    | some g => rfl
  rw [e₁, coin_bind, out_sample, pr_bind_ex]
  conv_rhs => rw [Ex, tsum_fintype, Finset.mul_sum]
  simp only [← e₂, out_bind, pr_bind_ex, PMF.uniformOfFintype_apply, Fintype.card_fin, ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp : ((u + 1 : ℕ) : ℝ≥0∞) ≠ 0) (by simp), one_mul]
  simp only [Ex, Finset.mul_sum]
  exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable

end Sylvanite.Quantum

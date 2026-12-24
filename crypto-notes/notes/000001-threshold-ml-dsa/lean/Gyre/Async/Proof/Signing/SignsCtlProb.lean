import Gyre.Async.Proof.Arith.Base2
import Gyre.Async.Proof.Model.BasicStep
import Common.Tools.Mean
open Gyre.Async.Arith Gyre.Async.Arith.Base Common Common.Coin
noncomputable section
namespace Gyre.Async.Base.Ctl
open Gyre.Async.Arith Classical
open scoped ENNReal
variable {α β σ Q Q' : Type} {R : Q → Type} {R' : Q' → Type}

theorem dist_all {p : Coin.P α} {c : α} (h : ∀ b, Arith.Leaf p b → b = c) (T : Table) : Coin.law p T = .pure c := by
  induction p generalizing T with
  | ret a => rw [h a (.ret a)]; rfl
  | coin n k ih => rw [dist_coin]; simp only [fun i => ih i (fun b l => h b (.coin i l)) T, PMF.bind_const]
  | ask x k ih =>
    cases hx : T x with
    | some o => rw [dist_ask_some hx]; exact ih o (fun b l => h b (.ask o l)) T
    | none => rw [dist_ask_none hx]; simp only [fun o T => ih o (fun b l => h b (.ask o l)) T, PMF.bind_const]
theorem prob_all {p : Coin.P Bool} (h : ∀ b, Arith.Leaf p b → b = true) (T : Table) : prob p T = 1 := by
  simp [prob, dist_all h]
theorem prob_le_ind {p : Coin.P Bool} {φ : Prop} (h : Arith.Leaf p true → φ) (T : Table) : prob p T ≤ ind φ := by
  unfold ind
  split_ifs with e
  · exact prob_le_one _ _
  · have : ∀ b, Arith.Leaf p b → b = false := fun b l => by cases b; rfl; exact absurd (h l) e
    simp [prob, dist_all this]
theorem prob_unif [Fintype β] [Nonempty β] (f : β → Coin.P Bool) (T : Table) :
    prob (Coin.unif β >>= f) T = mean (Common.unif β) fun b => prob (f b) T := prob_unif_bind β f T
theorem prob_bind_const {p : Coin.P α} {f : α → Coin.P Bool} {ε : ℝ≥0∞} (h : ∀ a T, prob (f a) T ≤ ε) (T : Table) :
    prob (p >>= f) T ≤ ε := by
  rw [prob_bind]
  exact mean_le (run p T) (g := fun r => prob (f r.1) r.2) fun r _ => h _ _
theorem serve_bind (h : (x : Q) → σ → Coin.Prog Q' R' (R x × σ)) (p : Coin.Prog Q R α) (f : α → Coin.Prog Q R β) (s : σ) :
    (p >>= f).serve h s = p.serve h s >>= fun r => (f r.1).serve h r.2 := by
  induction p generalizing s with
  | ret a => rfl
  | coin n k ih => exact congrArg (Prog.coin n) (funext fun i => ih i s)
  | ask x k ih => simp only [ask_bind, serve_ask, bind_assoc, ih]
theorem serve_unif [Fintype β] [Nonempty β] (h : (x : Q) → σ → Coin.Prog Q' R' (R x × σ)) (f : β → Coin.Prog Q R α) (s : σ) :
    (Coin.unif β >>= f).serve h s = Coin.unif β >>= fun b => (f b).serve h s := rfl
theorem leaf_serve {h : (x : Q) → σ → Coin.Prog Q' R' (R x × σ)} {p : Coin.Prog Q R α} {s : σ} {r : α × σ}
    (l : Arith.Leaf (p.serve h s) r) : Arith.Leaf p r.1 := by
  induction p generalizing s with
  | ret a => rw [leaf_pure.1 l]; exact .ret a
  | coin n k ih => obtain ⟨i, l⟩ := Base.leaf_coin.1 l; exact .coin i (ih i l)
  | ask x k ih => obtain ⟨y, -, l⟩ := leaf_bind.1 l; exact .ask _ (ih _ l)

theorem mean_line {G C : Type} [AddGroup G] [Fintype G] [Fintype C] [Nonempty C] (e : C → G) (φ : G → Prop)
    (h : ∀ w c c', φ (w + e c) → φ (w + e c') → c = c') :
    mean (Common.unif G) (fun w => ind (φ w)) ≤ 1 / Fintype.card C := by
  rw [← mean_const (Common.unif C) (mean (Common.unif G) fun w => ind (φ w))]
  rw [show (fun _ : C => mean (Common.unif G) fun w => ind (φ w)) =
    fun c => mean (Common.unif G) fun w => ind (φ (w + e c)) from
      funext fun c => (mean_unif_equiv (Equiv.addRight (e c)) fun w => ind (φ w)).symm, mean_comm]
  refine mean_le _ fun w _ => ?_
  have := mean_unif_set {c | φ (w + e c)} 1 (Set.encard_le_one_iff.2 fun c c' => h w c c')
  rwa [Nat.cast_one] at this
theorem passing_all {m n : ℕ} (hm : m ≤ n) {p : Fin n → Prop} (h : ∀ i, p i) : ∃ place, passing m p = some place := by
  unfold passing
  have : (List.finRange n).filter (fun i => decide (p i)) = List.finRange n := List.filter_eq_self.2 fun i _ => by simp [h i]
  simp only [this, List.length_map, List.length_finRange, hm, if_true]
  exact ⟨_, rfl⟩

end Gyre.Async.Base.Ctl

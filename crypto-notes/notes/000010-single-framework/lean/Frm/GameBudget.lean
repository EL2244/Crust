import Frm.GamePins
import Frm.MacFree
/-! The games and budgets in which the bounds end, each fixed from both sides. -/
namespace Frm.Con
open Skel Skel.Prog Classical Lean.Grind Frm.Sig Frm.Lss Arith
open Frm.Mod (smul)
variable {In HX : Type}

/-- For Schnorr signatures with a uniform challenge and keys other than 0, this probability is at most 1 / |K|. -/
theorem schnorr_blind {K Y : Type} [Field K] [FinT K] [Mod K Y] (gen : Dist K) (h0 : ¬ gen.Supp 0) {g : Y} (hg : g ≠ 0)
    (enc : Y → Y → In → HX) (B) (hB : ∀ y, Budget (fun _ => 1) (B y) 0) :
    ko (schnorr gen (univ K) id g enc) (univ K) B ≤ 1 / (card K : Nat) :=
  Pin.ko_blind _ (div_nonneg' (by decide) Rat.natCast_nonneg) (fun x hx r z => point_le _ fun a b ha hb => by
    have e : smul a (smul x g) = smul b (smul x g) := add_cancel (K := K) (c := r) (by
      rw [Mod.add_comm (K := K), Mod.add_comm (K := K) _ r]; exact ha.symm.trans hb)
    exact smul_inj (fun z => h0 (smul_inj hg (z.trans (Mod.zero_smul g).symm) ▸ hx)) e) B hB
end Frm.Con

namespace Skel.Prog
open Skel.Dist
variable {Q A α σ : Type}
/-- The call q, k times. -/
def times (q : Q) : Nat → Prog Q A Unit
  | 0 => .ret ()
  | k + 1 => .ask q fun _ => times q k
/-- k calls of q are within the budget n exactly if k c(q) ≤ n. -/
theorem budget_times [Nonempty A] (c : Q → Nat) (q : Q) (k n : Nat) : Budget c (times q k : Prog Q A Unit) n ↔ k * c q ≤ n := by
  induction k generalizing n with
  | zero => simp [times, Budget]
  | succ k ih =>
    simp only [times, Budget, ih, forall_const, Nat.succ_mul]; omega
/-- The challenger st with a counter of the costs of the calls. -/
def counted (c : Q → Nat) (st : Step σ Q A) : Step (σ × Nat) Q A := fun s q => (st s.1 q).map fun r => (r.1, (r.2, s.2 + c q))
/-- In each run of a program within the budget n, against any challenger, the costs of its calls add up to at most n. -/
theorem budget_run {c : Q → Nat} {T : Prog Q A α} {n : Nat} (h : Budget c T n) (st : Step σ Q A) (s : σ) (m : Nat) (r)
    (hr : (T.run (counted c st) (s, m)).Supp r) : r.2.2 ≤ m + n := by
  induction T generalizing n s m with
  | ret x => rw [supp_pure hr]; exact Nat.le_add_right _ _
  | ask q k ih =>
    obtain ⟨_, hx, hr⟩ := supp_bind hr
    obtain ⟨y, _, rfl⟩ := supp_map hx
    have := ih _ (h.2 y.1) _ _ hr
    have := h.1
    omega
  | coin d k ih => obtain ⟨b, hb, hr⟩ := supp_bind hr; exact ih b (h b hb) _ _ hr
/-- If each answered call keeps I, a program behind the wrapper ends in a state with I. -/
theorem via_keeps {Q' A' τ : Type} {impl : τ → Q → Prog Q' A' (A × τ)} {st : Step σ Q' A'} {I : τ → Prop}
    (h : ∀ t q s G, I t → (∀ r : (A × τ) × σ, I r.1.2 → G r = 0) → ((impl t q).run st s).E G = 0) (T : Prog Q A α) (t s G)
    (i : I t) (g : ∀ r : (α × τ) × σ, I r.1.2 → G r = 0) : ((T.via impl t).run st s).E G = 0 := by
  induction T generalizing t s with
  | ret x => simp only [via, run, E_pure]; exact g _ i
  | ask q k ih => rw [via, E_run_bind]; exact h _ _ _ _ i fun r j => ih _ _ _ j
  | coin d k ih => simp only [via, run, E_bind]; exact (E_congr _ fun b => ih b _ _ i).trans (E_zero _)
theorem via_bind {Q' A' τ β : Type} (impl : τ → Q → Prog Q' A' (A × τ)) (st : Step σ Q' A') (T : Prog Q A α) (f : α → Prog Q A β) (t s G) :
    (((T.bind f).via impl t).run st s).E G = ((T.via impl t).run st s).E fun r => (((f r.1.1).via impl r.1.2).run st r.2).E G := by
  induction T generalizing t s with
  | ret x => simp only [Prog.bind, via, run, E_pure]
  | ask q k ih => simp only [Prog.bind, via, E_run_bind, ih]
  | coin d k ih => simp only [Prog.bind, via, run, E_bind, ih]
end Skel.Prog

namespace Comp
variable {H B A C : Type}
/-- If calls cost nothing, the bound within a budget is the bound for all distinguishers. -/
theorem leB_free (n : Nat) (δ : Rat) (R R' : Res H B A C) : LeB (fun _ => 0) n δ R R' ↔ Le δ R R' :=
  ⟨fun h α T => h α T (budget_free (fun q => by cases q <;> rfl) T n), fun h α T _ => h α T⟩
end Comp

namespace Frm
open Skel Skel.Prog Skel.Dist Comp Classical
variable {X Pb Pp In Out Sg HX HY : Type}

namespace Pre
variable (F : Two X Pb Pp In Out HX HY) (vf : Pb → In → Sg → Prog HX HY Bool) (uY : List HY)
/-- Call Fin on (j, m) and go on only if it answers. -/
def finThen {α : Type} (j : Nat) (m : In) (k : Out → Prog (GQ In HX) (GA Pp Out HY) α) : Prog (GQ In HX) (GA Pp Out HY) α :=
  .ask (.inr (.inr (j, m))) fun a => match a with | .inr (.inr (some o)) => k o | _ => Prog.fail
/-- Call Pre on j and go on only if it answers. -/
def preThen {α : Type} (j : Nat) (k : Pp → Prog (GQ In HX) (GA Pp Out HY) α) : Prog (GQ In HX) (GA Pp Out HY) α :=
  .ask (.inr (.inl j)) fun a => match a with | .inr (.inl (some z)) => k z | _ => Prog.fail
theorem oracles_keep (k : X) {I : List Nat × List In → Prop} (hI : ∀ l j m, I l → I (j :: l.1, m :: l.2)) (t q s G) (i : I t.2)
    (g : ∀ r : (_ × _) × Table HX HY, I r.1.2.2 → G r = 0) : ((oracles F k t q).run (lazy uY) s).E G = 0 := by
  rcases q with x | j | ⟨j, m⟩ <;> simp only [oracles]
  · rw [E_run_map]; exact (E_congr _ fun r => g _ i).trans (E_zero _)
  · split
    · rw [E_coin]; exact (E_congr _ fun z => (E_ret _ _ _ _).trans (g _ i)).trans (E_zero _)
    · exact (E_ret _ _ _ _).trans (g _ i)
  · split
    · split
      · rw [E_run_map]; exact (E_congr _ fun r => g _ (hI _ _ _ i)).trans (E_zero _)
      · exact (E_ret _ _ _ _).trans (g _ i)
    · exact (E_ret _ _ _ _).trans (g _ i)
/-- Whatever the verifier accepts and the adversary does after a call of Fin on (j, m), the game is lost on m, and Fin does not
answer on j again. Fin does not answer on a presignature that Pre has not drawn. -/
theorem preEuf_spent {α : Type} (j : Nat) (m m' : In) (T : Pb → Pp → Out → Prog (GQ In HX) (GA Pp Out HY) Sg)
    (U : Pb → Pp → Out → Prog (GQ In HX) (GA Pp Out HY) α) (k : Pb → α → Out → Prog (GQ In HX) (GA Pp Out HY) (In × Sg))
    (k' : Pb → Out → Prog (GQ In HX) (GA Pp Out HY) (In × Sg)) :
    preEuf F vf uY (fun p => preThen j fun z => finThen j m fun o => (T p z o).map (m, ·)) = 0 ∧
      preEuf F vf uY (fun p => preThen j fun z => finThen j m fun o => (U p z o).bind fun a => finThen j m' (k p a)) = 0 ∧
      preEuf F vf uY (fun p => finThen j m (k' p)) = 0 := by
  unfold preEuf
  refine ⟨?_, ?_, by simp only [Pr, E_out, finThen, via, oracles, E_coin, E_run_bind, E_ret, Prog.fail, E_zero_dist, E_zero]⟩ <;>
  rw [← E_zero F.gen] <;> refine E_congr _ fun x => ?_ <;>
  simp only [Pr, E_out, E_pure, preThen, E_run_bind, via] <;>
  simp only [oracles.eq_2, if_true, E_coin, E_ret] <;> refine (E_congr _ fun z => ?_).trans (E_zero _) <;>
  rw [finThen] <;> simp only [via, E_run_bind, oracles.eq_3, put, if_true, List.not_mem_nil, not_false_eq_true, E_run_map] <;>
  refine (E_congr _ fun o => ?_).trans (E_zero _) <;> simp only [Prog.map, via_bind]
  · exact via_keeps (I := fun t => m ∈ t.2.2) (oracles_keep F uY x (I := fun l => m ∈ l.2) fun _ _ _ => List.mem_cons_of_mem _) _ _ _ _
      List.mem_cons_self fun r i => by simp only [via, E_ret]; rw [if_pos i, E_ret]; rfl
  · refine via_keeps (I := fun t => j ∈ t.2.1) (oracles_keep F uY x (I := fun l => j ∈ l.1) fun _ _ _ => List.mem_cons_of_mem _) _ _ _ _
      List.mem_cons_self fun r i => ?_
    simp only [finThen, via, E_run_bind, oracles]
    split <;> simp only [i, not_true, if_false, E_ret, Prog.fail, via, E_coin, E_zero_dist]
/-- gH counts the calls of H, and gF the calls of Fin. -/
theorem costs_count [Nonempty HY] (x : HX) (j : Nat) (m : In) (k n : Nat) :
    (Budget gH (times (.inl x) k : Prog (GQ In HX) (GA Pp Out HY) Unit) n ↔ k ≤ n) ∧
      (Budget gF (times (.inr (.inr (j, m))) k : Prog (GQ In HX) (GA Pp Out HY) Unit) n ↔ k ≤ n) := by
  simp only [budget_times, gH, gF, Nat.mul_one, and_self]
end Pre
end Frm

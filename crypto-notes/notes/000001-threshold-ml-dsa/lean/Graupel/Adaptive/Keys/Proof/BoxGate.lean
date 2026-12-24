import Graupel.Adaptive.Keys.Proof.Plan
import Graupel.Adaptive.Whole.Proof.BoxGate
import Graupel.Proof.Tamper.Late
/-! # The gate with given values: the bound -/
noncomputable section
namespace Graupel.Adaptive.After.Gate
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Falls.Gate Graupel.Proof
open Graupel.Tamper (any erase upto upto_avg upto_mono after fix_late worth_late val_early)
open scoped ENNReal

/-- A mean over tables that are covered by the values v, from the sum over the tables that hold these values. -/
theorem mean_cover {ι β : Type} [Fintype (ι → β)] [Nonempty (ι → β)] (v : ι → Option β) {F : (ι → β) → ℝ≥0∞} {c : ℝ≥0∞}
    (h : mass (fun g : ι → β => ∀ e u, v e = some u → g e = u) F ≤ mass (fun g : ι → β => ∀ e u, v e = some u → g e = u) 1 * c) :
    mean (unif (ι → β)) (fun g => F fun e => (v e).getD (g e)) ≤ c := by
  let C (g : ι → β) : Prop := ∀ e u, v e = some u → g e = u
  let swap (z : (ι → β) × (ι → β)) : (ι → β) × (ι → β) :=
    (fun e => if (v e).isSome then z.2 e else z.1 e, fun e => if (v e).isSome then z.1 e else z.2 e)
  have inv : Involutive swap := fun z => by
    refine Prod.ext (funext fun e => ?_) (funext fun e => ?_) <;> simp only [swap] <;> split_ifs <;> rfl
  have e : mean (unif (ι → β)) (fun g => ind (C g) * F g) =
      mean (unif (ι → β)) (fun g => ind (C g)) * mean (unif (ι → β)) fun g => F fun e => (v e).getD (g e) := by
    rw [mean_fst inv.toPerm, ← mean_mul]
    refine congrArg _ (funext fun g => ?_)
    rw [← mean_mul_const]
    refine congrArg _ (funext fun k => ?_)
    have iff : C (swap (g, k)).1 ↔ C k := forall₃_congr fun e u q => by simp only [swap, q, Option.isSome_some, if_true]
    show ind (C (swap (g, k)).1) * F (swap (g, k)).1 = _
    rw [ind_congr iff]
    by_cases m : C k
    swap; · simp [ind_neg m]
    refine congrArg (fun y => _ * F y) (funext fun e => ?_)
    simp only [swap]
    cases q : v e; exacts [rfl, m e _ q]
  have le : mean (unif (ι → β)) (fun g => ind (C g) * F g) ≤ mean (unif (ι → β)) (fun g => ind (C g)) * c := by
    simp only [mass, tsum_fintype, Pi.one_apply, mul_one] at h
    rw [mean_unif, mean_unif, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
    exact mul_le_mul_left h _
  rw [e] at le
  refine (ENNReal.mul_le_mul_iff_right ?_ (mean_ne_top _ fun _ => ind_le_one _)).1 le
  obtain ⟨g⟩ := ‹Nonempty (ι → β)›
  rw [mean_unif]
  refine ENNReal.div_ne_zero.2 ⟨fun z => ?_, by simp⟩
  have := sum_eq_zero_iff.1 z (fun e => (v e).getD (g e)) (mem_univ _)
  rw [ind_pos fun e u q => by simp only [q, Option.getD_some]] at this
  exact one_ne_zero this
/-- The chance of a game on finitely many uniform oracles, with all tables drawn at the start. -/
theorem chance_whole {I Q α A : Type} {R : Q → Type} (Γ : Game I R α) (d : PMF A) (tab : A → (z : Γ.Z) → Γ.V z) (B)
    (e : ∀ p : Prog Γ.Z Γ.V Bool, lazy Γ.ν p (fun _ => none) = d.bind fun a => fixed (tab a) p) :
    Γ.chance B = (mean d fun a => (Γ.fix (tab a)).worth B).toReal := by
  rw [chance_eq, e, bind_true]
  exact congrArg _ (congrArg _ (funext fun a => (Up.worth_on ..).symm))

/-- The state of the caller below once the values v are given. -/
def begun (v : Values) : Falls.Gate.Mid := ({ Record.start with read := fun e => (v e).isSome }, v)
theorem fits (v : Values) : Fits (begun v) := ⟨fun _ => .rfl, fun _ _ c => nomatch c⟩
/-- Before that, the oracle alone is answered. -/
def early : (x : Falls.Gate.Call) → Falls.Gate.Below x.Reply
  | .ask d i κ a => call (Keyed.Call.ask κ (d, i, a))
  | x => pure (any x)
/-- The caller of the games on hidden keys. -/
def walk : Prog (Falls.Gate.Call ⊕ Values) (Named Falls.Gate.Call.Reply Values) Bool → Falls.Gate.Below Bool
  | .ret _ => pure false
  | .draw q f => .draw q fun b => walk (f b)
  | .ask (.inl x) f => early x >>= fun u => walk (f u)
  | .ask (.inr v) f => (fun r => r.1 && !r.2.1.bad) <$> (erase (f ())).serve mid (begun v)
variable (G : Point → Opener)
/-- The answers before the values are given. -/
def first : (x : Falls.Gate.Call) → x.Reply
  | .ask d i κ a => G (d, i, κ, a)
  | x => any x
theorem val_walk {τ : Type} (H : (x : Keyed.Call Key may) → τ → PMF (x.Reply (fun _ => Opener) may × τ)) (t : τ)
    (h : ∀ κ x, H (.ask κ x) t = .pure (G (x.1, x.2.1, κ, x.2.2), t)) (p) :
    Hop.val H (fun (b : Bool) _ => ind (b ∧ True)) (walk p) t =
      upto (first G) (fun v q => Hop.val (Common.under H mid) (fun b u => endR b u.1.1) q (begun v, t)) p := by
  induction p with
  | ret a => exact (val_ret ..).trans (ind_neg (by simp))
  | draw q f ih => exact (val_draw ..).trans (congrArg _ (funext ih))
  | ask y f ih =>
    rcases y with x | v
    · cases x
      case ask d i κ a => exact (val_ask ..).trans ((congrArg (avg · _) (h κ (d, i, a))).trans ((avg_pure ..).trans (ih _)))
      all_goals exact ih _
    · refine (mean_lawWith_map ..).trans ((mean_lawWith_serve ..).trans (congrArg _ (funext fun r => ind_congr ?_)))
      simp
theorem first_rest (x : Falls.Gate.Call) (n : ¬ x.isAsk) : first G x = any x := by cases x <;> first | rfl | exact absurd rfl n
/-- The real gate at fixed tables reads the table that the values cover. -/
theorem given_at (g : Falls.Gate.Edge → Key) (v : Values) (q) (s : Record) :
    Hop.val (given.fix (tabReal (G, g))).host (given.fix (tabReal (G, g))).fin q (s, v) =
      Hop.val (fun x s => .pure (realAt G (fun e => (v e).getD (g e)) x s)) endR q s := by
  let r : (y : Falls.Gate.Edge ⊕ Point) → Prog _ (Two (fun _ : Falls.Gate.Edge => Key) fun _ : Point => Opener)
      (Two (fun _ => Key) (fun _ => Opener) y)
    | .inl e => (v e).elim (call (Sum.inl e)) pure
    | .inr z => call (Sum.inr z)
  have route {α : Type} (p : Prog _ (Two (fun _ : Falls.Gate.Edge => Key) fun _ : Point => Opener) α) :
      fixed (tabReal (G, g)) (p.via r) = fixed (tabReal (G, fun e => (v e).getD (g e))) p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg q.bind (funext ih)
    | ask y k ih =>
      rcases y with e | z
      swap; · exact ih _
      have u : fixed (tabReal (G, g)) (r (.inl e)) = .pure ((v e).getD (g e)) := by simp only [r]; cases v e <;> rfl
      exact (fixed_bind _ (r (.inl e)) _).trans (by rw [u, PMF.pure_bind]; exact ih _)
  have host (x) (s : Record) : (given.fix (tabReal (G, g))).host x (s, v) =
      (PMF.pure (realAt G (fun e => (v e).getD (g e)) x s)).map fun r => (r.1, r.2, v) := by
    refine (Up.host_on ..).trans ((fixed_map ..).trans (congrArg _ (Eq.trans ?_ ((route _).trans (real_at G _ x s)))))
    refine congrArg _ ?_
    cases x <;> simp only [realHost, Common.via_map, Common.via_bind, via_each, via_ite, Common.via_pure, via_call, r]
  induction q generalizing s with
  | ret a =>
    refine (val_ret ..).trans (Eq.trans ?_ (val_ret ..).symm)
    refine (Up.fin_on ..).trans ((avg_true _).symm.trans ((avg_pure ..).trans ?_))
    by_cases c : a ∧ ¬ s.bad
    · rw [endR, ind_pos c]; simp [indB, c.1, c.2]
    · rw [endR, ind_neg c]; cases a <;> simp_all [indB]
  | draw d k ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b s)).trans (val_draw ..).symm)
  | ask x k ih =>
    exact (val_ask ..).trans ((congrArg (avg · _) ((host x s).trans (PMF.pure_map ..))).trans ((avg_pure ..).trans
      ((ih ..).trans ((val_ask ..).trans (avg_pure ..)).symm)))
theorem early_le (B) : Game.chance real B ≤ (Keyed.early may fun _ => unif Opener).chance fun _ => walk (B ()) := by
  rw [chance_whole real _ (fun a => tabReal a) B (lazy_whole (fun | .inl _ | .inr _ => rfl) tabReal), Keyed.early, box_whole key_law tabKey]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => ind_le_one _) ?_
  rw [mean_pair, mean_pair]
  refine mean_mono _ fun G _ => ?_
  have left (g) : (Game.fix real (tabReal (G, g))).worth B = upto (first G) (fun v q =>
      Hop.val (fun x s => .pure (realAt G (fun e => (v e).getD (g e)) x s)) endR q (begun v).1) (B ()) := by
    refine ((congrArg (·.worth B) (fix_late given Call.isAsk any _ _)).trans (worth_late ..)).trans ?_
    refine (congrArg (avg · _) (Up.first_on ..)).trans ((avg_pure ..).trans ((val_early _ _ _ _ (a := first G) ?_ (first_rest G) _).trans ?_))
    · intro x h; cases x <;> first | exact Up.host_on .. | cases h
    · exact congrArg (upto _ · _) (funext₂ fun v q => (avg_pure ..).trans (given_at ..))
  simp only [left, mean_pair]
  refine (upto_avg ..).trans_le (le_mean _ fun o _ => le_of_le_of_eq (upto_mono _ fun v q => ?_)
    ((upto_avg ..).symm.trans (congrArg _ (funext fun nm => (val_walk G _ () (fun _ _ => rfl) _).symm))))
  have u := under_run G q (begun v) 0 (fits v)
  rw [Under, show Meets (begun v) 0 = fun g => ∀ e u, v e = some u → g e = u from funext fun g => propext ⟨(·.1), fun c => ⟨c, nofun⟩⟩] at u
  refine (mean_cover v u).trans (mean_mono _ fun nm _ => le_of_eq ?_)
  refine (val_still (ans G nm) mid (fun b m => endR b m.1) ..).symm.trans ?_
  congr 2; funext x u; cases x <;> rfl
theorem late_le (B) : ((Keyed.late may fun _ => unif Opener).chance fun _ => walk (B ())) ≤ Game.chance late B := by
  have e : (Keyed.late (N := Key) may fun _ => unif Opener) = Hop.box (Keyed.Cell.law fun _ => unif Opener) [] (keyHost (fun _ => Opener) may)
      fun _ => True := by
    unfold Keyed.late; congr
  rw [e, box_whole key_law tabKey, chance_whole late _ (fun a => tabLate a) B (lazy_whole (fun _ => rfl) tabLate)]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => (Up.worth_on ..).trans_le (PMF.coe_le_one ..)) ?_
  rw [mean_pair, mean_pair]
  refine mean_mono _ fun G _ => ?_
  have right (o) : (Game.fix late (tabLate (G, o))).worth B =
      upto (first G) (fun v q => Hop.val (rightAt G o) endT q { State.start with value := v }) (B ()) := by
    refine ((congrArg (·.worth B) (fix_late Falls.Gate.late Call.isAsk any _ _)).trans (worth_late ..)).trans ?_
    refine (congrArg (avg · _) (Up.first_on ..)).trans ((avg_pure ..).trans ((val_early _ _ _ _ (a := first G) ?_ (first_rest G) _).trans ?_))
    · intro x h; cases x
      case ask => exact (Up.host_on ..).trans rfl
      all_goals cases h
    · have a (x t) : (Falls.Gate.late.fix (tabLate (G, o))).host x t = rightAt G o x t := Up.host_on ..
      have b (b t) : (Falls.Gate.late.fix (tabLate (G, o))).fin b t = endT b t := by
        refine (Up.fin_on ..).trans ((avg_true _).symm.trans ((avg_pure ..).trans ?_))
        cases b <;> simp [endT, indB]
      exact congrArg (upto _ · _) (funext₂ fun v q => (avg_pure ..).trans
        (congrArg₂ (Hop.val · · q (⟨v, State.start.star, State.start.key, State.start.freed⟩ : Falls.Gate.State)) (funext₂ a) (funext₂ b)))
  rw [mean_pair, mean_comm]
  simp only [right]
  refine mean_le _ fun nm _ => ((congrArg _ (funext fun o => val_walk G (below G nm o) [] (fun _ _ => ask_base _ nofun) _)).trans
    (upto_avg ..)).trans_le (le_of_le_of_eq (upto_mono _ fun v q => ?_) (upto_avg ..).symm)
  exact late_run (G := G) (nm := nm) q (begun v) [] { State.start with value := v } 0 0
    ⟨fits v, rfl, rfl, fun _ _ => rfl, nofun, fun _ _ => by simp [State.start], fun _ _ c => nomatch c⟩
theorem calls_erase {Q D α : Type} {R : Q → Type} {o : Q → Bool} (p : Prog (Q ⊕ D) (Named R D) α) :
    ∀ n, Law.Calls (onBelow o) p n → Law.Calls o (erase p) n := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q f ih => exact fun n h b hb => ih b n (h b hb)
  | ask y f ih =>
    intro n h
    rcases y with x | d
    exacts [⟨h.1, fun r => ih r _ (h.2 r)⟩, ih () _ (h.2 ())]
theorem calls_walk (p) : ∀ n k, Law.Calls (onBelow Call.isAsk) p n → Law.Calls (onBelow Call.isSend) p k →
    Law.Calls asks (walk p) (n + 56 * k) := by
  induction p with
  | ret a => exact fun _ _ _ _ => trivial
  | draw q f ih => exact fun n k a b y hy => ih y n k (a y hy) (b y hy)
  | ask y f ih =>
    intro n k a b
    rcases y with x | v
    · refine calls_le (p := early x) (n := (Call.isAsk x).toNat) ?_ (fun r => ih r _ _ (a.2 _) (b.2 _)) ?_
      · cases x <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial
      · have := a.1; have := b.1; simp only [onBelow, Sum.elim_inl] at *; omega
    · exact calls_add (m := 0) (calls_served _ n k _ (calls_erase _ _ (a.2 ())) (calls_erase _ _ (b.2 ()))) fun _ => trivial
theorem bound : Bound := fun B n k a b => by
  have h := keysApart Key Falls.Gate.Handle Falls.Gate.Rest (fun _ => Opener) may (fun _ => unif Opener) (fun _ => walk (B ())) (.counted (n + 56 * k))
    (fun _ _ _ u v => u.trans v.symm)
    ((meets _ _ _ _ _).1 _ _ fun _ => by
      convert calls_walk (B ()) n k a b using 1
      exact funext fun x => by cases x <;> rfl)
  have c : (Fintype.card Key : ℝ) = 2 ^ 256 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
  simp only [Common.Near, Gains.counted, add_zero, c, Nat.cast_one, one_mul, Nat.cast_zero, mul_one_div] at h
  have l := chance_nonneg (Keyed.late may fun _ => unif Opener) fun _ => walk (B ())
  have e := early_le B; have e' := late_le B
  have p : (0 : ℝ) ≤ (n + 56 * k : ℕ) / 2 ^ 256 := div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  rw [Real.sqrt_le_sqrt_iff (add_nonneg l p), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
  exact e.trans (h.trans (add_le_add_left e' _))
end Graupel.Adaptive.After.Gate

import Common.Hops.Main
import Graupel.Adaptive.Whole.Proof.BoxGateLate
/-! # The gate: the bound -/
noncomputable section
namespace Graupel.Falls.Gate
open Classical Finset Function Common Common.Hop
open scoped ENNReal

instance : Finite (Keyed.Cell Key Handle Rest) := .of_surjective
  (fun y : Key × Rest ⊕ Handle × Rest ⊕ Handle => match y with
    | .inl y => Keyed.Cell.base y.1 y.2 | .inr (.inl y) => .own y.1 y.2 | .inr (.inr h) => .name h)
  fun | .base n x => ⟨.inl (n, x), rfl⟩ | .own h x => ⟨.inr (.inl (h, x)), rfl⟩ | .name h => ⟨.inr (.inr h), rfl⟩
instance : (z : Keyed.Cell Key Handle Rest) → Fintype (z.Ans fun _ => Opener)
  | .base .. | .own .. => inferInstanceAs (Fintype Opener) | .name _ => inferInstanceAs (Fintype Key)
instance : (z : Keyed.Cell Key Handle Rest) → Nonempty (z.Ans fun _ => Opener)
  | .base .. | .own .. => inferInstanceAs (Nonempty Opener) | .name _ => inferInstanceAs (Nonempty Key)
instance : (z : Edge ⊕ Point) → Fintype (Two (fun _ => Key) (fun _ => Opener) z)
  | .inl _ => inferInstanceAs (Fintype Key) | .inr _ => inferInstanceAs (Fintype Opener)
instance : (z : Edge ⊕ Point) → Nonempty (Two (fun _ => Key) (fun _ => Opener) z)
  | .inl _ => inferInstanceAs (Nonempty Key) | .inr _ => inferInstanceAs (Nonempty Opener)
theorem key_law : ∀ z : Keyed.Cell Key Handle Rest, z.law (Y := fun _ => Opener) (fun _ => unif Opener) = unif _
  | .base .. | .own .. | .name _ => rfl
theorem val_caller {τ : Type} (H : (x : Keyed.Call Key may) → τ → PMF (x.Reply (fun _ => Opener) may × τ)) (B : Caller Call.Reply) (t : τ) :
    val H (fun (b : Bool) _ => ind (b ∧ True)) (caller B ()) t =
      val (Common.under H mid) (fun b u => endR b u.1.1) (B ()) ((.start, fun _ => none), t) := by
  refine (mean_lawWith_map ..).trans ((mean_lawWith_serve ..).trans (congrArg _ (funext fun r => ind_congr ?_)))
  simp
theorem val_still {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} (a : (x : Q') → R' x) (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (fin : α → σ → ℝ≥0∞) (p : Prog Q R α) (s : σ) : val (Common.under (fun x (u : Unit) => .pure (a x, u)) h) (fun b u => fin b u.1) p (s, ()) =
      val (fun x s => fixed a (h x s)) fin p s := by
  induction p generalizing s with
  | ret b => rw [val_ret, val_ret]
  | draw q k ih => simp only [val_draw, ih]
  | ask x k ih =>
    rw [val_ask, val_ask, fixed_eq_lawWith]
    rw [Common.avg_eq_mean, Common.avg_eq_mean, Common.under, mean_map, mean_map]
    exact congrArg _ (funext fun r => ih ..)
theorem mean_pair {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] {i : Fintype (A × B)} {j : Nonempty (A × B)}
    (g : A × B → ℝ≥0∞) : mean (@unif _ i j) g = mean (unif A) fun a => mean (unif B) fun b => g (a, b) := by
  convert mean_unif_prod g
theorem early_le (B : Caller Call.Reply) : real.chance B ≤ (Keyed.early may fun _ => unif Opener).chance (caller B) := by
  rw [real, box_whole (fun | .inl _ | .inr _ => rfl) tabReal, Keyed.early, box_whole key_law tabKey]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => ind_le_one _) ?_
  rw [mean_pair, mean_pair]
  refine mean_mono _ fun G _ => ?_
  simp only [real_at, mean_pair]
  have u := under_run G (B ()) (.start, fun _ => none) 0 ⟨fun _ => by simp [Record.start], fun _ _ c => nomatch c⟩
  rw [Under, show Meets (.start, fun _ => none) 0 = fun _ => True from funext fun g => eq_true ⟨nofun, nofun⟩] at u
  refine (mean_le_of_mass u).trans (le_mean _ fun o _ => mean_mono _ fun nm _ => le_of_eq ?_)
  · refine Eq.trans ?_ (val_caller _ B ()).symm
    refine (val_still (ans G nm) mid (fun b m => endR b m.1) ..).symm.trans ?_
    congr 2; funext x u; cases x <;> rfl
theorem late_le (B : Caller Call.Reply) : (Keyed.late may fun _ => unif Opener).chance (caller B) ≤ late.chance B := by
  have e : (Keyed.late (N := Key) may fun _ => unif Opener) = Hop.box (Keyed.Cell.law fun _ => unif Opener) [] (keyHost (fun _ => Opener) may)
      fun _ => True := by
    unfold Keyed.late; congr
  rw [e, box_whole key_law tabKey, late, box_whole (fun _ => rfl) tabLate]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => ind_le_one _) ?_
  rw [mean_pair, mean_pair]
  refine mean_mono _ fun G _ => ?_
  rw [mean_pair, mean_comm]
  refine mean_le _ fun nm _ => le_of_eq_of_le (congrArg _ (funext fun o => val_caller _ B [])) ?_
  refine (late_run (G := G) (nm := nm) (B ()) (.start, fun _ => none) [] .start 0 0 ⟨⟨fun _ => by simp [Record.start], fun _ _ c => nomatch c⟩,
    rfl, rfl, fun _ _ => rfl, nofun, fun _ _ => by simp [State.start], fun _ _ c => nomatch c⟩).trans_eq ?_
  refine congrArg _ (funext fun o => ?_)
  show val _ endT _ _ = _
  congr 1; funext b s; exact ind_congr (and_iff_left trivial).symm

/-! ## Counts -/
abbrev asks : Keyed.Call Key may → Bool := (· matches .ask ..)
theorem calls_edge (e m) : Law.Calls asks (midEdge e m) 0 := by
  unfold midEdge
  cases m.2 e with
  | some u => trivial
  | none => simp only [Option.elim]; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, fun _ _ => trivial]
theorem calls_edges (e) (l : List Party) : ∀ m, Law.Calls asks (midEdges e l m) 0 := by
  induction l with
  | nil => exact fun _ => trivial
  | cons j l ih => exact fun m => calls_add (n := 0) (calls_edge ..) fun r => calls_add (n := 0) (m := 0) (ih r.2) fun _ => calls_pure _
theorem calls_mid (x m) : Law.Calls asks (mid x m) ((Call.isAsk x).toNat + 56 * (Call.isSend x).toNat) := by
  cases x with
  | ask => exact ⟨le_rfl, fun _ => trivial⟩
  | edge => exact calls_edge ..
  | free => trivial
  | send d i P I r =>
    refine calls_le (m := 0) (calls_each (n := 1) fun a => ?_) (fun _ => calls_add (n := 0) (m := 0) (calls_edges ..) fun _ => trivial) le_rfl
    unfold midMask
    split_ifs; exacts [⟨Nat.zero_le _, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, trivial]
theorem calls_served (p : Prog Call Call.Reply Bool) : ∀ n k m, Law.Calls Call.isAsk p n → Law.Calls Call.isSend p k →
    Law.Calls asks (p.serve mid m) (n + 56 * k) := by
  induction p with
  | ret a => exact fun _ _ _ _ _ => trivial
  | draw q f ih => exact fun n k m a b y hy => ih y n k m (a y hy) (b y hy)
  | ask x f ih =>
    intro n k m a b
    exact calls_le (p := mid x m) (calls_mid x m) (fun r => ih r.1 _ _ r.2 (a.2 _) (b.2 _)) (by have := a.1; have := b.1; omega)
theorem bound : Bound := fun B n k a b => by
  have h := keysApart Key Handle Rest (fun _ => Opener) may (fun _ => unif Opener) (caller B) (.counted (n + 56 * k))
    (fun _ _ _ u v => u.trans v.symm)
    ((meets _ _ _ _ _).1 _ _ fun _ => by
      convert calls_add (m := 0) (f := fun r => pure (r.1 && !r.2.1.bad)) (calls_served (B ()) n k (.start, fun _ => none) a b)
        fun _ => trivial using 1
      exacts [funext fun x => by cases x <;> rfl, rfl])
  have c : (Fintype.card Key : ℝ) = 2 ^ 256 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
  simp only [Near, Gains.counted, add_zero, c, Nat.cast_one, one_mul, Nat.cast_zero, mul_one_div] at h
  have l := chance_nonneg (Keyed.late may fun _ => unif Opener) (caller B)
  have e := early_le B; have e' := late_le B
  have p : (0 : ℝ) ≤ (n + 56 * k : ℕ) / 2 ^ 256 := div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  rw [Real.sqrt_le_sqrt_iff (add_nonneg l p), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
  exact e.trans (h.trans (add_le_add_left e' _))
end Graupel.Falls.Gate

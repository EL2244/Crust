import Graupel.Flat.Proof.Table.Blocks
import Graupel.Flat.Proof.Table.Rows
import Common.OracleGames.Proof.Move
/-! # Flat Graupel: blocks become fresh, at the price of the generator and of points that were read early -/
noncomputable section
namespace Graupel.Flat.Signer.Routes
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Caps)
open scoped ENNReal
variable {Q Z Z' α σ τ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}

/-- A simulation with a count of the caller's marked calls, and a potential for what it loses. -/
theorem val_near {o : Q → Bool} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞}
    {fin' : α → τ → ℝ≥0∞} (Rel : ℕ → σ → τ → Prop) (Φ : σ → ℝ≥0∞) (one : ∀ a s, fin a s ≤ 1)
    (last : ∀ m a s t, Rel m s t → fin a s ≤ fin' a t)
    (step : ∀ m x s t F F', (o x).toNat ≤ m → Rel m s t → (∀ r, F r ≤ 1) →
      (∀ r s' t', Rel (m - (o x).toNat) s' t' → F (r, s') ≤ F' (r, t') + Φ s') → mean (h x s) F ≤ mean (h' x t) F' + Φ s)
    (p : Prog Q R α) : ∀ m s t, Law.Calls o p m → Rel m s t → val h fin p s ≤ val h' fin' p t + Φ s := by
  induction p with
  | ret a => intro m s t _ e; rw [val_ret, val_ret]; exact (last m a s t e).trans le_self_add
  | draw q k ih =>
    intro m s t c e; rw [val_draw, val_draw]
    exact (mean_mono _ fun b hb => ih b m s t (c b hb) e).trans (mean_add_const ..).le
  | ask x k ih =>
    intro m s t c e; rw [val_ask, val_ask]
    exact step m x s t _ _ c.1 e (fun _ => mean_le_one _ fun _ => one ..) fun r s' t' e' => ih r _ s' t' (c.2 r) e'
variable (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z))
theorem lazyT_left (p : Prog Z V α) (T : Tab V) (U : Tab V') : lazyT (laws ν ν') (p.via fun z => call (Sum.inl z)) (join T U) =
    (lazyT ν p T).map fun r => (r.1, join r.2 U) := by
  induction p generalizing T with
  | ret a => rw [lazyT_ret, PMF.pure_map]; rfl
  | draw q k ih => exact (congrArg q.bind (funext fun b => ih b T)).trans (PMF.map_bind ..).symm
  | ask z k ih =>
    cases h : T z with
    | some v => rw [lazyT_ask_some k h, ← ih]; exact lazyT_ask_some (z := Sum.inl z) (T := join T U) _ h
    | none =>
      rw [lazyT_ask_none k h, PMF.map_bind]
      exact (lazyT_ask_none (z := Sum.inl z) (T := join T U) _ h).trans (congrArg (ν z).bind (funext fun v =>
        (congrArg _ (join_left ..).symm).trans (ih v _)))
theorem lazyT_right (p : Prog Z' V' α) (T : Tab V) (U : Tab V') : lazyT (laws ν ν') (p.via fun z => call (Sum.inr z)) (join T U) =
    (lazyT ν' p U).map fun r => (r.1, join T r.2) := by
  induction p generalizing U with
  | ret a => rw [lazyT_ret, PMF.pure_map]; rfl
  | draw q k ih => exact (congrArg q.bind (funext fun b => ih b U)).trans (PMF.map_bind ..).symm
  | ask z k ih =>
    cases h : U z with
    | some v => rw [lazyT_ask_some k h, ← ih]; exact lazyT_ask_some (z := Sum.inr z) (T := join T U) _ h
    | none =>
      rw [lazyT_ask_none k h, PMF.map_bind]
      exact (lazyT_ask_none (z := Sum.inr z) (T := join T U) _ h).trans (congrArg (ν' z).bind (funext fun v =>
        (congrArg _ (join_right ..).symm).trans (ih v _)))

variable (C : Caps) (n : ℕ)
/-- The table on the left holds the written values over the table on the right, and it is small. -/
def Beside (m : ℕ) (s : State × Tab Mid.Ans) (s' : ((Holder × GeneratorSeed) × Tries Named Try × Marks) × Tab Mid.Ans) : Prop :=
  ∃ k t T M U, s = ((k, t, ()), join T (merge M U)) ∧ s' = ((k, t, M), join T U) ∧
    Tab.size (merge M U) + m ≤ (n + 3 * t.blocks.length : ℕ)
/-- The price of the blocks that may still come. -/
def owed (s : State × Tab Mid.Ans) : ℝ≥0∞ := (C.blocks - s.1.2.1.blocks.length : ℕ) * (2 * ((n + 3 * C.blocks : ℕ) / 2 ^ 384))
theorem core_near (B : Given → Prog (Call Mid Batch) MidReply Output) (few : Few B n) :
    (core C).chance B ≤ (hybrid C true).chance B + (C.blocks * (2 * ((n + 3 * C.blocks : ℕ) / 2 ^ 384)) : ℝ≥0∞).toReal := by
  rw [core, hybrid, chance_on, chance_on]
  refine toReal_le_add (PMF.apply_ne_top _ _) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top
    ENNReal.ofNat_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (pow_ne_zero _ two_ne_zero)))) ?_
  simp only [play, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, lazy_sample, Hop.avg_eq_mean, ← mean_add_const]
  refine mean_mono _ fun k _ => mean_mono _ fun K _ => ?_
  rw [lazy_run _ (hosting C (coring C) (·.1.pk)) fun o s => (coring C s.1).forges s.1.1.pk o s.2,
    lazy_run _ (hosting C (mixing C true) (·.1.pk)) fun o s => (mixing C true s.1).forges s.1.1.pk o s.2]
  refine val_near (Beside n) (owed C n) (fun _ _ => PMF.coe_le_one ..) ?_ ?_
    _ n _ _ (few _) ⟨(k, K), .start, fun _ => none, fun _ => none, fun _ => none, ?_, ?_, ?_⟩
  · rintro m o _ _ ⟨k, t, T, M, U, rfl, rfl, -⟩
    simp only [coring, mixing, real_forges, lazy_eq_map]
    rw [Mid.dist, lazyT_left, lazyT_left, PMF.map_comp, PMF.map_comp]
    rfl
  · rintro m x _ _ F F' le ⟨k, t, T, M, U, rfl, rfl, size⟩ one near
    have less : Tab.size (merge M U) + (m - x.isOra.toNat : ℕ) ≤ (n + 3 * t.blocks.length : ℕ) :=
      (add_le_add_right (Nat.cast_le.2 (Nat.sub_le ..)) _).trans size
    simp only [hosting, mean_map, lazyT_map]
    rcases x with (z | z) | x | u
    · refine (congrArg (mean · _) ((lazyT_map ..).trans (congrArg _ ((lazyT_map ..).trans (congrArg _
        (lazyT_left Inner.dist Label.dist (call z) T _)))))).trans_le (le_trans ?_ (add_le_add_left (congrArg (mean · _)
        ((lazyT_map ..).trans (congrArg _ ((lazyT_map ..).trans (congrArg _
        (lazyT_left Inner.dist Label.dist (call z) T U)))))).ge _))
      simp only [mean_map, ← mean_add_const]
      exact mean_mono _ fun r _ => near _ _ _ ⟨k, t, r.2, M, U, rfl, rfl, less⟩
    · simp only [coring, mixing, real, Code.serve, marks, Marks.read, lazyT_map, mean_map]
      cases hM : M z with
      | some v =>
        refine (congrArg (mean · _) (lazyT_ask_some (z := Sum.inr z) (v := v) _ (by simp [join, merge, hM]))).trans_le ?_
        simp only [Option.elim, lazyT_ret, lazyT_pure, mean_pure]
        exact near _ _ _ ⟨k, t, T, M, U, rfl, rfl, less⟩
      | none =>
        simp only [Option.elim, call]
        cases hU : U z with
        | some v =>
          rw [lazyT_ask_some (z := Sum.inr z) (v := v) _ (by simp [join, merge, hM, hU]),
            lazyT_ask_some (z := Sum.inr z) (T := join T U) (v := v) _ (by simp [join, hU])]
          simp only [lazyT_ret, mean_pure]
          exact near _ _ _ ⟨k, t, T, M, U, rfl, rfl, less⟩
        | none =>
          rw [lazyT_ask_none (z := Sum.inr z) _ (by simp [join, merge, hM, hU]),
            lazyT_ask_none (z := Sum.inr z) (T := join T U) _ hU]
          simp only [lazyT_ret, mean_pure, mean_bind, ← mean_add_const]
          refine mean_mono _ fun v _ => near _ _ _ ⟨k, t, T, M, update U z (some v), ?_, ?_, ?_⟩
          · rw [update_merge U hM, join_right]
          · rw [join_right]
          · rw [update_merge U hM]
            refine (add_le_add_left (Tab.size_update_le ..) _).trans (le_trans (le_of_eq ?_) size)
            rw [add_assoc, ← Nat.cast_one (R := ℕ∞), ← Nat.cast_add]
            exact congrArg (fun j : ℕ => Tab.size (merge M U) + j) (Nat.add_sub_cancel' le)
    · have e : batch C (fun z => call (R := Mid.Ans) (Sum.inr z)) k.2 x t.blocks.length () =
          (batch C call k.2 x t.blocks.length ()).via fun z => call (Sum.inr z) := by
        simp only [via_batch, via_call]
      simp only [coring, mixing, real, Code.serve, lazyT_map, mean_map, e]
      rw [Mid.dist, lazyT_right, mean_map]
      simp only [sample, lazyT_draw, lazyT_ret, mean_bind, mean_pure, mixed]
      split_ifs with room; swap
      · rw [batch, if_neg room, lazyT_pure, mean_pure, mean_pure]
        exact near _ _ _ ⟨k, t, T, M, U, rfl, rfl, less⟩
      refine (batch_near C k.2 x room (n + 3 * C.blocks) _ ((add_le_add_left (le_self_add.trans size) _).trans
        (by rw [← Nat.cast_add]; exact Nat.cast_le.2 (by omega))) _ fun _ => one _).trans ?_
      have split : owed C n ((k, t, ()), join T (merge M U)) = (C.blocks - (t.blocks.length + (x.extra + 1)) : ℕ) *
          (2 * ((n + 3 * C.blocks : ℕ) / 2 ^ 384)) + (x.extra + 1 : ℕ) * (2 * ((n + 3 * C.blocks : ℕ) / 2 ^ 384)) := by
        rw [owed, ← add_mul, ← Nat.cast_add]
        exact congrArg (fun j : ℕ => (j : ℝ≥0∞) * _) (by dsimp only; omega)
      rw [split, ← add_assoc]
      refine add_le_add_left ?_ _
      simp only [rewritten, mean_bind, mean_map, ← mean_add_const]
      refine mean_mono _ fun ids _ => mean_mono _ fun d _ => mean_mono _ fun r _ => (near _ _ _
        ⟨k, { t with blocks := t.blocks ++ List.ofFn fun b => (ids (number x b), (r b).2) }, T, painted d.2 (number x)
          (fun b => (ids (number x b), (r b).1)) (update M (spot x d.1) (some d.2)), U, ?_, rfl, ?_⟩).trans ?_
      · rw [merge_painted, merge_update]
      · rw [merge_painted, merge_update]
        refine (add_le_add_left ((size_painted ..).trans (add_le_add_left (Tab.size_update_le ..) _)) _).trans ?_
        rw [add_right_comm, add_right_comm (Tab.size _)]
        refine (add_le_add_left (add_le_add_left less _) _).trans ?_
        rw [← Nat.cast_one (R := ℕ∞), ← Nat.cast_add, ← Nat.cast_add]
        refine Nat.cast_le.2 ?_
        simp only [List.length_append, List.length_ofFn]; omega
      · simp only [owed, List.length_append, List.length_ofFn, le_refl]
    · simp only [coring, mixing, real_use, lazyT_map, mean_map]
      rw [Mid.dist, lazyT_left, lazyT_left]
      simp only [mean_map, ← mean_add_const]
      exact mean_mono _ fun r _ => near _ _ _ ⟨k, _, r.2, M, U, rfl, rfl, less⟩
  · exact congrArg _ (funext fun | .inl _ | .inr _ => rfl)
  · exact congrArg _ (funext fun | .inl _ | .inr _ => rfl)
  · simp [Tab.size, Tab.dom, merge, Tries.start]
set_option exponentiation.threshold 400 in
theorem _root_.Graupel.Flat.Signer.blocks : Signer.Blocks := fun C B n sized few => by
  have near := core_near C n B few
  have cap : (C.blocks : ℝ) ≤ 2 ^ 64 := by exact_mod_cast sized.blocks
  have small : (C.blocks * (2 * ((n + 3 * C.blocks : ℕ) / 2 ^ 384)) : ℝ≥0∞).toReal ≤ (n + 2 ^ 67) / 2 ^ 319 := by
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
    push_cast
    calc _ ≤ (2 : ℝ) ^ 64 * (2 * ((n + 2 ^ 67) / 2 ^ 384)) := by gcongr; linarith
      _ = _ := by ring
  rw [advantage, ← blocks_eq C B sized.blocks, ← blocks_eq C B sized.blocks, ← top_eq]
  linarith [le_abs_self ((hybrid C true).chance B - (hybrid C false).chance B)]
end Graupel.Flat.Signer.Routes

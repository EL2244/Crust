import RobustTables.Proof.Luck.Base
import Common.OracleGames.Proof.WholeTop

/-! # Tables that are fixed on one part and drawn as read on the other -/
noncomputable section
namespace RobustTables.Luck
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open scoped ENNReal

section General
variable {Z α β σ : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (P : Z → Prop) (g : (z : Z) → V z)
/-- A bound for each whole table gives a bound for tables drawn as they are read. -/
theorem lazy_le_of_fixed [∀ z, Countable (V z)] (c : Prog Z V α) (c' : Prog Z V β) (F : α → ℝ≥0∞) (F' : β → ℝ≥0∞)
    (h : ∀ g, mean (fixed g c) F ≤ mean (fixed g c') F') : mean (lazy ν c fun _ => none) F ≤ mean (lazy ν c' fun _ => none) F' := by
  let _ : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have _ : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  unfold mean at *
  rw [Common.drawn _ _ _ ν c F, Common.drawn _ _ _ ν c' F']
  exact MeasureTheory.lintegral_mono h
/-- The same for a sum. -/
theorem lazy_le_sum_of_fixed [∀ z, Countable (V z)] {ι : Type} (I : Finset ι) (c : Prog Z V α) (c' : ι → Prog Z V β) (F : α → ℝ≥0∞) (F' : β → ℝ≥0∞)
    (h : ∀ g, mean (fixed g c) F ≤ ∑ i ∈ I, mean (fixed g (c' i)) F') :
    mean (lazy ν c fun _ => none) F ≤ ∑ i ∈ I, mean (lazy ν (c' i) fun _ => none) F' := by
  let _ : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have _ : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  unfold mean at *
  rw [Common.drawn _ _ _ ν c F, sum_congr rfl fun i _ => Common.drawn _ _ _ ν (c' i) F']
  exact (MeasureTheory.lintegral_mono h).trans (MeasureTheory.lintegral_finset_sum I fun i _ => measurable_fixed (c' i) F').le
/-- The host that passes the calls on `P` on, and keeps a table for the others. -/
def passes (z : Z) (T : Tab V) : Prog Z V (V z × Tab V) := if P z then (·, T) <$> call z else match T z with
  | some v => pure (v, T)
  | none => (fun v => (v, update T z (some v))) <$> sample (ν z)
theorem fixed_passes (c : Prog Z V α) (T : Tab V) : fixed g (c.serve (passes ν P) T) = lawWith (mixed ν P g) c T := by
  rw [fixed_serve]; congr 1; funext z T
  unfold passes mixed; split
  · rfl
  · cases e : T z with
    | none => rw [ro_none ν e]; rfl
    | some v => rw [ro_some ν e]; rfl
theorem lazy_passes (c : Prog Z V α) (T U : Tab V) :
    lazy ν (Prod.fst <$> c.serve (passes ν P) T) U = lazy ν c fun z => if P z then U z else T z := by
  induction c generalizing T U with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b T U)
  | ask x k ih =>
    by_cases h : P x
    · have : Prod.fst <$> (Prog.ask x k).serve (passes ν P) T = .ask x fun r => Prod.fst <$> (k r).serve (passes ν P) T := by
        simp only [Prog.serve, passes, if_pos h]; rfl
      rw [this]; simp only [lazy, if_pos h, ih]
      cases U x with
      | some v => rfl
      | none =>
        refine congrArg (ν x).bind (funext fun v => congrArg _ (funext fun z => ?_))
        by_cases e : z = x
        · subst e; simp [h]
        · simp [update_of_ne e]
    · simp only [lazy, if_neg h]
      cases e : T x with
      | some v =>
        have : Prod.fst <$> (Prog.ask x k).serve (passes ν P) T = Prod.fst <$> (k v).serve (passes ν P) T := by
          simp only [Prog.serve, passes, if_neg h, e]; rfl
        rw [this, ih]
      | none =>
        have : Prod.fst <$> (Prog.ask x k).serve (passes ν P) T =
            .draw (ν x) fun v => Prod.fst <$> (k v).serve (passes ν P) (update T x (some v)) := by
          simp only [Prog.serve, passes, if_neg h, e]; rfl
        rw [this]; simp only [lazy, ih]
        refine congrArg _ (funext fun v => congrArg _ (funext fun z => ?_))
        by_cases e : z = x
        · subst e; simp [h]
        · simp [update_of_ne e]
theorem lazy_map (f : α → β) (c : Prog Z V α) (T : Tab V) : lazy ν (f <$> c) T = (lazy ν c T).map f := by
  induction c generalizing T with
  | ret a => exact (PMF.pure_map f a).symm
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b T)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    show lazy ν (.ask x fun r => f <$> k r) T = _
    simp only [lazy, ih]; split
    · rfl
    · rw [PMF.map_bind]
theorem lazy_le_of_mixed [∀ z, Countable (V z)] (c : Prog Z V α) (c' : Prog Z V β) (F : α → ℝ≥0∞) (F' : β → ℝ≥0∞)
    (h : ∀ g, mean (lawWith (mixed ν P g) c fun _ => none) (fun r => F r.1) ≤ mean (lawWith (mixed ν P g) c' fun _ => none) fun r => F' r.1) :
    mean (lazy ν c fun _ => none) F ≤ mean (lazy ν c' fun _ => none) F' := by
  have e {γ : Type} (c : Prog Z V γ) : (lazy ν c fun _ => none) = (lazy ν (c.serve (passes ν P) fun _ => none) fun _ => none).map Prod.fst := by
    rw [← lazy_map, lazy_passes]; simp
  rw [e c, e c', mean_map, mean_map]
  exact lazy_le_of_fixed ν _ _ _ _ fun g => by rw [fixed_passes, fixed_passes]; exact h g
/-- A bound for each choice of the fixed part. -/
theorem lazy_le_mixed [∀ z, Countable (V z)] (c : Prog Z V α) (F : α → ℝ≥0∞) {b : ℝ≥0∞}
    (h : ∀ g, mean (lawWith (mixed ν P g) c fun _ => none) (fun r => F r.1) ≤ b) : mean (lazy ν c fun _ => none) F ≤ b :=
  (lazy_le_of_mixed ν P c (pure ()) F (fun _ => b) fun g => (h g).trans (mean_const _ _).ge).trans (mean_const _ _).le
theorem mixed_fixed {z : Z} (h : P z) (T : Tab V) : mixed ν P g z T = .pure (g z, T) := if_pos h
theorem mixed_some {z : Z} (h : ¬ P z) {T : Tab V} {v : V z} (e : T z = some v) : mixed ν P g z T = .pure (v, T) :=
  (if_neg h).trans (ro_some ν e)
theorem mixed_none {z : Z} (h : ¬ P z) {T : Tab V} (e : T z = none) : mixed ν P g z T = (ν z).map fun v => (v, update T z (some v)) :=
  (if_neg h).trans (ro_none ν e)
variable {ν P g}
theorem Grown.refl (T : Tab V) : Grown T T := fun _ _ h => h
theorem Grown.trans {T T' T'' : Tab V} (h : Grown T T') (h' : Grown T' T'') : Grown T T'' := fun z v e => h' z v (h z v e)
theorem Grown.filled_le {T T' : Tab V} (h : Grown T T') (K : Z → Prop) : filled K T ≤ filled K T' :=
  Set.encard_le_encard fun z hz => ⟨hz.1, by obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 hz.2; rw [h z v e]; simp⟩
/-- One call changes its own cell alone, and only if this is empty and not fixed. -/
theorem mem_mixed {z : Z} {T : Tab V} {r : V z × Tab V} (hr : r ∈ (mixed ν P g z T).support) :
    (P z ∧ r = (g z, T)) ∨ (¬ P z ∧ r.2 z = some r.1 ∧ r.2 = update T z (some r.1) ∧ ∀ v, T z = some v → r = (v, T)) := by
  by_cases h : P z
  · rw [mixed_fixed ν P g h, PMF.mem_support_pure_iff] at hr; exact .inl ⟨h, hr⟩
  · have hr' : r ∈ (ro ν z T).support := by rwa [mixed, if_neg h] at hr
    refine .inr ⟨h, by rw [(mem_ro ν hr').1, update_self], (mem_ro ν hr').1, fun v e => ?_⟩
    rwa [mixed_some ν P g h e, PMF.mem_support_pure_iff] at hr
theorem grown_call {z : Z} {T : Tab V} {r : V z × Tab V} (hr : r ∈ (mixed ν P g z T).support) : Grown T r.2 := by
  rcases mem_mixed hr with ⟨-, rfl⟩ | ⟨-, -, e, h⟩
  · exact .refl T
  · intro y v hy
    by_cases a : y = z
    · subst a; rw [h v hy]; exact hy
    · rw [e, update_of_ne a]; exact hy
theorem call_of_ne {z y : Z} {T : Tab V} {r : V z × Tab V} (hr : r ∈ (mixed ν P g z T).support) (a : y ≠ z) : r.2 y = T y := by
  rcases mem_mixed hr with ⟨-, rfl⟩ | ⟨-, -, e, -⟩
  · rfl
  · rw [e, update_of_ne a]
theorem grown_mixed {c : Prog Z V α} {T : Tab V} {r : α × Tab V} (hr : r ∈ (lawWith (mixed ν P g) c T).support) : Grown T r.2 :=
  lawWith_inv (Inv := Grown T) (fun _ _ i _ hy => i.trans (grown_call hy)) c (.refl T) r hr
/-- A cell that is new in the table was called. -/
theorem new_mixed {K : Z → Prop} {c : Prog Z V α} (hc : Law.Calls (fun z => decide (K z)) c 0) {T : Tab V} {r : α × Tab V}
    (hr : r ∈ (lawWith (mixed ν P g) c T).support) : ∀ z, K z → r.2 z = T z := by
  obtain ⟨_, -, e⟩ := lawWith_inv_calls (Inv := fun m U => m = 0 ∧ ∀ z, K z → U z = T z) (fun x U m l i y hy => ⟨by omega, fun z hz => by
    have : ¬ K x := fun k => by simp [k, i.1] at l
    rw [call_of_ne hy fun a => this (a ▸ hz), i.2 z hz]⟩) hc ⟨rfl, fun _ _ => rfl⟩ r hr
  exact e
theorem filled_call (K : Z → Prop) {z : Z} {T : Tab V} {r : V z × Tab V} (hr : r ∈ (mixed ν P g z T).support) :
    filled K r.2 ≤ filled K T + ((decide (K z)).toNat : ℕ) := by
  by_cases k : K z
  · refine (Set.encard_le_encard (t := insert z {y | K y ∧ T y ≠ none}) fun y hy => ?_).trans (by simpa [k, filled] using Set.encard_insert_le _ z)
    by_cases a : y = z
    · exact .inl a
    · exact .inr ⟨hy.1, call_of_ne hr a ▸ hy.2⟩
  · refine (Set.encard_le_encard fun y hy => ?_).trans le_self_add
    exact ⟨hy.1, call_of_ne hr (fun a => k (a ▸ hy.1)) ▸ hy.2⟩
theorem filled_mixed {K : Z → Prop} {c : Prog Z V α} {n : ℕ} (hc : Law.Calls (fun z => decide (K z)) c n) {T : Tab V} {r : α × Tab V}
    (hr : r ∈ (lawWith (mixed ν P g) c T).support) : filled K r.2 ≤ filled K T + n := by
  simpa using lawWith_grows (μ := filled K) (k := 1) (fun x U y hy => by simpa using filled_call K hy) hc T r hr
/-- Each end is an end under fixed functions, which agree with any later table. -/
theorem mem_fixed_laid {c : Prog Z V α} {T T' : Tab V} {r : α × Tab V} (hr : r ∈ (lawWith (mixed ν P g) c T).support) (h : Grown r.2 T') :
    r.1 ∈ (fixed (laid P g T') c).support := by
  induction c generalizing T with
  | ret a => rw [mem_lawWith_pure.1 hr]; exact (PMF.mem_support_pure_iff _ _).2 rfl
  | draw l k ih => obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, ih b hr⟩
  | ask x k ih =>
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have e : laid P g T' x = y.1 := by
      rcases mem_mixed hy with ⟨a, rfl⟩ | ⟨a, b, -⟩
      · exact if_pos a
      · rw [laid, if_neg a, h _ _ (grown_mixed hr _ _ b)]; rfl
    show r.1 ∈ (fixed _ (k (laid P g T' x))).support
    rw [e]; exact ih y.1 hr
/-- A cell may be drawn before the run, for a test that ignores it. -/
theorem mixed_early (z₀ : Z) (hz : ¬ P z₀) (c : Prog Z V α) (T : Tab V) (h₀ : T z₀ = none) {φ : α × Tab V → ℝ≥0∞}
    (hφ : ∀ a T' (w : Option (V z₀)), φ (a, update T' z₀ w) = φ (a, T')) :
    mean (lawWith (mixed ν P g) c T) φ = mean (ν z₀) fun v => mean (lawWith (mixed ν P g) c (update T z₀ (some v))) φ := by
  induction c generalizing T with
  | ret a =>
    simp only [lawWith, mean_pure]
    rw [show (fun v => φ (a, update T z₀ (some v))) = fun _ => φ (a, T) from funext fun v => hφ a T _, mean_const]
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm]; exact congrArg _ (funext fun b => ih b T h₀)
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    by_cases hP : P x
    · simp only [mixed_fixed ν P g hP, mean_pure]; exact ih _ T h₀
    by_cases hx : x = z₀
    · subst hx
      rw [mixed_none ν P g hP h₀, mean_map]
      refine congrArg _ (funext fun v => ?_)
      rw [mixed_some ν P g hP (by simp : update T x (some v) x = some v), mean_pure]
    · have e : ∀ v : V z₀, update T z₀ (some v) x = T x := fun v => update_of_ne hx _ _
      rcases h : T x with _ | w
      · rw [mixed_none ν P g hP h, mean_map]
        simp only [fun v => mixed_none ν P g hP ((e v).trans h), mean_map]
        rw [mean_comm]
        refine congrArg _ (funext fun w => ?_)
        rw [ih w (update T x (some w)) (by rw [update_of_ne (Ne.symm hx)]; exact h₀)]
        refine congrArg _ (funext fun v => ?_)
        rw [update_comm (Ne.symm hx)]
      · rw [mixed_some ν P g hP h, mean_pure, ih w T h₀]
        refine congrArg _ (funext fun v => ?_)
        rw [mixed_some ν P g hP ((e v).trans h), mean_pure]
/-- Oracles whose values are sure are fixed functions. -/
theorem lazy_pure (g : (z : Z) → V z) (c : Prog Z V α) (T : Tab V) : lazy (fun z => .pure (g z)) c T = fixed (cover T g) c := by
  induction c generalizing T with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b T)
  | ask x k ih =>
    simp only [lazy, fixed]
    cases e : T x with
    | some v => simp only [ih, cover, e, Option.getD_some]
    | none => simp only [PMF.pure_bind, ih, ← cover_update e, update_eq_self]; simp only [cover, e, Option.getD_none]
/-- Private oracles beside random oracles are cells of one table. -/
theorem lazy_keeps {Z' : Type} {V' : Z' → Type} (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (μ : (z : Z ⊕ Z') → PMF (Two V V' z))
    (h : ∀ z, μ (.inl z) = ν z) (h' : ∀ z, μ (.inr z) = ν' z) (c : Prog (Z ⊕ Z') (Two V V') α) (T : Tab (Two V V')) :
    lazy ν (Prod.fst <$> c.serve (keeps ν') fun z => T (.inr z)) (fun z => T (.inl z)) = lazy μ c T := by
  induction c generalizing T with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b T)
  | ask x k ih =>
    have ne (x y : Z ⊕ Z') (v) (e : y ≠ x) : @update _ _ (fun _ _ => propDecidable _) T x v y = T y := @update_of_ne _ _ (fun _ _ => propDecidable _) _ _ e _ _
    rcases x with x | x
    · have : Prod.fst <$> (Prog.ask (.inl x) k).serve (keeps ν') (fun z => T (.inr z)) =
          .ask x fun r => Prod.fst <$> (k r).serve (keeps ν') fun z => T (.inr z) := rfl
      rw [this]; simp only [lazy]
      cases T (.inl x) with
      | some v => exact ih v T
      | none =>
        rw [h]; refine congrArg (ν x).bind (funext fun v => ?_)
        rw [← ih]; congr 1
        · congr 2; funext z; exact (ne _ _ _ (by simp)).symm
        · funext z; by_cases e : z = x
          · subst e; simp
          · rw [update_of_ne e, ne _ _ _ (by simpa using e)]
    · simp only [lazy]
      cases e : T (.inr x) with
      | some v =>
        have : Prod.fst <$> (Prog.ask (.inr x) k).serve (keeps ν') (fun z => T (.inr z)) = Prod.fst <$> (k v).serve (keeps ν') fun z => T (.inr z) := by
          simp only [Prog.serve, keeps, e]; rfl
        rw [this, ih]
      | none =>
        have : Prod.fst <$> (Prog.ask (.inr x) k).serve (keeps ν') (fun z => T (.inr z)) =
            .draw (ν' x) fun v => Prod.fst <$> (k v).serve (keeps ν') (update (fun z => T (.inr z)) x (some v)) := by
          simp only [Prog.serve, keeps, e]; rfl
        rw [this, h']; refine congrArg (ν' x).bind (funext fun v => ?_)
        rw [← ih]; congr 1
        · beta_reduce; congr 2; funext z; by_cases e : z = x
          · subst e; simp
          · rw [update_of_ne e, ne _ _ _ (by simpa using e)]
        · funext z; exact (ne _ _ _ (by simp)).symm
theorem lazy_aside {Z' : Type} {V' : Z' → Type} (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (μ : (z : Z ⊕ Z') → PMF (Two V V' z))
    (h : ∀ z, μ (.inl z) = ν z) (h' : ∀ z, μ (.inr z) = ν' z) (c : Prog (Z ⊕ Z') (Two V V') α) :
    lazy ν (aside ν' c) (fun _ => none) = lazy μ c fun _ => none := lazy_keeps ν ν' μ h h' c fun _ => none
end General

section Counts
variable {Q α σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {o o' : Q → Bool}
/-- A potential with a price for each of two classes of calls. -/
theorem mean_le_two {Ψ : σ → ℝ≥0∞} {δ δ' : ℝ≥0∞} {Inv : σ → Prop} (hi : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2)
    (hh : ∀ x s, Inv s → mean (h x s) (fun r => Ψ r.2) ≤ Ψ s + (o x).toNat * δ + (o' x).toNat * δ')
    {c : Prog Q R α} {m m' : ℕ} (hc : Law.Calls o c m) (hc' : Law.Calls o' c m') {s : σ} (hs : Inv s) :
    mean (lawWith h c s) (fun r => Ψ r.2) ≤ Ψ s + m * δ + m' * δ' := by
  induction c generalizing s m m' with
  | ret a => exact (mean_pure _ _).le.trans (le_self_add.trans le_self_add)
  | draw l k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b hb => ih b (hc b hb) (hc' b hb) hs)
  | ask x k ih =>
    calc _ = mean (h x s) fun r => mean (lawWith h (k r.1) r.2) fun r => Ψ r.2 := mean_bind _ _ _
      _ ≤ mean (h x s) fun r => Ψ r.2 + ((m - (o x).toNat : ℕ) * δ + (m' - (o' x).toNat : ℕ) * δ') :=
        mean_mono _ fun r hr => (ih r.1 (hc.2 _) (hc'.2 _) (hi x s hs r hr)).trans (add_assoc ..).le
      _ ≤ Ψ s + (o x).toNat * δ + (o' x).toNat * δ' + ((m - (o x).toNat : ℕ) * δ + (m' - (o' x).toNat : ℕ) * δ') := by
        rw [mean_add_const]; gcongr; exact hh x s hs
      _ = Ψ s + (((o x).toNat + (m - (o x).toNat) : ℕ)) * δ + (((o' x).toNat + (m' - (o' x).toNat) : ℕ)) * δ' := by push_cast; ring
      _ = _ := by rw [Nat.add_sub_cancel' hc.1, Nat.add_sub_cancel' hc'.1]
theorem grows_two {μ : σ → ℕ∞} {k k' : ℕ} (hh : ∀ x s, ∀ r ∈ (h x s).support, μ r.2 ≤ μ s + (k * (o x).toNat + k' * (o' x).toNat : ℕ))
    {c : Prog Q R α} {m m' : ℕ} (hc : Law.Calls o c m) (hc' : Law.Calls o' c m') (s : σ) :
    ∀ r ∈ (lawWith h c s).support, μ r.2 ≤ μ s + (k * m + k' * m' : ℕ) := by
  induction c generalizing s m m' with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact le_self_add
  | draw l f ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hc b hb) (hc' b hb) s r hr
  | ask x f ih =>
    intro r hr; obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    refine (ih y.1 (hc.2 _) (hc'.2 _) y.2 r hr).trans ((add_le_add (hh x s y hy) le_rfl).trans (le_of_eq ?_))
    rw [add_assoc, ← Nat.cast_add, add_add_add_comm, ← Nat.mul_add, ← Nat.mul_add, Nat.add_sub_cancel' hc.1, Nat.add_sub_cancel' hc'.1]
/-- A potential under an invariant. -/
theorem mean_le_inv {Ψ : σ → ℝ≥0∞} {Inv : σ → Prop} (hi : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2)
    (hh : ∀ x s, Inv s → mean (h x s) (fun r => Ψ r.2) ≤ Ψ s) (c : Prog Q R α) {s : σ} (hs : Inv s) :
    mean (lawWith h c s) (fun r => Ψ r.2) ≤ Ψ s := by
  induction c generalizing s with
  | ret a => exact (mean_pure _ _).le
  | draw l k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b _ => ih b hs)
  | ask x k ih => exact (mean_bind _ _ _).le.trans ((mean_mono _ fun r hr => ih r.1 (hi x s hs r hr)).trans (hh x s hs))
/-- The ends of a run under two hosts. -/
theorem mem_under {Q' τ : Type} {R' : Q' → Type} {g : (y : Q') → τ → PMF (R' y × τ)} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {c : Prog Q R α} {s : σ} {t : τ}
    {r : α × σ × τ} : r ∈ (lawWith (under g k) c (s, t)).support ↔ ((r.1, r.2.1), r.2.2) ∈ (lawWith g (c.serve k s) t).support := by
  rw [lawWith_serve, PMF.mem_support_map_iff]
  exact ⟨fun h => ⟨r, h, rfl⟩, fun ⟨y, h, e⟩ => by
    obtain ⟨a, b, c⟩ := y; obtain ⟨a', b', c'⟩ := r; simp only [Prod.mk.injEq] at e; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e; exact h⟩
end Counts

variable {p : Profile} {X : Firm p} {α : Type}
instance countable_val (z : Cell X) : Countable z.Val := by
  rcases z with ((z | z) | z | z) | z | z
  · infer_instance
  · rcases z with (_ | _) | (_ | _ | _) | _ | _ <;> infer_instance
  · rcases z with _ | _ | _ | (_ | _ | _) <;> infer_instance
  · infer_instance
  · cases z <;> infer_instance
  · infer_instance
/-- A run with a fixed function for `H` is a run on one table. -/
theorem flat (H : Bytes → Out) (ν : Shares → PMF Pair) (c : X.Whole α) :
    fixed (V := fun _ => Out) H (closed ν c) = lazy (cellLaw H ν) c fun _ => none := by
  rw [← lazy_aside (fun z => cellLaw H ν (.inl z)) (Ahead.law ν) _ (fun _ => rfl) fun _ => rfl,
    ← lazy_aside (fun z => cellLaw (X := X) H ν (.inl (.inl z))) After.law _ (fun _ => rfl) fun _ => rfl,
    ← lazy_aside (fun z => .pure (H z)) Table.law _ (fun _ => rfl) fun _ => rfl, lazy_pure]
  rfl
variable (C C' : Finset p.Party) (Q : ℕ) (key : Key) (h : Host X)
/-- Runs of players and of the coordinator, as runs on the table. -/
theorem mean_onMove (A : X.Player α) (s : X.State) (T : Tabs X) (φ : α × X.State × Tabs X → ℝ≥0∞) :
    mean (lawWith (onMove C C' Q key h) A (s, T)) φ = mean (lawWith h (A.serve (host C C' Q key) s) T) fun r => φ (r.1.1, r.1.2, r.2) :=
  (mean_lawWith_serve h _ A s T fun r => φ (r.1.1, r.1.2, r.2)).symm
theorem mem_onMove {A : X.Player α} {s : X.State} {T : Tabs X} {r : α × X.State × Tabs X} :
    r ∈ (lawWith (onMove C C' Q key h) A (s, T)).support ↔ ((r.1, r.2.1), r.2.2) ∈ (lawWith h (A.serve (host C C' Q key) s) T).support :=
  mem_under
theorem mean_onOrder (Z : X.Cheats) (c : X.Office α) (N : X.Net Z.σ) (u : X.State × Tabs X) (φ : α × X.Net Z.σ × X.State × Tabs X → ℝ≥0∞) :
    mean (lawWith (onOrder C C' Q key Z h) c (N, u)) φ = mean (lawWith (onMove C C' Q key h) (c.serve (network C Z) N) u) fun r => φ (r.1.1, r.1.2, r.2) :=
  (mean_lawWith_serve _ _ c N u fun r => φ (r.1.1, r.1.2, r.2)).symm
theorem mem_onOrder {Z : X.Cheats} {c : X.Office α} {N : X.Net Z.σ} {u : X.State × Tabs X} {r : α × X.Net Z.σ × X.State × Tabs X} :
    r ∈ (lawWith (onOrder C C' Q key Z h) c (N, u)).support ↔ ((r.1, r.2.1), r.2.2) ∈ (lawWith (onMove C C' Q key h) (c.serve (network C Z) N) u).support :=
  mem_under
/-- A move on a table that is partly fixed is a move under fixed functions. -/
theorem moves_of_mem {ν : (z : Cell X) → PMF z.Val} {P : Cell X → Prop} {g : X.Fixed} {x : Bytes ⊕ X.Move} {s : X.State} {T T' : Tabs X} {r}
    (hr : r ∈ (onMove C C' Q key (mixed ν P g) x (s, T)).support) (h : Grown r.2.2 T') : Moves C C' Q key (laid P g T') x s r.1 r.2.1 := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact mem_fixed_laid hy h

end RobustTables.Luck

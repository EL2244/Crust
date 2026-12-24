import Graupel.Proof.BindSlot
import Graupel.Proof.HeadPoly
import Graupel.Proof.RangeWitBase
import Graupel.Proof.RowsField
import Graupel.Proof.Top.KeyWorld
import Graupel.Proof.TwoSignCoreEarly
import Graupel.Proof.TwoSignLabelAll
import Graupel.Proof.TwoSignLockNine
import Graupel.Proof.TwoSignLockTen
import Graupel.Proof.TwoSignSetCount
import Graupel.Proof.TwoSignTableAll
import Graupel.Proof.TwoSignTopShape
import Graupel.Proof.TwoUpFit
import Graupel.Proof.TwoWholeWidePlan
open Common.Hop
/-! # Graupel: lower bounds on programs whose oracles are drawn as they are read

A call at a point that the table does not hold yet gets a fresh draw. The lemmas below follow a program stage by stage:
a stage of calls at new and different points gives independent draws, a stage whose answers do not matter leaves every
other point of the table as it was, and a bound that holds on each path holds for the whole. -/
noncomputable section
namespace Graupel.Luck.Tie
open Classical Function Common
open Common (avg avg_pure avg_bind lazy lazyT lazy_bind lazyT_ret lazyT_draw lazyT_ask_some lazyT_ask_none lazy_ask_none)
open scoped ENNReal
variable {Z α β γ : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))

/-! ## Means -/
theorem avg_le_avg' {p : PMF α} {F F' : α → ℝ≥0∞} (h : ∀ a, F a ≤ F' a) : avg p F ≤ avg p F' :=
  ENNReal.tsum_le_tsum fun a => by gcongr; exact h a
theorem avg_const' (p : PMF α) (c : ℝ≥0∞) : avg p (fun _ => c) = c := by
  simp only [avg, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
theorem avg_add' (p : PMF α) (F F' : α → ℝ≥0∞) : avg p (fun a => F a + F' a) = avg p F + avg p F' := by
  simp only [avg, mul_add, ENNReal.tsum_add]
theorem avg_add_const (p : PMF α) (F : α → ℝ≥0∞) (c : ℝ≥0∞) : avg p (fun a => F a + c) = avg p F + c := by
  rw [avg_add', avg_const']
theorem avg_map' (p : PMF α) (f : α → β) (φ : β → ℝ≥0∞) : avg (p.map f) φ = avg p fun a => φ (f a) := by
  rw [PMF.map, avg_bind]; exact tsum_congr fun a => by rw [Function.comp_apply, avg_pure]
theorem avg_bind'' (p : PMF α) (f : α → PMF β) (φ : β → ℝ≥0∞) : avg (p.bind f) φ = avg p fun a => avg (f a) φ :=
  avg_bind ..
theorem avg_le_one' (p : PMF α) {F : α → ℝ≥0∞} (h : ∀ a, F a ≤ 1) : avg p F ≤ 1 :=
  (avg_le_avg' h).trans_eq (avg_const' p 1)
theorem avg_comm' (p : PMF α) (q : PMF β) (F : α → β → ℝ≥0∞) :
    avg p (fun a => avg q (F a)) = avg q fun b => avg p fun a => F a b := by
  simp only [avg, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => by ring
theorem avg_sum' {ι : Type} (s : Finset ι) (p : PMF α) (F : ι → α → ℝ≥0∞) :
    avg p (fun a => ∑ i ∈ s, F i a) = ∑ i ∈ s, avg p (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [avg]
  | insert i s hi ih => simp only [Finset.sum_insert hi, avg_add', ih]
/-- A value Y that holds where P holds is at most the mean plus the chance that P fails. -/
theorem le_avg_ite (p : PMF α) (P : α → Prop) {Y : ℝ≥0∞} (hY : Y ≤ 1) :
    Y ≤ avg p (fun a => if P a then Y else 0) + avg p fun a => if P a then 0 else 1 := by
  rw [← avg_add']
  refine le_of_eq_of_le (avg_const' p Y).symm (avg_le_avg' fun a => ?_)
  split_ifs <;> simp [hY]
theorem avg_each_succ (d : PMF β) (n : ℕ) (φ : (Fin (n + 1) → β) → ℝ≥0∞) :
    avg (each (n + 1) fun _ => d) φ = avg d fun a => avg (each n fun _ => d) fun w => φ (Fin.cons a w) := by
  show avg (d.bind fun a => (each n fun _ => d).bind fun w => PMF.pure (Fin.cons a w)) φ = _
  simp only [avg_bind'', avg_pure]

/-! ## Collisions among independent draws -/
/-- Among n independent draws from d, two agree under f with chance at most n ^ 2 ε, when each value of f has chance at
most ε. -/
theorem birthday (d : PMF β) (f : β → γ) (ε : ℝ≥0∞) (hε : ∀ c, avg d (fun a => if f a = c then 1 else 0) ≤ ε) (n : ℕ) :
    avg (each n fun _ => d) (fun v => if Injective (f ∘ v) then 0 else 1) ≤ n ^ 2 * ε := by
  induction n with
  | zero =>
    refine le_of_eq_of_le (?_) zero_le
    show avg (PMF.pure Fin.elim0) _ = 0
    rw [avg_pure, if_pos]; intro a; exact a.elim0
  | succ n ih =>
    rw [avg_each_succ]
    have split (a : β) (w : Fin n → β) : (if Injective (f ∘ (Fin.cons a w : Fin (n + 1) → β)) then (0 : ℝ≥0∞) else 1) ≤
        (if Injective (f ∘ w) then 0 else 1) + ∑ i : Fin n, if f a = f (w i) then 1 else 0 := by
      by_cases h : Injective (f ∘ (Fin.cons a w : Fin (n + 1) → β))
      · rw [if_pos h]; exact zero_le
      rw [if_neg h]
      by_cases hw : Injective (f ∘ w)
      · rw [if_pos hw, zero_add]
        obtain ⟨i, j, e, ne⟩ : ∃ i j, (f ∘ (Fin.cons a w : Fin (n + 1) → β)) i = (f ∘ (Fin.cons a w : Fin (n + 1) → β)) j ∧ i ≠ j := by
          by_contra no; push_neg at no; exact h fun i j e => no i j e
        have one : ∃ k : Fin n, f a = f (w k) := by
          induction i using Fin.cases with
          | zero =>
            induction j using Fin.cases with
            | zero => exact absurd rfl ne
            | succ j => exact ⟨j, by simpa using e⟩
          | succ i =>
            induction j using Fin.cases with
            | zero => exact ⟨i, by simpa using e.symm⟩
            | succ j => exact absurd (congrArg Fin.succ (hw (by simpa using e))) ne
        obtain ⟨k, hk⟩ := one
        exact (le_of_eq (if_pos hk).symm).trans (Finset.single_le_sum (f := fun i : Fin n => if f a = f (w i) then (1 : ℝ≥0∞) else 0)
          (fun _ _ => zero_le) (Finset.mem_univ k))
      · rw [if_neg hw]; exact le_self_add
    calc avg d (fun a => avg (each n fun _ => d) fun w => if Injective (f ∘ (Fin.cons a w : Fin (n + 1) → β)) then 0 else 1)
        ≤ avg d (fun a => avg (each n fun _ => d) fun w =>
            (if Injective (f ∘ w) then 0 else 1) + ∑ i : Fin n, if f a = f (w i) then 1 else 0) :=
          avg_le_avg' fun a => avg_le_avg' fun w => split a w
      _ = avg d (fun _ => avg (each n fun _ => d) fun w => if Injective (f ∘ w) then 0 else 1) +
            avg d (fun a => avg (each n fun _ => d) fun w => ∑ i : Fin n, if f a = f (w i) then 1 else 0) := by
          simp only [avg_add']
      _ = avg (each n fun _ => d) (fun w => if Injective (f ∘ w) then 0 else 1) +
            avg (each n fun _ => d) (fun w => ∑ i : Fin n, avg d fun a => if f a = f (w i) then 1 else 0) := by
          rw [avg_const', avg_comm' d]
          exact congrArg _ (congrArg _ (funext fun w => avg_sum' ..))
      _ ≤ n ^ 2 * ε + n * ε := by
          refine add_le_add ih ((avg_le_avg' fun w => Finset.sum_le_sum fun i _ => hε (f (w i))).trans ?_)
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, avg_const']
      _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) ^ 2 * ε := by
          rw [← add_mul]; gcongr
          exact_mod_cast (show n ^ 2 + n ≤ (n + 1) ^ 2 by nlinarith)

/-- The same, where no draw may also take the value c under f. -/
theorem birthday' (d : PMF β) (f : β → γ) (c : γ) (ε : ℝ≥0∞) (hε : ∀ c, avg d (fun a => if f a = c then 1 else 0) ≤ ε)
    (n : ℕ) : avg (each n fun _ => d) (fun v => if Injective (f ∘ v) ∧ ∀ j, f (v j) ≠ c then 0 else 1) ≤
      (n ^ 2 + n) * ε := by
  have each_one (j : Fin n) : avg (each n fun _ => d) (fun v => if f (v j) = c then 1 else 0) ≤ ε := by
    induction n with
    | zero => exact j.elim0
    | succ n ih =>
      rw [avg_each_succ]
      induction j using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        exact (avg_le_avg' fun a => le_of_eq (avg_const' _ _)).trans (hε c)
      | succ j =>
        simp only [Fin.cons_succ]
        exact (avg_le_avg' fun a => ih j).trans_eq (avg_const' _ _)
  have split (v : Fin n → β) : (if Injective (f ∘ v) ∧ ∀ j, f (v j) ≠ c then (0 : ℝ≥0∞) else 1) ≤
      (if Injective (f ∘ v) then 0 else 1) + ∑ j : Fin n, if f (v j) = c then 1 else 0 := by
    by_cases h : Injective (f ∘ v) ∧ ∀ j, f (v j) ≠ c
    · rw [if_pos h]; exact zero_le
    rw [if_neg h]
    by_cases hv : Injective (f ∘ v)
    · rw [if_pos hv, zero_add]
      obtain ⟨j, hj⟩ : ∃ j, f (v j) = c := by by_contra no; push_neg at no; exact h ⟨hv, no⟩
      exact (le_of_eq (if_pos hj).symm).trans (Finset.single_le_sum (f := fun j : Fin n => if f (v j) = c then (1 : ℝ≥0∞) else 0)
        (fun _ _ => zero_le) (Finset.mem_univ j))
    · rw [if_neg hv]; exact le_self_add
  calc _ ≤ avg (each n fun _ => d) (fun v => (if Injective (f ∘ v) then 0 else 1) + ∑ j : Fin n, if f (v j) = c then 1 else 0) :=
        avg_le_avg' split
    _ = avg (each n fun _ => d) (fun v => if Injective (f ∘ v) then 0 else 1) +
          ∑ j : Fin n, avg (each n fun _ => d) (fun v => if f (v j) = c then 1 else 0) := by
        rw [avg_add', avg_sum']
    _ ≤ n ^ 2 * ε + n * ε := by
        refine add_le_add (birthday d f ε hε n) ((Finset.sum_le_sum fun j _ => each_one j).trans (le_of_eq ?_))
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (n ^ 2 + n) * ε := by ring

/-! ## Programs -/
/-- Every call of the program is at a point that meets K. -/
def Only (K : Z → Prop) : Prog Z V α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Only K (k b)
  | .ask z k => K z ∧ ∀ v, Only K (k v)
variable {K : Z → Prop}
theorem bind_assoc' (p : Prog Z V α) (f : α → Prog Z V β) (g : β → Prog Z V γ) :
    (p >>= f) >>= g = p >>= fun a => f a >>= g := by
  show (p.bind f).bind g = p.bind fun a => (f a).bind g
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg _ (funext ih)
theorem Only.bind {p : Prog Z V α} {f : α → Prog Z V β} (hp : Only K p) (hf : ∀ a, Only K (f a)) : Only K (p >>= f) := by
  show Only K (p.bind f)
  induction p with
  | ret a => exact hf a
  | draw q k ih => exact fun b => ih b (hp b)
  | ask z k ih => exact ⟨hp.1, fun v => ih v (hp.2 v)⟩
theorem only_call {z : Z} (h : K z) : Only K (call z : Prog Z V (V z)) := ⟨h, fun _ => trivial⟩
theorem only_each {n : ℕ} {f : Fin n → Prog Z V β} (h : ∀ i, Only K (f i)) : Only K (each n f) := by
  induction n with
  | zero => exact trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem only_via {Z' : Type} {V' : Z' → Type} {K' : Z' → Prop} {p : Prog Z' V' α} {r : (z : Z') → Prog Z V (V' z)}
    (hr : ∀ z, K' z → Only K (r z)) (hp : Only K' p) : Only K (p.via r) := by
  induction p with
  | ret a => exact trivial
  | draw q k ih => exact fun b => ih b (hp b)
  | ask z k ih => exact (hr z hp.1).bind fun v => ih v (hp.2 v)
/-- On each path, the points that do not meet K keep their value. -/
theorem only_path {p : Prog Z V α} (hp : Only K p) (T : Tab V) :
    ∀ r ∈ (lazyT ν p T).support, ∀ z, ¬ K z → r.2 z = T z := by
  induction p generalizing T with
  | ret a => intro r hr; rw [lazyT_ret, PMF.mem_support_pure_iff] at hr; subst hr; exact fun _ _ => rfl
  | draw q k ih =>
    intro r hr; rw [lazyT_draw, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, -, hb⟩ := hr; exact ih b (hp b) T r hb
  | ask z k ih =>
    intro r hr y hy
    cases h : T z with
    | some v => rw [lazyT_ask_some k h] at hr; exact ih v (hp.2 v) T r hr y hy
    | none =>
      rw [lazyT_ask_none k h, PMF.mem_support_bind_iff] at hr
      obtain ⟨v, -, hv⟩ := hr
      rw [ih v (hp.2 v) _ r hv y hy, update_of_ne (by rintro rfl; exact hy hp.1)]

/-! ## Lower bounds -/
/-- A lower bound on each path bounds the whole. -/
theorem low_bind {p : Prog Z V α} {k : α → Prog Z V Bool} {T : Tab V} {x e : ℝ≥0∞}
    (h : ∀ r ∈ (lazyT ν p T).support, x ≤ lazy ν (k r.1) r.2 true + e) : x ≤ lazy ν (p >>= k) T true + e := by
  rw [lazy_bind, PMF.bind_apply]
  calc x = ∑' r, lazyT ν p T r * x := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ ∑' r, lazyT ν p T r * (lazy ν (k r.1) r.2 true + e) := ENNReal.tsum_le_tsum fun r => by
        by_cases m : r ∈ (lazyT ν p T).support
        · gcongr; exact h r m
        · rw [(PMF.apply_eq_zero_iff _ _).2 m, zero_mul, zero_mul]
    _ = ∑' r, lazyT ν p T r * lazy ν (k r.1) r.2 true + e := by
        simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
/-- The same for a bound that reads the result of the first part. -/
theorem low_mean {p : Prog Z V α} {k : α → Prog Z V Bool} {T : Tab V} {X : α → ℝ≥0∞} {e : ℝ≥0∞}
    (h : ∀ r ∈ (lazyT ν p T).support, X r.1 ≤ lazy ν (k r.1) r.2 true + e) :
    avg (lazy ν p T) X ≤ lazy ν (p >>= k) T true + e := by
  rw [lazy_eq_map, avg_map', lazy_bind, bind_true, ← avg_add_const]
  exact avg_le_avg h
/-- A stage whose answers do not matter, at points that meet K. -/
theorem low_any {p : Prog Z V α} (hp : Only K p) {k : α → Prog Z V Bool} {T : Tab V} {x e : ℝ≥0∞}
    (h : ∀ a T', (∀ z, ¬ K z → T' z = T z) → x ≤ lazy ν (k a) T' true + e) : x ≤ lazy ν (p >>= k) T true + e :=
  low_bind ν fun r hr => h r.1 r.2 (only_path ν hp T r hr)
/-- The program draws its result from d, at points of P that the table does not hold yet, and leaves the other points as
they were. -/
def Draws (f : Prog Z V β) (P : Z → Prop) (d : PMF β) : Prop :=
  ∀ (T : Tab V), (∀ z, P z → T z = none) → ∀ (k : β → Prog Z V Bool) (φ : β → ℝ≥0∞) (e : ℝ≥0∞),
    (∀ v T', (∀ z, ¬ P z → T' z = T z) → φ v ≤ lazy ν (k v) T' true + e) → avg d φ ≤ lazy ν (f >>= k) T true + e
variable {ν}
theorem draws_call (z : Z) : Draws ν (call z) (· = z) (ν z) := by
  intro T new k φ e hk
  show avg (ν z) φ ≤ lazy ν (.ask z k) T true + e
  rw [lazy_ask_none _ (new z rfl), PMF.bind_apply]
  refine (avg_le_avg' fun v => hk v (update T z (some v)) fun y hy => update_of_ne hy ..).trans (le_of_eq ?_)
  rw [avg_add_const]; rfl
theorem Draws.map {f : Prog Z V β} {P : Z → Prop} {d : PMF β} (h : Draws ν f P d) (g : β → γ) :
    Draws ν (g <$> f) P (d.map g) := by
  intro T new k φ e hk
  rw [avg_map']
  have : (g <$> f) >>= k = f >>= fun b => k (g b) := by
    rw [map_eq_bind, bind_assoc']; rfl
  rw [this]
  exact h T new _ _ e fun v T' same => hk (g v) T' same
theorem Draws.law {f : Prog Z V β} {P : Z → Prop} {d d' : PMF β} (h : Draws ν f P d) (e : d = d') : Draws ν f P d' := e ▸ h
theorem draws_each {n : ℕ} {f : Fin n → Prog Z V β} {P : Fin n → Z → Prop} {d : Fin n → PMF β}
    (h : ∀ i, Draws ν (f i) (P i) (d i)) (apart : ∀ i j, i ≠ j → ∀ z, P i z → ¬ P j z) :
    Draws ν (each n f) (fun z => ∃ i, P i z) (each n d) := by
  induction n with
  | zero =>
    intro T new k φ e hk
    show avg (PMF.pure Fin.elim0) φ ≤ lazy ν (pure Fin.elim0 >>= k) T true + e
    rw [avg_pure]; exact hk _ T fun _ _ => rfl
  | succ n ih =>
    intro T new k φ e hk
    have e1 : each (n + 1) f >>= k = f 0 >>= fun a => each n (fun i => f i.succ) >>= fun w => k (Fin.cons a w) := by
      show (f 0 >>= fun a => each n (fun i => f i.succ) >>= fun v => pure (Fin.cons a v)) >>= k = _
      rw [bind_assoc']
      refine congrArg _ (funext fun a => ?_)
      rw [bind_assoc']; rfl
    rw [e1]
    show avg (d 0 >>= fun a => each n (fun i => d i.succ) >>= fun w => pure (Fin.cons a w)) φ ≤ _
    have avg1 : avg ((d 0).bind fun a => (each n fun i => d i.succ).bind fun w => PMF.pure (Fin.cons a w)) φ =
        avg (d 0) fun a => avg (each n fun i => d i.succ) fun w => φ (Fin.cons a w) := by
      simp only [avg_bind'', avg_pure]
    refine le_of_eq_of_le avg1 (h 0 T (fun z hz => new z ⟨0, hz⟩) _ _ e fun a T' same => ?_)
    refine ih (fun i => h i.succ) (fun i j ne => apart _ _ (fun e => ne (Fin.succ_injective _ e))) T'
      (fun z ⟨i, hz⟩ => (same z (apart _ _ (Fin.succ_ne_zero i) z hz)).trans (new z ⟨_, hz⟩)) _ _ e fun w T'' same' =>
        hk _ T'' fun z out => (same' z fun ⟨i, hz⟩ => out ⟨_, hz⟩).trans (same z fun hz => out ⟨0, hz⟩)
end Graupel.Luck.Tie

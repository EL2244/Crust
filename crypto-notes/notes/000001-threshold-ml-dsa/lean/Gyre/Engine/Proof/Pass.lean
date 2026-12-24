import Gyre.Engine.Proof.Run
import Gyre.Engine.Proof.Field
/-! # Transcripts that are true and end at the lock, and completeness of a fold -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup}

/-- The transcript is true and ends at the lock. -/
def Plan.Pass (c : Plan Fq) (V : View p) : Prop := c.LocksAt V ∧ c.True V
def Plan.Open (c : Plan Fq) : Prop := c.settle = (c, false)

theorem Plan.not_pass_nil (c : Plan Fq) : ¬ c.Pass ([] : View p) := fun h => by simpa [Plan.run_nil] using h.1.1
theorem Plan.not_pass_stop (V : View p) : ¬ (Plan.stop : Plan Fq).Pass V := fun h => by
  simpa [Plan.stop_run] using h.1.1
theorem Plan.locksAt_cons (c : Plan Fq) (e : Event p) (V : View p) (h : (c.pre e).Open) :
    c.LocksAt (e :: V) ↔ (c.pre e).LocksAt V := by
  have ha : c.after e = (c.pre e, false) := by rw [Plan.after_eq]; exact h
  cases V with
  | nil => simp [Plan.LocksAt, Plan.run_cons, ha, Plan.run_nil]
  | cons e' V => simp only [Plan.LocksAt, List.dropLast_cons_cons, Plan.run_cons c, ha, Bool.false_or]
def Plan.Meets (c : Plan Fq) (e : Event p) : Prop :=
  match c, e with | .sum v _, .sums o => o = v | .show v .., .shown o => o = v | _, _ => _root_.True
theorem Plan.true_cons (c : Plan Fq) (e : Event p) (V : View p) : c.True (e :: V) ↔ c.Meets e ∧ (c.after e).1.True V := Iff.rfl
theorem Plan.pass_cons (c : Plan Fq) (e : Event p) (V : View p) (h : (c.pre e).Open) :
    c.Pass (e :: V) ↔ c.Meets e ∧ (c.pre e).Pass V := by
  have ha : c.after e = (c.pre e, false) := by rw [Plan.after_eq]; exact h
  simp only [Plan.Pass, Plan.locksAt_cons c e V h, Plan.true_cons, ha]; tauto
theorem Plan.not_pass_of_stop (c : Plan Fq) (e : Event p) (V : View p) (h : c.pre e = .stop) : ¬ c.Pass (e :: V) := by
  rw [Plan.pass_cons c e V (by rw [h]; rfl), h]; exact fun h => Plan.not_pass_stop V h.2
theorem Plan.open_stop : (Plan.stop : Plan Fq).Open := rfl
theorem pass_sum (v : List Fq) (k : List Fq → Plan Fq) (hk : ∀ o, (k o).Open) (V : View p) :
    (Plan.sum v k).Pass V ↔ ∃ V', V = .sums v :: V' ∧ (k v).Pass V' := by
  cases V with
  | nil => simp [Plan.not_pass_nil]
  | cons e V =>
    cases e
    case sums o =>
      rw [Plan.pass_cons _ _ _ (by exact hk o)]
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨V, rfl, h⟩
      · rintro ⟨V', h, h'⟩; cases h; exact ⟨rfl, h'⟩
    all_goals exact iff_of_false (Plan.not_pass_of_stop _ _ _ rfl) (by simp)
theorem pass_coin (k : Ext Fq → Plan Fq) (hk : ∀ r, (k r).Open) (V : View p) :
    (Plan.coin k).Pass V ↔ ∃ r V', V = .coin r :: V' ∧ (k r).Pass V' := by
  cases V with
  | nil => simp [Plan.not_pass_nil]
  | cons e V =>
    cases e
    case coin r =>
      rw [Plan.pass_cons _ _ _ (by exact hk r)]
      constructor
      · rintro ⟨-, h⟩; exact ⟨r, V, rfl, h⟩
      · rintro ⟨r', V', h, h'⟩; cases h; exact ⟨trivial, h'⟩
    all_goals exact iff_of_false (Plan.not_pass_of_stop _ _ _ rfl) (by simp)
theorem pass_echo (k : Plan Fq) (hk : k.Open) (V : View p) :
    (Plan.echo k).Pass V ↔ ∃ V', V = .echoed :: V' ∧ k.Pass V' := by
  cases V with
  | nil => simp [Plan.not_pass_nil]
  | cons e V =>
    cases e
    case echoed => rw [Plan.pass_cons _ _ _ (by exact hk)]; simp [Plan.pre, Plan.Meets]
    all_goals exact iff_of_false (Plan.not_pass_of_stop _ _ _ rfl) (by simp)
theorem pass_ends (v : List Fq) (k : Plan Fq) (V : View p) :
    (Plan.show v [] (lockIf k)).Pass V ↔ V = [.shown v] ∧ endsMeet v := by
  cases V with
  | nil => simp [Plan.not_pass_nil]
  | cons e V =>
    cases e
    case shown o =>
      by_cases ho : endsMeet o
      · have ha : (Plan.show v [] (lockIf k)).after (.shown o : Event p) = (k, true) := by
          rw [Plan.after_eq]; simp [Plan.pre, lockIf_pos k ho, Plan.settle]
        cases V with
        | nil =>
          simp only [Plan.Pass, Plan.LocksAt, Plan.run_cons, ha, Plan.true_cons, Plan.Meets, List.dropLast_singleton, Plan.run_nil]
          constructor
          · rintro ⟨-, rfl, -⟩; exact ⟨rfl, ho⟩
          · rintro ⟨h, -⟩; cases h; exact ⟨⟨rfl, trivial⟩, rfl, trivial⟩
        | cons e' V => simp [Plan.Pass, Plan.LocksAt, List.dropLast_cons_cons, Plan.run_cons (Plan.show ..), ha]
      · have hs : (Plan.show v [] (lockIf k)).pre (.shown o : Event p) = .stop := by
          simp only [Plan.pre]; exact lockIf_neg k ho
        refine iff_of_false (Plan.not_pass_of_stop _ _ _ hs) ?_
        rintro ⟨h, h'⟩; cases h; exact ho h'
    all_goals exact iff_of_false (Plan.not_pass_of_stop _ _ _ rfl) (by simp)

/-! ## One fold -/
/-- The folded vector. -/
def foldAt (n : ℕ) (W : ℕ → Ext Fq) (r : Ext Fq) (s : ℕ) : Ext Fq := interpolate n (fun j => W (j + n * s)) r
/-- The polynomial of a fold at a point. -/
def foldVal (n m : ℕ) (X Y : ℕ → Ext Fq) (r : Ext Fq) : Ext Fq := ∑ s ∈ range m, (foldAt n X r s).mul (foldAt n Y r s)
def foldSums (n m : ℕ) (l X Y : ℕ → Ext Fq) : List Fq :=
  (List.range (2 * n - 2)).flatMap fun u => List.ofFn (foldVal n m X Y (.of ((u + 1 : ℕ) : Fq)) - l u)

theorem interpolate_congr {n : ℕ} {v v' : ℕ → Ext Fq} {r : Ext Fq} (h : ∀ u < n, v u = v' u) :
    interpolate n v r = interpolate n v' r := sum_congr rfl fun u hu => by rw [h u (mem_range.1 hu)]
theorem getD_flatMap16 (f : ℕ → Ext Fq) (N u : ℕ) (hu : u < N) (c : Fin 16) :
    ((List.range N).flatMap fun u => List.ofFn (f u)).getD (16 * u + c) 0 = f u c := by
  induction N with
  | zero => omega
  | succ N ih =>
    have hl : ((List.range N).flatMap fun u => List.ofFn (f u)).length = 16 * N := by
      simp [List.length_flatMap, mul_comm]
    rw [List.range_succ, List.flatMap_append]
    have hc := c.isLt
    by_cases h : u < N
    · rw [List.getD_append _ _ _ _ (by rw [hl]; omega), ih h]
    · obtain rfl : u = N := by omega
      rw [List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.add_sub_cancel_left]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hc), List.getElem_ofFn]

theorem interpolate_foldVal (n m : ℕ) (hn : 0 < n) (hn' : n ≤ 16) (X Y : ℕ → Ext Fq) (r : Ext Fq) (h : ℕ → Ext Fq)
    (hh : ∀ u < 2 * n - 1, h u = foldVal n m X Y (.of (u : Fq))) : interpolate (2 * n - 1) h r = foldVal n m X Y r := by
  let P (W : ℕ → Ext Fq) (s : ℕ) : K[X] :=
    Lagrange.interpolate (range n) (Nat.cast : ℕ → K) fun j => (W (j + n * s)).ev
  have hq : 2 * n - 1 ≤ q := by unfold q; omega
  have hP (W s) : (P W s).natDegree ≤ n - 1 := by
    have := Lagrange.degree_interpolate_lt (fun j => (W (j + n * s)).ev) (cast_K_injOn (n := n) (by unfold q; omega))
    rw [card_range] at this
    by_cases h0 : P W s = 0
    · simp [h0]
    · have := (natDegree_lt_iff_degree_lt h0).2 this; omega
  have hev (x : Ext Fq) : (foldVal n m X Y x).ev = (∑ s ∈ range m, P X s * P Y s).eval x.ev := by
    simp [foldVal, foldAt, ev_interpolate, eval_finsetSum, P]
  have hdeg : (∑ s ∈ range m, P X s * P Y s).degree < #(range (2 * n - 1)) := by
    rw [card_range]
    refine lt_of_le_of_lt degree_le_natDegree (Nat.cast_lt.2 ?_)
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := 2 * n - 2) fun s _ => natDegree_mul_le.trans ?_) (by omega)
    have := hP X s; have := hP Y s; omega
  apply Ext.ev_injective
  rw [ev_interpolate, hev, ← Lagrange.eq_interpolate_of_eval_eq _ (cast_K_injOn hq) hdeg]
  intro u hu
  rw [hh u (mem_range.1 hu), hev, Ext.ev_of, map_natCast]

/-- If the claim holds, a true fold goes on with the true value. -/
theorem pass_fold (n m : ℕ) (hn : 0 < n) (hn' : n ≤ 16) (w l X Y : ℕ → Ext Fq) (Z : Ext Fq)
    (k : Ext Fq → (ℕ → Ext Fq) → (ℕ → Ext Fq) → Ext Fq → Plan Fq) (hk : ∀ r X Y Z, (k r X Y Z).Open) (V : View p) :
    (fold n m w l X Y Z k).Pass V ↔ ∃ r V', V = .sums (foldSums n m l X Y) :: .coin r :: V' ∧
      (k r (foldAt n X r) (foldAt n Y r) (interpolate (2 * n - 1) (fun u => if u = 0 then
        Z - ∑ j ∈ range (n - 1), (w (j + 1)).act (foldVal n m X Y (.of ((j + 1 : ℕ) : Fq))) else foldVal n m X Y (.of (u : Fq))) r)).Pass V' := by
  have key (u : ℕ) (hu : u < 2 * n - 2) : (fun c : Fin 16 => held ((foldSums n m l X Y).getD (16 * u + c) 0) (l u c)) =
      foldVal n m X Y (.of ((u + 1 : ℕ) : Fq)) := by
    funext c; rw [foldSums, getD_flatMap16 _ _ _ hu]; simp [held]
  have e : interpolate (2 * n - 1) (fun u => if u = 0 then Z - ∑ j ∈ range (n - 1), (w (j + 1)).act
      (fun c : Fin 16 => held ((foldSums n m l X Y).getD (16 * j + c) 0) (l j c)) else
      fun c : Fin 16 => held ((foldSums n m l X Y).getD (16 * (u - 1) + c) 0) (l (u - 1) c)) =
      interpolate (2 * n - 1) (fun u => if u = 0 then
        Z - ∑ j ∈ range (n - 1), (w (j + 1)).act (foldVal n m X Y (.of ((j + 1 : ℕ) : Fq))) else foldVal n m X Y (.of (u : Fq))) := by
    funext r
    refine interpolate_congr fun u hu => ?_
    by_cases h0 : u = 0
    · rw [if_pos h0, if_pos h0]
      exact congrArg (Z - ·) (sum_congr rfl fun j hj => by rw [key j (by rw [mem_range] at hj; omega)])
    · rw [if_neg h0, if_neg h0, key _ (by omega), Nat.sub_add_cancel (by omega)]
  have hf : fold n m w l X Y Z k = Plan.sum (foldSums n m l X Y) fun o => .coin fun r => k r (foldAt n X r) (foldAt n Y r)
      (interpolate (2 * n - 1) (fun u => if u = 0 then Z - ∑ j ∈ range (n - 1), (w (j + 1)).act
        (fun c : Fin 16 => held (o.getD (16 * j + c) 0) (l j c)) else
        fun c : Fin 16 => held (o.getD (16 * (u - 1) + c) 0) (l (u - 1) c)) r) := rfl
  rw [hf, pass_sum _ _ (by intro _; rfl)]
  simp only [pass_coin _ (fun r => hk r _ _ _), ← e]
  constructor
  · rintro ⟨V', rfl, r, V'', rfl, h⟩; exact ⟨r, V'', rfl, h⟩
  · rintro ⟨r, V', rfl, h⟩; exact ⟨_, rfl, r, V', rfl, h⟩
end Gyre.Engine

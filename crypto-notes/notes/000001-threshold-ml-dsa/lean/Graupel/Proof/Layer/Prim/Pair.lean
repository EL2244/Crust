import Graupel.Proof.Layer.Box.Spec
import Graupel.Proof.Layer.Prim.Law
open Common.Hop
noncomputable section
namespace Graupel.Proof.Hops.Tool.Hyb
open Classical Function Common
open scoped ENNReal
variable {Q α σ : Type} {R : Q → Type}
theorem val_zero {h : (x : Q) → σ → PMF (R x × σ)} {fin : α → σ → ℝ≥0∞} (Dead : σ → Prop) (last : ∀ a s, Dead s → fin a s = 0)
    (step : ∀ x s F, Dead s → (∀ r, Dead r.2 → F r = 0) → avg (h x s) F = 0) (p : Prog Q R α) {s : σ} (hs : Dead s) :
    val h fin p s = 0 := by
  induction p generalizing s with
  | ret a => simp [last a s hs]
  | draw p k ih => simp [ih _ hs, avg_const]
  | ask x k ih => exact (val_ask ..).trans (step x s _ hs fun r hr => ih _ hr)
variable {ι : Type} (K : Kem) (c j : ℕ) (i : ι)
abbrev Noted (ι : Type) := (ι → Dig) × List (ι × K.CT) × List ι × Option ι
abbrev Solving (ι : Type) := (K.EK × K.CT × Key) × (ι → Dig) × List (ι × K.CT) × List ι × Bool
def realAt (β : Bool) (n : ℕ) : Bool := decide (j < n) || (decide (n = j) && β)
def noting (β : Bool) : (x : Pairing K ι) → Noted K ι → PMF (x.Reply K × Noted K ι)
  | .key n, s => .pure ((K.gen (s.1 n)).1, s)
  | .enc n, (x, l, u, o) => if l.length < c ∧ n ∉ u then (unif (Key × Key)).map fun m => let y := K.enc (K.gen (x n)).1 m.1
      (some (y.1, if realAt j β l.length then y.2 else m.2), x, (n, y.1) :: l, u, if l.length = j then some n else o)
    else .pure (none, x, l, u, o)
  | .dec n ct, (x, l, u, o) => .pure (if (n, ct) ∈ l then none else some (K.dec (K.gen (x n)).2 ct), x, l, n :: u, o)
def solving (d : K.CT → Option Key) : (x : Pairing K ι) → Solving K ι → PMF (x.Reply K × Solving K ι)
  | .key n, (y, x, l, u, b) => .pure (if n = i then y.1 else (K.gen (x n)).1, y, x, l, u, b)
  | .enc n, (y, x, l, u, b) => if l.length < c ∧ n ∉ u then
      if l.length = j ∧ n = i then .pure (some y.2, y, x, (n, y.2.1) :: l, u, true)
      else (unif (Key × Key)).map fun m => let e := K.enc (if n = i then y.1 else (K.gen (x n)).1) m.1
        (some (e.1, if l.length < j then m.2 else e.2), y, x, (n, e.1) :: l, u, b)
    else .pure (none, y, x, l, u, b)
  | .dec n ct, (y, x, l, u, b) =>
    .pure (if (n, ct) ∈ l then none else if n = i then d ct else some (K.dec (K.gen (x n)).2 ct), y, x, l, n :: u, b)
def notedAs (E : Option ι) (b : Bool) (s : Noted K ι) : ℝ≥0∞ := indB (b && decide (s.2.2.2 = E))
def flagged (b : Bool) (s : Solving K ι) : ℝ≥0∞ := indB (b && s.2.2.2.2)
variable {K c j i} {β : Bool} {d : K.CT → Option Key} (p : Prog (Pairing K ι) (Pairing.Reply K) Bool)
theorem noted_dead {x l u o} (ho : o ≠ some i) (h : j < l.length ∨ i ∈ u) :
    val (noting K c j β) (notedAs K (some i)) p (x, l, u, o) = 0 := by
  refine val_zero (fun s => s.2.2.2 ≠ some i ∧ (j < s.2.1.length ∨ i ∈ s.2.2.1)) (fun a s hs => by simp [notedAs, hs.1, indB])
    (fun y ⟨x, l, u, o⟩ F ⟨a, b⟩ hF => ?_) p ⟨ho, h⟩
  rcases y with n | n | ⟨n, ct⟩ <;> simp only [noting]
  · exact (avg_pure ..).trans (hF _ ⟨a, b⟩)
  · split_ifs with g
    all_goals first
      | exact (avg_pure ..).trans (hF _ ⟨a, b⟩)
      | refine (avg_map ..).trans ((congrArg _ (funext fun m => hF _ ⟨?_, b.imp_left Nat.lt_succ_of_lt⟩)).trans (avg_const ..))
    all_goals first
      | exact a
      | (rintro ⟨⟩; rcases b with b | b; · dsimp only at b; omega
         exact g.2 b)
  · exact (avg_pure ..).trans (hF _ ⟨a, b.imp_right (List.mem_cons_of_mem _)⟩)
theorem noted_set {x l u} {n : ι} : val (noting K c j β) (notedAs K none) p (x, l, u, some n) = 0 := by
  refine val_zero (fun s => s.2.2.2 ≠ none) (fun a s hs => by simp [notedAs, hs, indB])
    (fun y ⟨x, l, u, o⟩ F a hF => ?_) p (by simp)
  rcases y with n | n | ⟨n, ct⟩ <;> simp only [noting]
  · exact (avg_pure ..).trans (hF _ a)
  · by_cases g : l.length < c ∧ n ∉ u
    · rw [if_pos g]
      refine (avg_map ..).trans ((congrArg _ (funext fun m => hF _ ?_)).trans (avg_const ..))
      dsimp only; split_ifs; exacts [by simp, a]
    · rw [if_neg g]; exact (avg_pure ..).trans (hF _ a)
  · exact (avg_pure ..).trans (hF _ a)
theorem solving_dead {y x l u} (h : j < l.length ∨ i ∈ u) : val (solving K c j i d) (flagged K) p (y, x, l, u, false) = 0 := by
  refine val_zero (fun s => s.2.2.2.2 = false ∧ (j < s.2.2.1.length ∨ i ∈ s.2.2.2.1)) (fun a s hs => by simp [flagged, hs.1, indB])
    (fun z ⟨y, x, l, u, o⟩ F ⟨a, b⟩ hF => ?_) p ⟨rfl, h⟩
  rcases z with n | n | ⟨n, ct⟩ <;> simp only [solving]
  · exact (avg_pure ..).trans (hF _ ⟨a, b⟩)
  · by_cases g : l.length < c ∧ n ∉ u
    · have e : ¬ (l.length = j ∧ n = i) := fun e => b.elim (fun b => by dsimp only at b; omega) fun b => g.2 (e.2 ▸ b)
      rw [if_pos g, if_neg e]
      exact (avg_map ..).trans ((congrArg _ (funext fun m => hF _ ⟨a, b.imp_left Nat.lt_succ_of_lt⟩)).trans (avg_const ..))
    · rw [if_neg g]; exact (avg_pure ..).trans (hF _ ⟨a, b⟩)
  · exact (avg_pure ..).trans (hF _ ⟨a, b.imp_right (List.mem_cons_of_mem _)⟩)
theorem noted_none (s : Noted K ι) : val (noting K c j true) (notedAs K none) p s = val (noting K c j false) (notedAs K none) p s := by
  induction p generalizing s with
  | ret a => simp
  | draw p k ih => simp [ih]
  | ask y k ih =>
    obtain ⟨x, l, u, o⟩ := s
    rcases y with n | n | ⟨n, ct⟩ <;> simp only [val_ask, noting, avg_pure, ih]
    by_cases g : l.length < c ∧ n ∉ u
    · rw [if_pos g, if_pos g, avg_map, avg_map]
      by_cases e : l.length = j
      · simp only [if_pos e, noted_set]
      · simp only [realAt, e, decide_false, Bool.false_and]
    · simp only [g, if_false]
theorem after (k : Dig) {y : K.EK × K.CT × Key} (hy : y.1 = (K.gen k).1)
    (hd : ∀ ct, ct ≠ y.2.1 → d ct = some (K.dec (K.gen k).2 ct)) {x l u} (h : j < l.length) (m : (i, y.2.1) ∈ l) :
    val (solving K c j i d) (flagged K) p (y, x, l, u, true) =
      val (noting K c j β) (notedAs K (some i)) p (update x i k, l, u, some i) := by
  have ek (n : ι) : (if n = i then y.1 else (K.gen (x n)).1) = (K.gen (update x i k n)).1 := by
    by_cases e : n = i <;> simp [e, hy]
  induction p generalizing l u with
  | ret a => simp [flagged, notedAs]
  | draw p k ih => simp [ih _ h m]
  | ask z k ih =>
    rcases z with n | n | ⟨n, ct⟩ <;> simp only [val_ask, noting, solving, avg_pure, ek]
    · exact ih _ h m
    · by_cases g : l.length < c ∧ n ∉ u
      · have e : l.length ≠ j := by omega
        simp only [if_pos g, e, false_and, if_false, avg_map, realAt, h, decide_true, Bool.true_or, if_true, h.not_gt]
        exact congrArg _ (funext fun r => ih _ (Nat.lt_succ_of_lt h) (List.mem_cons_of_mem _ m))
      · simp only [if_neg g, avg_pure]; exact ih _ h m
    · rw [ih _ h m]
      by_cases a : (n, ct) ∈ l
      · simp only [if_pos a]
      · by_cases e : n = i
        · subst e; simp only [if_neg a, if_true, update_self, hd ct fun e => a (e ▸ m)]
        · simp only [if_neg a, if_neg e, update_of_ne e]
variable (K) in
def input (β : Bool) (k : Dig) (m : Key × Key) : K.EK × K.CT × Key :=
  ((K.gen k).1, (K.enc (K.gen k).1 m.1).1, if β then (K.enc (K.gen k).1 m.1).2 else m.2)
variable (K) in
def opener (k : Dig) (m : Key) (ct : K.CT) : Option Key :=
  if ct = (K.enc (K.gen k).1 m).1 then none else some (K.dec (K.gen k).2 ct)
theorem before (k : Dig) {x l u} (h : l.length ≤ j) (hu : i ∉ u) :
    avg (unif (Key × Key)) (fun m => val (solving K c j i (opener K k m.1)) (flagged K) p (input K β k m, x, l, u, false)) =
      val (noting K c j β) (notedAs K (some i)) p (update x i k, l, u, none) := by
  have ek (n : ι) (m) : (if n = i then (input K β k m).1 else (K.gen (x n)).1) = (K.gen (update x i k n)).1 := by
    by_cases e : n = i <;> simp [e, input]
  induction p generalizing l u with
  | ret a => simp [flagged, notedAs, indB, avg_const]
  | draw p k ih => simp only [val_draw]; rw [avg_comm]; simp only [ih _ h hu]
  | ask z f ih =>
    rcases z with n | n | ⟨n, ct⟩ <;> simp only [val_ask, noting, solving, avg_pure, ek]
    · exact ih _ h hu
    · by_cases g : l.length < c ∧ n ∉ u
      · simp only [if_pos g, avg_map]
        by_cases e : l.length = j
        · by_cases a : n = i
          · subst a
            simp only [e, and_self, if_true, avg_pure, update_self, realAt, lt_irrefl, decide_false, decide_true, Bool.false_or,
              Bool.true_and]
            refine congrArg (avg _) (funext fun m => ?_)
            exact after (y := input K β k m) (d := opener K k m.1) (β := β) (l := (n, (input K β k m).2.1) :: l) _ k rfl
              (fun ct hc => if_neg hc) (by simp [e]) List.mem_cons_self
          · have lt (a : ι × K.CT) : j < (a :: l).length ∨ i ∈ u := .inl (by simp [e])
            simp only [a, and_false, if_false, avg_map, if_pos e, solving_dead _ (lt _), avg_const,
              noted_dead _ (show some n ≠ some i by simpa using a) (lt _)]
        · have lt : l.length < j := by omega
          simp only [e, false_and, if_false, avg_map, realAt, lt, if_true, lt.not_gt, decide_false, Bool.false_and, Bool.or_self,
            Bool.false_eq_true]
          rw [avg_comm]
          exact congrArg _ (funext fun r => ih _ (Nat.succ_le_of_lt lt) hu)
      · simp only [if_neg g, avg_pure]; exact ih _ h hu
    · by_cases a : n = i
      · have hm : j < l.length ∨ i ∈ n :: u := .inr (by simp [a])
        simp only [solving_dead _ hm, avg_const, noted_dead _ (show none ≠ some i by simp) hm]
      · simp only [if_neg a, update_of_ne a]; exact ih _ h (by simp [hu, Ne.symm a])
end Graupel.Proof.Hops.Tool.Hyb

-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.ByteFieldPlan`.
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.ByteRep
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.SeatPackMore
namespace MoulinMajority.Adaptive.OnBytes.Code
namespace Byte
end Byte
export MoulinMajority.Adaptive.Code (tries_le)
export MoulinMajority.Adaptive.Code.Seats (Grants)
export MoulinMajority.Counted.Programs (counts exact form list_size long size_le_of_lt)
end MoulinMajority.Adaptive.OnBytes.Code
open Cost MoulinMajority.Check
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.OnBytes.Code.Byte
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {k : Adaptive.Code.Kit G} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n x y N N' β π : ℕ} {t : Task G}

def products (K : ℕ) : ℕ := if K = 0 then 44305 else 72329 * K
def firstLength (K : ℕ) : ℕ := 2 ^ (((List.range 17).argmin fun j => 2 ^ j + ceilDiv (products K) (2 ^ j)).getD 0)
def firstLengths : List ℕ := (List.range 33).map fun K => min (firstLength K) 3183
theorem products_eq (h : t.Ok) : t.plan.products = products t.attempts := by
  cases t with
  | batch S key K => obtain ⟨K, _, _⟩ := K; have : 4 ≤ K := h.2.2.2.1; simp [products, Task.plan, Task.attempts, show K ≠ 0 by omega]
  | _ => rfl
theorem lengths_le [Fair G] (h : t.Ok) : t.plan.k1 + t.plan.k2 ≤ 3183 :=
  t.plan.sum_le (by have := tries_le h; rw [products_eq h, products]; split_ifs <;> omega)
theorem k1_eq [Fair G] (h : t.Ok) : t.plan.k1 = firstLengths.getD t.attempts 0 := by
  have := tries_le h; have e := lengths_le h
  have e' : t.plan.k1 = firstLength t.attempts := by rw [Plan.k1, products_eq h, firstLength]
  rw [firstLengths, List.getD_eq_getElem _ _ (by simp; omega)]; simp only [List.getElem_map, List.getElem_range]; omega
theorem lengths_many : many (upto 3183) 33 firstLengths (code firstLengths) :=
  (many_code (r := upto 3183) fun x hx => by obtain ⟨K, -, rfl⟩ := List.mem_map.1 hx; exact ⟨rfl, min_le_right ..⟩).le (by simp [firstLengths])
theorem lengths_made : Made 500 fun g => ∀ E v, Ev E v firstLengths (many (upto 3183) 33) g 500 := by
  have s : (code firstLengths).size ≤ 500 := (list_size (b := 13) fun x hx => by
    obtain ⟨K, -, rfl⟩ := List.mem_map.1 hx; exact size_le_of_lt (d := 12) ((min_le_right ..).trans_lt (by decide))).trans (by simp [firstLengths])
  exact ⟨quote (code firstLengths), fun E v => ⟨_, _, run_quote E v _, lengths_many, s⟩, (size_quote _).trans_le s⟩
instance : Ev E v firstLengths (many (upto 3183) 33) lengths_made.code 500 := lengths_made.spec E v
instance (priority := 900) [h : Ev E v x (upto N) c m] [h' : Ev E v y (sized b) c' m'] :
    Ev E v (x / y) (upto N) (ap .div c c') (m + m' + 1 + wd N * b + 1) :=
  have := h.as (r' := sized (wd N)) (e' := x) fun _ => upto_sized
  Ev.upto (b := wd N) inferInstance ((Nat.div_le_self ..).trans h.most)
instance {r} [h : Ev E v ((x + y - 1) / y) r c m] : Ev E v (ceilDiv x y) r c m := h
variable (G)
theorem k1_made : Grants G (2 ^ 10) task (fun t : Task G => t.plan.k1) (upto 3183) (2 ^ 11) 0 :=
  ⟨_, fun k E β π _ z => by
    have := lengths_le z.ok.2.1
    have e := k1_eq z.ok.2.1
    exact ((inferInstance : Ev E z.w (firstLengths.getD z.a.attempts 0) (upto _) _ _).as (r' := upto 3183) (e' := z.a.plan.k1)
      fun _ u => ⟨e ▸ u.1, by omega⟩).le (by rw [zero_mul]; decide +kernel), Sized.out.trans (by decide +kernel)⟩
variable {G} in
instance [l : Adaptive.Code.Lends E G k β π] [h : Ev E v t task c m] :
    Ev E v t.plan.k1 (upto 3183) (.comp (k1_made G).code c) (m + (2 ^ 11 + 0 * π) + 1) := (k1_made G).ev h
theorem k2_made : Grants G (2 ^ 12) task (fun t : Task G => t.plan.k2) (upto 3183) (2 ^ 13) 0 :=
  ⟨_, fun k E β π _ z => by
    have := lengths_le z.ok.2.1
    have e : z.a.plan.k2 = ceilDiv (if z.a.attempts = 0 then 44305 else 72329 * z.a.attempts) z.a.plan.k1 := by rw [Plan.k2, products_eq z.ok.2.1, products]
    rw [e] at this; simp only [e]
    exact (Ev.upto Ev.wantCode (by omega)).le (by simp only [zero_mul]; decide +kernel), Sized.out.trans (by decide +kernel)⟩
variable {G} in
instance [l : Adaptive.Code.Lends E G k β π] [h : Ev E v t task c m] :
    Ev E v t.plan.k2 (upto 3183) (.comp (k2_made G).code c) (m + (2 ^ 13 + 0 * π) + 1) := (k2_made G).ev h
variable {G}
def counts (kind K k1 k2 : ℕ) (b : Bool) : ℕ × ℕ :=
  (if kind = 2 then (if b then 2960 else 32) else if b then (if kind = 1 then 6130 * K + 2824 else 10155)
    else (if kind = 1 then 66697 * K else 37135) + 32 + 16 * k1 + 16 * k2,
   if kind = 2 then (if b then 1312 else 64) else if b then (if kind = 1 then 5632 * K + 16 else 1317) else 16)
theorem count_eq (t : Task G) (b : Bool) : t.plan.count t b = counts t.cap.1 t.attempts t.plan.k1 t.plan.k2 b := by
  cases t <;> cases b <;> simp [Plan.count, counts, Task.cap, Task.attempts] <;> simp [Task.plan] <;> omega
theorem count_tight [Fair G] (h : t.Ok) (b : Bool) : (t.plan.count t b).1 ≤ 2185264 ∧ (t.plan.count t b).2 ≤ 180240 := by
  have := tries_le h; have := lengths_le h
  rw [count_eq, counts]; constructor <;> dsimp only <;> split_ifs <;> omega
theorem count_le [Fair G] (h : t.Ok) (b : Bool) : (t.plan.count t b).1 ≤ 2 ^ 21 + 2 ^ 17 ∧ (t.plan.count t b).2 ≤ 2 ^ 18 := by
  have := tries_le h; have := lengths_le h
  rw [count_eq, counts]; constructor <;> dsimp only <;> split_ifs <;> omega
variable (G)
theorem count_made : Grants G (2 ^ 13) (_root_.Cost.both task (sized 2)) (fun x : Task G × Bool => x.1.plan.count x.1 x.2)
    (_root_.Cost.both (upto (2 ^ 21 + 2 ^ 17)) (upto (2 ^ 18))) (2 ^ 14) 0 :=
  ⟨_, fun k E β π _ z => by
    have e := count_le z.ok.1.2.1 z.a.2
    simp only [count_eq] at e ⊢; unfold counts at e ⊢
    exact (((Ev.upto Ev.wantCode e.1).two (Ev.upto Ev.wantCode e.2)).as fun _ ⟨_, _, e, p, p'⟩ => e ▸ ⟨p, p'⟩).le
      (by simp only [zero_mul]; decide +kernel), Sized.out.trans (by decide +kernel)⟩
variable {G}
instance [l : Adaptive.Code.Lends E G k β π] {x : Bool} [h : Ev E v t task c m] [h' : Ev E v x (sized a) c' m'] :
    Ev E v (t.plan.count t x) (_root_.Cost.both (upto (2 ^ 21 + 2 ^ 17)) (upto (2 ^ 18))) (.comp (count_made G).code (.pair c c'))
      (m + m' + 1 + (2 ^ 14 + 0 * π) + 1) := (count_made G).ev₂ h h'

def counted (N k : ℕ) : _root_.Cost.Rep Form := fun f w => many (_root_.Cost.both (sized 2) (upto N)) k f w ∧ (f.map (·.2)).sum ≤ N
class Writes (E : Library) (v : Val) (f : Form) (N k : outParam ℕ) (c : outParam Code) (m : outParam ℕ) : Prop where
  ev : Ev E v f (counted N k) c m
instance : Writes E v [] 0 0 (.num 0) 1 := ⟨_, _, rfl, ⟨many_nil.2 rfl, le_rfl⟩, le_rfl⟩
instance {j : ℕ} {y : Bool} {f : Form} [h : Ev E v y (sized a) c m] [h' : Up E v x N c' m'] [h'' : Writes E v f N' j c'' m''] :
    Writes E v ((y, x) :: f) (N + N') (j + 1) (.pair (.pair c c') c'') (m + m' + 1 + m'' + 1) :=
  ⟨((h.two h'.ev).two h''.ev).as fun _ ⟨_, _, e, ⟨_, _, e', p, p'⟩, q⟩ => e ▸ e' ▸
    ⟨many.cons ⟨⟨p.1, p.1 ▸ Small.out y⟩, p'.1, p'.2.trans (Nat.le_add_right ..)⟩
      (many_mono (fun _ _ u => ⟨u.1, u.2.1, u.2.2.trans (Nat.le_add_left ..)⟩) q.1 q.1.1), by
      have := p'.2; have := q.2; simp only [List.map_cons, List.sum_cons] at *; omega⟩⟩
theorem counted_form {j : ℕ} {f : Form} (h : counted N j f w) (e : N ≤ long) (e' : j ≤ 5) : form f w :=
  ⟨many_mono (fun _ _ u => ⟨u.1, u.2.1, u.2.2.trans e⟩) h.1 (h.1.1.trans e'), h.1.1.trans e', h.2.trans e⟩
theorem Writes.form {j : ℕ} {f : Form} (h : Writes E v f N j c m) (e : N ≤ long) (e' : j ≤ 5) : Ev E v f Code.form c m :=
  h.ev.as fun _ u => counted_form u e e'
theorem dealForm_made (G : Setup) : Grants G (2 ^ 15) (_root_.Cost.both task (sized 2)) (fun x : Task G × Bool => dealForm x.1 x.2) form (2 ^ 18) 4 :=
  ⟨_, fun k E β π _ z => by
    have A : Ev E z.w (z.a.1.plan.count z.a.1 z.a.2, z.a.1.width) _ _ _ := inferInstance
    exact (A.once (f := fun y => [(false, ceilDiv y.1.1 y.2), (true, ceilDiv y.1.2 y.2)]) fun y =>
      Ev.le (n := 2 ^ 12) (Writes.form inferInstance (by decide) (by decide)) (by decide +kernel)).le (by omega),
    Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.OnBytes.Code.Byte

import Gyre.Party.Proof.AlgebraBlocks
import Gyre.Engine.Proof.Natural
/-! # The program of a task, its rows, and the marks that tags read -/
noncomputable section
namespace Gyre.Party
open Common Classical Finset
open Gyre.Engine (Setup Ext Plan Suite View Event Members programIn rowsOf folds check)
variable {p : Setup}

/-! ## A program reads the values that it counts -/
section Reads
variable {S : Type} [CommRing S] [Algebra Fq S] {τ τ' : ℕ → S}
theorem fold_congr {n m : ℕ} {w : ℕ → Ext Fq} {l l' X Y : ℕ → Ext S} {Z : Ext S} {k} (h : ∀ u < 2 * n - 2, l u = l' u) :
    Engine.fold n m w l X Y Z k = Engine.fold n m w l' X Y Z k := by
  unfold Engine.fold
  dsimp only
  congr 1
  · exact List.flatMap_congr fun u hu => by rw [h u (List.mem_range.1 hu)]
  · funext o; congr 1; funext r; congr 1
    refine sum_congr rfl fun u hu => ?_
    have := mem_range.1 hu
    congr 1
    dsimp only
    split_ifs
    · exact congrArg (Z - ·) (sum_congr rfl fun j hj => by rw [h j (by have := mem_range.1 hj; omega)])
    · rw [h (u - 1) (by omega)]
omit [CommRing S] [Algebra Fq S] in
theorem read_congr (h : ∀ x < 2944, τ x = τ' x) {i : ℕ} (hi : i + 16 ≤ 2944) : Ext.read τ i = Ext.read τ' i :=
  funext fun k => h _ (by have := k.isLt; omega)
theorem folds_congr (h : ∀ x < 2944, τ x = τ' x) (k : Plan S) : ∀ i m w X Y Z, folds τ k i m w X Y Z = folds τ' k i m w X Y Z := by
  have last : ∀ (X Y : ℕ → Ext S) Z c, Engine.fold 2 1 0 (fun u => .read τ (2880 + 16 * u)) (fun j => if j = 0 then X 0 else .read τ 2912)
      (fun j => if j = 0 then Y 0 else .read τ 2928) Z c = Engine.fold 2 1 0 (fun u => .read τ' (2880 + 16 * u))
      (fun j => if j = 0 then X 0 else .read τ' 2912) (fun j => if j = 0 then Y 0 else .read τ' 2928) Z c := fun X Y Z c => by
    rw [read_congr h (i := 2912) (by omega), read_congr h (i := 2928) (by omega)]
    exact fold_congr fun u hu => read_congr h (by omega)
  intro i
  induction i with
  | zero => intro m w X Y Z; rw [folds, folds] <;> first | exact last .. | simp
  | succ i ih =>
    intro m w X Y Z
    rcases m with _ | _ | m
    · rw [folds, folds] <;> first | exact last .. | simp
    · rw [folds, folds] <;> first | exact last .. | simp
    · rw [folds, folds, show folds τ k i ((m + 17) / 16) (fun _ => .of 1) = folds τ' k i ((m + 17) / 16) fun _ => .of 1 from
        funext₃ (ih _ _)]
      exact fold_congr fun u hu => read_congr h (by omega)
theorem check_congr (h : ∀ x < 2944, τ x = τ' x) (cs) (k : Plan S) : check τ cs k = check τ' cs k := by
  simp only [check, folds_congr h]
/-- A program on n values reads no place from n on. -/
theorem programIn_congr (Γ : Suite) (H E) {n : ℕ} (h : ∀ x < n, τ x = τ' x) (s1 : Vec 5 S) (task : Engine.Task p) :
    programIn Γ H E n s1 τ task = programIn Γ H E n s1 τ' task := by
  cases task <;> simp only [programIn] <;> split_ifs with hn
  · have : (fun i : Fin 11544 => τ (2944 + i)) = fun i : Fin 11544 => τ' (2944 + i) := funext fun i => h _ (by have := i.isLt; omega)
    simp only [Engine.keygen, this, check_congr fun x hx => h x (by omega)]
  · rfl
  · rename_i B
    simp only [Engine.sign, check_congr fun x hx => h x (by omega)]
    congr 2
    refine List.map_congr_left fun b hb => congrArg _ (funext fun i => h _ ?_)
    have b1 : b + 1 ≤ (n - 2944) / Γ.len := (List.mem_range.1 hb).trans_le (min_le_right ..)
    have := (Nat.mul_le_mul_left Γ.len b1).trans (Nat.mul_div_le ..)
    have := i.isLt
    rw [Nat.mul_add_one] at *; omega
  · rfl
end Reads

/-! ## Tasks -/
/-- The task on bytes is this task of the engine, as far as programs and sizes read it. -/
def Task.Means (x : Task) : Engine.Task p → Prop
  | .keygen => x.kind = .keygen
  | .sign a w B => x.kind = .sign ∧ (∃ s ∈ x.sharing, s.rho = a.rho ∧ s.t = a.t) ∧ w = x.atOnce - 1 ∧ B = x.attempts
/-- The rows that the code on bytes deals, as a value for the field used of a setup. -/
def rowsUsed (Γ : Suite) (T f : ℕ) : Option ℕ → ℕ → ℕ
  | none, _ => (2944 + 11544) ⌈/⌉ (T - f)
  | some B, m => (2944 + B * Γ.len) ⌈/⌉ (m - f)
variable {x : Task} {task : Engine.Task p} (H : Bytes → Out) (E : Rho → Mat)

theorem rows_eq (h : x.Means task) (hT : x.who.T = p.T) (hf : x.who.f = p.f) (used : p.used = rowsUsed x.suite p.T p.f)
    (M : Members p) (room : x.rows #(listed M) ≤ p.rows) : rowsOf (task, M) = x.rows #(listed M) := by
  rw [← min_eq_right room, rowsOf, used]
  cases task with
  | keygen => simp only [Task.rows, Task.values, show x.kind = _ from h, hT, hf, rowsUsed, reduceCtorEq, if_false]
  | sign a w B => obtain ⟨k, -, -, rfl⟩ := h; simp only [Task.rows, Task.values, k, hf, rowsUsed, if_true]; rfl
theorem rows_le_values (x : Task) (m : ℕ) : x.rows m ≤ x.values := by
  rw [Task.rows]
  generalize (if x.kind = .sign then m else x.who.T) - x.who.f = d
  rcases d.eq_zero_or_pos with rfl | hd
  · simp
  · exact (ceilDiv_le_iff_le_mul hd).2 (Nat.le_mul_of_pos_left _ hd)
/-- In key generation T dealers give the values of a full batch. -/
theorem values_le (k : x.kind ≠ .sign) (few : x.who.f < x.who.T) {d : ℕ} (many : x.who.T ≤ d) (m : ℕ) :
    x.values ≤ x.rows m * (d - x.who.f) := by
  rw [Task.rows, if_neg k, mul_comm]
  exact ((ceilDiv_le_iff_le_mul (by omega)).1 le_rfl).trans (Nat.mul_le_mul_right _ (by omega))
theorem program_eq (h : x.Means task) {n : ℕ} (key : x.kind = .keygen → x.values ≤ n) (fit : x.kind = .sign → x.fit n ≠ 0)
    (s1 : Vec 5 Fq) (τ : ℕ → Fq) : x.program H E n s1 τ = Engine.program x.suite H E n s1 τ task := by
  cases task with
  | keygen =>
    have k : x.kind = .keygen := h
    have := key k
    simp only [Task.values, k] at this
    simp only [Task.program, k, Engine.program, if_pos this]
  | sign a w B =>
    obtain ⟨k, ⟨s, hs, rho, t⟩, rfl, rfl⟩ := h
    have : 2944 ≤ n := by_contra fun c => fit k (by simp [Task.fit, show n - 2944 = 0 by omega])
    simp only [Task.program, k, Option.mem_def.1 hs, Engine.program, if_pos this, rho, t, Task.fit]
/-- The program that a member begins after its test is that of the engine on the embedded points. -/
theorem program_tape (h : x.Means task) (hf : x.who.f = p.f) (few : x.who.f < x.who.T) {m : ℕ} (room : x.rows m ≤ p.rows)
    {D : Finset (Engine.Party p)} (many : x.who.T ≤ #D) (fit : x.kind = .sign → x.fit (x.rows m * (#D - p.f)) ≠ 0)
    (s1 : Vec 5 Fq) {v : List (List Fq)} (len : v.length = #D) :
    x.program H E (x.rows m * (#D - p.f)) s1 (tape (rising D) v p.f) = Engine.program x.suite H E (x.rows m * (#D - p.f)) s1
      (Engine.tape D fun i => embed (x.rows m) (entry (rising D) v (num i))) task := by
  rw [program_eq H E h (fun k => hf ▸ values_le (by simp [k]) few many m) fit, Engine.program_eq, Engine.program_eq]
  exact programIn_congr _ H E (fun _ hx => tape_eq room D len hx) s1 task

/-! ## Marks -/
section Marks
variable {S S' : Type}
/-- The number of the current opening after a node is entered. -/
def shownAt (c : Plan S) (locked : Bool) (shown : ℕ) : ℕ :=
  if c.front.1 = 3 then if ¬ locked then 0 else if c.front.2.2 = [] then shown + 1 else 1 else shown
/-- The node, the lock and the number of the opening on arrival at a node, and after an event. -/
def arrive (c : Plan S) (locked : Bool) (shown : ℕ) : Plan S × Bool × ℕ :=
  (c.settle.1, locked || c.settle.2, shownAt c.settle.1 (locked || c.settle.2) shown)
def advance (y : Plan S × Bool × ℕ) (e : Event p) : Plan S × Bool × ℕ := arrive (y.1.pre e) y.2.1 y.2.2
/-- The same after the events V. -/
def marks (c : Plan S) (V : View p) : Plan S × Bool × ℕ := V.foldl advance (c, false, 0)
theorem marks_append (c : Plan S) (V W : View p) : marks c (V ++ W) = W.foldl advance (marks c V) := List.foldl_append
theorem marks_run (c : Plan S) (V : View p) : ((marks c V).1, (marks c V).2.1) = c.run V := by
  induction V using List.reverseRecOn with
  | nil => rfl
  | append_singleton V e ih => rw [marks_append, Plan.run_snoc, ← ih, Plan.after_eq]; rfl
theorem marks_map (φ : S → S') (c : Plan S) (V : View p) : marks (c.map φ) V = ((marks c V).1.map φ, (marks c V).2) := by
  induction V using List.reverseRecOn with
  | nil => rfl
  | append_singleton V e ih =>
    simp only [marks_append, ih, List.foldl_cons, List.foldl_nil, advance, arrive, Plan.pre_map, Plan.settle_map, shownAt,
      Plan.front_map]
end Marks

/-- What the task, the count of values and the events fix: the kind of the node, the number of values that it opens, its
note, the lock and the number of the opening. -/
def outline (Γ : Suite) (n : ℕ) (task : Engine.Task p) (V : View p) : ℕ × ℕ × Engine.Note × Bool × ℕ :=
  let y := marks (programIn (S := PUnit) Γ H E n 0 0 task) V
  (y.1.front.1, y.1.front.2.1.length, y.1.front.2.2, y.2)
theorem outline_eq {Γ : Suite} (G : Γ.Good) (n : ℕ) (s1 : Vec 5 Fq) (τ : ℕ → Fq) (task : Engine.Task p) (V : View p) :
    let y := marks (Engine.program Γ H E n s1 τ task) V
    outline H E Γ n task V = (y.1.front.1, y.1.front.2.1.length, y.1.front.2.2, y.2) := by
  have : programIn (S := PUnit) Γ H E n 0 0 task = _ := Engine.programIn_map (Engine.forget Fq) G H E n s1 τ task
  simp only [outline, this, marks_map, Plan.front_map, List.length_map, Engine.program_eq]
/-- The kinds of tags read the lock and the number of the opening alone. -/
theorem kinds_eq {r : Run} {locked : Bool} {shown : ℕ} (h : (r.locked, r.shown) = (locked, shown)) :
    Member.echoKind r = (if locked then 3 else 1) ∧ Member.showKind r = if locked then 3 + shown else 2 := by
  cases h; exact ⟨rfl, rfl⟩
end Gyre.Party

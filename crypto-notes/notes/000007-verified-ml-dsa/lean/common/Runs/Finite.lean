import Runs.RunFacts
import Runs.Play
import Orc.Under
/-! A call can ask only finitely many points, so one program gives its events under all oracle functions. -/
namespace MlDsa.Processor.Finite
open Lang Orc Classical

/-- All byte strings of at most n bytes. -/
def strings : Nat → List Bytes
  | 0 => [[]]
  | n + 1 => [] :: (List.range 256).flatMap fun b => (strings n).map (b :: ·)
theorem mem_strings : ∀ (n : Nat) (x : Bytes), x.length ≤ n → (∀ b ∈ x, b < 256) → x ∈ strings n
  | 0, [], _, _ => List.mem_cons_self
  | _ + 1, [], _, _ => List.mem_cons_self
  | n + 1, b :: x, h, k => List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨b, List.mem_range.2 (k b List.mem_cons_self),
      List.mem_map_of_mem (mem_strings n x (Nat.le_of_succ_le_succ h) fun a m => k a (List.mem_cons_of_mem _ m))⟩)
theorem le_sum {l : List Nat} {a : Nat} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | m
    · omega
    · have := ih m; omega
theorem inside_le {l : List (Nat × Nat)} {a n : Nat} (h : inside l a n = true) : n ≤ (l.map (·.2)).sum := by
  obtain ⟨r, m, z⟩ := List.any_eq_true.1 h
  have := le_sum (List.mem_map_of_mem (f := (·.2)) m)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at z this
  omega
variable (c : Call)
def room : Nat := ((c.rights.read ++ c.rights.write).map (·.2)).sum
/-- A list that holds each point that the call can ask. -/
def points : List XQ :=
  c.I.hooks.flatMap fun h => (strings (h.2.2 * room c)).flatMap fun x => (List.range (room c + 1)).map fun j => (h.2.1, x, j)
variable {c} {O O' : Oracle} {s : State}
theorem read_parts {f g : Nat → Nat} : ∀ {l : List Nat} {p : List Bytes}, l.mapM (fun j => c.read s (f j) (g j)) = some p →
    p.flatten.length ≤ l.length * room c ∧ ∀ b ∈ p.flatten, b < 256
  | [], _, h => by cases h; exact ⟨Nat.zero_le _, nofun⟩
  | a :: l, _, h => by
    rw [List.mapM_cons] at h
    obtain ⟨x, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨h3, h4⟩ := read_parts h2
    unfold Call.read at h1
    split at h1
    · next i =>
      cases h1
      have : g a ≤ room c := inside_le i
      refine ⟨?_, fun b m => (List.mem_append.1 m).elim (fun m => ?_) (h4 b)⟩
      · rw [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul, bytes, List.length_map, List.length_range]; omega
      · obtain ⟨k, -, rfl⟩ := List.mem_map.1 m; exact BitVec.isLt _
    · cases h1
theorem xof_same {d : Dom} {x : Bytes} {n : Nat} (h : ∀ j < (n + 63) / 64, O (d, x, j) = O' (d, x, j)) :
    xof (m := Id) O d x n = xof (m := Id) O' d x n := by
  have k : ∀ l : List Nat, (∀ j ∈ l, O (d, x, j) = O' (d, x, j)) →
      l.mapM (m := Id) (fun j => O (d, x, j)) = l.mapM (m := Id) fun j => O' (d, x, j) := fun l z => by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.mapM_cons, List.mapM_cons, z a List.mem_cons_self, ih fun j m => z j (List.mem_cons_of_mem _ m)]
  unfold xof
  rw [k _ fun j m => h j (List.mem_range.1 m)]
theorem lookup_mem {β : Type} {a : Nat} {b : β} : ∀ {l : List (Nat × β)}, l.lookup a = some b → ∃ a', (a', b) ∈ l
  | (k, v) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · cases h; exact ⟨k, List.mem_cons_self⟩
    · obtain ⟨a', m⟩ := lookup_mem h; exact ⟨a', List.mem_cons_of_mem _ m⟩
theorem opt_congr {α β : Type} {x : Option α} {f g : α → OptionT Id β} (h : ∀ a, x = some a → f a = g a) :
    (OptionT.mk (pure x) >>= f : OptionT Id β) = OptionT.mk (pure x) >>= g := by
  cases x with
  | none => rfl
  | some a => exact h a rfl
theorem guard_congr {β : Type} {p : Prop} [Decidable p] {f g : Unit → OptionT Id β} (h : p → f () = g ()) :
    (guard p >>= f : OptionT Id β) = guard p >>= g := by
  unfold guard
  split
  · next k => exact h k
  · rfl
theorem hash_same (h : ∀ q ∈ points c, O q = O' q) {a d k} (m : (a, d, k) ∈ c.I.hooks) :
    c.hash (m := Id) O d k s = c.hash (m := Id) O' d k s := by
  unfold Call.hash
  refine opt_congr fun p e => guard_congr fun i => ?_
  obtain ⟨p1, p2⟩ := read_parts e
  have r : load s.mem (val s c.T.fp + 8 + 8 * (2 * k + 1)) 8 ≤ room c := by
    have := inside_le i.2
    unfold room
    rw [List.map_append, List.sum_append]
    exact Nat.le_trans this (Nat.le_add_left ..)
  rw [xof_same (O := O) (O' := O') fun j lt => h _ (List.mem_flatMap.2 ⟨_, m, List.mem_flatMap.2
    ⟨_, mem_strings _ _ (by rwa [List.length_range] at p1) p2, List.mem_map_of_mem (List.mem_range.2 (by
      dsimp only at lt; generalize load s.mem _ 8 = v at r lt; omega))⟩⟩)]
theorem next_same (h : ∀ q ∈ points c, O q = O' q) (s : State) : c.move O s = c.move O' s := by
  unfold Call.move
  split
  · rfl
  · next e => obtain ⟨a, m⟩ := lookup_mem e; rw [hash_same h m]
  · rfl
theorem runs_same (h : ∀ q ∈ points c, O q = O' q) {l} (r : c.Runs O s l) : c.Runs O' s l := by
  induction r with
  | back a => exact .back a
  | stuck a b => exact .stuck a (next_same h _ ▸ b)
  | step a b _ ih => exact .step a (next_same h _ ▸ b) ih

/-- The function with the values ys at the points l. -/
noncomputable def table : List XQ → List Chunk → Oracle
  | x :: l, y :: ys => fun q => if q = x then y else table l ys q
  | _, _ => fun _ _ => 0
theorem table_map (O : Oracle) : ∀ (l : List XQ), ∀ q ∈ l, O q = table l (l.map O) q
  | x :: l, q, m => by
    rw [List.map_cons, table]
    dsimp only
    split
    · next e => rw [e]
    · next e => exact table_map O l q ((List.mem_cons.1 m).resolve_left e)
noncomputable def whole (c : Call) (s : State) : Orc Events :=
  (Problems.askAll (points c)).map fun ys => if h : ∃ l, c.Runs (table (points c) ys) s l then choose h else [.fault]
theorem whole_gives : (∀ l, c.Runs O s l → Gives O (whole c s) l) ∧ ((¬ ∃ l, c.Runs O s l) → Gives O (whole c s) [.fault]) := by
  have k := (gives_askAll O (points c)).map fun ys => if h : ∃ l, c.Runs (table (points c) ys) s l then choose h else [.fault]
  refine ⟨fun l r => ?_, fun n => ?_⟩
  · have r' := runs_same (table_map O _) r
    rwa [dif_pos ⟨l, r'⟩, (choose_spec (⟨l, r'⟩ : ∃ l, c.Runs _ s l)).unique r'] at k
  · rwa [dif_neg fun ⟨l, r⟩ => n ⟨l, runs_same (fun q m => (table_map O _ q m).symm) r⟩] at k

/-- Reads each point that the call can ask, then gives the events of the run, or a fault if there is none. -/
noncomputable def calls {ι ε : Type} (B : ι → Binary ε) (code : ε → Proc) : Callee ι ε :=
  fun x e ins => whole (x.2.call (B x.1) code e ins) (x.2.start e ins)
end MlDsa.Processor.Finite
/-- **For all binaries this program follows the relation and counts a call that never stops as a fault.** -/
theorem MlDsa.Processor.callee {ι ε : Type} (B : ι → Binary ε) (code : ε → Lang.Proc) :
    Plays B code (Finite.calls B code) ∧ Strict B code (Finite.calls B code) :=
  ⟨fun _ _ _ _ => Finite.whole_gives.1, fun _ _ _ _ => Finite.whole_gives.2⟩

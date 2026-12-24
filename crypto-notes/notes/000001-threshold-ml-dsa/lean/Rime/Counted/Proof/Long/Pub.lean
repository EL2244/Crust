import Rime.Counted.Proof.Long.Str
open Cost Rime.Counted.Witness Rime.Encoding
noncomputable section
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4000
namespace Rime.Counted.Long
open Classical Cost.Val Rime.Counted.Strings
open Rime
open Common (Bytes Vec Fq)
open Rime.Encoding (digs wide)
open Cost.Data (code)
variable {α : Type} {x : Caps} {E : Library} {d : ℕ}

theorem cells_le [Data α] : ∀ l : List α, 2 * l.length + 1 ≤ (code l).size
  | [] => le_rfl
  | a :: l => by
    have := cells_le l; have : 1 ≤ (code a).size := by cases code a <;> exact Nat.le_add_left _ _
    change _ ≤ (code a).size + (code l).size + 1; simp only [List.length_cons]; omega
theorem flat_le [Data α] {f : α → Bytes} : ∀ l : List α, (∀ a ∈ l, 8 * (f a).length ≤ (code a).size + d) →
    8 * (l.flatMap f).length + 1 ≤ (code l).size + d * l.length
  | [], _ => le_rfl
  | a :: l, H => by
    have := flat_le l fun y hy => H y (by simp [hy]); have := H a (by simp)
    change _ ≤ (code a).size + (code l).size + 1 + _
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]; omega
theorem turn_size [Data α] (l : List α) : (code l.reverse).size = (code l).size := by
  have : ∀ l o : List α, (code (l ++ o)).size + 1 = (code l).size + (code o).size := fun l o => by
    induction l with
    | nil => exact Nat.add_comm _ 1
    | cons y l ih => change (code y).size + (code (l ++ o)).size + 1 + 1 = (code y).size + (code l).size + 1 + _; omega
  induction l with
  | nil => rfl
  | cons y l ih =>
    have := this l.reverse [y]
    change _ = _ + ((code y).size + 1 + 1) at this
    change _ = (code y).size + (code l).size + 1; rw [List.reverse_cons]; omega
theorem pub_at (h : x.ρ ∈ Rime.rows) : Made 4300 fun g => ∀ E (P : Public x.G), (code P).size < 2 ^ 257 →
    Ev E (code P) (x.C.code (.h (.publicValues P))) (sized ((code P).size + 323200)) g (649 * (code P).size + 18500000) := by
  apply Exists.intro; refine ⟨fun E P hs => ?_, ?_⟩
  · obtain ⟨a, b, u, r⟩ := P
    generalize e : (pieceSets x.G).map (fun C => Wide.of (r C)) = l
    generalize e' : List.ofFn u = i
    have cl : code ((pieceSets x.G).map r) = code l := by
      rw [← e]; induction pieceSets x.G with
      | nil => rfl
      | cons C l ih => exact congrArg₂ pair (code_of _).symm ih
    have ll : l.length ≤ 10 := by rw [← e, List.length_map]; exact parts_le h
    have li : i.length ≤ 5 := by rw [← e', List.length_ofFn]; exact (row_small h).1
    have c₀ : code (⟨a, b, u, r⟩ : Public x.G) = pair (code a) (pair (code b) (pair (code i) (code l))) := by rw [← cl, ← e']; rfl
    have e₀ : x.C.code (.h (.publicValues ⟨a, b, u, r⟩)) = Encoding.frame "rime/keygen/public" [(a.bytes ++ b.bytes) ++ (i.flatMap idBytes ++ l.flatMap Encoding.wide)] := by
      subst e e'
      change Encoding.frame "rime/keygen/public" [publicBytes _ _] = _
      simp only [publicBytes, idsBytes, List.ofFn_eq_map, List.flatMap_map, List.append_assoc]; rfl
    rw [c₀] at hs
    rw [e₀, c₀]
    have sa := b_size a; have sb := b_size b
    simp only [Val.size] at hs ⊢
    have ok (y) (hy : y ∈ i) : (code y).size < 2 ^ 257 := (part_le hy).trans_lt (by omega)
    have l₁ := flat_le (d := 0) (f := idBytes) i fun y hy => by have := (id_ev (E := E) y (ok y hy)).2; omega
    have l₂ := flat_le (d := 32255) (f := Encoding.wide) l fun y _ => by
      have := cells_le (List.ofFn y); rw [List.length_ofFn] at this; rw [wide_len]; change _ ≤ (code (List.ofFn y)).size + _; omega
    have l₃ := Encoding.flat_len _ _ wide_len l
    let V := pair (code a) (pair (code b) (pair (code i) (code l)))
    have W : Ev E V l (many (sized 39937) l.length) (.comp .snd (.comp .snd .snd)) 5 :=
      ⟨_, _, rfl, many_code fun y _ => ⟨rfl, (Small.out y).trans (by decide +kernel)⟩, le_rfl⟩
    obtain ⟨j₁, hj₁, e₁⟩ := ev_exact (Ev.exactly (rows_ev 4 wide_len W wide_body (by omega) le_rfl))
    have := (by unfold rowsSteps; decide +kernel : ∀ k ≤ 10, rowsSteps (8 * 4416) k 4 2400000 ≤ 1535000 * k + 18300000) _ ll
    obtain ⟨j₂, hj₂, e₂⟩ := ev_exact (turn_ev (E := E) (v := V) (l := i) (c := .comp .fst (.comp .snd .snd)) (s := 3) ⟨_, _, rfl, rfl, le_rfl⟩
      (Nat.size_le.2 (by omega)))
    obtain ⟨j₃, hj₃, e₃⟩ := again_cats (E := E) (t := 633) (d := 0) (g := idCode) (f := idBytes) i.reverse (l.flatMap Encoding.wide) (by simpa using li)
      fun y hy => have hy := List.mem_reverse.1 hy; ⟨(id_ev y (ok y hy)).1.le (Nat.le_add_right ..), (id_ev (E := E) y (ok y hy)).2, ok y hy⟩
    rw [List.reverse_reverse, ← rounds_code] at e₃
    rw [turn_size, List.length_reverse] at hj₃
    have := Nat.mul_le_mul_right (2 * (code i).size) (show i.length - 1 ≤ 4 by omega)
    have := Nat.mul_le_mul_right (16 * (l.flatMap Encoding.wide).length) li
    have Y : Ev E V (i.flatMap idBytes ++ l.flatMap Encoding.wide) exact _ _ :=
      ⟨_, _, run_after (c' := .snd) (run_after (c' := .loop _) (run_after (c' := .pair .fst .id) (run_two e₂ e₁) rfl) e₃) rfl, rfl, le_rfl⟩
    have A : Ev E V a.bytes exact .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    have B : Ev E V b.bytes exact (.comp .fst .snd) 3 := ⟨_, _, rfl, rfl, le_rfl⟩
    have F := framed heads.2 (cat_ev (s := 9) A B (by rw [bytes_length]; omega)) Y (by simp) (by rw [List.length_append]; omega)
    simp only [List.length_append, bytes_length] at F
    exact Ev.mono F (fun _ u => sized_le (by omega) u) (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem pub_made (x : Caps) : Made 4300 fun g => ∀ E, x.ρ ∈ Rime.rows → ∀ P : Public x.G, (code P).size < 2 ^ 257 →
    Ev E (code P) (x.C.code (.h (.publicValues P))) (sized ((code P).size + 323200)) g (649 * (code P).size + 18500000) :=
  Made.imp (Made.when (H := x.ρ ∈ Rime.rows) pub_at) fun _ H E h => H h E
end Rime.Counted.Long

import Small.GlueRun
import Small.Stmt
/-! A calling program that keeps its rules exists. -/
namespace Small
open Threshold Threshold.Processor
open Lang

namespace Void
theorem rd_table (n : Nat) (g : Nat → Nat) (a : Nat) : rd ((Array.range n).map g) a = if a < n then g a else 0 := by
  by_cases h : a < n <;> simp [rd, h]
theorem memory (f : Nat → Nat → Nat) :
    ∃ m : Array Nat, m.size = 12 * 2 ^ 40 ∧ ∀ j o, j < 12 → o < 2 ^ 40 → rd m (j * 2 ^ 40 + o) = f j o := by
  have k : ∀ (n : Nat) (g : Nat → Nat), ∃ m : Array Nat, m.size = n ∧ ∀ a < n, rd m a = g a := fun n g =>
    ⟨(Array.range n).map g, by simp, fun a h => by rw [rd_table, if_pos h]⟩
  obtain ⟨m, a, b⟩ := k (12 * 2 ^ 40) fun a => f (a / 2 ^ 40) (a % 2 ^ 40)
  refine ⟨m, a, fun j o hj ho => ?_⟩
  rw [b _ (by omega), show (j * 2 ^ 40 + o) / 2 ^ 40 = j by omega, show (j * 2 ^ 40 + o) % 2 ^ 40 = o by omega]
theorem load_of {m : Array Nat} {a n v : Nat} (h : ∀ j < n, rd m (a + j) % 256 = v / 256 ^ j % 256) : load m a n = v % 2 ^ (8 * n) := by
  rw [← load_store (m := zeros n) (a := 0) (by simp [zeros])]
  refine load_congr fun j hj => ?_
  rw [h j hj, rd_store, if_pos (by simp [zeros]; omega), Nat.mod_mod, Nat.zero_add, Nat.sub_zero]
theorem map_getD (A : List Nat) {n : Nat} (h : n ≤ A.length) : (List.range n).map (A.getD · 0) = A.take n := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  have : i < A.length := by simp at h1; omega
  simp [List.getD_eq_getElem?_getD, this]
/-- Byte o of the words W. -/
def word (W : List Nat) (o : Nat) : Nat := W.getD (o / 8) 0 / 256 ^ (o % 8) % 256
theorem load_word {m : Array Nat} {b k : Nat} {W : List Nat} (h : ∀ o < 2 ^ 40, rd m (b + o) = word W o) (hk : k < 2 ^ 30)
    (hW : ∀ x ∈ W, x < 2 ^ 64) : load m (b + 8 * k) 8 = W.getD k 0 := by
  rw [load_of (v := W.getD k 0) fun j hj => by
    rw [Nat.add_assoc, h _ (by omega), word, show (8 * k + j) / 8 = k by omega, show (8 * k + j) % 8 = j by omega, Nat.mod_mod]]
  refine Nat.mod_eq_of_lt ?_
  rw [List.getD_eq_getElem?_getD]
  cases e : W[k]? with
  | none => decide
  | some x => exact hW x (List.mem_of_getElem? e)
theorem bytes_of {m : Array Nat} {b : Nat} {l : Bytes} (h : ∀ o < 2 ^ 40, rd m (b + o) = l.getD o 0) (hl : l.length < 2 ^ 40)
    (hb : ∀ x ∈ l, x < 256) : bytes m b l.length = l := by
  refine List.ext_getElem (by simp [bytes]) fun i h1 h2 => ?_
  simp only [bytes, List.getElem_map, List.getElem_range]
  rw [h i (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  exact Nat.mod_eq_of_lt (hb _ (List.getElem_mem h2))
theorem length_flat {α : Type} (l : List α) (f : α → List Nat) (h : ∀ x, 1 ≤ (f x).length ∧ (f x).length ≤ 2) :
    l.length ≤ (l.flatMap f).length ∧ (l.flatMap f).length ≤ 2 * l.length := by
  induction l with
  | nil => simp
  | cons x l ih => have := h x; simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega

def arr : List Nat := [4 * 2 ^ 40, 5 * 2 ^ 40, 6 * 2 ^ 40, 7 * 2 ^ 40, 8 * 2 ^ 40, 9 * 2 ^ 40]
def args (h : Head) (lens : List Nat) : List Nat :=
  2 * 2 ^ 40 :: 3 * 2 ^ 40 :: ((h.params.zip (arr.zip lens)).flatMap fun (p, a, n) => if p.size.isSome then [a] else [a, n])
def reg (T : Target) (A : List Nat) (r : Nat) : Nat :=
  if r = T.sp then 11 * 2 ^ 40 + 16 - over T else if r = 30 then 4 else A.getD (T.args.idxOf r) 0
def place (T : Target) (h : Head) (lens : List Nat) : Place :=
  ⟨1 * 2 ^ 40, 2 * 2 ^ 40, 3 * 2 ^ 40, arr, [0, 1, 2, 3], 4, (Array.range 64).map (reg T (args h lens))⟩

theorem ready (c : Call) (ins : List Bytes) (hT : Two c.T) (hP : c.P = place c.T c.head c.lens) (hl : c.lens = ins.map (·.length))
    (hb : ∀ b ∈ c.I.bytes, b < 256) (hI : c.I.bytes.length < 2 ^ 32 ∧ c.I.stack < 2 ^ 32 ∧ c.work < 2 ^ 32)
    (h6 : c.head.params.length = 6) (h6' : ins.length = 6) (hi : ∀ b ∈ ins, b.length ≤ 2 ^ 32 ∧ ∀ x ∈ b, x < 256) :
    ∃ s, c.Ready s ins := by
  have eA : c.args = args c.head c.lens := by rw [Call.args, hP]; rfl
  have lA : 8 ≤ c.args.length ∧ c.args.length ≤ 14 := by
    have := length_flat (c.head.params.zip (arr.zip c.lens)) (fun (p, a, n) => if p.size.isSome then [a] else [a, n])
      fun (p, a, n) => by dsimp only; split <;> simp
    rw [List.length_zip, List.length_zip, h6, hl, List.length_map, h6'] at this
    rw [eA, args, List.length_cons, List.length_cons, hl]
    simp only [arr, List.length_cons, List.length_nil, Nat.min_self] at this ⊢
    omega
  have bA : ∀ x ∈ c.args, x < 2 ^ 64 := by
    rw [eA, args]
    simp only [List.forall_mem_cons, List.mem_flatMap]
    refine ⟨by decide, by decide, ?_⟩
    rintro x ⟨⟨p, a, n⟩, hx, k⟩
    obtain ⟨ha, hn⟩ := List.of_mem_zip (List.of_mem_zip hx).2
    have a1 : a < 2 ^ 64 := (by decide : ∀ a ∈ arr, a < 2 ^ 64) a ha
    have n1 : n < 2 ^ 64 := by
      rw [hl] at hn; obtain ⟨b, h1, rfl⟩ := List.mem_map.1 hn; have := (hi b h1).1; omega
    dsimp only at k
    split at k <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at k
    · omega
    · omega
  have tf : c.T.sp < 64 ∧ c.T.sp ≠ 30 ∧ c.T.args.length ≤ 8 ∧ (∀ r ∈ c.T.args, r < 64 ∧ r ≠ c.T.sp ∧ r ≠ 30) ∧
      c.T.args.map (c.T.args.idxOf ·) = List.range c.T.args.length ∧ over c.T ≤ 8 ∧ (c.T.pushes = true → over c.T = 8) := by
    rcases hT with e | e <;> rw [e] <;> decide
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := tf
  have rr : ∀ r, rd c.P.regs r = if r < 64 then reg c.T c.args r else 0 := fun r => by rw [hP, eA]; exact rd_table ..
  have ov : c.over = over c.T := rfl
  have tp : c.top = 11 * 2 ^ 40 + 16 - over c.T := by rw [Call.top, rr, if_pos t1, reg, if_pos rfl]
  let W := 0 :: 4 :: c.args.drop c.T.args.length
  have bW : ∀ x ∈ W, x < 2 ^ 64 := by
    simp only [W, List.forall_mem_cons]
    exact ⟨by decide, by decide, fun x hx => bA x (List.mem_of_mem_drop hx)⟩
  obtain ⟨m, ms, hm⟩ := memory fun j o => if j = 1 then c.I.bytes.getD o 0 else if j = 2 then word [0, 1, 2, 3] o
    else if j = 11 then word W o else (ins.getD (j - 4) []).getD o 0
  have w11 := fun k hk => load_word (m := m) (b := 11 * 2 ^ 40) (k := k) (W := W) (fun o ho => hm 11 o (by decide) ho) hk bW
  have pc : c.P.code = 1 * 2 ^ 40 := by rw [hP]; rfl
  have pi : c.P.io = 2 * 2 ^ 40 := by rw [hP]; rfl
  have pw : c.P.work = 3 * 2 ^ 40 := by rw [hP]; rfl
  have pa : c.P.arr = arr := by rw [hP]; rfl
  have ps : c.P.caller = [0, 1, 2, 3] := by rw [hP]; rfl
  have pb : c.P.back = 4 := by rw [hP]; rfl
  match ins, h6', hl, hi, hm with
  | [b0, b1, b2, b3, b4, b5], _, hl, hi, hm =>
    simp only [List.forall_mem_cons] at hi
    obtain ⟨i0, i1, i2, i3, i4, i5, -⟩ := hi
    have rg : c.rights = ⟨[(1 * 2 ^ 40, c.I.bytes.length), (2 * 2 ^ 40, 32), (11 * 2 ^ 40 + 16, 8 * (c.args.length - c.T.args.length)),
        (6 * 2 ^ 40, b2.length), (7 * 2 ^ 40, b3.length), (8 * 2 ^ 40, b4.length), (9 * 2 ^ 40, b5.length)],
        [(3 * 2 ^ 40, c.work), (4 * 2 ^ 40, b0.length), (5 * 2 ^ 40, b1.length)], (c.top - c.I.stack, c.I.stack + c.over)⟩ := by
      rw [Call.rights, pc, pi, pw, pa, hl, show c.top + c.over = 11 * 2 ^ 40 + 16 by omega]; rfl
    refine ⟨⟨c.P.regs, none, c.P.code + c.entry, m, 0, ⟨fun _ => 0, fun _ => 0, 0⟩⟩, ⟨rfl, rfl, rfl⟩, ⟨hl, by rw [pa]; rfl, by rw [ps]; rfl⟩, ⟨?_, by rw [pc]⟩, ?_, ?_,
      ⟨by rw [hP]; simp [place], fun r => ?_, ?_, fun _ _ => rfl⟩, ⟨by omega, by omega, ?_⟩, ?_, ?_, ?_⟩
    · rw [pc]; exact bytes_of (fun o ho => hm 1 o (by decide) ho) (by omega) hb
    · rw [pi, ps]
      have := fun k hk => load_word (m := m) (b := 2 * 2 ^ 40) (k := k) (W := [0, 1, 2, 3]) (fun o ho => hm 2 o (by decide) ho) hk
        (by decide)
      exact (List.map_congr_left fun k hk => this k (by have := List.mem_range.1 hk; omega)).trans rfl
    · rw [pa, hl]
      simp only [arr, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right]
      rw [bytes_of (l := b0) (fun o ho => hm 4 o (by decide) ho) (by omega) i0.2,
        bytes_of (l := b1) (fun o ho => hm 5 o (by decide) ho) (by omega) i1.2,
        bytes_of (l := b2) (fun o ho => hm 6 o (by decide) ho) (by omega) i2.2,
        bytes_of (l := b3) (fun o ho => hm 7 o (by decide) ho) (by omega) i3.2,
        bytes_of (l := b4) (fun o ho => hm 8 o (by decide) ho) (by omega) i4.2,
        bytes_of (l := b5) (fun o ho => hm 9 o (by decide) ho) (by omega) i5.2]
    · have : rd c.P.regs r < 2 ^ 64 := by
        rw [rr, reg]
        split
        · split
          · omega
          · split
            · omega
            · rw [List.getD_eq_getElem?_getD]
              cases e : c.args[c.T.args.idxOf r]? with
              | none => decide
              | some x => exact bA x (List.mem_of_getElem? e)
        · omega
      show rd c.P.regs r < _
      split <;> omega
    · rw [← map_getD _ (by omega), ← t5, List.map_map]
      refine List.map_congr_left fun r hr => ?_
      obtain ⟨x, y, z⟩ := t4 r hr
      show rd c.P.regs r = _
      rw [rr, if_pos x, reg, if_neg y, if_neg z]; rfl
    · have := map_getD (c.args.drop c.T.args.length) (Nat.le_refl _)
      rw [List.take_length, List.length_drop] at this
      rw [← this]
      refine List.map_congr_left fun k hk => ?_
      have := List.mem_range.1 hk
      show load m _ 8 = _
      rw [show c.top + c.over + 8 * k = 11 * 2 ^ 40 + 8 * (k + 2) by omega, w11 _ (by omega)]; rfl
    · rw [pb]
      split
      · rename_i e
        have := t7 e
        show load m _ 8 = _
        rw [show c.top = 11 * 2 ^ 40 + 8 * 1 by omega, w11 _ (by omega)]; rfl
      · show rd c.P.regs 30 = _
        rw [rr, if_pos (by decide), reg, if_neg t2.symm, if_pos rfl]
    · rw [rg]
      simp only [List.pairwise_cons, List.forall_mem_cons, List.cons_append, List.nil_append, List.not_mem_nil, false_imp_iff,
        implies_true, List.Pairwise.nil, and_true, apart, ms]
      omega
    · rw [pb, ps, pc]
      refine ⟨by decide, ?_⟩
      simp only [List.drop_one, List.tail_cons, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, apart]
      omega
end Void

theorem caller_exists {ε : Type} (B : Binary ε) (code : ε → Proc) (hT : Two B.T) (hb : ∀ b ∈ B.I.bytes, b < 256)
    (hI : B.I.bytes.length < 2 ^ 32 ∧ B.I.stack < 2 ^ 32 ∧ ∀ e, (B.entry e).2 < 2 ^ 32) (h6 : ∀ e, (code e).head.params.length = 6) :
    ∃ H : Caller ε, H.Ok B code := by
  classical
  let c := fun e (ins : List Bytes) => B.call code e (Void.place B.T (code e).head (ins.map (·.length))) ins (fun _ => true) id true
  refine ⟨⟨fun e lens => Void.place B.T (code e).head lens,
    fun e ins => if h : ∃ s, (c e ins).Ready s ins then h.choose else { r := #[], flag := none, ip := 0, mem := #[] }, fun _ _ => id⟩, fun e ins hi hf => ?_⟩
  have l : ins.length = 6 := by
    simp only [Head.fits, Bool.and_eq_true, beq_iff_eq, List.length_map] at hf
    rw [hf.1.2, h6]
  have h : ∃ s, (c e ins).Ready s ins := Void.ready _ ins hT rfl rfl hb ⟨hI.1, hI.2.1, hI.2.2 e⟩ (h6 e) l hi
  show (c e ins).Ready (dite _ _ _) ins
  rw [dif_pos h]
  exact h.choose_spec

end Small

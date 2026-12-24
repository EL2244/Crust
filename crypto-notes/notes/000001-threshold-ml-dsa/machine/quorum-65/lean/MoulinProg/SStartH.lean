import MoulinProg.SStartA
import MoulinProg.LBytes
import MoulinProg.SAdm
/-! Facts on strings of bytes for the starts. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)

namespace Sb
theorem sl3 {a : Vec} {o : Nat} (h : o + 3 ≤ a.size) : (slice a o 3).toList = [rd a o, rd a (o + 1), rd a (o + 2)] := by
  rw [toList_slice_map h]; rfl
theorem sl2 {a : Vec} {o : Nat} (h : o + 2 ≤ a.size) : (slice a o 2).toList = [rd a o, rd a (o + 1)] := by
  rw [toList_slice_map h]; rfl
theorem le_num : ∀ {b : Bytes}, (∀ x ∈ b, x < 256) → Moulin.le b.length (num b) = b
  | [], _ => rfl
  | x :: b, h => by
    have ih := le_num (b := b) fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    have e : num (x :: b) = x + 256 * num b := rfl
    have d : (x + 256 * num b) / 256 = num b := by omega
    rw [Moulin.le, tab] at ih
    rw [e, Moulin.le, tab, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine List.cons_eq_cons.2 ⟨by rw [Nat.pow_zero, Nat.div_one]; omega, Eq.trans (List.map_congr_left fun i _ => ?_) ih⟩
    show (x + 256 * num b) / 256 ^ (i + 1) % 256 = num b / 256 ^ i % 256
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, d]
theorem num_lt : ∀ {b : Bytes}, (∀ x ∈ b, x < 256) → num b < 256 ^ b.length
  | [], _ => Nat.zero_lt_one
  | x :: b, h => by
    have ih := num_lt (b := b) fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    show x + 256 * num b < 256 ^ (b.length + 1)
    rw [Nat.pow_succ]; omega
theorem bytesOf_yAt {a : Vec} {o : Nat} (b : Bnd a 256) (h : o + 64 ≤ a.size) : (slice a o 64).toList = bytesOf (yAt a.toList o) :=
  Pf.bytesOf_fin b h
theorem octs {a : Vec} {n : Nat} (h : a.size = n) (b : Bnd a 256) : Octs n a.toList := ⟨by rw [length_toList', h], fun _ hx => b.mem hx⟩
theorem take_coins (b : Big) : b.take 32 = bytesOf (coinsOf b) := by
  rw [Big.take]
  apply List.ext_getElem (by simp [tab, bytesOf])
  intro i h1 h2
  have hi : i < 32 := by simpa [tab] using h1
  simp only [tab, bytesOf, List.getElem_map, List.getElem_range, List.getElem_finRange, Big.byte, coinsOf]
  rw [dif_pos (by omega)]; rfl
theorem bytesOf_key {x : Bytes} (l : x.length = 32) (b : IsBytes x) : bytesOf (key32 x) = x := by
  apply List.ext_getElem (by simp [bytesOf, l])
  intro i h1 h2
  have e : x.getD i 0 = x[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
  simp only [bytesOf, List.getElem_map, List.getElem_finRange, key32, Fin.val_ofNat]
  exact (congrArg (· % 256) e).trans (Nat.mod_eq_of_lt (b _ (List.getElem_mem _)))
theorem le20 : Moulin.le 2 0 = [0, 0] := rfl
/-- A string moves with the bytes that hold it. -/
theorem has_move {a c : Vec} {u v : Nat} {b : Bytes} (h : Has a u b) (s : v + b.length ≤ c.size)
    (e : ∀ k, k < b.length → rd c (v + k) = rd a (u + k)) : Has c v b :=
  has_iff.2 ⟨s, fun k hk => (e k hk).trans ((has_iff.1 h).2 k hk)⟩
theorem has_rows {α : Type} {F : α → Bytes} {n : Nat} {a : Vec} : ∀ {L : List α} {o : Nat}, (∀ x ∈ L, (F x).length = n) → Has a o (L.flatMap F) →
    ∀ k (hk : k < L.length), Has a (o + n * k) (F L[k])
  | [], _, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | x :: L, o, hF, h, k, hk => by
    rw [List.flatMap_cons, has_append, hF x List.mem_cons_self] at h
    cases k with
    | zero => exact h.1
    | succ k =>
      have := has_rows (fun y hy => hF y (List.mem_cons_of_mem _ hy)) h.2 k (by simpa using hk)
      rw [show o + n * (k + 1) = o + n + n * k by rw [Nat.mul_succ]; omega]
      exact this
theorem ld3_spec (s : Vec) (h : s.size = 3) (b : Bnd s 256) :
    j_ld3.Does O [] [s] fun r _ => r = rd s 0 + rd s 1 * 2 ^ 8 + rd s 2 * 2 ^ 16 := by
  vc_start; vc; omega
theorem has_q {a : Vec} {o : Nat} {l : List Fq} (h : Has a o (encQ l)) {i : Nat} (hi : i < l.length) :
    rd a (o + 3 * i) + rd a (o + 3 * i + 1) * 2 ^ 8 + rd a (o + 3 * i + 2) * 2 ^ 16 = (l.getD i 0).val := by
  have e := (has_iff.1 (has_rows (F := fun a : Fq => Moulin.le 3 a.val) (n := 3) (fun _ _ => length_le _ _) h i hi)).2
  rw [length_le] at e
  have e0 : rd a (o + 3 * i) = (l[i]).val / 256 ^ 0 % 256 := e 0 (by decide)
  have e1 : rd a (o + 3 * i + 1) = (l[i]).val / 256 ^ 1 % 256 := e 1 (by decide)
  have e2 : rd a (o + 3 * i + 2) = (l[i]).val / 256 ^ 2 % 256 := e 2 (by decide)
  have := valQ_lt l[i]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, e0, e1, e2]
  omega
theorem bound_lt (o : Ops) (r : Bytes) : Moulin.bound o r < 2 ^ 512 := by
  have := num_lt (b := bytesOf (o.H (255 :: r))) (Pf.bytesOf_lt _)
  rw [show (bytesOf (o.H (255 :: r))).length = 64 by simp [bytesOf]] at this
  exact Nat.lt_of_lt_of_eq this (by rw [show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul])
theorem le_bound (o : Ops) (r : Bytes) : Moulin.le 64 (Moulin.bound o r) = bytesOf (o.H (255 :: r)) := by
  have := le_num (b := bytesOf (o.H (255 :: r))) (Pf.bytesOf_lt _)
  rwa [show (bytesOf (o.H (255 :: r))).length = 64 by simp [bytesOf]] at this
theorem bound_spec {o : Ops} (T : Tied O o) (t : E2E.Head) (nm : Option Y) (ro : Bytes) (tk r : Vec) (l : Nat) (ht : t.kind ≠ .batch)
    (hw : t.w = Moulin.bound o ro) (er : r.toList = ro) (lr : 64 ≤ r.size) (st : tk.size = 4928) (hl : l ≤ 4864) (e : (slice tk 0 l).toList = front t nm) :
    j_bound.Does O [l] [tk, r] fun x out => (out 0).size = 4928 ∧ x ≤ 4928 ∧ (slice (out 0) 0 x).toList = encTask t nm := by
  vc_start
  vc
  have z : tk'.toList = Moulin.le 64 t.w := by
    rw [xof_tk', hw, le_bound, Pf.stream_64, ← er, show (wr (Lang.zeros 1) 0 255).toList = [255] by decide]
    exact congrArg bytesOf (T.H _ (by simp; omega))
  have a : Has tk 0 (front t nm) := Has.of_slice e (by omega)
  have ln : (front t nm).length = l := by rw [← e, length_toList', size_slice (by omega)]
  have g := grow (b := tk') (o := l) a ln (by omega)
  rw [z, task_run ht] at g
  have lt : (encTask t nm).length = l + 64 := by rw [← task_run ht, List.length_append, ln, length_le]
  refine ⟨by rw [size_splice, st], by omega, ?_⟩
  rw [← lt]; exact g.slice
end Sb
end Threshold.JPf

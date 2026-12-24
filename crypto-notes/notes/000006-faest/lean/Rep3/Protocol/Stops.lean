import Rep3.Protocol.Tape
import Rep3.Protocol.Paths
import Rep3.Protocol.CheckPoly
import Rep3.Spec.Completeness
/-! Step V1 rarely stops. -/
namespace Faest.Rep3.Three.Live
open List (range)
open Thr.Shamir (Deg)

theorem repeat_square (k) (x : K) : Nat.repeat (fun x => x * x) k x = x ^ 2 ^ k := by
  induction k with
  | zero => exact (Lean.Grind.Semiring.pow_one x).symm
  | succ k ih => rw [Nat.repeat, ih, Nat.pow_succ, Nat.mul_two]; exact (Lean.Grind.Semiring.pow_add ..).symm

theorem rare_subfield {k} (h : 1 ≤ k) : avg (fun x : K => ind (Nat.repeat (fun x => x * x) k x = x)) ≤ ((2 ^ k : Nat) : Rat) / 2 ^ 128 := by
  have d : Deg (2 ^ k) fun x : K => x :=
    ((Deg.pow 1).congr Lean.Grind.Semiring.pow_one).mono (Nat.pow_le_pow_right (n := 2) (by decide) h)
  refine Rat.le_trans (avg_mono fun x => ind_mono fun e => ?_) (Chk.roots_of_leading d (a := (1 : K)) (by decide))
  rw [repeat_square] at e
  show x + (1 : K) * x ^ 2 ^ k = 0
  rw [e, K.one_mul, K.add_self]

theorem reg_element {n i} (h : i < n) {a : Bits} (l : a.length = 128 * n) : Reg fun v : BitVec (128 * n) => element (a ⊻ toBits v) i := by
  refine ((Reg.gf_add_left (element a i)).comp (Reg.gf_mk.comp (Reg.extract (128 * i) 128 (by omega)))).congr fun v => ?_
  rw [element_xor (by simp [l])]
  refine congrArg (element a i + GF.mk ·) (bv_ext fun k _ => ?_)
  rw [BitVec.getLsbD_extractLsb', getLsbD_ofBits, getD_eq_bitAt, bitAt_drop, bitAt_toBits]

theorem frac_nonneg (n : Nat) : (0 : Rat) ≤ n / 2 ^ 128 := Chk.frac_nn n

theorem frac_add {a b : Rat} {m n : Nat} (x : a ≤ m / 2 ^ 128) (y : b ≤ n / 2 ^ 128) : a + b ≤ ((m + n : Nat) : Rat) / 2 ^ 128 := by
  rw [Rat.natCast_add, Rat.div_def, Rat.add_mul, ← Rat.div_def, ← Rat.div_def]
  exact Rat.le_trans (Rat.add_le_add_right.2 x) (Rat.add_le_add_left.2 y)

theorem union {α ι : Type} [Enum α] (l : List ι) (q : ι → α → Prop) (w : ι → Nat) (h : ∀ i ∈ l, avg (fun a => ind (q i a)) ≤ (w i : Rat) / 2 ^ 128) :
    avg (fun a => ind (∃ i ∈ l, q i a)) ≤ ((l.map w).sum : Nat) / 2 ^ 128 := by
  refine Rat.le_trans (avg_ind_exists_le l q) ?_
  induction l with
  | nil => exact frac_nonneg 0
  | cons i l ih => exact frac_add (h i (.head _)) (ih fun j m => h j (.tail _ m))

theorem never {α : Type} [Enum α] {q : α → Prop} (h : ∀ a, ¬ q a) (n : Nat) : avg (fun a => ind (q a)) ≤ (n : Rat) / 2 ^ 128 := by
  rw [avg_congr fun a => ind_false (h a), avg_zero]; exact frac_nonneg n

theorem rare_any {n k} (hk : 1 ≤ k) {a : Bits} (l : a.length = 128 * n) :
    avg (fun v : BitVec (128 * n) => ind (((range n).any fun i => element (a ⊻ toBits v) i = 0 ∨
      i = 0 ∧ Nat.repeat (fun x => x * x) k (element (a ⊻ toBits v) i) = element (a ⊻ toBits v) i) = true)) ≤ ((2 ^ k + n : Nat) : Rat) / 2 ^ 128 := by
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · exact never (fun _ => by simp) _
  have x := rare_subfield hk
  rw [← reg_element pos l] at x
  have y := union (range n) (fun i (v : BitVec (128 * n)) => element (a ⊻ toBits v) i = 0) (fun _ => 1) fun i m => by
    rw [(reg_element (List.mem_range.1 m) l).ind_eq, card_gf]; decide +kernel
  rw [show ((range n).map fun _ => 1).sum = n by simp [List.map_const']] at y
  refine Rat.le_trans (avg_mono fun v => ind_mono fun e => ?_) (Rat.le_trans (avg_ind_or_le ..) (frac_add x y))
  obtain ⟨i, m, e⟩ := List.any_eq_true.1 e
  rcases of_decide_eq_true e with e | ⟨rfl, e⟩
  · exact .inr ⟨i, m, e⟩
  · exact .inl e

theorem rare_stop (I : Inst) (c : I.c = 0) {path} (hB : bitsRead path 2 ≤ I.B) :
    avg (fun σ => ind (∃ r ∈ range path.length, (honestLine path (I.streams σ) r).accepts [] = false)) ≤ (stopWeight path : Rat) / 2 ^ 128 := by
  have e : path = (range path.length).map (opAt path) := List.ext_getElem (by simp) fun i a _ => by simp [opAt, a]
  rw [congrArg stopWeight e, stopWeight, List.map_map]
  refine union _ _ _ fun r _ => ?_
  by_cases t : ∃ p, opAt path r = .toss p 0
  · obtain ⟨p, t⟩ := t
    have need (j) : (opAt path r).need j .main = 128 * p.vars := by rw [t]; rfl
    have s (σ) : I.streams σ 0 = I.known 0 ∧ I.streams σ 1 = I.known 1 ∧ I.streams σ 2 = σ.getLsbD := by
      unfold Inst.streams; rw [c]; exact ⟨rfl, rfl, rfl⟩
    simp only [honestLine, Function.comp, t, s, Bool.not_eq_false']
    rw [avg_block hB (need 2) fun b => ind (p.stops (element (block path 0 (I.known 0) r .main ⊻ block path 1 (I.known 1) r .main ⊻ b)) = true)]
    unfold Plan.stops
    exact rare_any (k := 64) (by decide) (by simp [need])
  · refine never (fun σ => ?_) _
    simp only [honestLine]
    split
    · exact absurd ⟨_, ‹_›⟩ t
    · nofun

end Faest.Rep3.Three.Live

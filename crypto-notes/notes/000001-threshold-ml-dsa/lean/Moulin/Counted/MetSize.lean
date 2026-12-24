import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Cost.Statement.Machine
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Oracle.Lifted.Base
import Moulin.Proof.Shell.Base
import Moulin.Proof.Shell.Base.Via
noncomputable section
set_option exponentiation.threshold 1100
namespace Cost.Met
open Classical Shared.Games Shared.GamesMoulin Common Cost.Val
open Cost.Data (code)

theorem bytes_size' (y : Bytes) : (code y).size = 8 * y.length + 2 := by
  have lt := Nat.ofDigits_lt_base_pow_length (b := 256) (l := y.map Fin.val) (by decide) fun d hd => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hd; exact b.isLt
  have e : (256 : ℕ) ^ y.length = 2 ^ (8 * y.length) := by rw [pow_mul]; rfl
  show Nat.size _ + 1 = _
  rw [Nat.ofDigits_append, Nat.ofDigits_singleton, mul_one, List.length_map] at *
  generalize Nat.ofDigits 256 (y.map Fin.val) = x at *
  have a := Nat.size_le.2 (show x + 256 ^ y.length < 2 ^ (8 * y.length + 1) by rw [pow_succ, ← e]; omega)
  have b := Nat.lt_size.2 (show 2 ^ (8 * y.length) ≤ x + 256 ^ y.length by rw [← e]; omega)
  omega
theorem out_size' (y : Out) : (code y).size = 2050 := (bytes_size' (List.ofFn y)).trans (by rw [List.length_ofFn])
theorem list_size' {α : Type} [Data α] {b : ℕ} (l : List α) (h : ∀ x ∈ l, (code x).size ≤ b) :
    (code l).size ≤ l.length * (b + 1) + 1 := by
  induction l with
  | nil => exact Nat.le_add_left 1 _
  | cons a l ih =>
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx); have := h a List.mem_cons_self
    show (code a).size + (code l).size + 1 ≤ _
    rw [List.length_cons, Nat.succ_mul]; omega
theorem fun_size' {α : Type} [Data α] {n b : ℕ} (f : Fin n → α) (h : ∀ i, (code (f i)).size ≤ b) :
    (code f).size ≤ n * (b + 1) + 1 := by
  have := list_size' (List.ofFn f) fun x hx => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx; exact h i
  rwa [List.length_ofFn] at this
theorem fq_size' (x : Fq) : (code x).size ≤ 24 :=
  Nat.succ_le_succ (Nat.size_le.2 ((ZMod.val_lt x).trans (by norm_num)))
theorem mat_size' (A : Mat) : (code A).size ≤ 192073 :=
  fun_size' (b := 32011) A fun i => fun_size' (b := 6401) (A i) fun j => fun_size' (A i j) fun _ => fq_size' _
theorem vec_size' (b : Vec 6 Fq) : (code b).size ≤ 38401 := fun_size' b fun _ => fq_size' _
end Cost.Met

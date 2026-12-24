import Proof.Left.Runs
import Proof.Api.Helpers
import Proof.Api.Table
/-! # The object that is made after a call of the portable target ends filled with zeros -/
namespace PQ
open NistP.Edge

variable {P : Program} {X : Outside} {Λ : Leak}

/-- Code without objects, calls, branches and loops. -/
def flat : Code → Bool
  | .unset | .num _ | .get _ => true
  | .set _ a | .alloca a => flat a
  | .seq a b | .bin _ _ a b | .step _ _ a b => flat a && flat b
  | .fill a b c | .copy _ a b c => flat a && flat b && flat c
  | _ => false

theorem flat_operands {c a} (h : flat c = true) (o : operands c = some a) : a.all flat = true := by
  cases c <;> cases o <;> simp_all [flat]

theorem Run.flat {t v m e w n l r} (h : Run P X Λ t v m e w n l r) :
    (match t with | .code c => flat c = true | .list a => a.all flat = true | .call .. => False) → r = [] := by
  induction h with
  | nil => exact fun _ => rfl
  | cons _ _ a b => intro k; simp only [List.all_cons, Bool.and_eq_true] at k; rw [a k.1, b k.2]; rfl
  | consJump _ a => intro k; simp only [List.all_cons, Bool.and_eq_true] at k; exact a k.1
  | op o _ _ a | opJump o _ a => exact fun k => a (flat_operands k o)
  | seq _ _ a b => intro k; simp only [PQ.flat, Bool.and_eq_true] at k; rw [a k.1, b k.2]; rfl
  | jump c _ a =>
    rcases c with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> intro k <;> simp only [PQ.flat, Bool.and_eq_true, Bool.false_eq_true] at k
    exact a k.1
  | _ => exact nofun

namespace Api
open Top

theorem freed_written (m : Mem) {n} (al : Nat) {l : List Cell} (len : l.length = n) :
    freed (Mem.write (m.push ⟨.replicate n .unset, true, al, none, 0⟩) ⟨m.size, 0, n, 0⟩ l) m.size = [l.toArray] := by
  generalize e : Mem.write (m.push _) _ _ = k
  have size : k.size = m.size + 1 := by simp [← e]
  have lt : m.size < k.size := by omega
  have ex : k[m.size].cells.size = n := by
    have : k.extent m.size = n := by rw [← e, Mem.extent_write, Mem.extent_push]; simp
    simpa [Mem.extent, lt] using this
  rw [freed, List.drop_eq_getElem_cons (by simpa using lt), List.drop_of_length_le (by simp; omega)]
  refine congrArg ([·]) (Array.ext (by simpa [len] using ex) fun i a b => ?_)
  have hi : i < l.length := by simpa using b
  have : k.cell m.size i = l[i] := by rw [← e, Mem.cell_write, ite_eq_left (by simp [Mem.extent_push, hi, ← len])]; simp [hi]
  simpa [Mem.cell, lt, ex, ← len, hi] using this

theorem clear_zeros {A : Program} (H : A.funcs.lookup clear = some ⟨1, 2, .seq (.set 1 (.alloca (kib 0))) (.seq (.fill (.get 1) (.num 0) (kib 0)) (.get 1))⟩)
    {k m e n l r} (hk : k < 2 ^ 32) (h : Run A X Λ (.call clear [.int k]) #[] m e #[] n l r) : r = [.replicate (1024 * k) (.byte 0)] := by
  have size {w m} (h : w[0]? = some (.int k)) : Ev A X Λ (.code (kib 0)) w m (.ok [.int (1024 * k)]) w m [] :=
    ev_bin ev_num (ev_get h nofun) (by simp [Op.eval, Ty.fit, Ty.pat, Ty.val, u64]; omega)
  cases h with
  | outside q => cases q.symm.trans H
  | inside q _ _ b =>
    cases q.symm.trans H
    obtain ⟨-, -, rfl, -⟩ := (Ev.seq (ev_set (ev_one (e := .ok _) rfl (size (by simp)) rfl) (by simp))
      (.seq (ev_fill (ev_get rfl nofun) (size rfl) (room_new (Nat.mod_one _))) (ev_get (a := .ptr ⟨m.size, 0, 1024 * k, 0⟩) rfl nofun))).det b.ev
    rw [b.flat rfl, List.append_nil]
    exact (freed_written m _ List.length_replicate).trans (by simp)

theorem cleared : ∀ A ∈ [x86 Text.apiX86, a64 Text.apiA64], ∀ k ∈ Text.cleared, ∀ X Λ m e n l r,
    Run A.text X Λ (.call clear [.int k.2]) #[] m e #[] n l r → r = [.replicate (1024 * k.2) (.byte 0)] := fun A h k hk _ _ _ _ _ _ _ => by
  have lt := (by decide +kernel : ∀ k ∈ Text.cleared, k.2 < 2 ^ 32) k hk
  have row : ∃ r, r ∈ rows := ⟨_, List.getElem_mem (l := rows) (n := 0) (by decide +kernel)⟩
  obtain ⟨_, row⟩ := row
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact clear_zeros ((Has.of x86_checked row).helpers _ (.tail _ (.tail _ (.tail _ (.head _))))) lt
  · exact clear_zeros ((Has.of a64_checked row).helpers _ (.tail _ (.tail _ (.tail _ (.head _))))) lt

end Api
end PQ

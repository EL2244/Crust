import Rime.Counted.Proof.Library.Programs.TopStub
import Rime.Counted.Proof.Plan
import Rime.Proof.KeyGeneration.ShellInvEval
import Rime.Proof.KeyGeneration.ShellRunGo
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
namespace Rime.Counted
open Classical Finset Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans)
open Cost.Data (code)
open Rime.Counted.Library.Programs (atop port tuple Refuses)
open scoped ENNReal
variable {x : Caps} {E : Library} {φ : Fees} {θ : Ghost x} {α : Type} {v : Val}

theorem no_nought {a : α} {r : _root_.Cost.Rep α} (h : r a (num 0)) : Ev E v a r (.num 0) (2 ^ 20) := ⟨_, _, rfl, h, by decide⟩
abbrev atTag (k : ℕ) (a : Code) : Code := .ite (ap .eq .fst (.num k)) a (.num 0)
theorem no_test {j k : ℕ} (e : v.fst = num j) (hj : j < 64) (hk : k < 64) : Ev E v (j = k) (sized 2) (ap .eq .fst (.num k)) 32 :=
  have a := Nat.size_le.2 (show j < 2 ^ 6 from hj); have b := Nat.size_le.2 (show k < 2 ^ 6 from hk)
  have : Ev E v j (sized 7) .fst 1 := ⟨_, _, rfl, sized_num.2 ⟨e, by omega⟩, le_rfl⟩
  have : Ev E v k (sized 7) (.num k) 7 := ⟨_, _, rfl, sized_num.2 ⟨rfl, by omega⟩, by omega⟩
  Ev.le inferInstance (by decide)
theorem no_other {a : α} {r : _root_.Cost.Rep α} {j k : ℕ} {c : Code} (e : v.fst = num j) (n : j ≠ k) (hj : j < 64) (hk : k < 64) (h : r a (num 0)) :
    Ev E v a r (atTag k c) (2 ^ 20) :=
  ((no_test e hj hk).branch (m' := 1) (m'' := 1) (fun _ => test_zero) (fun u => absurd u n) fun _ => ⟨_, _, rfl, h, le_rfl⟩).le (by decide)
theorem no_tag {a : α} {r : _root_.Cost.Rep α} {k n : ℕ} {c : Code} (e : v.fst = num k) (hk : k < 64) (h : Ev E v a r c n) (hn : n ≤ 2 ^ 19) :
    Ev E v a r (atTag k c) (2 ^ 20) :=
  ((no_test e hk hk).branch (m'' := 0) (fun _ => test_zero) (fun _ => h) fun u => absurd rfl u).le (by omega)

def noTop (x : Caps) : (z : Call x) → Shake.Replies x.ρ x.W Bytes x.L z
  | .inl (.inl _) | .inl (.inr _) => 0 | .inr (.name _) => () | .inr (.start _) | .inr (.deliver ..) | .inr (.ack ..) | .inr (.request ..) => none
  | .inr (.recover ..) => false
theorem no_top {f : ℕ} : Refuses E (topPort x f) Sum.isLeft (noTop x) (.num 0) := by
  rintro (z | y) v h -
  · exact absurd rfl h
  · cases y <;> exact no_nought ⟨rfl, by decide⟩
theorem no_move_nought {O : Type} {Rp : O → Type} (d : (o : O) → Rp o) (y : Model.Move x.ρ x.W) : moveReply y (noMove x d (.inr y)) (num 0) := by
  cases y <;> exact ⟨⟨rfl, by decide⟩, trivial⟩
theorem no_move {O : Type} {Rp : O → Type} (d : (o : O) → Rp o) : Refuses E (movePort θ φ Rp) Sum.isLeft (noMove x d) (.num 0) := by
  rintro (z | y) v h -
  · exact absurd rfl h
  · exact no_nought (no_move_nought d y)
theorem no_mid : Refuses E (midPort x φ) (midMark x) (noMid x) (.num 0) := by
  rintro ((z | y) | y) v h -
  · exact absurd rfl h
  · exact no_nought (no_move_nought _ y)
  · exact no_nought ⟨rfl, by decide⟩
theorem no_call : Refuses E (callPort θ φ) Rime.Call.isOra (noCall x) (atTag 4 (.pair (.num 0) (.num 1))) := by
  rintro z v h ⟨_, e, u, -⟩
  obtain rfl := Sum.inl.inj e
  cases z with
  | ora z => exact absurd rfl h
  | name p => obtain ⟨_, rfl, -⟩ := u; exact no_other (j := 1) rfl (by decide) (by decide) (by decide) trivial
  | start i => obtain rfl := u; exact no_other (j := 2) rfl (by decide) (by decide) (by decide) rfl
  | step m r => obtain ⟨rfl, -⟩ := u; exact no_other (j := 3) rfl (by decide) (by decide) (by decide) rfl
  | recover i r => obtain ⟨rfl, -⟩ := u; exact no_tag (n := 4) rfl (by decide) ⟨_, _, rfl, ⟨rfl, by decide⟩, by decide⟩ (by decide)
  | request s l y => obtain ⟨⟨rfl, -⟩, -⟩ := u; exact no_other (j := 5) rfl (by decide) (by decide) (by decide) ⟨rfl, by decide⟩
  | away i y =>
    cases y <;> first | exact u.elim | skip
    obtain rfl := u; exact no_other (j := 6) rfl (by decide) (by decide) (by decide) ⟨⟨rfl, by decide⟩, nofun⟩
theorem no_op : Refuses E (opPort θ φ) Keygen.Op.isOra (noOp x) (.num 0) := by
  rintro z v h -
  cases z <;> first | exact absurd rfl h | exact no_nought rfl | exact no_nought ⟨rfl, nofun⟩
theorem no_dealt : Refuses E (dealtPort θ φ) Dealt.Call.isOra (noDealt x) (atTag 5 (.pair (.num 0) (.num 0))) := by
  rintro z v h ⟨_, e, ⟨⟨u, -⟩, -⟩, -⟩
  obtain rfl := Sum.inl.inj e
  subst u
  cases z with
  | s z => exact absurd rfl h
  | f z => exact absurd rfl h
  | tries => exact no_other (j := 1) rfl (by decide) (by decide) (by decide) rfl
  | deal => exact no_other (j := 2) rfl (by decide) (by decide) (by decide) rfl
  | load => exact no_other (j := 3) rfl (by decide) (by decide) (by decide) rfl
  | name => exact no_other (j := 4) rfl (by decide) (by decide) (by decide) rfl
  | request => exact no_tag (n := 4) rfl (by decide) ⟨_, _, rfl, ⟨rfl, show 1 ≤ _ by omega, Nat.zero_le _⟩, by decide⟩ (by decide)
theorem no_sums : Refuses E (sumsPort x φ) Sums.Call.isOra (noSums x) (.num 0) := by
  rintro z v h -
  cases z <;> first | exact absurd rfl h | exact no_nought rfl | exact no_nought ⟨rfl, nofun⟩
theorem no_core : Refuses E (corePort x φ) Core.Call.isOra (noCore x) (.num 0) := by
  rintro z v h -
  cases z <;> first | exact absurd rfl h | exact no_nought rfl | exact no_nought ⟨rfl, nofun⟩
theorem no_zero_code (n : ℕ) : code (0 : B n) = num (1 * 2 ^ (8 * n)) := by
  have : ∀ n, Nat.ofDigits 256 (List.replicate n 0 ++ [1]) = 2 ^ (8 * n) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.cons_append, Nat.ofDigits_cons, ih]; ring
  change num (Nat.ofDigits 256 ((List.ofFn (0 : B n)).map Fin.val ++ [1])) = _
  rw [one_mul, ← this, show (0 : B n) = fun _ => 0 from rfl, List.ofFn_const, List.map_replicate]; rfl
theorem no_zeros (n : ℕ) : Ev E v (0 : B n) exact (ap .shl (.num 1) (.num (8 * n))) (8 * n + 2 * (8 * n).size + 7) :=
  ⟨_, _, rfl, (no_zero_code n).symm, by simp only [Val.fst, Val.snd, Val.nat, Nat.size_one]; omega⟩
theorem no_pair : Refuses E (pairPort x φ) (fun _ => false) (noPair x) (atTag 1 (ap .shl (.num 1) (.num (8 * 1568)))) := by
  rintro z v h ⟨_, e, u, -⟩
  obtain rfl := Sum.inl.inj e
  cases z with
  | key m => obtain rfl := u; exact no_tag rfl (by decide) (no_zeros 1568) (by decide +kernel)
  | enc m => obtain rfl := u; exact no_other (j := 2) rfl (by decide) (by decide) (by decide) rfl
  | dec m c => obtain rfl := u; exact no_other (j := 3) rfl (by decide) (by decide) (by decide) rfl
end Rime.Counted

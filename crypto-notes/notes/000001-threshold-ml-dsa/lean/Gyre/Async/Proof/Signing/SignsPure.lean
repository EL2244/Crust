import Gyre.Async.Proof.Arith.AheadRun
import Gyre.Async.Proof.Arith.SignsHint
import Gyre.Async.Proof.Arith.Wit2
import Gyre.Async.Proof.Runs.RunTrue
import Gyre.Async.Proof.Runs.RunAttemptLive
import Gyre.Async.Proof.Signing.Run
import Gyre.Async.Statement.Circuit.Runs
import Common.Regularity.Proof.Ring
open Gyre.Async.Arith Common Common.Coin
noncomputable section
namespace Gyre.Async.Base.Wit
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.JoinRun Classical Gyre.Async.Arith.Signs
variable (H : Bytes → Common.Out) {α : Type} {F : ℕ → Fq}

theorem runs_of_reach {c : Arith.Circ Fq α} {m : ℕ} {a : α} (h : Witness.Reach H c m (.ret a)) : ∃ vs, Runs H c vs a := by
  generalize e : (Coin.Prog.ret a : Arith.Circ Fq α) = d at h
  induction h with
  | refl => exact ⟨[], e ▸ .ret a⟩
  | fresh v _ ih => exact (ih e).imp fun _ h => .fresh v h
  | hash _ ih => exact (ih e).imp fun _ h => .hash h
  | reveal _ ih => exact (ih e).elim fun _ h => ⟨_, .reveal h⟩
  | multiply _ ih => exact (ih e).elim fun _ h => ⟨_, .multiply h⟩
theorem keyRun : ∃ ws, Runs H (keygen 0) ws (some (0, 0)) := by
  obtain ⟨_, rfl, h⟩ := Witness.keygen_ok (h := H) 0
  exact runs_of_reach H h

theorem runs_of_runOn {c : Arith.Circ Fq α} {u ans a} (h : RunOn F c u ans a) : Runs H c ans a := by
  induction h with
  | ret => exact .ret _
  | fresh _ ih => exact .fresh _ ih
  | reveal _ ih => exact .reveal ih
  | multiply _ ih => exact .multiply ih
theorem steps_of_runOn {c : Arith.Circ Fq α} {u ans a} (h : RunOn F c u ans a) :
    ∀ b, (stepsOn H F ans.length (c, u)).2.1 = .ret b → b = a := by
  induction h with
  | ret => exact fun b e => (Coin.Prog.ret.inj e).symm
  | @fresh n k u ans a _ ih =>
    cases ans with
    | nil => exact fun b e => nomatch e
    | cons => exact ih
  | reveal _ ih => exact ih
  | multiply _ ih => exact ih

theorem pack_val {n len m b : ℕ} {v : Fin n → Fq} {a : Fin n → ℕ} (hv : ∀ i, v i = (a i : Fq)) (ha : ∀ i, a i < b)
    (hb : 0 < b) (hq : b ^ m ≤ q) (g : Fin len) : (pack len m b v g).val < b ^ m ∧
      (pack len m b v g).val = ∑ j ∈ Finset.range m, b ^ j * nth a (m * g + j) := by
  have hna : ∀ j, nth a j < b := fun j => by unfold nth; split_ifs; exacts [ha _, hb]
  have hnv : ∀ j, nth v j = (nth a j : ℕ) := fun j => by unfold nth; split_ifs; exacts [hv _, by simp]
  have key := digit_sum (a := fun j => nth a (m * g + j)) (fun j => hna _) m
  have e : pack len m b v g = ((∑ j ∈ Finset.range m, b ^ j * nth a (m * g + j) : ℕ) : Fq) := by
    rw [pack]; simp [hnv]
  rw [e, ZMod.val_natCast_of_lt (key.1.trans_le hq)]
  exact ⟨key.1, rfl⟩

theorem getD_prefix {l l' : List Fq} (h : l <+: l') {i : ℕ} (hi : i < l.length) : l'.getD i 0 = l.getD i 0 := by
  obtain ⟨r, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

end Gyre.Async.Base.Wit

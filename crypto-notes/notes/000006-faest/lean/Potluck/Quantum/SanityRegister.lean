import Potluck.Spec.QuantumSanity
import Faest.QProof.QAtMost
import Faest.QProof.QSanityExt
import Faest.QProof.Run
import Faest.Proof.Bits
import Faest.Proof.SimCount
/-! A classical program that only hashes can ask every query through a register of one qubit. -/
namespace Faest.Quantum.Sanity
open Prog hiding pure bind
variable {S S' : Sig} {m : Nat} {α σ : Type}

def toggle (c : Bool) (w : Fin 2) : Fin 2 := if c then 1 - w else w
theorem toggle_toggle (c w) : toggle c (toggle c w) = w := by revert c w; decide

/-- Read bit `i` of the answer into the qubit, or clear it again. -/
def askBit (q : Query) (i : Nat) (k : QProg S m 2 α) : QProg S m 2 α :=
  .qquery (fun _ => q) (fun y w => toggle (y.getLsbD i) w) (fun _ _ => ⟨rfl, toggle_toggle _ _⟩) k

/-- Learn the low `n` bits of the answer, with two queries for each. -/
def askBits (q : Query) : (n : Nat) → (Bits → QProg S m 2 α) → QProg S m 2 α
  | 0, k => k []
  | n + 1, k => askBit q n (.measure (· == 1) fun b => askBit q n (askBits q n fun l => k (l ++ [b])))

/-- A program that only hashes, with every query made through the quantum register. -/
def viaRegister : Prog (RO m) α → QProg S m 2 α
  | .pure a => .pure a
  | .unif n k => .unif n fun i => viaRegister (k i)
  | .query q k => askBits q m fun l => viaRegister (k (ofBits m l))

theorem askBits_sim (h : (q : S.Q) → σ → Prog S' (S.R q × σ)) (s : σ) (q n) (k : Bits → QProg S m 2 α) :
    (askBits q n k).simulate h (fun _ _ => none) s = askBits q n fun l => (k l).simulate h (fun _ _ => none) s := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [askBits, askBit, QProg.simulate, ih, Option.getD_none]

theorem via_sim (h : (q : S.Q) → σ → Prog S' (S.R q × σ)) (s : σ) (p : Prog (RO m) α) :
    (viaRegister (S := S) p).simulate h (fun _ _ => none) s = viaRegister (p.bind fun a => .pure (a, s)) := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [viaRegister, QProg.simulate, ih, Prog.bind]
  | query q k ih => simp only [viaRegister, askBits_sim, ih, Prog.bind]

theorem runK_null (H : Fn m) {d} (p : QProg (RO m) m d α) {K : α → QState d → Rat} (hK : ∀ a, K a (fun _ => 0) = 0) :
    p.runK H (fun _ => 0) K = 0 := by
  induction p with
  | pure a => exact hK a
  | unif n k ih => simp only [QProg.runK_unif, ih, avg_const]
  | query q k ih => exact ih _
  | gate U _ k ih =>
    rw [QProg.runK_gate, show applyGate U (fun _ => 0) = fun _ => 0 from funext fun i => by simp [applyGate_eq, lsum_zero]]; exact ih
  | measure b k ih =>
    have : ∀ v, cut b v (fun _ => (0 : Rat)) = fun _ => 0 := fun v => funext fun w => by simp [cut]
    simp only [QProg.runK_measure, this, ih, Rat.add_zero]
  | qquery x put _ k ih => exact ih

theorem st_hit (c : Bool) : (fun w => cut (· == 1) c (fun w => qinit 2 (toggle c w)) (toggle c w)) = qinit 2 := by
  funext w; revert c w; decide +kernel
theorem st_miss (c : Bool) : (fun w => cut (· == 1) (!c) (fun w => qinit 2 (toggle c w)) (toggle c w)) = fun _ => 0 := by
  funext w; revert c w; decide +kernel

theorem askBits_run (H : Fn m) (q n) (k : Bits → QProg (RO m) m 2 α) {K} (hK : ∀ a, K a (fun _ => 0) = 0) :
    (askBits q n k).runK H (qinit 2) K = (k ((List.range n).map (H q).getLsbD)).runK H (qinit 2) K := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [askBits, askBit, QProg.runK_qquery, QProg.runK_measure, List.range_succ, List.map_append, List.map_cons, List.map_nil]
    have a := st_hit ((H q).getLsbD n)
    have b := st_miss ((H q).getLsbD n)
    cases e : (H q).getLsbD n <;> simp only [e, Bool.not_false, Bool.not_true] at a b ⊢ <;>
      rw [a, b, runK_null H _ hK, ih] <;> simp [Rat.add_zero, Rat.zero_add]

theorem via_run (H : Fn m) (p : Prog (RO m) α) {K} (hK : ∀ a, K a (fun _ => 0) = 0) :
    (viaRegister (S := RO m) p).runK H (qinit 2) K = p.ev H fun a => K a (qinit 2) := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [viaRegister, QProg.runK_unif, ih, Prog.ev_unif]
  | query q k ih =>
    rw [viaRegister, askBits_run H _ _ _ hK, Prog.ev_query, ← ih]
    show QProg.runK H (viaRegister (k (ofBits m (toBits (H q))))) _ _ = _
    rw [ofBits_toBits]

theorem askBits_count {P : S.Q → Bool} {P' : Query → Bool} (q n N) (k : Bits → QProg S m 2 α) (h : ∀ l, (k l).AtMost P P' N) :
    (askBits q n k).AtMost P P' (N + if P' q then 2 * n else 0) := by
  induction n generalizing k with
  | zero => simpa [askBits] using h []
  | succ n ih =>
    have t : QProg.touches P' (fun _ : Fin 2 => q) = P' q := by simp [QProg.touches, List.finRange]
    have := fun b => ih (fun l => k (l ++ [b])) fun l => h _
    rw [askBits, askBit, QProg.atMost_qquery, t]
    cases e : P' q <;> simp only [e, ite_true, Bool.false_eq_true, ite_false, Nat.add_zero, false_implies, true_and, true_implies] at this ⊢
    · intro b; show QProg.AtMost _ _ (.qquery _ _ _ _) _; rw [QProg.atMost_qquery, t]; simpa [e] using this b
    · refine ⟨by omega, fun b => ?_⟩
      show QProg.AtMost _ _ (.qquery _ _ _ _) _
      rw [QProg.atMost_qquery, t]; simp only [e, ite_true, true_implies]
      exact ⟨by omega, (this b).mono (by omega)⟩

theorem via_count {P : S.Q → Bool} {P' : Query → Bool} {p : Prog (RO m) α} {n} (h : p.AtMost (S := RO m) P' n) :
    (viaRegister (S := S) p).AtMost P P' (2 * m * n) := by
  induction p generalizing n with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i (h i)
  | query q k ih =>
    simp only [Prog.AtMost] at h
    rw [viaRegister]
    split at h
    · next e =>
      refine (askBits_count q m _ _ fun l => ih _ (h.2 _)).mono ?_
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      simp [e, Nat.mul_add]
    · next e => exact (askBits_count q m _ _ fun l => ih _ (h _)).mono (by simp [e])

theorem via_silent {P : S.Q → Bool} (p : Prog (RO m) α) : (viaRegister (S := S) p).AtMost P (fun _ => false) 0 :=
  via_count (n := 0) (Ctx.atMost_false p 0)

theorem askBits_unitary (q n) (k : Bits → QProg S m 2 α) (h : ∀ l, (k l).Unitary) : (askBits q n k).Unitary := by
  induction n generalizing k with
  | zero => exact h _
  | succ n ih => exact fun b => ih _ fun l => h _

theorem via_unitary (p : Prog (RO m) α) : (viaRegister (S := S) p).Unitary := by
  induction p with
  | pure a => trivial
  | unif n k ih => exact ih
  | query q k ih => exact askBits_unitary _ _ _ fun l => ih _

theorem via_noCalls (p : Prog (RO m) α) : NoCalls (viaRegister (S := S) p) := ⟨via_unitary p, via_silent p⟩

theorem prob_eq_classical {d} {p : QProg (RO m) m d Bool} {q : Prog (RO m) Bool} (h : ∀ H, p.run H (qinit d) b2r = q.ev H b2r) :
    probQROM p = probROM q := by
  obtain ⟨L, _, _, a, b⟩ := exists_list p (QProg.ofProg q : QProg (RO m) m 1 Bool) 0
  rw [probQROM_eq a, probROM_eq_Es (within_ofProg.1 b)]
  exact Es_congr h

theorem init2 : qnorm (qinit 2) = 1 := by decide +kernel

theorem via_then (H : Fn m) (p : Prog (RO m) α) (f : α → Prog (RO m) Bool) :
    ((viaRegister (S := RO m) p).bind fun a => .ofProg (f a)).runK H (qinit 2) (fun a χ => b2r a * qnorm χ) = (p.bind f).ev H b2r := by
  rw [runK_bind, via_run, Prog.ev_bind]
  · simp only [runK_ofProg, init2, Rat.mul_one]
  · intro a; simp only [runK_ofProg, qnorm_zero, Rat.mul_zero, Prog.ev_const]

end Faest.Quantum.Sanity

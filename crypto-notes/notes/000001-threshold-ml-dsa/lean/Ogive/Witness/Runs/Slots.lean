import Ogive.Witness.Runs.Statement
import Ogive.Witness.Sends
/-! # What slots hold, at each table -/
noncomputable section
namespace Ogive.Witness.Runs
open Classical Common Common.Hop Function Pairs
open Finset hiding image

theorem sum_bits (x n : ℕ) : ∑ e : Fin n, (if x.testBit e then 1 else 0) * 2 ^ e.val = x % 2 ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Nat.mod_pow_succ]
    simp only [Fin.val_castSucc, ih, Fin.val_last, Nat.testBit_eq_decide_div_mod_eq (i := n)]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ n) with h | h <;> simp [h]
theorem unpack_pack (z : Resp) : unpack20 (pack20 z) = z := by
  funext i
  have v (b : Bool) : (if b then 1 else 0 : ZMod 2).val = if b then 1 else 0 := by cases b <;> rfl
  have d (e : Fin 20) : (20 * i.val + e.val) / 20 = i.val ∧ (20 * i.val + e.val) % 20 = e.val := by omega
  simp only [unpack20, pack20, v, (d _).1, (d _).2, Fin.eta, sum_bits]
  rw [Nat.mod_eq_of_lt ((ZMod.val_lt _).trans (by decide)), ZMod.natCast_zmod_val]
variable {Γ : Setting} (g : (z : Ora (.pairs true) Γ) → z.Ans) (pid : Hash) (S : Pairs.Seats true Γ) (p : Fin 4) (x : Key) (w : ℕ)
  (how : ℕ × Attempt × Pick → Pairs.Code true Γ (Bool × Vec 5 ℤ))
def cover (ch d : Hash) (n : ℕ) : Slot := eval g (do H (.slot ch (← H (.shows ch (← keys pid S (groupOf p) d n true))) (S p) x))
theorem one_body (y m used out c) : ∃ a b ch kept, ∀ l, eval g (bodies pid S p x w how (y :: l) m used out c) =
    eval g (bodies pid S p x w how l (m + 1) (if used < w ∧ (eval g (how y)).1 then used + 1 else used) (a, b, fun e =>
      if (used < w ∧ (eval g (how y)).1) ∧ e.val = used then pack20 (partOf p (eval g (how y)).2) + cover g pid S p x c.ch c.d y.1 else out.2.2 e)
      { c with ch := ch, kept := kept }) := by
  have e : (0 < w ∧ (w = 0 ∨ used < w)) ↔ used < w := by omega
  by_cases f : (eval g (how y)).1 = true
  · exact ⟨_, _, _, _, fun l => by
      simp only [bodies, eval_bind, f, if_true, decide_eq_true_eq, and_true, e, cover]; rfl⟩
  · exact ⟨_, _, _, _, fun l => by
      simp only [bodies, eval_bind, f, if_false, decide_eq_true_eq, and_false, false_and, Bool.false_eq_true]; rfl⟩
theorem slot_stays (l m used out c) (e : Fin 8) (h : e.val < used) : (eval g (bodies pid S p x w how l m used out c)).1.2.2 e = out.2.2 e := by
  induction l generalizing m used out c with
  | nil => rfl
  | cons y l ih =>
    obtain ⟨_, _, _, _, s⟩ := one_body g pid S p x w how y m used out c
    rw [s, ih _ _ _ _ (by split_ifs <;> omega)]
    exact if_neg fun c => h.ne c.2
theorem slot_holds (l₁ y l₂ z m used out c) (k : Fin 8) (e : k.val = used + l₁.countP fun y => (eval g (how y)).1) (h : k.val < w) (pass : eval g (how y) = (true, z)) :
    (eval g (bodies pid S p x w how (l₁ ++ y :: l₂) m used out c)).1.2.2 k =
      pack20 (partOf p z) + cover g pid S p x (eval g (bodies pid S p x w how l₁ m used out c)).2.ch c.d y.1 := by
  induction l₁ generalizing m used out c with
  | nil =>
    obtain rfl : k.val = used := e
    obtain ⟨_, _, _, _, s⟩ := one_body g pid S p x w how y m k out c
    rw [List.nil_append, s, pass, if_pos ⟨h, rfl⟩, slot_stays _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.lt_succ_self _)]
    exact if_pos ⟨⟨h, rfl⟩, rfl⟩
  | cons y' l₁ ih =>
    obtain ⟨_, _, _, _, s⟩ := one_body g pid S p x w how y' m used out c
    rw [List.cons_append, s, s]
    refine ih _ _ _ _ ?_
    rw [List.countP_cons] at e
    by_cases c : (eval g (how y')).1 = true <;> simp [c, show used < w by omega] at e ⊢ <;> omega
theorem slots : Slots := by
  intro Γ g pid S p x w how l₁ y l₂ out c z k ch cv h h' pass
  have v : (Fin.ofNat 8 k).val = k := Nat.mod_eq_of_lt (by omega)
  rw [slot_holds g pid S p x w how l₁ y l₂ z 0 0 out c _ (by rw [v, Nat.zero_add]) (v.trans_lt h) pass, add_assoc]
  erw [show ∀ a : Slot, a + a = 0 from fun a => funext fun _ => two_zero _, add_zero, unpack_pack]
end Ogive.Witness.Runs

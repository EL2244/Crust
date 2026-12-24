import LateApproval.Proof.Quantum.Bound
import LateApproval.Witness.Play
import LateApproval.Witness.Two.Play
import MoulinCores.Witness.Quantum

/-! # The premises for quantum adversaries hold together, and the bound is below one -/
set_option exponentiation.threshold 600
noncomputable section
namespace LateApproval.Keys.Witness
open Common Common.KeyOnly Classical Function Quantum
open MoulinCores.Witness (slot point mass_point)
open MoulinTables (Setup Row Profile)
open MoulinCores (bits)
open MoulinCores.Join
variable (s : Setup)

abbrev Replies : Bytes ⊕ Call s → Type := Two (fun _ => Out) (Reply s)
def code : (x : Bytes ⊕ Call s) → Replies s x → Out | .inl _, o => o | .inr _, _ => 0
/-- It makes one move or approval, calls the hash once in superposition, and outputs. -/
def once (x : Call s) : LateApproval.Attacker s :=
  ⟨slot, point, fun _ => .ask (.inr x) fun _ =>
    .layer Finset.univ (fun b => .ask (.inl (if b then [0] else [1])) fun o => .ret (code s _ o)) (.ret ([], ⟨[], 0, fun _ => false⟩))⟩
/-- **The premises on counts hold together,** at `W = 2^96`. -/
theorem counts_met (x : Call s) : Sends Sum.isLeft (once s x).shadow 1 ∧ (once s x).Usual Sum.isLeft (code s) 1 1 0 ∧
    (once s x).Caps Sum.isLeft 1 1 1 0 ∧ 2 ^ 22 * (1 + 1) ≤ 2 ^ 96 := by
  have u : (once s x).Usual Sum.isLeft (code s) 1 1 0 :=
    ⟨mass_point, fun _ => ⟨le_rfl, fun _ => ⟨fun b => ⟨_, rfl, rfl⟩, (Finset.card_univ.trans (Fintype.card_fin 1)).le, le_rfl, trivial⟩⟩⟩
  refine ⟨fun _ => ⟨by simp, fun _ => ?_⟩, u, usualCaps _ _ _ _ _ _ _ _ _ _ u, by norm_num⟩
  have one (b : Bool) : Law.Calls (fun x : Bytes ⊕ Call s => !x.isLeft) (.ask (.inl (if b then [0] else [1])) fun o => .ret (code s _ o) :
      Prog (Bytes ⊕ Call s) (Replies s) Out) 0 := ⟨le_rfl, fun _ => trivial⟩
  exact Hop.calls_le (m := 0) (Law.calls_map.2 (Hop.calls_each fun _ => one _)) (fun _ => trivial) (by simp)

/-- **The bound in numbers is below one:** under `2^-93` up to `W = 2^96`, at an advantage of `2^-128`. By a generic search among the challenges, all adversaries meet this
premise on the advantage only for `q d` under about `2^95`. The linear rule of security/margins.md gives it up to work `2^53` in the model Core. -/
theorem quantum_below (ok : s.Ok) {W m : ℕ} {x : ℝ} (hW : W ≤ 2 ^ 96) (hm : 2 ^ 22 * (m + 1) ≤ W) (hx : x ≤ bits 128) : numbersAt s W m 128 x < bits 93 := by
  have a : (W : ℝ) ≤ 2 ^ 96 := by exact_mod_cast hW
  have b : (m : ℝ) + 1 ≤ 2 ^ 74 := by
    have : m + 1 ≤ 2 ^ 74 := by omega
    exact_mod_cast this
  have c : (s.tries : ℝ) ≤ 2 ^ 65 := by exact_mod_cast MoulinTables.Keys.tries_le ok
  have far : bits s.row.farBits ≤ bits 160 := Real.rpow_le_rpow_of_exponent_le one_le_two (by cases s.row <;> norm_num [Row.farBits])
  have pw : (2 : ℝ) ^ (extra s.row + 128 / 256) ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (show _ ≤ (2 : ℝ) by cases s.row <;> norm_num [extra])).trans_eq (by norm_num)
  have b0 := bits_pos s.row.farBits
  have mx : max (x + W ^ 3 * bits 504 + bits 300) (bits 128) ≤ bits 128 + (2 ^ 96) ^ 3 * bits 504 + bits 300 := by
    have := bits_pos 504; have := bits_pos 300
    exact max_le (by gcongr) (by linarith [show 0 ≤ ((2 : ℝ) ^ 96) ^ 3 * bits 504 by positivity])
  have main := mul_le_mul pw mx ((bits_pos _).le.trans (le_max_right ..)) (by norm_num)
  simp only [numbersAt]
  refine (add_le_add_right main _).trans_lt ?_
  simp only [bits_ofNat 217, bits_ofNat 298, bits_ofNat 332, bits_ofNat 467, bits_ofNat 160, bits_ofNat 128, bits_ofNat 504, bits_ofNat 300,
    bits_ofNat 93] at far ⊢
  calc _ ≤ 1 / 2 ^ 217 + 1 / 2 ^ 298 + 2 ^ 74 * (1 / 2 ^ 332) + 2 ^ 96 * 2 ^ 74 * (1 / 2 ^ 467) + 2.001 * 2 ^ 65 * (1 / 2 ^ 160) +
        4 * (1 / 2 ^ 128 + ((2 : ℝ) ^ 96) ^ 3 * (1 / 2 ^ 504) + 1 / 2 ^ 300) := by gcongr
    _ < _ := by norm_num

abbrev KCalls {G : ℕ} (s : Fin G → Setup) := Bytes ⊕ (g : Fin G) × Call (s g)
abbrev KReplies {G : ℕ} (s : Fin G → Setup) : KCalls s → Type := Two (fun _ => Out) fun x => Reply (s x.1) x.2
def kcode {G : ℕ} (s : Fin G → Setup) : (x : KCalls s) → KReplies s x → Out | .inl _, o => o | .inr _, _ => 0
def konce {G : ℕ} (s : Fin G → Setup) (g : Fin G) (x : Call (s g)) : Quantum.Attacker Unit (KCalls s) (KReplies s) (Fin G × Bytes × Sig) :=
  ⟨slot, point, fun _ => .ask (.inr ⟨g, x⟩) fun _ =>
    .layer Finset.univ (fun b => .ask (.inl (if b then [0] else [1])) fun o => .ret (kcode s _ o)) (.ret (g, [], ⟨[], 0, fun _ => false⟩))⟩
/-- **The premises on counts for many keys hold together,** at `W = 2^96`. -/
theorem keyed_met {G : ℕ} (s : Fin G → Setup) (g : Fin G) (x : Call (s g)) : Sends Sum.isLeft (konce s g x).shadow 1 ∧
    (konce s g x).Caps Sum.isLeft 1 1 1 0 ∧ 2 ^ 23 * (1 + 1) ≤ 2 ^ 96 := by
  have u : (konce s g x).Usual Sum.isLeft (kcode s) 1 1 0 :=
    ⟨mass_point, fun _ => ⟨le_rfl, fun _ => ⟨fun b => ⟨_, rfl, rfl⟩, (Finset.card_univ.trans (Fintype.card_fin 1)).le, le_rfl, trivial⟩⟩⟩
  refine ⟨fun _ => ⟨by simp, fun _ => ?_⟩, usualCaps _ _ _ _ _ _ _ _ _ _ u, by norm_num⟩
  have one (b : Bool) : Law.Calls (fun x : KCalls s => !x.isLeft) (.ask (.inl (if b then [0] else [1])) fun o => .ret (kcode s _ o) :
      Prog (KCalls s) (KReplies s) Out) 0 := ⟨le_rfl, fun _ => trivial⟩
  exact Hop.calls_le (m := 0) (Law.calls_map.2 (Hop.calls_each fun _ => one _)) (fun _ => trivial) (by simp)

/-- **Inside the class of the quantum claims the game can be won.** The forger with no bound on its work has no quantum call, four classical calls and one move. -/
theorem quantum_winnable (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (ok : (Setup.three p C C' Q).Ok) (ν : Notion) :
    ∃ F : LateApproval.Attacker (.three p C C' Q), F.Caps Sum.isLeft 1 0 0 4 ∧ Sends Sum.isLeft F.shadow 1 ∧ 0.66 ≤ Pr (game ν (.three p C C' Q) (F.shadow ())) := by
  let A : Three.Late p (Bytes × Sig) := silent (Three.Witness.thief [] (pure () : MoulinTables.Adversary p Unit))
  let F : LateApproval.Attacker (.three p C C' Q) := ⟨slot, point, fun _ => after A .ret⟩
  have e : F.shadow () = A := (shadow_after _ _ _).trans (bind_ret _)
  have c : Law.Calls Sum.isLeft A 4 := ⟨by simp, fun k => by
    cases k with
    | none => exact trivial
    | some k => exact ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩⟩
  have c' : Law.Calls (fun x => !x.isLeft) A 1 := ⟨by simp, fun k => by
    cases k with
    | none => exact trivial
    | some k => exact ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩⟩⟩
  refine ⟨F, ⟨mass_point, fun _ => caps_after.2 (Law.calls_iff.1 c)⟩, fun _ => e ▸ c', ?_⟩
  rw [e]
  exact (Three.Witness.winnable C C' Q ok.1 ok.2.1 ok.2.2.1 ν [] (pure () : MoulinTables.Adversary p Unit)).2
/-- The same in two rounds. -/
theorem quantum_winnable_two (p : MoulinTables.Two.Profile) (C C' : Finset p.Party) (Q : ℕ) (ok : (Setup.two p C C' Q).Ok) (ν : Notion) :
    ∃ F : LateApproval.Attacker (.two p C C' Q), F.Caps Sum.isLeft 1 0 0 4 ∧ Sends Sum.isLeft F.shadow 1 ∧ 0.66 ≤ Pr (game ν (.two p C C' Q) (F.shadow ())) := by
  let A : Two.Late p (Bytes × Sig) := silent (Two.Witness.thief [] (pure () : MoulinTables.Two.Adversary p Unit))
  let F : LateApproval.Attacker (.two p C C' Q) := ⟨slot, point, fun _ => after A .ret⟩
  have e : F.shadow () = A := (shadow_after _ _ _).trans (Common.bind_ret _)
  have c : Law.Calls Sum.isLeft A 4 := ⟨by simp, fun k => by
    cases k with
    | none => exact trivial
    | some k => exact ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩⟩
  have c' : Law.Calls (fun x => !x.isLeft) A 1 := ⟨by simp, fun k => by
    cases k with
    | none => exact trivial
    | some k => exact ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩⟩⟩
  refine ⟨F, ⟨mass_point, fun _ => caps_after.2 (Law.calls_iff.1 c)⟩, fun _ => e ▸ c', ?_⟩
  rw [e]
  exact (Two.Witness.winnable C C' Q ok.1 ok.2.1 ok.2.2.1 ν [] (pure () : MoulinTables.Two.Adversary p Unit)).2

end LateApproval.Keys.Witness

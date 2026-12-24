import RobustTables.Witness.BothBlameSignsOrders
import RobustTables.Witness.Rows.Rule
import RobustTables.Statement.Sworn.Foul
import RobustTables.Proof.Sworn

/-! # Blame with accounts as messages and an ideal run for `u`: the number of signatures -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Counts
open RobustTools (Checks)
open Adaptive.Records (Scheme)
variable {p : Profile} {X : Firm p} {C : Finset p.Party} {α : Type} {Y : X.Ledger}
namespace Signing.Apart

/-- The moves at which an honest party may sign. -/
def signed (x : Bytes ⊕ Y.Deed C) : ℕ := (match x with | .inr (.prove ..) | .inr (.sign ..) => true | _ => false : Bool).toNat
theorem passed_free (c : X.Player α) : Takes signed (Ledger.passed (Y := Y) (C := C) c) 0 := by
  induction c with
  | ret x => exact .pure trivial
  | draw μ f ih => exact fun b _ => ih b
  | ask x f ih =>
    rcases x with z | x
    · exact ⟨le_rfl, ih⟩
    · refine ⟨le_rfl, fun r => ?_⟩
      cases r
      exacts [.pure trivial, ih _]
attribute [local irreducible] Cost Pays
theorem does_takes (x : Y.Deed C) {a : ℕ} (h : signed (.inr x) = a) : Takes signed (Ledger.does x) a := h ▸ Cost.call (Sum.inr x)
theorem signers_free (x : Call p) : Takes signed (Ledger.signers (Y := Y) (C := C) x) 0 := .map (passed_free _)
theorem peep_free (N x T) : Takes signed (Ledger.peep (Y := Y) (C := C) N x T) 0 := by
  rcases x with z | (x | z | _ | _ | _)
  · exact .map (Cost.call (w := signed) (Sum.inl z))
  · exact .map (passed_free _)
  · cases z
    case name => refine .map ?_; split; exacts [does_takes _ rfl, .pure trivial]
    all_goals exact .map (does_takes _ rfl)
  all_goals exact .map (does_takes _ rfl)
variable {Z : Y.Cheats C}
theorem tell_free (w N) : Takes signed (Ledger.tell Z w N) 0 := .map (.serve (w := fun _ => 0) (peep_free _) (free_all _) _)
theorem gather_takes {β : Type} {S h w} {a : ℕ} (hh : ∀ j, Takes signed (h j) a) (hw : ∀ x, Takes signed (w x) 0) : Takes signed (Ledger.gather (β := β) Z S h w) (p.N * a) :=
  .step (.each fun j => by split; exacts [hh j, .pure trivial]) le_rfl fun _ => skip (hw _) fun _ => .pure trivial
theorem talk_free (S : Y.Statement) (next : (Y.accounting C).Talk → (Y.accounting C).Part) (n d t) : Takes signed (Checks.talk (G := (Y.accounting C).toChecks) S
    (fun r g e => Ledger.does (.ask (.step r g e))) (fun t => pure (next t)) n d t) 0 := by
  induction n generalizing d t with
  | zero => exact .pure trivial
  | succ n ih =>
    rw [Checks.talk, pure_bind]
    refine skip (does_takes _ rfl) fun _ => ?_
    split
    exacts [.pure trivial, ih _ _]
theorem aloud_free (x N) : Takes signed (Ledger.aloud Z x N) 0 := skip (signers_free _) fun _ => skip (tell_free ..) fun _ => .pure trivial
theorem naming_free (y N) : Takes signed (Ledger.naming Z y N) 0 := skip (tell_free ..) fun _ => skip (does_takes _ rfl) fun _ => .pure trivial
theorem making_free (y N) : Takes signed (Ledger.making Z y N) 0 := by
  cases y
  exacts [skip (tell_free ..) fun _ => .map (aloud_free ..), skip (tell_free ..) fun _ => .map (aloud_free ..), .map (aloud_free ..)]
theorem verdict_free (j c m N) : Takes signed (Ledger.verdict Z j c m N) 0 := by
  rw [Ledger.verdict]
  split
  · exact .pure trivial
  refine skip (.map (passed_free _)) fun S => skip (does_takes _ rfl) fun _ => skip (talk_free ..) fun t => ?_
  cases t
  · exact .pure trivial
  refine skip (does_takes _ rfl) fun _ => skip (does_takes _ rfl) fun _ => ?_
  split
  · exact skip (gather_takes (a := 0) (fun _ => does_takes _ rfl) fun _ => tell_free ..) fun _ => .pure trivial
  · exact .pure trivial
theorem network_takes (x N) : Takes signed (Ledger.network Z x N) (mark X (p.N * 1) x) := by
  rcases x with z | (_ | _ | _ | _ | _ | b | ⟨b, K⟩ | ⟨S, r⟩ | ⟨S, x⟩ | ⟨S, c⟩ | _ | _)
  · exact .map (Cost.call (w := signed) (Sum.inl z))
  · exact skip (aloud_free ..) fun _ => skip (free_forM (fun _ => .map (does_takes _ rfl)) _) fun _ => skip (tell_free ..) fun _ => skip (does_takes _ rfl) fun _ =>
      skip (naming_free ..) fun _ => .pure trivial
  · exact .map (signers_free _)
  iterate 3 exact .map (does_takes _ rfl)
  · exact free_foldlM (fun _ _ => skip (making_free ..) fun _ => skip (naming_free ..) fun _ => .pure trivial) _ _
  · refine skip (tell_free ..) fun _ => ?_
    dsimp only
    split
    exacts [skip (does_takes _ rfl) fun _ => .pure trivial, .pure trivial]
  · cases r
    case sign =>
      exact .step (gather_takes (a := 1) (fun _ => does_takes _ rfl) fun _ => tell_free ..) le_rfl fun _ => skip (does_takes _ rfl) fun _ =>
        skip (free_each fun _ => does_takes _ rfl) fun _ => .pure trivial
    all_goals exact skip (gather_takes (a := 0) (fun _ => .map (passed_free _)) fun _ => tell_free ..) fun _ => .pure trivial
  · exact skip (free_forM (fun j => .map (passed_free _)) _) fun _ => tell_free ..
  · refine .step (gather_takes (a := 1) (fun _ => .map (does_takes _ rfl)) fun _ => tell_free ..) le_rfl fun y => (free_foldlM (fun _ j => ?_) _ _).mono (Nat.zero_le _)
    cases y.1 j
    exacts [.pure trivial, .map (verdict_free ..)]
  · exact skip (gather_takes (a := 0) (fun _ => does_takes _ rfl) fun _ => tell_free ..) fun _ => .pure trivial
  · exact .map (does_takes _ rfl)
end Signing.Apart
open Signing Signing.Apart

/-- **Few moves ask for a signature,** beside any cheaters. Let `c ≥ 2`, and let each batch of the rule audit `a` attempts with `2 a + 1 ≤ c`. Then `n` steps have at most `c N n` moves
`prove` or `sign`. -/
theorem sworn_signs_met (Z : Y.Cheats C) (Q : ℕ) (next : Books p → Turn p) (n c : ℕ) (two : 2 ≤ c) (few : ∀ B b a, next B = .batch b a → 2 * a + 1 ≤ c) :
    (Ledger.together Z Q next n).Signs (c * p.N * n) := by
  have h : Takes signed (Ledger.together Z Q next n) (n * (c * (p.N * 1))) := .serve network_takes (coordinator_takes two few n) _
  refine Cost.calls.1 ((h.mono (le_of_eq (by ring))).lighter ?_)
  rintro (_ | x)
  exacts [le_rfl, by cases x <;> exact le_rfl]
/-- **In numbers.** Under the rule of the witnesses, among at most 25 holders and beside any cheaters, each forger in the game of `SwornProgress` and `SwornFoul` asks for at most `75 n`
signatures in `n` steps, for each final test. -/
theorem sworn_signs_in_numbers (hN : p.N ≤ 25) (C' : Finset p.Party) (Z : Y.Cheats C) (Q k : ℕ) (msg : Books p → Bytes) (n : ℕ) (key : Key) (test) (j s) :
    Law.Calls Sum.isRight (Scheme.forger (Ledger.tested C' Q key (Ledger.together Z Q (rule X k msg) n) test) j s) (75 * n) := by
  refine (swornSigns p X Y C C' Q _).2 key _ _ test (Cost.calls.1 ((Cost.calls.2 (sworn_signs_met Z Q _ n 3 (by norm_num) fun B b a e => ?_)).mono ?_)) j s
  · unfold rule at e
    split_ifs at e
    cases e; rfl
  · exact Nat.mul_le_mul_right n (by omega)

end RobustTables.Witness

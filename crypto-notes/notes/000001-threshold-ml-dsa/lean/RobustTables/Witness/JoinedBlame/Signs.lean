import RobustTables.Witness.BothBlameSignsOrders
import RobustTables.Witness.Rows.Rule
import RobustTables.Proof.PassesJoined.Signs

/-! # Blame with joined accounts: the number of signatures

Only the clerks ask an honest holder for an account or a signed sketch, so the calls of the cheaters do not enter this count. -/
noncomputable section
namespace RobustTables.Witness.Knitted
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Counts
open RobustTools (Checks)
open Adaptive.Records (Scheme)
variable {p : Profile} {X : Firm p} {C : Finset p.Party} {α : Type}
namespace JoinedSigning
open Signing

/-! ## With the run for `u` on messages -/
section Run
variable {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁]
/-- The moves at which an honest party may sign. -/
def signed (x : Bytes ⊕ J.Deed C) : ℕ := (match x with | .inr (.prove ..) | .inr (.sign ..) => true | _ => false : Bool).toNat
theorem passed_free (c : X.Player α) : Takes signed (Knit.passed (J := J) (C := C) c) 0 := by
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
theorem does_takes (x : J.Deed C) {a : ℕ} (h : signed (.inr x) = a) : Takes signed (Knit.does x) a := h ▸ Cost.call (Sum.inr x)
theorem chain_free (z : J.R.Extra C) : Takes signed (Knit.chain z) 0 := .map (does_takes _ rfl)
theorem signers_free (x : Call p) : Takes signed (Knit.signers (J := J) (C := C) x) 0 := .map (passed_free _)
theorem peep_free {σ : Type} (N : J.Net σ) (x T) : Takes signed (Knit.peep (C := C) N x T) 0 := by
  rcases x with z | (x | z | _ | _ | _ | _)
  · exact .map (Cost.call (w := signed) (Sum.inl z))
  · exact .map (passed_free _)
  · cases z
    case name => refine .map ?_; split; exacts [does_takes _ rfl, .pure trivial]
    all_goals exact .map (does_takes _ rfl)
  all_goals exact .map (does_takes _ rfl)
variable {Z : J.Cheats C}
theorem tell_free (w N) : Takes signed (Knit.tell Z w N) 0 := .map (.serve (w := fun _ => 0) (peep_free _) (free_all _) _)
theorem gather_takes {β : Type} {S h w} {a : ℕ} (hh : ∀ j, Takes signed (h j) a) (hw : ∀ x, Takes signed (w x) 0) : Takes signed (Knit.gather (β := β) Z S h w) (p.N * a) :=
  .step (.each fun j => by split; exacts [hh j, .pure trivial]) le_rfl fun _ => skip (hw _) fun _ => .pure trivial
theorem talk_free (S : J.toJoint.Statement) (next : (J.accounting C).Talk → (J.accounting C).Part) (n d t) : Takes signed (Checks.talk (G := (J.accounting C).toChecks) S
    (fun r g e => Knit.does (.ask (.step r g e))) (fun t => pure (next t)) n d t) 0 := by
  induction n generalizing d t with
  | zero => exact .pure trivial
  | succ n ih =>
    rw [Checks.talk, pure_bind]
    refine skip (does_takes _ rfl) fun _ => ?_
    split
    exacts [.pure trivial, ih _ _]
theorem aloud_free (x N) : Takes signed (Knit.aloud Z x N) 0 := skip (signers_free _) fun _ => skip (tell_free ..) fun _ => .pure trivial
theorem naming_free (y N) : Takes signed (Knit.naming Z y N) 0 := skip (tell_free ..) fun _ => skip (does_takes _ rfl) fun _ => .pure trivial
theorem making_free (y N) : Takes signed (Knit.making Z y N) 0 := by
  cases y
  exacts [skip (tell_free ..) fun _ => .map (aloud_free ..), skip (tell_free ..) fun _ => .map (aloud_free ..), .map (aloud_free ..)]
theorem onward_free {β γ : Type} [Inhabited β] {b h w} {f : (p.Party → β) → J.Net Z.σ → J.Player C ((Event p ⊕ γ) × J.Net Z.σ)}
    (hh : ∀ j, Takes signed (h j) 0) (hw : ∀ x, Takes signed (w x) 0) (hf : ∀ m N, Takes signed (f m N) 0) : Takes signed (Knit.onward Z b h w f) 0 := by
  refine skip (gather_takes hh hw) fun r => ?_
  dsimp only
  split
  exacts [.pure trivial, hf _ _]
theorem reveals_free (b u said h N) : Takes signed (Knit.reveals Z b u said h N) 0 :=
  skip (chain_free _) fun _ => onward_free (fun _ => .map (does_takes _ rfl)) (fun _ => tell_free ..) fun _ _ => skip (free_each fun _ => chain_free _) fun _ => .pure trivial
theorem talks_free [J.Reader] (b K n u said m N) : Takes signed (Knit.talks Z b K n u said m N) 0 := by
  induction n generalizing u said m N with
  | zero =>
    rw [Knit.talks]
    exact skip (chain_free _) fun _ => onward_free (fun _ => .map (does_takes _ rfl)) (fun _ => tell_free ..) fun _ _ => reveals_free ..
  | succ n ih =>
    rw [Knit.talks]
    exact skip (chain_free _) fun _ => onward_free (fun _ => .map (does_takes _ rfl)) (fun _ => tell_free ..) fun _ _ => ih ..
theorem verdict_free (j c m N) : Takes signed (Knit.verdict Z j c m N) 0 := by
  rw [Knit.verdict]
  split
  · exact .pure trivial
  refine skip (by cases c; exacts [.map (passed_free _), .pure trivial]) fun S => skip (does_takes _ rfl) fun _ => skip (talk_free ..) fun t => ?_
  cases t
  · exact .pure trivial
  refine skip (does_takes _ rfl) fun _ => skip (does_takes _ rfl) fun _ => ?_
  split
  · exact skip (gather_takes (a := 0) (fun _ => does_takes _ rfl) fun _ => tell_free ..) fun _ => .pure trivial
  · exact .pure trivial
theorem accounts_takes (S c N) : Takes signed (Knit.accounts Z S c N) (p.N * 1) := by
  refine .step (gather_takes (a := 1) (fun _ => .map (does_takes _ rfl)) fun _ => tell_free ..) le_rfl fun y => (free_foldlM (fun _ j => ?_) _ _).mono (Nat.zero_le _)
  cases y.1 j
  exacts [.pure trivial, .map (verdict_free ..)]
theorem run_takes [J.Reader] (b K N) : Takes signed (Knit.run Z b K N) (p.N * 1) := by
  refine skip (tell_free ..) fun o => skip (does_takes _ rfl) fun _ => skip (onward_free (fun _ => .map (does_takes _ rfl)) (fun _ => tell_free ..) fun _ _ =>
    skip (chain_free _) fun _ => talks_free ..) ?_
  rintro ⟨_ | y, N⟩
  · exact .pure trivial
  refine skip (free_forM (fun _ => .map (does_takes _ rfl)) _) fun _ => ?_
  split
  exacts [.pure trivial, .step (accounts_takes ..) le_rfl fun _ => .pure trivial]
theorem network_takes [J.Reader] (x N) : Takes signed (Knit.network Z x N) (mark X (p.N * 1) x) := by
  rcases x with z | (_ | _ | _ | _ | _ | b | ⟨b, _ | K⟩ | ⟨S, r⟩ | ⟨S, x⟩ | ⟨S, c⟩ | _ | _)
  · exact .map (Cost.call (w := signed) (Sum.inl z))
  · exact skip (aloud_free ..) fun _ => skip (free_forM (fun _ => .map (does_takes _ rfl)) _) fun _ => skip (tell_free ..) fun _ => skip (does_takes _ rfl) fun _ =>
      skip (does_takes _ rfl) fun _ => skip (naming_free ..) fun _ => .pure trivial
  · exact .map (signers_free _)
  iterate 3 exact .map (does_takes _ rfl)
  · exact free_foldlM (fun _ _ => skip (making_free ..) fun _ => skip (naming_free ..) fun _ => .pure trivial) _ _
  · refine skip (tell_free ..) fun _ => ?_
    dsimp only
    split
    exacts [skip (does_takes _ rfl) fun _ => .pure trivial, .pure trivial]
  · exact run_takes ..
  · cases r
    case sign =>
      exact .step (gather_takes (a := 1) (fun _ => does_takes _ rfl) fun _ => tell_free ..) le_rfl fun _ => skip (does_takes _ rfl) fun _ =>
        skip (free_each fun _ => does_takes _ rfl) fun _ => .pure trivial
    all_goals exact skip (gather_takes (a := 0) (fun _ => .map (passed_free _)) fun _ => tell_free ..) fun _ => .pure trivial
  · exact skip (free_forM (fun j => .map (passed_free _)) _) fun _ => tell_free ..
  · exact accounts_takes ..
  · exact skip (gather_takes (a := 0) (fun _ => does_takes _ rfl) fun _ => tell_free ..) fun _ => .pure trivial
  · exact .map (does_takes _ rfl)
end Run
end JoinedSigning
open Signing JoinedSigning
variable {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader]

/-- **Few moves ask for a signature,** beside any cheaters. Let `c ≥ 2`, and let each batch of the rule audit `a` attempts with `2 a + 1 ≤ c`. Then `n` steps have at most `c N n` moves
`prove` or `sign`. -/
theorem joined_signs_met (Z : J.Cheats C) (Q : ℕ) (next : Books p → Turn p) (n c : ℕ) (two : 2 ≤ c) (few : ∀ B b a, next B = .batch b a → 2 * a + 1 ≤ c) :
    (Knit.together Z Q next n).Signs (c * p.N * n) := by
  have h : Takes signed (Knit.together Z Q next n) (n * (c * (p.N * 1))) := .serve network_takes (coordinator_takes two few n) _
  refine Cost.calls.1 ((h.mono (le_of_eq (by ring))).lighter ?_)
  rintro (_ | x)
  exacts [le_rfl, by cases x <;> exact le_rfl]
/-- **In numbers.** Under the rule of the witnesses, among at most 25 holders and beside any cheaters, each forger in the game of `JoinedProgress` and `JoinedFoul` asks for at most `75 n`
signatures in `n` steps, for each final test. -/
theorem joined_signs_in_numbers (hN : p.N ≤ 25) (U : Sets p.Party p.f) (Z : J.Cheats C) (Q k : ℕ) (msg : Books p → Bytes) (n : ℕ) (key : Key) (test) (j s) :
    Law.Calls Sum.isRight (Scheme.forger (Knit.looked U Q key (Knit.together Z Q (rule X k msg) n) test) j s) (75 * n) := by
  refine joinedLookedSigns p X J C U Q _ key _ _ test (Cost.calls.1 ((Cost.calls.2 (joined_signs_met Z Q _ n 3 (by norm_num) fun B b a e => ?_)).mono ?_)) j s
  · unfold rule at e
    split_ifs at e
    cases e; rfl
  · exact Nat.mul_le_mul_right n (by omega)

end RobustTables.Witness.Knitted

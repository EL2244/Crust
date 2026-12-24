import MoulinMajority.Sessions.Claims
import MoulinMajority.Sessions.Proof.Bound
import MoulinMajority.Proof.Forms
import Common.Threshold.Main
import Resets.Main
/-! # The bound of the protocol in sessions, through the compilers -/
namespace MoulinMajority.Sessions.Forms
open Common Common.Threshold Resets Finset
variable {τ : Types} {O α : Type} {RO : O → Type} {P : Sessions τ O RO} {U : Headers τ} {Q : Type} {R : Q → Type}

theorem unforgeable : Unforgeable := fun G V Y D n₀ M₀ S₀ n M level A ⟨ok, room, s, c⟩ a m =>
  ((hierarchy _ _ _ _ (model D) _ G.corrupt A ⟨fun _ _ _ _ => pure (), Eq⟩ fun _ _ h => h.1).1 level 4 (Fin.le_last level)).trans
    ((againstClassical G V Y D A n₀ M₀ S₀ M n ok room s c a m).trans_eq (by
      rw [MoulinMajority.Forms.bound_eq]; unfold bound fixedPoint collision; push_cast; rfl))
theorem law_calls {o : Q → Bool} {p : Prog Q R α} {n} (h : p.Calls o n) : Law.Calls o p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_none (p : Prog Q R α) : p.Calls (fun _ => false) 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ⟨le_rfl, ih⟩
def isCorrupt {S : Scheme τ O RO} : Threshold.Move S → Bool | .corrupt _ => true | _ => false
theorem sends {p : Prog (Threshold.Move P.plain) Threshold.Move.Reply α} {n} (h : p.Calls isStep n) (h' : p.Calls isCorrupt 0) :
    Law.Calls (!Threshold.Move.isOracle ·) p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b (h b) (h' b)
  | ask x k ih =>
    cases x with
    | corrupt => exact absurd h'.1 (Nat.not_succ_le_zero 0)
    | ideal _ x => exact x.elim
    | _ => exact ⟨h.1, fun r => ih r (h.2 r) (h'.2 r)⟩
theorem unguard_static (C) (A : Threshold.Adversary (P.guarded U) α) (x) : (unguard C A x).Calls isCorrupt 0 :=
  Prog.Calls.map (Prog.Calls.serve (k := 0) (fun x b => by
    cases x with
    | step i run x =>
      simp only [replay]
      repeat' split
      all_goals first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
    | oracle => exact ⟨le_rfl, fun _ => trivial⟩
    | _ => trivial) (calls_none _) _)
theorem unwrap_static {lead} (C) (A : Threshold.Adversary (P.sealed U lead) α) (x) : (unwrap C A x).Calls isCorrupt 0 :=
  Prog.Calls.map (Prog.Calls.serve (k := 0) (fun x b => by
    rcases x with (o | z) | ⟨i, run, x⟩ | _ | ⟨_, x⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
    · simp only [opener]; split
      exacts [trivial, fun _ => trivial]
    · simp only [opener]
      repeat' split
      all_goals first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
    all_goals trivial) (calls_none _) _)
theorem leaves_all {β : Type} {K : β → Prop} {f : α → β} (h : ∀ a, K (f a)) (p : Prog Q R α) : Leaves K (f <$> p) := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact ih
  | ask x k ih => exact ih
theorem guarded : UnforgeableGuarded := fun G V Y D U n₀ M₀ S₀ n M level A fits c =>
  have g := Resets.guarded _ _ _ (sessions D) U faults _ G.corrupt (repeats_random (Oracle.law G))
  (g.1 A level).1.trans (unforgeable G V Y D n₀ M₀ S₀ n M level _ fits (fun x => law_calls ((g.2.2 _ A n).2 c.1 x))
    fun x => sends ((g.2.2 _ A M).1 c.2 x) (unguard_static ..))
theorem sealed : UnforgeableSealed := fun G V Y D U lead n₀ M₀ S₀ n M level A fits c b =>
  have g := Resets.sealed _ _ _ (sessions D) U lead faults (Oracle.law G) G.corrupt
  le_trans (le_of_eq_of_le (by congr 2; funext x; cases x <;> rfl) (g.1 A level b).1) (unforgeable G V Y D n₀ M₀ S₀ n M level _ fits (fun x => law_calls (((g.2.2 _ A).1 n).2 c.1 x))
    fun x => sends (((g.2.2 _ A).1 M).1 c.2 x) (unwrap_static ..))
theorem padded : UnforgeablePadded := fun G V Y K T _ _ _ _ _ _ D U lead tell n₀ M₀ S₀ n M q q' level A fits quorum c b =>
  have g := Resets.padded _ _ _ (sessions D) U K T lead tell faults (Oracle.law G) G.corrupt q q' quorum fun _ _ _ _ _ _ _ =>
    leaves_all (fun _ => ⟨fun _ => nofun, fun _ => nofun⟩) _
  (g.1 A level b).1.trans (add_le_add (unforgeable G V Y D n₀ M₀ S₀ n M level _ fits (fun x => law_calls ((g.2.2 _ A n).2 c.1 x))
    fun x => sends ((g.2.2 _ A M).1 c.2 x) (unwrap_static ..)) le_rfl)
open Classical in
theorem oneGoodParty : OneGoodParty := fun G V Y Str D number w => by
  refine forall_congr' fun H => forall_congr' fun i => forall₄_congr fun r x y l => imp_congr_right fun _ => ?_
  show #H.1.1.parties + #{j ∈ H.1.1.parties | ¬ Resets.Good w j (H.2 j)} < 2 * #H.1.1.parties ↔ _
  rw [two_mul, add_lt_add_iff_left, (card_filter_le _ _).lt_iff_ne, Ne, card_filter_eq_iff]
  simp
open Classical in
theorem bearsHits : BearsHits := fun G V Y Str D number w few => (oneGoodParty G V Y Str D number w).2 fun H _ _ _ _ _ _ => by
  obtain ⟨sub, some, size, -⟩ := H.1.2
  by_contra none
  refine absurd ((few _ (some.mono sub)).trans_le size) (not_lt.2 (card_le_card fun j m => ?_))
  exact mem_filter.2 ⟨sub m, H.2 j, fun g => none ⟨j, m, g⟩⟩
end MoulinMajority.Sessions.Forms

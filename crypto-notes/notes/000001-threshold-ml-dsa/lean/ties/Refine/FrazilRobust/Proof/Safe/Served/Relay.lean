import Refine.FrazilRobust.Proof.Safe.Served.Desk
import Refine.SeedEngineFirm.Proof.Party
/-! # A round of the relay -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Served
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Relay Refine.SeedEngineFirm.Proof.Desk
open Refine.SeedEngineFirm.Desk (Move naming)
variable {P : Plan} {c : relay.Relay} {x : Desk} {m : List Bytes}

/-- A step names holders alone. -/
def Names (P : Plan) (a : Move) : Prop := ∀ U, a.1 = .error (.named U) → U < 2 ^ P.terms.n.val
theorem names_naming (h : FirmOk P) {bad next} (k : Names P next) : Names P (naming P x bad next) := by
  unfold naming
  split
  swap; · exact k
  rintro _ ⟨⟩
  refine Nat.lt_pow_two_of_testBit _ fun b hb => ?_
  rw [← Bool.not_eq_true, ranks, marks_sum bad le_rfl b]
  rintro ⟨j, a, -, rfl⟩
  exact absurd (h.toFramed.target_lt (holder_mem (List.mem_range.2 a))) (not_lt.2 hb)
theorem names_step (h : FirmOk P) : Names P (coordinateFirm P x m) := by
  unfold coordinateFirm
  split
  · exact nofun
  rename_i r _
  extract_lets y a
  by_cases t : m.length ≠ (ranks P).length ∨ rounds P + (if P.run then 0 else 1) < r
  · rw [if_pos t]; exact nofun
  rw [if_neg t]
  show Names P a
  unfold a
  split
  · exact names_naming h (by split; exacts [nofun, names_naming h nofun])
  split
  · rw [round_eq]
    split
    · exact nofun
    · refine names_naming h (names_naming h ?_)
      unfold Desk.ending
      cases revealIn P _
      exacts [nofun, names_naming h nofun]
  · exact names_naming h (names_naming h nofun)
/-- The replies with the state after them, or the end. -/
def Took (P : Plan) (x : Desk) (m : List Bytes) (e : core.result.Result (alloc.vec.Vec (alloc.vec.Vec U8)) firm.Fault) (c : relay.Relay) : Prop :=
  match e with
  | .Ok l => c.plan = P ∧ ∃ y, Keeps P c y ∧ Stepped P x m (l.val.map (bytes ·.val)) y
  | .Err (.Named U) => U.val < 2 ^ P.terms.n.val
  | .Err (.Late _) => False
  | .Err .Order => True
theorem took (h : FirmOk P) (S : Desk.Sound P x) (F : Filled P x) {e c} (a : Answers e (coordinateFirm P x m).1) (K : Keeps P c (coordinateFirm P x m).2) :
    Took P x m e c := by
  have n := names_step (x := x) (m := m) h
  generalize q : coordinateFirm P x m = z at a K n
  obtain ⟨(_ | _) | _, y⟩ := z <;> rcases e with _ | _ | _ | _ <;> simp only [Answers] at a
  · exact a.trans_lt (n _ rfl)
  · trivial
  · exact ⟨K.engine.plan, y, K, a ▸ stepped h S F q⟩
variable [Ext] (W : Words64) (h : FirmOk P) (K : Keeps P c x) (F : Filled P x) (l : Slice (alloc.vec.Vec U8))
include W h K F
theorem firm_spec : relay.firm.Relay.round_firm c l ⦃ z => Took P x (l.val.map (bytes ·.val)) z.1 z.2 ⦄ :=
  spec_mono (relaysFirm_holds W P c x l h K).1 fun _ k => took h (keeps_iff.1 K).2 F k.1 k.2
theorem with_spec (b : Slice U8) (hb : b.val.length ≤ 16) :
    relay.firm.Relay.round_with c l b ⦃ z => Took P { x with more := bytes b.val } (l.val.map (bytes ·.val)) z.1 z.2 ⦄ := by
  refine spec_mono ((relaysFirm_holds W P c x l h K).2.1 b) ?_
  rintro ⟨e, c'⟩ ⟨a, k⟩
  unfold coordinateWith at a k
  split at a
  · rcases e with _ | _ | _ | _ <;> simp only [Answers] at a; trivial
  rw [if_neg ‹_›] at k
  exact took (x := { x with more := bytes b.val }) h ⟨K.logs, K.turn⟩ ⟨F.values, F.replies, F.log, F.join, (List.length_map _).trans_le hb⟩ a k
omit W K l in
/-- After the last round all replies are in. -/
theorem all_there (R : ∀ u < P.publics.val.length, ∃ p < P.steps.val.length, (step P p).public.map (·.val) = some u) (full : rounds P < x.views.length) :
    ∀ u < P.publics.val.length, (x.publics u).There := fun u hu => by
  obtain ⟨p, hp, e⟩ := R u hu
  obtain ⟨a, ea, rfl⟩ := Option.map_eq_some_iff.1 e
  exact F.replies p hp ((h.steps p hp).2.2.2.2.1.trans_lt full) a ea
omit W K F l in
/-- With one tally, whose commit comes in the last round but one, the reveals come in the last round. -/
theorem reveal_last {k r b} (e : SeedEngineFirm.tallies P = [k]) (q : k.commit.val + 1 = rounds P) (R : Revealed P r m b) : r = rounds P := by
  obtain ⟨i, ei, -⟩ := R
  obtain ⟨lt, two, -⟩ := revealIn_some h ei
  rw [revealIn, if_neg (by omega)] at ei
  have := (commitIn_some ei).2
  obtain rfl : i = 0 := by simpa [e] using lt
  simp only [e, List.getElem!_cons_zero] at this
  omega

end Refine.FrazilRobust.Proof.Served

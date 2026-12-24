import RobustTables.Proof.PassesJoined.Plan
import RobustTables.Proof.Joined.Cleared
import RobustTables.Proof.Joined.Game.Wires
import RobustTables.Proof.Sworn.Truth
import RobustTables.Proof.Sworn.Keeps

/-! # If all accounts of a run hold, the entries sum to zero -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
set_option linter.unusedSectionVars false
open RobustTables.Rowing (trueAt_last entered_eq)
namespace Summing
variable {b : Name} {K : Finset Name} {v : J.R.Sight} {m : p.Party → J.R.Msg}

/-- The reply of the clerk has the form that is due. -/
theorem takes_reply (hK : K ⊆ (X.attempts b).toFinset) (hn : v.said.length < Course.Sight.rounds J.R b) : v.Takes b (replyTo b K v m) := by
  unfold replyTo
  split_ifs with h h'
  · exact ⟨by rw [h]; rfl, hK⟩
  · exact ⟨List.length_pos_iff.2 h, h'⟩
  · refine ⟨?_, hn⟩
    have := List.length_pos_iff.2 h
    unfold Course.Sight.rounds at hn
    cases e : J.R.blocks b with
    | none => rw [e] at hn; simp only [Option.elim_none] at hn; omega
    | some l => rw [e] at hn h'; simp only [Option.elim_some, Option.getD_some] at hn h' ⊢; omega
/-- It is what the bundles decode to, or what the messages add to. -/
theorem adds_reply : Gathers (Reader.bundles b) b v m (replyTo b K v m) := by
  unfold replyTo
  split_ifs
  · exact Reader.gathers b v m K
  · exact fun i hi => if_neg hi
  · exact fun s hs => if_pos hs
/-- Bundles, later elements and the entry of a record are those of the terms under their words. -/
def Bundled (U : Sets p.Party p.f) (w : Hid J C) (G : J.R.Ground) (b : Name) (j : p.Party) (r : J.Record) : Prop :=
  (∀ y ∈ r.said, let m := Wording.real w.1 (y.1.sending C U.1 G b j)
    (∀ B ∈ Reader.bundles (J := J) b, (Joint.sentOf b j y.1 B).sum y.2 = (Joint.sentOf b j y.1 B).sum m) ∧ ∀ x, j ∈ (y.1.frame b (.inr x)).P → y.2 (.inr x) = m (.inr x)) ∧
  ∀ e ∈ r.entry, e = Tallying.real w.2 (.enter r.now.last j ⟨X.crew b, univ, r.now.name⟩ (r.now.entering C G b j U)) ()
end Summing
open Summing

theorem summed : Summed := fun p X J _ _ _ C U w _ ε key g fine ok u b K y up hK formed honest corrupt => by
  obtain ⟨j₀, h₀⟩ : (X.crew b \ C).Nonempty := by
    refine card_pos.1 ?_
    have a := fine.ok.crews b
    have c := (card_le_card fine.sub).trans fine.card.le
    have d := le_card_sdiff C (X.crew b)
    rw [fine.ok.holders.2.1] at a
    omega
  obtain ⟨-, -, -, G, ground, -⟩ := up.runs.records j₀ b _ (honest j₀ h₀)
  have true' (j) (hj : j ∈ X.crew b) : Bundled U w G b j (y.record j) := by
    by_cases c : j ∈ C
    swap
    · obtain ⟨-, -, -, G', ground', said, entry⟩ := up.runs.records j b _ (honest j (mem_sdiff.2 ⟨hj, c⟩))
      obtain rfl : G = G' := Option.some.inj ((Option.mem_def.1 ground).symm.trans ground')
      exact ⟨fun x hx => ⟨fun _ _ => by rw [said x hx], fun z _ => congrFun (said x hx) _⟩, entry⟩
    obtain ⟨h, e, hh, sound⟩ := corrupt j (mem_inter.2 ⟨hj, c⟩)
    obtain ⟨k, hk, ground⟩ := Option.bind_eq_some_iff.1 (Option.mem_def.1 ground)
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 ground
    have names := (up.runs.offers b (ho.trans_ne nofun)).2
    let W₀ := worldAt g u (sourcesOf (J := J.toJoint) (.inr (b, y.record j))).1 (sourcesOf (J := J.toJoint) (.inr (b, y.record j))).2
    let W : J.World C := (W₀.1, ⟨blanked (opened u.state), u.track.known, fun n => if n ∈ [b] then u.track.offers n else none, w.1, w.2⟩)
    have same : hand U W₀ j .word = hand U W j .word := by
      funext z
      rcases z with z | z
      · rfl
      · refine congrArg J.ι (Knitting.Wiring.point_mem fine.sub up.tracks.2.1 (fun n => ?_) c z)
        have := up.tracks.2.2
        simp only [W₀, W, worldAt, falseOf, sourcesOf, this]
        split_ifs
        · cases u.track.offers n <;> rfl
        · rfl
    have ties : Ties W ⟨blanked (opened u.state), k, o.1, o.2, fun a => u.state.1.at' (some (.attempt a))⟩ b := ⟨rfl, hk, (if_pos (List.mem_singleton_self b)).trans ho,
      fun a ha => ⟨(Sworn.Bridge.named_some (key := key) (a := low g) (t := keysIn g) _ u.state.2.2 _ (List.mem_map_of_mem ha)).trans
        (congrArg (fun n : Option Item → Option (Wire.Named X.R) => (n (some (.attempt a))).getD {}) up.tracks.1.1),
        up.runs.slots a _ (Sworn.Keeping.at_named (names a ha)), rfl⟩⟩
    have hands (c) : (h c).1 = hand U W j c := by
      cases c
      exacts [hh .key, hh .wide, hh .lane, (hh .word).trans same]
    replace sound : Checks.Sound (G := (J.accounting C).toChecks) (flat C (J.account b j (y.record j))) h e := sound
    rw [Reader.joined (J := J)] at sound
    exact RobustTables.Knots.rowsAny p X J.toJoint C U ε W _ _ b j _ h e fine ok.toOk ties hands sound
  have all : y.view.AllTrue U.1 G b := fun n hn => by
    have hn' : n < y.said.length := formed.length.2 ▸ hn
    obtain ⟨e₁, e₂, e₃⟩ := formed.replies n hn' hn
    have due : y.said[n].1.Takes b (replyTo b K y.said[n].1 y.said[n].2) :=
      takes_reply hK (by rw [e₂, List.length_take, ← formed.length.1]; omega)
    have at' (j) (hj : j ∈ X.crew b) := (true' j hj).1 (y.said[n].1, y.said[n].2 j) (List.mem_map.2 ⟨y.said[n], List.getElem_mem hn', rfl⟩)
    have := RobustTables.Knots.trueAt_of (u := y.said[n].1) (m := y.said[n].2) fine.ok ok.course (Reader.covers b) (fun j hj => (at' j hj).1) (fun j hj => (at' j hj).2) due adds_reply
    have view : y.said[n].1 = { ({ y.view with said := y.view.said.take n } : J.R.Sight) with last := y.said[n].1.last } := by
      dsimp only
      rw [← e₁, ← e₂]
    rw [← e₃] at this due
    rw [view] at this due
    refine ⟨?_, (trueAt_last (u := { y.view with said := y.view.said.take n }) _ _).1 this⟩
    generalize y.view.said[n].1 = z at due
    cases z <;> exact due
  rw [sum_congr rfl fun j hj => ((true' j hj).2 ((y.list j).1 ()) rfl).trans entered_eq]
  dsimp only [Joint.Dossier.record]
  exact (runPasses p X J.R C U ε G b y.view fine ok.course).2 formed.length.1 all _ _

end RobustTables.Passes.Onward

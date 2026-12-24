import RobustTables.Proof.Passes.Plan
import RobustTables.Proof.Both.RowsCleared
import RobustTables.Proof.Both.Wires
import RobustTables.Proof.Sworn.Truth
import RobustTables.Proof.Sworn.Keeps

/-! # If all accounts of a run hold, the entries sum to zero -/
noncomputable section
namespace RobustTables.Passes
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Both (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
open RobustTables.Rowing (Faithful reads_hand holds_run sound_word trueAt_of trueAt_last entered_eq)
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
/-- It is what the messages decode or add to. -/
theorem adds_reply : Adds b v m (replyTo b K v m) := by
  unfold replyTo
  split_ifs
  · exact fun a ha c => if_pos ha
  · exact fun i hi => if_neg hi
  · exact fun s hs => if_pos hs
end Summing
open Summing

theorem summed : Summed := fun p X J _ _ C U w _ ε key g fine ok u b K y up hK formed honest corrupt => by
  obtain ⟨j₀, h₀⟩ : (X.crew b \ C).Nonempty := by
    refine card_pos.1 ?_
    have a := fine.ok.crews b
    have c := (card_le_card fine.sub).trans fine.card.le
    have d := le_card_sdiff C (X.crew b)
    rw [fine.ok.holders.2.1] at a
    omega
  obtain ⟨-, -, -, G, ground, -⟩ := up.runs.records j₀ b _ (honest j₀ h₀)
  have true' (j) (hj : j ∈ X.crew b) : Faithful U w.1 w.2 G b j (y.record j) := by
    by_cases c : j ∈ C
    swap
    · obtain ⟨-, -, -, G', ground', said, entry⟩ := up.runs.records j b _ (honest j (mem_sdiff.2 ⟨hj, c⟩))
      obtain rfl : G = G' := Option.some.inj ((Option.mem_def.1 ground).symm.trans ground')
      exact ⟨fun x hx z _ => congrFun (said x hx) z, entry⟩
    obtain ⟨h, e, hh, sound⟩ := corrupt j (mem_inter.2 ⟨hj, c⟩)
    obtain ⟨k, hk, ground⟩ := Option.bind_eq_some_iff.1 (Option.mem_def.1 ground)
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 ground
    have names := (up.runs.offers b (ho.trans_ne nofun)).2
    let W₀ := worldAt g u (sourcesOf (J := J) (.inr (b, y.record j))).1 (sourcesOf (J := J) (.inr (b, y.record j))).2
    let W : J.World C := (W₀.1, ⟨blanked (opened u.state), u.track.known, fun n => if n ∈ [b] then u.track.offers n else none, w.1, w.2⟩)
    have same : hand U W₀ j .word = hand U W j .word := by
      funext z
      rcases z with z | z
      · rfl
      · refine congrArg J.ι (Both.Wiring.point_mem fine.sub up.tracks.2.1 (fun n => ?_) c z)
        have := up.tracks.2.2
        simp only [W₀, W, worldAt, falseOf, sourcesOf, this]
        split_ifs
        · cases u.track.offers n <;> rfl
        · rfl
    have reads := reads_hand (U := U) (j := j) (W := W) (b := b) (G := ⟨blanked (opened u.state), k, o.1, o.2, fun a => u.state.1.at' (some (.attempt a))⟩) fine.ok ok rfl hk
      ((if_pos (List.mem_singleton_self b)).trans ho) fun a ha => ⟨(Sworn.Bridge.named_some (key := key) (a := low g) (t := keysIn g) _ u.state.2.2 _ (List.mem_map_of_mem ha)).trans
        (congrArg (fun n : Option Item → Option (Wire.Named X.R) => (n (some (.attempt a))).getD {}) up.tracks.1.1),
        up.runs.slots a _ (Sworn.Keeping.at_named (names a ha)), rfl⟩
    rw [← same, ← hh .word] at reads
    exact ((holds_run reads ok fine.ok _ _).1 ((sound_word _ _ _).1 sound)).2
  have all : y.view.AllTrue U.1 G b := fun n hn => by
    have hn' : n < y.said.length := formed.length.2 ▸ hn
    obtain ⟨e₁, e₂, e₃⟩ := formed.replies n hn' hn
    have due : y.said[n].1.Takes b (replyTo b K y.said[n].1 y.said[n].2) :=
      takes_reply hK (by rw [e₂, List.length_take, ← formed.length.1]; omega)
    have := trueAt_of (u := y.said[n].1) (m := y.said[n].2)
      (fun j hj => (true' j hj).1 (y.said[n].1, y.said[n].2 j) (List.mem_map.2 ⟨y.said[n], List.getElem_mem hn', rfl⟩)) fine.ok ok.course due adds_reply
    have view : y.said[n].1 = { ({ y.view with said := y.view.said.take n } : J.R.Sight) with last := y.said[n].1.last } := by
      dsimp only
      rw [← e₁, ← e₂]
    rw [← e₃] at this due
    rw [view] at this due
    refine ⟨?_, (trueAt_last (u := { y.view with said := y.view.said.take n }) _ _).1 this⟩
    generalize y.view.said[n].1 = z at due
    cases z <;> exact due
  rw [sum_congr rfl fun j hj => ((true' j hj).2 ((y.list j).1 ()) rfl).trans entered_eq]
  dsimp only [Dossier.record]
  exact (runPasses p X J.R C U ε G b y.view fine ok.course).2 formed.length.1 all _ _

end RobustTables.Passes

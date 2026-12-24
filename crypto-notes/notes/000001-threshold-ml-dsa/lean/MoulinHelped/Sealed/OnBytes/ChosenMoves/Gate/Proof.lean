import MoulinHelped.Sealed.OnBytes.ChosenMoves.Gate.Books
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Bound
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Joined
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Reduced
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Tables.Top
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Vetted.Proof
/-! # The bounds on early stores -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinMajority Classical Finset Function Common Common.Threshold Common.Hop Shared.Games Moulin.Proof
open Moulin.Proof.Box (Ora X)
open RealKem (Judges Booked classical_by under_by)
open Core.Wider (early nothing)
variable {G : Setup} {W : Wire G} {K : MoulinHelped.Kem}

theorem judges_gate : Judges (W := W) ungated early := fun _ _ _ _ e _ => congrArg PMF.pure (decide_eq_decide.2 (by rw [← e]))
theorem booked_gate {M} (room : Room G M) : Booked (W := W) early nothing (fun _ _ => pure false) M := fun _ _ hM => Core.Wider.books_gate room hM
theorem never (B : Adversary G Win) : (gameLate (G := G) fun (_ : Win) _ => pure false).chance B = 0 := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  rw [gameLate, chance_on]
  refine (congrArg ENNReal.toReal (le_antisymm ?_ zero_le)).trans ENNReal.toReal_zero
  refine (lazy_le Ora.law _ (pure false) (pure false) 1 0 fun g => ?_).trans_eq ?_
  · simp only [Hop.play, pure_bind, fixed_bind, fixed_pure, bind_true, one_mul, add_zero]
    exact (avg_const ..).le.trans le_self_add
  · have : lazy Ora.law (pure false : X Bool) (fun _ => none) true = 0 := PMF.pure_apply_of_ne _ _ nofun
    rw [this]; simp
/-- The party of a step, and its answer. -/
def whose : Event (layered W) → Option (Party G × Said G) | .step i _ _ y _ => some (i, y) | .corrupt _ => none
theorem gated_of {w w' : Log (layered W)} (e : w.events.map whose = w'.events.map whose) (h : Gated w) : Gated w' := by
  intro l i run x y notes l' u key st
  rw [u, List.map_append, List.map_cons] at e
  obtain ⟨a, b, e₁, -, e₂⟩ := List.map_eq_append_iff.1 e
  obtain ⟨c, d, rfl, e₃, e₄⟩ := List.map_eq_cons_iff.1 e₂
  cases c with
  | corrupt => cases e₃
  | step j r x' y' n =>
    cases e₃
    obtain ⟨t, rid, k, m, p₁, p₂, p₃, p₄, p₅, p₆, p₇, all⟩ := h a _ r x' _ n d e₁ key st
    refine ⟨t, rid, k, m, p₁, p₂, p₃, p₄, p₅, p₆, p₇, fun j mj q hq => ?_⟩
    obtain ⟨r', x'', y'', n', mem, mk⟩ := all j mj q hq
    obtain ⟨c, mc, ec⟩ := List.mem_map.1 (e₄ ▸ List.mem_map_of_mem (f := whose) mem)
    cases c with
    | corrupt => cases ec
    | step => cases ec; exact ⟨_, _, _, _, mc, mk⟩
theorem seemly_gate : Seemly K (ungated (W := W)) := by
  refine seemly_of (fun _ _ => ⟨.ret _, rfl⟩) fun _ c u => ?_
  have h := blank_like c u
  have e : (RealKem.plain (blank c)).log.events.map whose = (RealKem.plain c).log.events.map whose := by
    simp only [RealKem.plain, blank, List.map_map]
    exact List.map_congr_left fun e _ => by cases e <;> rfl
  simp only [ungated, h.budget, h.capped, propext (Iff.intro (gated_of e) (gated_of e.symm))]
theorem gate_holds : Gate := fun G T K n M S A s ev co room few c p => by
  intro _ _
  have k := (relays G T K _).2.2 n M S A p
  have u := classical_by (RealKem.steps RealKem.Solve.reduced) s room few (k.2.2 c) k.2.1 judges_gate (booked_gate room)
  rw [never, zero_add] at u
  exact (reach_le draws masking veils forgets swaps relayed room.1 ev co seemly_gate ((tools.meets _ _ _ _ Threshold.Move.isOracle).1 A n c) p.1).trans (add_le_add u le_rfl)
theorem gateBy_holds : GateBy := fun G T K n d h M S A s ev co room few hv hb p => by
  intro m v c B
  have g := relay_gains (T := T) relays hv hb p
  have u := under_by (RealKem.steps RealKem.Solve.reduced) s room few g.1 g.2 ((relays G T K _).2.2 0 M S A p).2.1 judges_gate (booked_gate room)
  rw [never] at u
  exact near_add (reach_le draws masking veils forgets swaps relayed room.1 ev co seemly_gate hv p.1) u
    (add_nonneg le_rfl (add_nonneg (added_nonneg ..) (kem_nonneg ..))) (root_nonneg ..) (byte_nonneg n d h M)
theorem gateQuantum_holds : GateQuantum := fun G T K n d h M S A s ev co room few caps p =>
  gateBy_holds G T K n d h M S _ s ev co room few ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d h caps) ((Hop.back.2.1 _ _ _ _ Threshold.Move.isOracle).2 A n d h caps) p
theorem free_le (A) : attain K ungatedFree A ≤ reach K ungated ((vet K G _).run A) :=
  Vetted.attain_le (fun _ _ => pure ()) (P := fun _ g _ => ¬ Gated g.log ∧ Budget g.log ∧ Caps g.log) (Q := fun _ g _ => ¬ Gated g.log ∧ Budget g.log ∧ Capped g.log)
    (fun _ _ _ s v => ⟨v.1, v.2.1, s v.2.2⟩) A
theorem vettedGate : Vetted.Gate := fun G T K n M S A s ev co f few c p => let k := (Vetted.keeps G K _).2 n M S A
  (free_le A).trans (gate_holds G T K n M S _ s ev co f few (k.2 c) (k.1 p))
theorem vettedGateBy : Vetted.GateBy := fun G T K n d h M S A s ev co f few hv hb p => let g := Vetted.vet_gains hv hb p.1
  (Real.sqrt_le_sqrt (free_le A)).trans (gateBy_holds G T K n d h M S _ s ev co f few g.1 g.2 (((Vetted.keeps G K _).2 0 M S A).1 p))
theorem vettedGateQuantum : Vetted.GateQuantum := fun G T K n d h M S A s ev co room few caps p =>
  vettedGateBy G T K n d h M S _ s ev co room few ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d h caps) ((Hop.back.2.1 _ _ _ _ Threshold.Move.isOracle).2 A n d h caps) p
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making

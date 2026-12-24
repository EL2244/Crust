import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.OwnKey.Statement
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Main
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Stored.Proof
/-! # The stricter goal, down to a forgery or torn shares in the game -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
open Classical Function Common Common.Threshold Common.Hop Shared.Games Moulin Moulin.Proof
open MoulinMajority.Approvals (pubs)
open Moulin.Proof.Box (Ora X)
open MoulinMajority.LateNames (fixed_torn torn_mono tornAt)
set_option exponentiation.threshold 6000
variable {G : Setup} {W : Wire G} {K : MoulinMajority.Kem}

def judgedHere (f : Claim) (s : Seats W) : X Bool := do
  let ok ← KeyOnly.accepts hash 55 ⟨f.1.rho, ← call (Ora.a f.1.rho), high f.1.t⟩ f.2.1 f.2.2
  pure (decide (ok ∧ Stored s.log f.1 ∧ ¬ ExcusedHere s.log f.1 f.2.1 ∧ Budget s.log ∧ Capped s.log))
theorem judges_here : Judges (W := W) forgedHere judgedHere := fun g f c s e _ => by
  refine congrArg (fixed g) ?_
  show _ <$> (ChosenMoves.lifted _ >>= _) = _
  simp only [judgedHere, ← e, ChosenMoves.lifted, Hop.via_bind, _root_.map_bind, LawfulMonad.bind_assoc, map_pure]
  congr!
  exact congrArg Prog.ret (decide_eq_decide.2 Iff.rfl)
theorem here_at (o : (z : Ora) → z.Ans) (s : Seats W) (f : Claim) : ∃ v : Prop, fixed o (judged' s.log f) =
      .pure (decide (v ∧ Stored s.log f.1 ∧ ¬ Excused s.log f.1 f.2.1 ∧ Budget s.log ∧ Capped s.log)) ∧ fixed o (judgedHere f s) =
      .pure (decide (v ∧ Stored s.log f.1 ∧ ¬ ExcusedHere s.log f.1 f.2.1 ∧ Budget s.log ∧ Capped s.log)) := by
  obtain ⟨v, hv, e⟩ := Core.judged_at o s.log f
  refine ⟨_, e.trans (congrArg _ (decide_eq_decide.2 Iff.rfl)), ?_⟩
  show fixed o (.ask (.a _) fun A => (verify hash ⟨_, A, _⟩ f.2.1 f.2.2 >>= _) >>= _) = _
  rw [fixed]
  simp only [fixed_bind, hv, PMF.pure_bind, fixed_pure]
/-- A forgery or torn shares. -/
def either (w : Win) (s : State G) : X Bool := do let a ← KeyOnly.stock false false w s; let b ← Kept.torn s.stored; pure (a || b)
theorem either_at (o : (z : Ora) → z.Ans) (w) (s : State G) : fixed o (either w s) =
    if Kept.Torn s.stored fun ρ => o (.a ρ) then .pure true else fixed o (KeyOnly.stock false false w s) := by
  simp only [either, fixed_bind, fixed_torn, PMF.pure_bind, fixed_pure]
  split_ifs with t <;> simp [t]
theorem booked_here {M} (room : Room G M) : Booked (W := W) judgedHere (passedOn G) either M := fun _ A hM => by
  refine Core.Wider.books_by (fun o f s d => ?_) (fun o f w m J => ?_) (fun _ _ _ _ h f => ?_) room hM
  · obtain ⟨v, -, e⟩ := here_at o s f
    rw [e]; exact PMF.pure_apply_of_ne _ _ fun u => d (of_decide_eq_true u.symm).2.2.2
  · rw [either_at]
    split_ifs with t
    · exact (PMF.coe_le_one _ _).trans_eq (PMF.pure_apply_self _).symm
    refine le_trans ?_ (Core.last_step room.1 o f J)
    obtain ⟨v, e, e'⟩ := here_at o w.S f
    rw [e, e']
    refine pure_le fun u => ⟨u.1, u.2.1, fun ⟨k, S, ts, a, b, c⟩ => u.2.2.1 ⟨k, S, ts, a, b, by_contra fun n => t ?_, c⟩, u.2.2.2⟩
    have held {k} (s : Stored w.S.log k) : ∃ y ∈ w.z.2.stored, y.2.1 = k :=
      let ⟨_, m⟩ := Core.stored_low J s; let ⟨y, my, e⟩ := List.mem_map.1 m; ⟨y, my, congrArg Prod.snd e⟩
    obtain ⟨x, mx, ex⟩ := held u.2.1; obtain ⟨y, my, rfl⟩ := held a
    exact tears _ _ x mx ⟨y, my, ex ▸ b, ex ▸ n⟩
  · rw [either, either, Core.Numbers.same_forged h f, torn_renumbered h.ds.fair h.sr.stored]
theorem either_le (B : Adversary G Win) : (gameLate either).chance B ≤ (gameLate (KeyOnly.stock false false)).chance B + (gameLate (tornAt Win)).chance B := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  rw [gameLate, gameLate, gameLate, chance_on, chance_on, chance_on, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ((lazy_le Ora.law _ _ _ 1 0 fun g => ?_).trans_eq (by rw [one_mul, add_zero]))
  have add {β : Type} (p : PMF β) (f f' : β → ENNReal) : avg p f + avg p f' = avg p fun b => f b + f' b := by
    unfold avg; rw [← ENNReal.tsum_add]; exact tsum_congr fun b => (mul_add ..).symm
  simp only [Hop.play, pure_bind, fixed_bind, bind_true, one_mul, add_zero, add]
  refine avg_le_avg fun y _ => ?_
  rw [either_at, fixed_torn]
  split_ifs with t
  · rw [decide_eq_true t]; exact le_add_self
  · exact le_self_add
theorem stricter : Stricter := fun G K W A hG => reach_le hG (fun g f c _ => by
  simp only [forged, forgedHere, _root_.map_bind, map_pure, fixed_bind, fixed_pure, PMF.bind_apply]
  exact ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl (pure_le fun u => ⟨u.1, u.2.1, fun ⟨k, S, ts, a, b, _, c⟩ => u.2.2.1 ⟨k, S, ts, a, b, c⟩, u.2.2.2⟩)) A
theorem unforgeableHere : UnforgeableHere := fun G K W n M S A sz ⟨room, s, c⟩ a m => by
  intro _
  obtain ⟨-, k₂, k₁⟩ := reductionPasses G K W _ (passedOn G) A M room.1 m.1
  rw [add_assoc]
  exact (classical_by (steps Solve.reduced) sz room a m judges_here (booked_here room)).trans (add_le_add ((either_le _).trans
    (add_le_add (LateNames.unforgeable G _ _ _ ⟨room.1, s, c, k₁ n a, k₂⟩) (LateNames.storedConsistent G _ _ room.1))) le_rfl)
theorem unforgeableHereQuantum : UnforgeableHereQuantum := fun G K W n d k M S A sz f caps m => by
  intro N v c
  refine near_up (quantum_by (steps Solve.reduced) sz f.1 caps m judges_here (booked_here f.1)) le_rfl
    (add_le_add ((either_le _).trans (add_le_add ?_ (LateNames.storedConsistent G _ _ f.1.1))) le_rfl)
  rw [← KeyOnly.bound_eqLate]
  obtain ⟨hv, hS, -⟩ := reductionPasses G K W _ (passedOn G) A.shadow M f.1.1 m.1
  refine (late_quantum f.1.1 f.2.1 f.2.2 (hv _ ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d k caps)) hS false).2.trans (le_of_eq ?_)
  simp only [Gains.under, max_self, one_mul, N, c, Nat.add_comm (own G M)]; rfl
theorem borneHere : BorneHere := fun G K W e A hG few => reach_le hG (fun g f c s => by
  simp only [forgedHere, _root_.map_bind, map_pure, fixed_bind, fixed_pure, PMF.bind_apply]
  exact ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl (pure_le fun v => ⟨v.1, v.2.1, v.2.2.1, budget_of hG few s v.2.2.2.1, v.2.2.2.2⟩)) A
theorem shortTest : ShortTest := fun _ _ _ _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩⟩
theorem unforgeableHereUnder : UnforgeableHereUnder := fun G K W n d k m M S A sz f => by
  intro v hv hb hM N c
  refine near_up (under_by (steps Solve.reduced) sz f.1 hv hb hM judges_here (booked_here f.1)) le_rfl
    (add_le_add ((either_le _).trans (add_le_add ?_ (LateNames.storedConsistent G _ _ f.1.1))) le_rfl)
  rw [← KeyOnly.bound_eqLate]
  obtain ⟨hv', hS, -⟩ := reductionPasses G K W _ (passedOn G) A M f.1.1 hM.1
  exact (late_relayed f.1.1 f.2.1 f.2.2 (hv' _ hv) hS false).2
end MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem

import Refine.GlazeLevers.Proof.Joins
import Refine.GlazeLevers.Proof.Pool.Chains
import Refine.GlazeLasting.Witness.Signer
/-! # A round of the chain closes and leaves -/
noncomputable section
namespace Refine.GlazeLevers.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open Common (Bytes)
open Glaze (F Words64 Holds Canon Vec cshake fp text strs two)
open glaze_proof.field (Fp)
open glaze_lasting (error.Abort)
open _root_.Refine.MoulinUnaided (Word)
open MoulinUnaided.Wire hiding Abort Holds due le
open GlazeLasting (Alike ChanIs chan_absorb outcome need due)
open GlazeLasting.Desk (check_eq' owned_get text_length)
open GlazeLasting.Pool (alike_either alike_err alike_ok check_need engine_err ex_bind rel_some word_at)
open GlazeLasting.Setup.Turns (need_pos need_neg)
open GlazeSamples (Beside.Laws frame spanned)
open GlazeSamples.Desk (rows Square)
open GlazeJoined.Coord (owned_length)
open GlazeLevers.Pool (Ask RequestIs Stage stageOf stage_eq twos_at two_at set_at' rel_set)
set_option linter.unusedSectionVars false

open GlazeLasting.Sign (slice_of)
section
variable [Ext] (w64 : Words64) [Pool.Requests] [Layout.Laws] [Chain.Laws] [Plan.Laws] [Program.Laws] [Beside.Laws] [Pools]
theorem fill {a : Ask} : ∀ n p h g, HubIs p a h → h.gather = some g → a.stage h.round = .chain → g.owing.length = n →
    ∃ p' h' g', HubIs p' a h' ∧ h'.gather = some g' ∧ g'.owing = [] ∧ h'.round = h.round ∧ h'.chain = h.chain
  | 0, p, h, g, H, e, _, n => ⟨p, h, g, H, e, List.length_eq_zero_iff.1 n, rfl, rfl⟩
  | n + 1, p, h, g, H, e, ch, l => by
    obtain ⟨j, owes⟩ := List.exists_mem_of_length_pos (l := g.owing) (by omega)
    obtain ⟨nd, -, lt⟩ := H.owing e
    obtain ⟨f1, -, -, lv⟩ := H.gather.2 g e
    have late := Ask.stage_chain.1 ch; have mul := Ask.multiply_le (a := a)
    have s0 : h.sums = none := by by_contra z; have := (H.sums.2 z).2; omega
    have few := H.request.fits.size; have sm := H.small; have pl := (Plan.small H.request.fits.plan few.2 0)
    obtain ⟨bits, c, lb, ec⟩ : ∃ (bits : Bytes), ∃ c, bits.length = (if h.carries.isSome then a.plan.sentBits a.set.length else 0) ∧ h.carries.mapM (·.take bits) = some c := by
      cases ec : h.carries with
      | none => exact ⟨[], none, rfl, rfl⟩
      | some u =>
        obtain ⟨C, -, hc⟩ := rel_some (ec ▸ H.carries.1)
        have z : (List.replicate (a.plan.sentBits a.set.length) (0 : Fin 256)).length = u.sums.length * u.bits / 8 := by
          rw [List.length_replicate, hc.2.2.1.2.2.1, hc.2.2.2.1, Plan.sentBits, mul_assoc, mul_assoc]; omega
        exact ⟨.replicate (a.plan.sentBits a.set.length) 0, _, by simp, by simp only [Option.mapM, Adder.take, if_pos z]; rfl⟩
    obtain ⟨g', t, k⟩ := Meet.adds a h g j bits h.values c e s0 ch (lt j owes) owes (f1.trans (Ask.fields_chain late)) rfl lb ec
    obtain ⟨y, ey, ly⟩ := slice_of (bits ++ packMod h.values) (by
      rw [List.length_append, packed_length, bitsOf_P, lv ch, lb]; split <;> omega)
    obtain ⟨J, eJ⟩ : ∃ J : Usize, J.val = j := ⟨.ofNatCore j (by have := lt j owes; have := usize_big; scalar_tac), by simp⟩
    obtain ⟨⟨r, p'⟩, -, -, H'⟩ := spec_imp_exists (Pools.take J y H (by
      rw [ly, List.length_append, packed_length, bitsOf_P, lv ch, lb]; split <;> omega))
    rw [eJ, ey, k] at H'
    obtain ⟨p4, h4, g4, b1, b2, b3, b4, b5⟩ := fill n p' _ g' H' rfl ch (by have := (owing_take t nd).2.2; omega)
    exact ⟨p4, h4, g4, b1, b2, b3, b4, b5⟩
end
/-- The premise Leaves of Chains is met at the round of Multiply, for each request, with carries and with the word if a block waits. -/
theorem leaves [Ext] (w64 : Words64) [Pool.Requests] [Layout.Laws] [Chain.Laws] [Plan.Laws] [Program.Laws] [Beside.Laws] [Pools] {q a} (R : RequestIs q a) (ρ₀ : Pool.Run) (word : Bool) (ww : word → (Chain.start a.L a.ahead).Waits) :
    ∃ h ys ρ, Leaves a h word ys ρ ∧ a.stage h.round = .chain ∧ h.round = a.multiply ∧ h.carries ≠ none := by
  obtain ⟨⟨p, _⟩, -, H, -⟩ := spec_imp_exists (Pools.new R)
  have mul := Ask.multiply_le (a := a); have few := R.fits.size
  obtain ⟨M, eM⟩ : ∃ M : Usize, M.val = a.multiply := ⟨.ofNatCore a.multiply (by have := usize_big; scalar_tac), by simp⟩
  generalize eh : Hub.start a _ = h at H
  have st : a.stage 0 = .nonces := by simp [Ask.stage]
  obtain ⟨s0, c0, k0, n0⟩ : h.sums = none ∧ h.carries = none ∧ h.closed = none ∧ h.chain = .start a.L a.ahead := by
    rw [← eh]; simp [Hub.start, Hub.opened, st]
  have busy : ¬ h.chain.Empty := n0 ▸ Chain.start_busy R.fits.blocks.1 _
  have H1 : HubIs { p with gather := none, round := M, channel := { p.channel with task := none } } a
      { h with gather := none, round := a.multiply, ch := { h.ch with task := none } } :=
    { H with gather := ⟨.none, nofun⟩, round := eM
             channel := ⟨{ H.channel.1 with task := rfl, listed := nofun }, H.channel.2.1, H.channel.2.2.1, fun _ => rfl⟩
             chain := ⟨H.chain.1, H.chain.2.1, by rw [n0]; simp [Chain.start], H.chain.2.2.2⟩
             sums := ⟨by have := H.sums.1; rw [s0] at this ⊢; cases e : p.sums <;> rw [e] at this <;> cases this; exact .none, fun z => absurd s0 z⟩
             carries := ⟨by have := H.carries.1; rw [c0] at this ⊢; cases e : p.carries <;> rw [e] at this <;> cases this; exact .none, by simp [c0]⟩
             closed := ⟨H.closed.1, by simp [k0]⟩
             busy := by simp [k0] }
  obtain ⟨p2, -, H2⟩ := spec_imp_exists (open_spec w64 H1 rfl k0 (.inr rfl) fun z => busy z.1)
  obtain ⟨p3, h3, g, H3, eg, all, r3, c3⟩ := fill _ p2 _ _ H2 rfl (Ask.stage_chain.2 le_rfl) rfl
  have cl : (h3.close calls a).1 = .ok () := by simp [Hub.close, eg, all]
  have ch3 : (h3.close calls a).2.chain = h.chain ∧ (h3.close calls a).2.closed ≠ none ∧ (h3.close calls a).2.round = a.multiply := by
    simp only [Hub.close, eg, all, ne_eq, not_true, if_false]
    refine ⟨Eq.trans ?_ c3, nofun, Eq.trans ?_ r3⟩ <;>
    · unfold Hub.beside; dsimp only; split <;> [skip; split <;> [skip; split]] <;> rfl
  obtain ⟨⟨f, t⟩, ex⟩ := Option.ne_none_iff_exists'.1 ch3.2.1
  have out : ∃ ys, ((h3.close calls a).2.replies a word).1 = .ok ys := by
    rw [Hub.replies, if_neg (by
      cases word
      · simp [Hub.Idle, ch3.1, busy]
      · simp only [if_true, not_not, Hub.TakesWord, ex, ch3.1, ch3.2.2, n0]; exact ⟨rfl, Ask.stage_chain.2 le_rfl, ww rfl⟩), ex]; exact ⟨_, rfl⟩
  obtain ⟨ys, out⟩ := out
  exact ⟨h3, ys, { ρ₀ with ask := a, round := h3.round, chain := h3.chain, ch := h3.ch, place := 0 }, ⟨⟨p3, H3⟩, cl, out, rfl, rfl, rfl, rfl, by simp only [Pool.Run.size]; omega⟩,
    r3 ▸ Ask.stage_chain.2 le_rfl, r3, H3.carries.2.2 ⟨by simp [eg], r3⟩⟩

end Refine.GlazeLevers.Desk

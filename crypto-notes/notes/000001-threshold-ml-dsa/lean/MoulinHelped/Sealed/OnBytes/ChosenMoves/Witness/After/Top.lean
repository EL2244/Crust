import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.After.Lap
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.After.SignsProc
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.After.SixBatch
/-! # The run that makes a key, moves it and signs -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen.After
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinHelped.ByteMove.Hand (Tri Sit tK tH Kind zeros commonOf privateOf listOf handOf sumOf Plain keyTask handTask)
open MoulinHelped.Linking (passAt)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.ByteMove.Hand (Sc lvl all_rounds lvl_self lvl_out lvl_other lvl_next)

open MoulinHelped.ByteMove.Six (S1 tb)
open MoulinHelped.Sealed.OnBytes.RunSix (two partsB Valued ProcPart Small)
open MoulinHelped.Sessions (holding share)

theorem path (key : KeyInfo) (d : Vals) : ∃ T feed St w₁ w₄ σ, Path (moved key) d T feed St w₁ w₄ ∧ (∀ n j, Small (feed n j)) ∧
    eval Chain.table (Keys.Making.finish (tb (moved key)) (moved key) [] (fun _ => []) w₁ w₄) = some σ ∧ (∀ j ∈ S1, w₄ j ≠ List.replicate 7040 0) ∧
    ∀ msg, fixed Chain.table (do KeyOnly.accepts hash 55 ((moved key).pk (← call (Ora.a (moved key).rho))) msg σ) = .pure True := by
  obtain ⟨T, feed, St, w₁, w₄, σ, a, b, c, e, f⟩ := RunSix.procPart_of MoulinHelped.ByteMove.Six.batchValues RunSix.formats (moved key) rfl (fun _ => d) (fun k => if k = 0 then d else 0)
    fun j _ => by simp [curve, sum_range_succ]
  exact ⟨T, feed, St, w₁, w₄, σ, ⟨rfl, a, c, fun n j => (b n j).2, e⟩, fun n j => (b n j).1, f⟩
theorem signs : SignsAfterMove := by
  obtain ⟨T₀, l₀, key, d, home, pl, -, h₀⟩ := moved_at (P := fun _ => True) (fun _ _ _ _ _ _ => trivial) fun _ _ _ _ _ _ _ => trivial
  obtain ⟨T, feed, St, w₁, w₄, σ, ok, -, sg, sh, valid⟩ := path key d
  obtain ⟨l, -, h⟩ := runs_at ok pl (h₀ T)
  refine ⟨Tri, site, kem, Chain.table, funs T₀ T, spares T, l, key, 1, one, two, [], σ, MoulinHelped.Witness.trio_ok 2, fun _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]),
    MoulinHelped.ByteMove.Wit.plain_fail, even_codes.1, even_codes.2, by rw [home]; decide, rfl, by rw [home]; decide, by decide, fun m => ⟨_, opened _, ?_⟩⟩
  obtain ⟨e₁, e₂, e₄, e₀, e₅, e₆, e₇⟩ := (h m).ends sg sh
  rw [code_one]
  refine ⟨fun i k u => let ⟨a, b, c, n, v, w⟩ := (h m).took i k u; ⟨a, b, c, n, v, home ▸ w⟩, (h m).none, e₁, e₂, (h m).old, home ▸ (h m).ran, (h m).new, e₄, e₀, e₅, e₇, valid [], [0], ?_⟩
  show fixed _ (Prog.via _ ((Prog.via _ _ : Prog _ _ Prop) >>= _)) = _
  rw [Hop.via_bind, Hop.fixed_bind, Common.via_via, Keys.Making.Seen.fixed_through _ Chain.table _ fun _ => rfl]
  erw [valid [0]]
  rw [PMF.pure_bind]
  exact congrArg PMF.pure (eq_true ⟨trivial, (h m).new, e₆, e₁, e₂⟩)
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen.After

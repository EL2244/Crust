import MoulinMajority.Witness.AllKeys.Nums
import MoulinMajority.Witness.AllKeys.Reach
import MoulinMajority.Witness.AllKeys.ShutT
open Moulin.Proof.Box
noncomputable section
namespace MoulinMajority.AllKeys.Witness
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Shared.Gauss.Core (support_fixed leaves_any leaves_ite leaves_mono)
open Shared.Gauss.Live (mem_bind mem_pure mem_map mem_lazy)
open Moulin.Proof.Chain (table table_mem full pk0 offset mu0 gv0 coin0 tries0 tries0_y signs0 key_zero any_mem mem_sample image_zero H serve_map' noDraw_mu noDraw_forges forges_true mem_eval ring_left)
open Shared.Gauss.Live (script)
open Shared.Gauss.Top (layered layered_shadow script_calls after_caps mass_one map_map)

theorem wins : Wins := fun forgery => by
  let o := winOut forgery
  let p : Prog IdealSigner.Call IdealSigner.Call.Reply Box.Output := (fun _ => o) <$> script opening2
  have s (i) : (layered (.ora (.h [])) p : Quantum.Attacker Unit IdealSigner.Call IdealSigner.Call.Reply Box.Output).shadow i =
      (fun _ => o) <$> script (⟨.ora (.h []), full⟩ :: opening2) :=
    (layered_shadow _ p i).trans (congrArg _ (funext fun r => (Shared.Gauss.Top.map_map _ (fun _ => o) _).symm))
  refine ⟨layered (.ora (.h [])) p, opening2.length, opening2.length + 1,
    ⟨mass_one, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, after_caps _ _ (script_calls _ o _)⟩⟩,
    fun i => s i ▸ script_calls _ o _, fun i => s i ▸ script_calls _ o _, fun i => s i ▸ Hop.leaves_map _ fun _ => ?_, ?_, ?_⟩
  · cases forgery <;> exact ⟨rfl, rfl⟩
  · rw [show (layered (.ora (.h [])) p : Quantum.Attacker Unit IdealSigner.Call IdealSigner.Call.Reply Box.Output).shadow = _ from funext s]
    exact wins_pool forgery
  · rw [show (layered (.ora (.h [])) p : Quantum.Attacker Unit IdealSigner.Call IdealSigner.Call.Reply Box.Output).shadow = _ from funext s]
    exact wins_bare forgery
theorem tries_hold : Attempts :=
  ⟨offset, tries_pool, tries_bare, tries_signs 1 2 (by decide) (by decide), tries_signs 2 1 (by decide) (by decide)⟩
theorem limits : Limits := fun a C hC => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  exacts [⟨pool_zero _ (.inl rfl) a, forge_zero (.inl rfl) a⟩, ⟨pool_zero _ (.inr rfl) a, forge_zero (.inr rfl) a⟩]
theorem dies_hold : Dies := ⟨offset, dies_pool, dies_bare⟩
theorem witnesses : Witnesses := ⟨wins, tries_hold, limits, dies_hold, compounds, values⟩
end MoulinMajority.AllKeys.Witness

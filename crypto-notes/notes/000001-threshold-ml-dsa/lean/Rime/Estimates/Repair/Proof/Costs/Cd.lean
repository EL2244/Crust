import Rime.Estimates.Proof.Costs.Cd
import Rime.Estimates.Repair.Proof.Costs.One
import Rime.Estimates.Repair.Proof.Costs.Top
import Rime.Estimates.Repair.Proof.LongDigest.Shape
import Rime.Estimates.Repair.Proof.Statement.Cd
open Common.Hop Rime.Estimates.Repair.Bound Rime.Estimates.Repair.Still.Keygen
noncomputable section
namespace Rime.Estimates.Repair.Costs
open Rime.Estimates.Costs
variable [Caps]
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen Rime.Tool
open Rime.Estimates.Repair.Still.Keygen
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G}
def lighter : Still.Keygen.Op T ⊕ Cd.Spot G → ℕ
  | .inl (.pub (.h (.coin ..))) | .inr _ => 1 | .inl (.toss ..) => 0 | .inl y => weight (width G) y
theorem inner_lighter (y : Still.Keygen.Op T ⊕ Cd.Spot G) (t : Last T) :
    Law.Calls (every Dealt.Call.isOra) ((bottom T C' ld).inner (Cd.Spot.Ans (G := G)) y t) (lighter y) := by
  have down {y : Still.Keygen.Op T} {n : ℕ} (h : Law.Calls (every Dealt.Call.isOra) (finish C' ld y t) n) :
      Law.Calls (every Dealt.Call.isOra) ((bottom T C' ld).inner (Cd.Spot.Ans (G := G)) (.inl y) t) n :=
    Made.calls_of_spends (spends_every (Law.calls_iff.1 h))
  unfold lighter; split
  · refine down (Law.calls_map.2 (Shape.side_calls ?_))
    simp only [Still.Keygen.ask, Still.Keygen.read]; split <;> exact calls_one _
  · exact ⟨le_rfl, fun _ => trivial⟩
  · refine down (Law.calls_map.2 (Shape.side_calls (refuse_calls _ _ ?_)))
    rw [act]
    exact costO_bind (n := 0) (m := 0) (cost_must _) fun _ => costO_bind (n := 0) (m := 0)
      (by exact costO_bind (n := 0) (m := 0) (costO_discard trivial) fun _ => cost_up (cost_sample _)) fun _ => costO_pure _
  · exact down (finish_calls ..)
export Rime.Estimates.Costs (weighs_each)
theorem weighs_look {α : Type} {p : Cd.Look T α} {n : ℕ} (h : Weighs (Sum.elim (fun z => lighter (.inl (Op.pub z))) fun _ => 1) p n) :
    Weighs lighter (Cd.look p) n := h.via fun | .inl _ | .inr _ => weighs_call _ le_rfl
theorem digest_calls (y : Still.Keygen.Op T) (t : (Cd.bottom T C' ld).σ) :
    Law.Calls (every Dealt.Call.isOra) ((Cd.bottom T C' ld).host y t) (weight 2 y) := by
  have via {n : ℕ} (h : Weighs lighter (Cd.host y t.1) n) : Law.Calls (every Dealt.Call.isOra) ((Cd.bottom T C' ld).host y t) n :=
    Law.calls_map.2 (Made.calls_of_spends (spends_weighed (m := 0) inner_lighter h (spends_none _) t.2 le_rfl))
  cases y
  case pub z =>
    cases z
    case s | f => exact via (Weighs.map _ (weighs_look (weighs_call _ le_rfl)))
    all_goals
      erw [Cd.bottom_pub]
      exact Law.calls_map.2 (Made.weigh_plain (Cd.weigh_reads (t.1.2, t.2.1.data) _ 1)).calls
  case toss V cs ds =>
    have := width_small (G := G); have := n_le (G := G)
    refine via (Weighs.mono (n := G.n * 1 + (G.n * 1 + (0 + width G))) (Weighs.bind (weighs_look (weighs_each fun j => ?_)) fun _ =>
      Weighs.bind (weighs_look (weighs_each fun j => ?_)) fun _ => Weighs.bind (weighs_call _ le_rfl) fun
        | some _ => Weighs.map _ (weighs_look (weighs_call _ le_rfl)) | none => trivial) (by simp only [weight]; omega))
    · split; exacts [trivial, Weighs.map _ (weighs_call _ le_rfl)]
    · split; exacts [trivial, weighs_call _ le_rfl]
  all_goals exact via (Weighs.map _ (weighs_call _ le_rfl))
theorem digested_weighed : Weighed Bound.digested :=
  ⟨fun G => by show 1 ≤ 2 ∧ 2 ≤ _; omega,
    fun _ _ _ _ _ _ _ => trivial,
    fun _ _ _ _ => digest_calls, fun _ _ _ _ _ _ => trivial⟩
theorem digested : Through Bound.digested ∧ OneThrough Bound.digested := ⟨through digested_weighed, oneThrough digested_weighed⟩
end Rime.Estimates.Repair.Costs

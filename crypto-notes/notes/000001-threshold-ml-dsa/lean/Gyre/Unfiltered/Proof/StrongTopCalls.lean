import Gyre.Unfiltered.Proof.Calls
import Gyre.Unfiltered.Proof.StrongPlan
open Common

noncomputable section
namespace Gyre.Unfiltered.StrongTop
open Classical Gyre.Unfiltered.Top

theorem within_ahead (H : Bytes → Coin.P Out) {c : Attempt} (hc : NoHash c) : Within 0 (fun _ => True) (ahead H c) :=
  (within_next H c hc).bind (m' := 0) fun r1 h1 => (within_next H r1.2 h1).bind (m' := 0) fun r2 h2 =>
    (within_next H r2.2 h2).bind (m' := 0) fun r3 h3 => (within_next H r3.2 h3).bind (m' := 0) fun _ _ =>
    Within.pure trivial

theorem oneCall_drawFree (A : Mat) (s1 : Vec 5 Fq) (s2 t : Vec 6 Fq) (b : ℕ → Option (Vec 6 Fq)) (swap : ℕ → Prop) :
    OneCall (drawFree A s1 s2 t b swap) := by
  intro s r mu hs
  refine (oneCall_draw A s1 s2 t b swap s r mu hs).bind (m' := 0) fun e he =>
    (within_ahead s.hash he.1).bind (m' := 0) fun v _ => Within.pure ⟨he.1, ?_⟩
  dsimp only
  split
  · exact hs
  · exact he.2

end Gyre.Unfiltered.StrongTop

namespace Gyre.Unfiltered
open Gyre.Unfiltered.Top Gyre.Unfiltered.StrongTop
attribute [local irreducible] setup play

theorem strongCalls : StrongCalls := by
  intro 𝒜 qH N hc A t
  unfold toSis'
  rw [game_eq]
  rw [show qH + 2 * N + 4 = 1 + (qH + 2 * N + 3) by omega]
  refine noAsk_bind_calls (NoAsk.unif _) fun rho => noAsk_bind_calls (NoAsk.setup A) fun r => ?_
  cases r.2 with
  | none => trivial
  | some key =>
    rw [Option.elim_some]
    dsimp only [keyless']
    refine play_calls (m := 3) (hc rho A t r.1) A rho t (oneCall_drawFree A 0 0 t _ _) fun f s => ?_
    exact ((recompute_calls s rho A t f).map (J := fun _ => True) fun _ _ => trivial).1

end Gyre.Unfiltered

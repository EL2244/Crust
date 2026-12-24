import AllLive.Proof.All
import AllLive.Proof.KeyOnly.Box
import AllLive.Proof.KeyOnly.Forge
/-! # The ending at key-only forgery -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop KeyOnly
open Finset hiding image

/-- The last game before the two problems, under the layer that notes sessions. The step reads no count of calls. -/
theorem looped_wary {G : Setting} (S : Finset G.Party) (A : Adversary G) (ok : G.r.Ok) (few : #G.C < G.r.T) (dis : Disjoint S G.C)
    (card : #S = G.r.h) : (looped G.C G.qs S (startOnce S true)).chance ((Inner.wary G.r).run ((outer G).run A)) ≤
      advKeyWary S A + advStockKey S A + advKeyOnly S A + 1 / 2 ^ 512 := by
  have a1 := keys _ _ S G.qs ((Inner.wary G.r).run ((outer G).run A)) ok few dis card true
  have a2 := (keyless_le G.C G.qs S ((outer G).run A)).trans_eq (congrArg (· + _) (uniformWin_eq _))
  have a3 := neg_le_abs (World.rom.mlwe65 (Ladder.toMlwe World.rom false 55 (keyOnlyForger S A)))
  unfold advKeyWary advStockKey advKeyOnly
  unfold keyOnlyForger at a3 ⊢
  linarith
theorem keyOnlyEnd : KeyOnlyEnd := fun G S _ F A q M Qh ok few dis card hα π0 qs cnt qc hQ => by
  have v := wary_bounds _ _ (relays G A ok few _ M ((meets _ _ _ _ _).1 A q cnt.1) cnt.2)
  rw [under_under] at v
  have two := ok.size
  refine join_gen outerSteps ok few card π0 cnt qc hQ ((boxes_wary A ok few _).trans ((box_gen boxSteps (Qh := Qh) F _ ok few dis card hα qs v
    (by have := room qc hQ; omega) (looped_wary S A ok few dis card)).trans_eq ?_))
  simp only [εcoreKeyOnly, add_assoc]
theorem keyOnlyCheap : KeyOnlyCheap := fun G S A q M cnt _ i t _ => by
  have w : effort G.r + 6 ≤ G.r.work := by unfold Row.work effort; nlinarith
  have sum : q + effort G.r * M + G.r.K * (9 * 2701) * G.qs + 6 ≤ q + G.r.work * (M + 2) + 9 * 2701 * (G.qs * G.r.K) := by
    have := Nat.mul_le_mul_right (M + 2) w
    nlinarith
  exact Law.calls_mono (Rel.calls_aside _ (Rel.calls_simulated (f := (Inner.toForgery G.C G.qs S).first (i.1, t))
    (l := (Inner.toForgery G.C G.qs S).last) (Rel.calls_outer cnt) (fun _ _ => trivial) (fun _ => rfl) fun _ _ => calls_pure _)) sum
end AllLive.Proof

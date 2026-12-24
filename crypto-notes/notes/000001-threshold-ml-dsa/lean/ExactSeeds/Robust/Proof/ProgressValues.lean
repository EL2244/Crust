import ExactSeeds.Robust.Proof.ProgressCourse
import ExactSeeds.Robust.Proof.ProgressValuesRelease
import ExactSeeds.Robust.Proof.Check
import ExactSeeds.Robust.Proof.ProgressValuesSumTrue
/-! Progress: true messages give true replies, a list that sums to zero, and the true response. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
variable {Y : Scene} {J : Turn Y} {m m' : Y.X.Mem} {w w' : Desk Y} {u u' v : Y.G.Sight} {e : Y.G.Msg} {y : Y.G.Dg × Y.G.Coins}
  {o o' : Y.G.H → Y.G.Answer Y.ρ} {h h' : Pledge Y} {x : Y.G.Test} {j : Y.G.H}
/-- If all elements under a test are true, the true entries sum to zero. -/
theorem sum_zero (c : J.Course m u) (n : Y.X.Named m J.r) (q : u.check Y.X.t = some x)
    (t : ∀ j ∈ J.r.O, ∀ z ∈ m.trail j, ∀ c e, Under Y.X.pk x (j ∈ J.panel) z.u c (some e) → TrueAt w j z c (some e)) (c : Rg) :
    ∑ j ∈ u.O, u.entry Y.X.A x j (w.held j) c = 0 := Values.sum_zero ‹_› n q t c
/-- True points of Release give the true response. -/
theorem release_true (P : J.Paused m u w) (pin : Acc.Pinned w.m u) (s : u.step Y.X.t = .release 0) {S : Finset Y.G.H}
    (card : #S = Y.Γ.f + 1) {k : Y.G.H → Y.G.Packet}
    (t : ∀ j ∈ S, ∀ i, k j .long (.bare (.release i)) = u.message Y.X.A Y.X.t j (w.held j) .long (.bare (.release i))) :
    (fun i => Y.G.slotsQ.decode S (fun j => k j .long (.bare (.release i))) (u.seen 0).slot) =
      modq (w.st.values.nonce (J.b, 0)) + scale (u.seen 0).c (modq Y.s.1) :=
  Values.release_true P pin s card t
end ExactSeeds.Robust.Proof.Progress

import Refine.MoulinMajorityFull.Proof.JoinPointsEarly
import Refine.MoulinMajorityFull.Proof.JoinPointsWide
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type} (X : Tables) (k : Kit G) (ch : Pick)

theorem reply_early_points_all0 (hX : Fits k X) {s : OnState G} {c : ℕ} {p : Paused G β} {rest : Last (PrepResult G) → Run G β}
    (hM : MirrorE0 k.K s c p rest) (common private' : Bytes) (n : ℕ) (h : Host) (a : Option (Option Bytes)) (f : Feed)
    (hH : HostIs k h p.H.l.party (s.1.2.2, s.2) f) (hfeed : f.u.length = 3)
    (hrest : ∀ e H l, l.past = [] → ∀ z ∈ pointsAsked X (Run.prog (rest e) H) l, ¬ Risky z) :
    PointsIn X (p.prog (some (common, private', n))) ⟨[], some h, [], none, a, false⟩
      (wireAtT k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2 := by
  by_cases hwd : p.H.l.n = 22 ∧ isMake p.H.l.task = true
  · exact reply_early_wide_points X k ch hM common private' n h a f hH hfeed hwd hrest
  · exact reply_early_points X k ch hX hM common private' n h a f hH hwd hrest
theorem reply_early_points_all (hX : Fits k X) {s : OnState G} {c : ℕ} {p : Paused G β} {rest : Last (PrepResult G) → Run G β}
    (hM : MirrorE k.K s c p rest) (common private' : Bytes) (n : ℕ) (h : Host) (a : Option (Option Bytes)) (f : Feed)
    (hH : HostIs k h p.H.l.party (s.1.2.2, s.2) f) (hfeed : f.u.length = 3)
    (hrest : ∀ e H l, l.past = [] → ∀ z ∈ pointsAsked X (Run.prog (rest e) H) l, ¬ Risky z) :
    PointsIn X (p.prog (some (common, private', n))) ⟨[], some h, [], none, a, false⟩
      (wireAtT k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2 :=
  reply_early_points_all0 X k ch hX hM.zero common private' n h a f hH hfeed hrest
end Refine.MoulinMajorityFull

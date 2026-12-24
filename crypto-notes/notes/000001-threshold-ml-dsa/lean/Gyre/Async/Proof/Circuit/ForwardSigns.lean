import Gyre.Async.Proof.Circuit.Base
import Gyre.Async.Proof.Circuit.Forward
import Gyre.Async.Proof.Circuit.ForwardSignsRuns
open Gyre.Async.Arith Common

noncomputable section
namespace Gyre.Async.Circuit.Accepted
open Classical Finset

variable {H : Bytes → Out}

theorem verify_of {rho : Seed} {A : Arith.Mat} {t : Vec 6 Fq} {f : Forgery} (short : infNorm f.z < 524288 - 196)
    (few : hints f.h ≤ 55) (hct : f.ct = ctOf H (muOf H rho t f.msg) fun k => Arith.useHint (f.h k)
      ((A.app f.z - Arith.scale (Arith.sampleInBall (H f.ct)) fun i => (Arith.high (t i) * 2 ^ 13 : Fq)) k)) :
    distH H (verify rho A t f) = .pure true := by
  unfold verify Arith.verify Arith.recompute
  simp only [bind_assoc, pure_bind, distH_call_bind, distH_pure]
  rw [decide_eq_true few, decide_eq_true ⟨short, hct⟩, Bool.and_self]

theorem verify_sig {rho : Seed} {A : Arith.Mat} {s2 t lam' : Vec 6 Fq} {lam xi y z : Vec 5 Fq} {u : Vec 6 (ZMod 16)}
    {v : View} {m : Bytes} {ct : Bytes} (hct : ct = ctOf H (muOf H rho t m) v.1)
    (F : Facts A s2 t lam' lam xi y z u (Arith.sampleInBall (H ct)) v) :
    distH H (verify rho A t (sigOf A t m ct (Arith.sampleInBall (H ct)) v lam)) = .pure true := by
  generalize hc : Arith.sampleInBall (H ct) = c at *
  have back : (fun k => Arith.useHint (decide (highBits ((A.app y - Arith.scale c s2 + Arith.scale c (low t)) k) ≠ v.1 k))
      ((A.app y - Arith.scale c s2 + Arith.scale c (low t)) k)) = v.1 := by
    funext k
    obtain ⟨g, g0, g1, hg⟩ := Signs.short_int F.carry.le k
    have hs := abs_lt.1 (F.small k)
    refine Signs.useHint_back (e := lowBits ((A.app y - Arith.scale c s2) k) + g) ?_ (by omega) (by omega) decide_eq_true_iff
    have := high_low ((A.app y - Arith.scale c s2) k)
    rw [F.high] at this
    rw [Pi.add_apply, hg, Int.cast_add]; linear_combination this
  have few : hints (fun k => decide (highBits ((A.app y - Arith.scale c s2 + Arith.scale c (low t)) k) ≠ v.1 k)) ≤ 55 := by
    simpa only [hints, decide_eq_true_eq, Pi.add_apply] using F.few
  unfold sigOf
  dsimp only
  rw [F.read, rounded_key, F.same]
  refine verify_of ?_ ?_ ?_ <;> dsimp only
  · exact F.short
  · exact few
  · rw [hc, rounded_key, F.same, back]; exact hct

theorem signature_eq {A : Arith.Mat} {t d : Vec 6 Fq} {m mu : Bytes} {e psi lam : List Fq} {v : View} {lam₀ : Vec 5 Fq}
    (hw : (fun k : Fin (6 * 256) => ((((e.getD (k / 5) 0).val / 16 ^ (k % 5 : ℕ) % 16 : ℕ) : ZMod 16) + 1 -
      (d k).val)) = v.1)
    (hz : (fun i : Fin (5 * 256) => (((psi.getD i 0).val / 8 : ℕ) : Fq) - 523776 -
      (((lam.getD (i / 2) 0).val / 1024 ^ (i % 2 : ℕ) % 1024 : ℕ) - 288)) = fun i =>
      (((v.2.1 i).val / 8 : ℕ) : Fq) - 523776 - lam₀ i) (k : Forgery → Coin.P Bool) :
    distH H (signature A t d m mu e psi lam >>= k) =
      distH H (k (sigOf A t m (ctOf H mu v.1) (Arith.sampleInBall (H (ctOf H mu v.1))) v lam₀)) := by
  unfold signature sigOf
  dsimp only
  rw [bind_assoc, distH_challenge_bind, pure_bind, ← hz, ← hw]

end Gyre.Async.Circuit.Accepted

namespace Gyre.Async.Circuit
open Gyre.Async.Circuit.Accepted

theorem signs : PrepareDist → KeyDist → AppScale → ScaleShort → Signs := by
  intro hp hk happ hs H rho A m s1 t r opened prepared e psi psi' lam mu hkey hprep hfin
  obtain ⟨k1, k2⟩ := Signs.key_short hk hkey
  obtain ⟨lam', u, hl, hl', hx, he⟩ := prepared_drawn hp hprep
  have hw : (fun k : Fin (6 * 256) => (((nth (pack 308 5 16 (r.e - 1)) (k / 5)).val / 16 ^ (k % 5 : ℕ) % 16 : ℕ) :
      ZMod 16) + 1 - (r.d k).val) = w1Of r.d r.x u := by
    funext k; rw [he]; exact Signs.w1_back _ _ k
  have fin := finish_opens hfin
  simp only [hw] at fin
  obtain ⟨he', hpsi, hlam, ok⟩ := fin
  obtain ⟨s2, rfl⟩ : ∃ s2, t = A.app s1 + s2 := ⟨t - A.app s1, by abel⟩
  rw [add_sub_cancel_left] at k2
  generalize hct : ctOf H mu (w1Of r.d r.x u) = ct at *
  have hv : (w1Of r.d r.x u, r.xi + 8 • Arith.scale (Arith.sampleInBall (H ct)) s1, r.x - 16 • Arith.scale (Arith.sampleInBall (H ct))
      (A.app s1 + s2 - A.app s1)) =
      viewOf A (A.app s1 + s2) s1 r.d (A.app r.lam - lam') r.xi u (Arith.sampleInBall (H ct)) := by rw [viewOf, ← hx]
  rw [hv] at ok
  have F := facts happ (hs 5 _ s1 4 (Signs.norm_of_int k1)) (hs 6 _ s2 4 (Signs.norm_of_int k2))
    (hs 6 _ _ 4096 (low_short _)) hl hl' ok
  rw [← hv] at F
  generalize hv' : (w1Of r.d r.x u, r.xi + 8 • Arith.scale (Arith.sampleInBall (H ct)) s1, r.x - 16 • Arith.scale (Arith.sampleInBall (H ct))
      (A.app s1 + s2 - A.app s1)) = v at F
  have h1 : v.1 = w1Of r.d r.x u := by rw [← hv']
  have h2 : v.2.1 = r.xi + 8 • Arith.scale (Arith.sampleInBall (H ct)) s1 := by rw [← hv']
  rw [← h1] at hct hw
  rw [← h2] at hpsi
  rw [PrH_eq, probH, signature_eq (v := v) (lam₀ := r.lam) (by simp only [he', Signs.getD_ofFn, hw]) ?_, hct,
    verify_sig hct.symm F]
  · simp
  · funext i; rw [hpsi, hlam, Signs.getD_ofFn, Signs.getD_ofFn, lam_back hl, nth, dif_pos i.2]

end Gyre.Async.Circuit

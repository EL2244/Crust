import Refine.Freshet.Proof.Carry.Beside
import Refine.Freshet.Witness.Whole.Figures
import Refine.Freshet.Witness.SoundRun.Duo
import Freshet.Dealing.Joint
/-! # A finalization beside a notarization: figures and a run -/
set_option exponentiation.threshold 2000
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical _root_.Freshet

open Finset _root_.Freshet.Dealing.Witness.Figures Sound in
theorem besideAtRows : BesideAtRows := by
  intro _ Y E B O q n u ok A hc hq hn U1 hU w mem hw o₀ εM εS C hM0 hS0 hB
  obtain ⟨hL, fit, near, hb, f1, f2⟩ := at_row ok U1 mem hw
  obtain ⟨core, once⟩ := once_le ok hq hn U1 hU
  obtain ⟨v, -, zero, calls, -⟩ := carried Y E A q n u ok hc
  have b := Dealing.Joint.unforgeable Y.G 0 v ⟨trivial, fun _ _ => trivial⟩ w.widths _ _ _ _ fit Witness.Design.imageE_bounds.1 near (by positivity) o₀
    (toModel E A) _ _ (fun i => (calls i).1) fun i => (calls i).2
  rw [Dealing.bound, zero, zero_add] at b
  refine (beside Y E B O q n u ok hc).mono ?_
  have keys := (sum_le_sum fun j hj => perKey_fig hL f1 f2 hb core o₀ _ hM0 hS0 fun guess => hB j (mem_range.1 hj) guess).trans_eq
    (show _ = Y.U * Y.K * (Y.row.L + 1) * (1.005 * (εM + εS) + 1.001 / 2 ^ 160) by
      rw [sum_const, card_range, nsmul_eq_mul, show Y.G.views.S.cap = Y.row.L from rfl]; push_cast; ring)
  unfold loss
  linarith

namespace Duo
open Refine.Nilas.Code (value_ok)
open Refine.RangeKeys.Witness (zeros_len)
open Trio (a0 g0 small short M0 claim0 keys0_length)
theorem besideLive : BesideLive := fun hw => by
  obtain ⟨grp, L, xs, s, hg, run, b, d⟩ := ran (m := fun _ => M0 ++ []) hw rfl (Nat.zero_le _) rfl (Nat.zero_le _)
  obtain ⟨o, hM, fin, safe⟩ := stands (κ := 0) hw hg rfl (Nat.zero_le _) b (d 0)
  obtain ⟨M, eM, fit⟩ := small hw (M0 ++ [0]) (by simp [M0])
  obtain ⟨x, ex, -⟩ := small hw claim0 (by simp [claim0, listHead])
  let O : Oracles := reading (Y := duo) 0 T0 a0
  have side := ownHashes duo (duo_ok hw) a0 T0 0
  obtain ⟨r, er, hr⟩ := spec_imp_exists
    (((@notarizations _ O ⟨4⟩ (duo.X O) grp.setting ⟨hw, (duo_ok hw).runs O side.1 side.2.1, hg.setting⟩).1 M x (short fit)).2.1 grp.members
      (hg.members ▸ Trio.fit0))
  have c := Code.claim_passes O (m := g0.m) keys0_length (fun i _ b σ c => verify_loud (n := 65) (k := keyAt g0.m.keys i) (m := b) (σ := σ) (by omega))
    (M0 ++ [0]) (φ := [0, 0]) (zeros_len 64) rfl (zeros_len (3309 * 3))
  rw [eM, ex, hg.members, claim0, c] at hr
  rcases r with c | _
  swap; · cases hr
  exact ⟨duo, T0, a0, s, (o, M, x), 0, both_sessions hw run b, safe, fun κ κ' i f _ v ⟨N', ne, _, v'⟩ => ne ((b.own _ v').trans (b.own _ v).symm), fin,
    ⟨short fit, side.1, side.2.1, side.2.2.1, grp, b.group, c, value_ok er⟩, by rw [hM, eM]; exact same_view .., by rw [hM, eM]; decide⟩
end Duo

end Refine.Freshet.Whole

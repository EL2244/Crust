import Quant.Stmt
import Quant.Tools
import Quant.RunOutB
import Orc.RunOut
/-! The verifier rarely runs out of its streams. -/
namespace MlDsa.Quant
open Skel Skel.Dist Skel.Prog Skel.Q Classical
open Problems (Y)
open Orc (grpPts grpBad grpOf)

/-- Whether the verifier runs out. -/
def runsOut : Option (Bytes × Bytes × Bytes) → Orc Bool
  | some o => (Fips.verify o.1 o.2.1 o.2.2).map (· == none)
  | none => .ret false

theorem none_leQ {α : Type} [DecidableEq XQ] {R : Reg XQ Y} (T : QP R XQ Y α) (sel : α → Option (Bytes × Bytes × Bytes)) (n : Nat)
    (hT : T.Budget (fun _ => 1) 1 n) :
    val (FinSum.univ Y) [] (T.bind fun a => .ofProg (runsOut (sel a))) ≤ ((n : Rat) + 2) * ((4 * n + (57 : Nat)) * (1 / 2 ^ 400)) := by
  refine Grp.groups (P := grpPts) (bad := grpBad) ⟨FinSum.nodup_univ, FinSum.mem_univ⟩
    (fun ⟨b, x⟩ => by cases b <;> exact Orc.nodup_pts ..)
    (fun ⟨b, x⟩ ⟨b', x'⟩ z h h' => by
      cases b <;> cases b' <;> simp only [grpPts, Orc.mem_pts] at h h'
      · rw [← h.2.1, ← h'.2.1]
      · exact absurd (h.1.symm.trans h'.1) (by decide)
      · exact absurd (h.1.symm.trans h'.1) (by decide)
      · rw [← h.2.1, ← h'.2.1])
    (fun ⟨b, x⟩ => by
      cases b
      · rw [grpPts, Orc.length_pts]
        exact Rat.le_trans (le_of_eq' (Orc.iid_hash 384 fun s => ind (decide ((Sig.sibLoop (fun t => (s.getD (t / 8) 0).testBit (t % 8))
          (s.drop 8) 196 fun _ => 0).2 < 256)))) (Rat.le_trans Orc.ball_short_le (by decide +kernel))
      · rw [grpPts, Orc.length_pts]
        exact Rat.le_trans (le_of_eq' (Orc.iid_hash 1008 fun s => ind (decide ((Fips.coeffs s).length < 256))))
          (Rat.le_trans Orc.short_le (by decide +kernel)))
    (by decide +kernel) (fun p => [(true, p.2.1), (false, p.2.1)])
    (fun ⟨b, x⟩ => by
      cases b
      · exact ⟨(.shake256, x, 0), Orc.mem_pts.2 ⟨rfl, rfl, Nat.zero_lt_succ _⟩, List.mem_cons_of_mem _ List.mem_cons_self⟩
      · exact ⟨(.shake128, x, 0), Orc.mem_pts.2 ⟨rfl, rfl, Nat.zero_lt_succ _⟩, List.mem_cons_self⟩)
    (fun a => grpOf (sel a)) (fun a => by cases sel a <;> simp [grpOf]) T hT _ fun h a => ?_
  cases sel a with
  | none => exact ind_nonneg _
  | some o =>
    obtain ⟨r, hr⟩ := (Orc.verify_noCoin o.1 o.2.1 o.2.2).gives h
    rw [runsOut, Grp.pv_gives ind (hr.map _)]
    cases r with
    | none => rw [Orc.none_bad h _ _ _ hr]; exact Rat.le_refl
    | some r => exact ind_nonneg _

end MlDsa.Quant

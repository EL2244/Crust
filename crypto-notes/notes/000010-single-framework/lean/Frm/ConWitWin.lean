import Frm.ConWit
namespace Frm.Con
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Sig Frm.Lss
open Frm.Mod (smul)
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) {uY : List HY}

theorem phi_scale (c : K) (x : X) : S.φ (smul c x) = 0 + smul c (S.φ x) := by
  have := S.lin 0 x c; rwa [Mod.zero_add (K := K), Sig.phi_zero] at this
theorem E_twice (hY : uY ≠ []) (z : HX) (G : HY → HY → Rat) (h : ∀ y, G y y = 1) :
    (lazy uY [] z).E (fun r => (lazy uY r.2 z).E fun r' => G r.1 r'.1) = 1 := by
  rw [E_lazy_none rfl]
  exact (E_congr _ fun y => (E_lazy_some (y := y) (by simp [look]) _).trans (h y)).trans (mass_unif hY)

theorem forge_run {Pb Out A C : Type} (P : Pol Pt) (once) (vf : Pb → In → Out → Prog HX HY Bool) (R : Res (SH Pt In HX) (SB Pb HY) A C) (T) :
    forge P once vf R T = R.init.E fun s => (T.run (wrap Frm.note R.sys.step) ([], s)).E fun r =>
      ((Ev.last P once vf (r.1, r.2.1)).run R.sys.step r.2.2).E fun z => ind z.1 := by
  unfold forge Pr
  rw [E_out, Ev.game_last]
  exact E_congr _ fun s => (E_run_bind _ _ _ _ _).trans (E_run_via Frm.note R.sys.step T [] s fun r =>
    ((Ev.last P once vf (r.1, r.2.1)).run R.sys.step r.2.2).E fun z => ind z.1)

theorem shamir_sum {pt w : Pt → K} {d : Nat} {C : List Pt} (h : Weights pt d C w) (c : Nat → X) (x : X) :
    msum K C (fun j => smul (w j) (row (fun i n => pt i ^ (n + 1)) (List.range d) c j + smul (1 : K) x)) = x := by
  have a : msum K C (fun j => smul (w j) (row (fun i n => pt i ^ (n + 1)) (List.range d) c j)) = 0 := by
    simp only [row, smul_msum, ← Mod.mul_smul]
    rw [msum_swap, msum_congr (g := fun _ => 0) fun n hn => by
      rw [← ksum_smul, h.2 n (List.mem_range.1 hn), Mod.zero_smul], msum_zero]
  simp only [Mod.smul_add, Mod.one_smul]
  rw [msum_add, a, ← ksum_smul, h.1, Mod.one_smul, Mod.zero_add (K := K)]

end Frm.Con

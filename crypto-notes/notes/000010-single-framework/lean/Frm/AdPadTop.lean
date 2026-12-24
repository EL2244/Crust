import Frm.AdPadMacMain
import Frm.AdPadShamir
import Frm.AdPadMain
import Frm.AdFixSrc
import Frm.SigInst
namespace Frm.Ad.Pad
open Skel Comp Lean.Grind Arith Unif
open Frm.Ad.Sum (ofMod)
variable {K Pt Pb L X O A C : Type} [Field K] [Mod K X] [Mod K O] [FinT K] [FinT Pt] [FinT X] [FinT O] {m g : Nat}
  {B : BoxPar Pt X O} {pt : Pt → K} {S : Src Pt Pb X A C} {val : S.σ → Nat → X}

theorem keys_mass {K Pt : Type} {u : Dist K} (hu : u.mass = 1) (z : K) (l : List Pt) : (Mv.keys u z l).mass = 1 := by
  induction l with
  | nil => exact mass_pure _
  | cons i l ih => exact mass_bind_supp ih fun _ _ => (Unif.map_mass _ _).trans hu
/-- One uniform key for each receiver. -/
noncomputable def keys (K Pt : Type) [Field K] [FinT K] [FinT Pt] : Dist (Pt → K) := Mv.keys (unifT K) 0 (univ Pt)
/-- **Verified sums on shares.** A dealer shares the values and their MACs with degree g, each message is sent under pairwise pads,
and a receiver tests the sums against its key. At most f parties are corrupted, at most d tests are made, and the keys are drawn from DK. -/
noncomputable def shares (L : Type) (h : Degree K pt B m g) (hS : Fixed S val) (f d : Nat) (DK : Dist (Pt → K) := keys K Pt) :=
  letI := ofMod K X; letI := ofMod K O
  engine (shamir L (Option Pt) h) (·.length ≤ f) (unifT _) (univ _) (host B m d hS DK (unifT _) [])
/-- The simulator of the pads on top of the simulator of the MACs. -/
noncomputable def sharesSim (L A C : Type) (h : Degree K pt B m g) (d : Nat) :=
  letI := ofMod K X; letI := ofMod K O
  (sim (shamir L (Option Pt) h) (unifT _) (univ _) _ _).comp (macSim B m d (keys K Pt) (unifT _) L A C)

/-- **Shares of degree g, pads, MACs and tags realize verified sums under f ≤ g adaptive corruptions**, among sets of more than g
parties, for maps into any finite module, with error d / |K|. The simulator inverts no map. -/
theorem shares_vbox (h : Degree K pt B m g) (hS : Fixed S val) {f : Nat} (hf : f ≤ g) (d : Nat) :
    Realizes (d * (card K : Rat)⁻¹) (shares L h hS f d) (sharesSim L A C h d) (vboxA (·.length ≤ f) B S) := by
  letI := ofMod K X; letI := ofMod K O
  have a := pads_realize (P := shamir L (Option Pt) h) (fit := (·.length ≤ f)) (D := unifT _) (ps := univ _)
    (Z := host B m d hS (keys K Pt) (unifT _) [])
    (fun _ hc => shamir_safe h (Nat.le_trans hc hf)) unifT_add nodup_univ mem_univ
  have b := mac_realizes (shamir L (Option Pt) h) (·.length ≤ f) hS d (keys K Pt) (unifT _) (univ Pt) h.maps (fun _ => ⟨rfl, fun _ => rfl⟩)
    (fun v F => (unifT_add v F).symm) (Mv.guess_field nodup_univ) (keys_mass (unifT_mass K (h := ⟨0⟩)) _ _) mem_univ
    fun k x F => Mv.keys_fresh (Dist.mass_unif (List.ne_nil_of_mem (mem_univ 0))) 0 _ k x F
  exact (a.trans b).mono (le_of_eq' (Rat.zero_add _))

/-- All linear maps on records below m may open, among sets of more than g parties. -/
def wideBox (K : Type) [Field K] [Mod K X] [Mod K O] (m g : Nat) : BoxPar Pt X O :=
  ⟨fun _ => false, fun W => W.Nodup ∧ g < W.length, fun G φ => Lin K G φ ∧ ∀ a ∈ G, a < m, 0⟩
omit [FinT K] [FinT Pt] [FinT X] [FinT O] in
theorem wide_degree (nz : ∀ i, pt i ≠ 0) (inj : ∀ i j, pt i = pt j → i = j) : Degree K pt (wideBox K m g : BoxPar Pt X O) m g :=
  ⟨nz, inj, fun _ h => h, fun _ _ h => h⟩

end Frm.Ad.Pad

namespace Frm.Ad.Pad
open Skel Lean.Grind Arith
variable {K Pt X Y In HX HY : Type} [Field K] [Mod K X] [Mod K Y] [FinT K] [FinT Pt] [FinT X] [FinT Y] {pt : Pt → K}
omit [FinT K] [FinT Pt] [FinT X] [FinT Y] in
/-- Both maps of the signer are admitted on each of the n slots. -/
theorem late_adm (S : Sig.Sigma K X Y In HX HY) {n a : Nat} (ha : a < n) (g : Nat) (c : K) :
    (wideBox (Pt := Pt) K (n + 1) g).adm [0, a + 1] (fun v : Nat → X => ((S.φ (v (a + 1)), 0) : Y × X)) ∧
    (wideBox (Pt := Pt) K (n + 1) g).adm [0, a + 1] fun v : Nat → X => ((0, v (a + 1) + Mod.smul c (v 0)) : Y × X) :=
  ⟨⟨Sig.lin_com S a, by simp; omega⟩, ⟨Sig.lin_resp a c, by simp; omega⟩⟩
/-- **Schnorr signatures in two rounds on shares, with R opened in the group, under f ≤ g adaptive corruptions.** The dealer draws the
key and n nonces. The bound is EUF-CMA of the single-party scheme plus d / |K|. -/
theorem schnorr_shares (S : Sig.Sigma K X Y In HX HY) (nz : ∀ i, pt i ≠ 0) (inj : ∀ i j, pt i = pt j → i = j) {f g : Nat} (hf : f ≤ g)
    (d n : Nat) (ok : List Pt → Prop) {uY : List HY} (hY : uY ≠ []) (T) :
    let B : BoxPar Pt X (Y × X) := wideBox K (n + 1) g
    let h : Degree K pt B (n + 1) g := wide_degree nz inj
    let hS := stdEarly_fixed S.gen (S.alg (Pt := Pt)).pub (fun _ => Dist.unif S.uX) Sig.mkSlot n
    forgeA ok true S.vf (W.schemeA (Sig.late S) ok uY (shares _ h hS f d)) T ≤
      cma S.alg S.vf uY (Ev.toCma ((Std.simStd (Sig.late S) (pol ok []) Sig.mkSlot some n (Sig.simLate (K := K))).absorb
        (toStill (Sig.late S) ok (·.length ≤ f) (((((sharesSim _ _ _ h d).left HX HY).right _ _).comp
          (W.simA (Sig.late S) ok B _ _)).absorb T)))) + d * (card K : Rat)⁻¹ := by
  intro B h hS
  have := W.noEcho_cma (Sig.late S) ok (·.length ≤ f) B (fun G φ a => a.1.reads) uY (shares_vbox h hS hf d) S.alg
    (ideal_of_le (stdEarly_le _ _ _ _ _) (Sig.late_realizes S (pol ok []) n hY)) S.vf T
  rwa [Rat.add_zero] at this
end Frm.Ad.Pad

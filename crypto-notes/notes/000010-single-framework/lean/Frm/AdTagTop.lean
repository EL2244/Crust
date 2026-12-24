import Frm.AdTag
import Frm.AdRunTags
namespace Frm.Ad.Pad
open Skel Comp Classical Lean.Grind Arith Unif
open Frm.Ad.Sum (ofMod)

section
variable {K Pt Pb L X O A C : Type} [Field K] [Mod K X] [Mod K O] {m g : Nat} {B : BoxPar Pt X O} {pt : Pt → K}
  {S : Src Pt Pb X A C} {val : S.σ → Nat → X}
/-- A member takes a delivery on an admitted request once it has accepted the tags of all other members. -/
def Tagged (B : BoxPar Pt X O) (got : List (Ix Pt (Rq L B))) : MA Pt L X O A → Prop
  | .dlv j r _ _ => ∃ h, j ∈ r.W ∧ ∀ k ∈ r.W, k ≠ j → (k, j, ⟨r, h⟩) ∈ got
  | _ => True
theorem tagged_same (d : Nat) (α : Pt → K) (c) (s : MS L O S m) (got a) (i : ∀ x ∈ got, Shown c (adm B (Mac.Vs.names s.b)) x) (p : Tagged B got a) :
    advU (val := val) B m d α c s a = adv B S val m d [] α c s a := by
  cases a with
  | dlv j r y t =>
    obtain ⟨h, w, p⟩ := p
    have e : Can B d s.n c (Mac.Vs.names s.b) j r ↔ j ∉ c ∧ (j, r) ∈ Mac.Vs.names s.b ∧ s.n < d ∧ B.adm r.G r.fn :=
      ⟨fun x => ⟨x.1, x.2.1, x.2.2.2⟩, fun x => ⟨x.1, x.2.1, ⟨fun k a b => if e : k = j then e ▸ x.2.1 else
        mem_adm.1 (((i _ (p k a e)).resolve_left b).resolve_left x.1), j, w, x.1⟩, x.2.2⟩⟩
    simp only [advU, adv, e, List.not_mem_nil, false_implies, and_true]
  | _ => rfl
variable [FinT K] [FinT Pt] [FinT X] [FinT O] (L) (T : Type) [FinT T]
/-- **Verified sums on shares with dealt tags.** As shares, but a receiver tests tags in T, at most e in all, and not who has asked. -/
noncomputable def tagged (h : Degree K pt B m g) (hS : Fixed S val) (f d e : Nat) :=
  letI := ofMod K X; letI := ofMod K O
  engine (shamir L (Option Pt) h) (·.length ≤ f) (unifT _) (univ _)
    (tags (univ T) e (Tagged B) (.bit false) False (untagged B m d hS (keys K Pt) (unifT _)))
/-- The simulators of the pads, of the tags and of the MACs. -/
noncomputable def taggedSim (A C : Type) (h : Degree K pt B m g) (d e : Nat) :=
  letI := ofMod K X; letI := ofMod K O
  (sim (shamir L (Option Pt) h) (unifT _) (univ _) _ _).comp
    ((tagSim (univ T) e (Tagged B) (.bit false) (Option Pt → O)).comp (macSim B m d (keys K Pt) (unifT _) L A C))
variable {L T}
/-- **Shares of degree g, pads, MACs and dealt tags realize verified sums under f ≤ g adaptive corruptions**, with error
e / |T| + d / |K| for e tests of tags and d tests of MACs. A corruption shows all tags that the party sends or receives. -/
theorem tagged_vbox [Nonempty T] (h : Degree K pt B m g) (hS : Fixed S val) {f : Nat} (hf : f ≤ g) (d e : Nat) :
    Realizes (e * (card T : Rat)⁻¹ + d * (card K : Rat)⁻¹) (tagged L T h hS f d e) (taggedSim L T A C h d e) (vboxA (·.length ≤ f) B S) := by
  letI := ofMod K X; letI := ofMod K O
  have a := pads_realize (P := shamir L (Option Pt) h) (fit := (·.length ≤ f)) (D := unifT _) (ps := univ _)
    (Z := tags (univ T) e (Tagged B) (.bit false) False (untagged B m d hS (keys K Pt) (unifT _)))
    (fun _ hc => shamir_safe h (Nat.le_trans hc hf)) unifT_add nodup_univ mem_univ
  have pt1 : ∀ t : T, (Dist.unif (univ T)).E (fun v => ind (decide (v = t))) = (card T : Rat)⁻¹ := fun t => by
    have := Comp.Mac.unif_point t
    rw [Rat.div_def, Rat.one_mul] at this
    exact (Dist.E_congr _ fun a => by congr).trans this
  have t := tags_realize (univ T) e (Tagged B) (.bit false) (shamir L (Option Pt) h) (·.length ≤ f) (host B m d hS (keys K Pt) (unifT _) [])
    (List.ne_nil_of_mem (mem_univ (choice ‹_›))) (pt1 (choice ‹_›) ▸ Dist.E_nonneg _ fun _ => ind_nonneg _) (fun t => le_of_eq' (pt1 t))
    (untagged B m d hS (keys K Pt) (unifT _)).adv (untagged B m d hS (keys K Pt) (unifT _)).keepA
    fun c s got a i p => congrArg (Dist.map fun r => (r.1, (s.1, r.2))) (tagged_same (val := val) d s.1 c s.2 got a i p)
  have b := mac_realizes (shamir L (Option Pt) h) (·.length ≤ f) hS d (keys K Pt) (unifT _) (univ Pt) h.maps (fun _ => ⟨rfl, fun _ => rfl⟩)
    (fun v F => (unifT_add v F).symm) (Mv.guess_field nodup_univ) (keys_mass (unifT_mass K (h := ⟨0⟩)) _ _) mem_univ
    fun k x F => Mv.keys_fresh (Dist.mass_unif (List.ne_nil_of_mem (mem_univ 0))) 0 _ k x F
  exact (a.trans (t.trans b)).mono (le_of_eq' (Rat.zero_add _))
end

variable {K Pt X Y In HX HY T : Type} [Field K] [Mod K X] [Mod K Y] [FinT K] [FinT Pt] [FinT X] [FinT Y] [FinT T] [Nonempty T] {pt : Pt → K}
/-- **Schnorr signatures in two rounds on shares with dealt tags**, under f ≤ g adaptive corruptions. The bound is EUF-CMA of the
single-party scheme plus e / |T| + d / |K|. -/
theorem schnorr_tagged (S : Sig.Sigma K X Y In HX HY) (nz : ∀ i, pt i ≠ 0) (inj : ∀ i j, pt i = pt j → i = j) {f g : Nat} (hf : f ≤ g)
    (d e n : Nat) (ok : List Pt → Prop) {uY : List HY} (hY : uY ≠ []) (U) :
    let B : BoxPar Pt X (Y × X) := wideBox K (n + 1) g
    let h : Degree K pt B (n + 1) g := wide_degree nz inj
    let hS := stdEarly_fixed S.gen (S.alg (Pt := Pt)).pub (fun _ => Dist.unif S.uX) Sig.mkSlot n
    forgeA ok true S.vf (W.schemeA (Sig.late S) ok uY (tagged _ T h hS f d e)) U ≤
      cma S.alg S.vf uY (Ev.toCma ((Std.simStd (Sig.late S) (pol ok []) Sig.mkSlot some n (Sig.simLate (K := K))).absorb
        (toStill (Sig.late S) ok (·.length ≤ f) (((((taggedSim _ T _ _ h d e).left HX HY).right _ _).comp
          (W.simA (Sig.late S) ok B _ _)).absorb U)))) + (e * (card T : Rat)⁻¹ + d * (card K : Rat)⁻¹) := by
  intro B h hS
  have := W.noEcho_cma (Sig.late S) ok (·.length ≤ f) B (fun G φ a => a.1.reads) uY (tagged_vbox (T := T) h hS hf d e) S.alg
    (ideal_of_le (stdEarly_le _ _ _ _ _) (Sig.late_realizes S (pol ok []) n hY)) S.vf U
  rwa [Rat.add_zero] at this
end Frm.Ad.Pad

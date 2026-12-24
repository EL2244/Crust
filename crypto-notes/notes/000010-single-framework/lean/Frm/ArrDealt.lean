import Frm.ArrRowsSeed
import Frm.AdPlainMain
import Frm.ArrWorld
namespace Frm.Arr
open Skel Skel.Prog Comp Lean.Grind

section
variable {K Pb Pp In X O Out Sg HX HY : Type} [CommRing K] [Mod K X] [Mod K O] {a : Arr} (w : World a) (E : Env a K X O)
  {Γ : Prg (Fin a.N) Pb In Nat X O HX HY} {uY : List HY} {ε : Rat}
/-- **Presignatures on a dealer**: forgery is at most the success in the game with presignatures plus the error of MACs, if any,
plus n ε. Under conditional release no step after the first is a plain sum. -/
theorem dealt_pre (hv : a.valid = true) (hΓ : Fits a K (Lin K) Γ) {F : Pre.Two X Pb Pp In Out HX HY} {mk d sim} (n : Nat)
    (hU : uY ≠ []) (hε : 0 ≤ ε) (hs : Pre.Shape Γ d) (ho : Pre.FinSim Γ F mk d uY sim ε) {u : List X} (hn : u.Nodup) (hm : ∀ x, x ∈ u)
    (hV : ∀ lam n, a.eng = .macs lam n → Mac.Indep (E.keys lam) lam) (G : a.form = .gated → Gate a K In Nat X O E.pad)
    (hG : ∀ h, a.cls.masked = true → ∀ j, 2 ≤ j → (G h).kind j ≠ .sum)
    {uM : ∀ h, List (X × (G h).M)} (hM : ∀ h, (uM h).Nodup ∧ ∀ x, x ∈ uM h) (vf : Pb → In → Sg → Prog HX HY Bool) (T) :
    let p := Dl.onDealer w E _ (Dl.preBorn F mk n) Γ uY u G uM
    forge (target a w) true vf p.R T ≤
      Pre.preEuf F vf uY (Pre.toPre ((p.σ.comp (Pre.simPre Γ (target a w) mk n sim)).absorb T)) + (err a E 0 + n * ε) :=
  Pre.pre_bound F _ uY (Dl.dealt_then w hv E hΓ _ _ hn hm hV G (fun h c => .inl (hG h c)) hM (Pre.pre_realizes _ 0 n hU hε hs ho)) vf T
end

section
variable {K Pb In Sl X O HX HY A C : Type} [Field K] [DecidableEq K] [Mod K X] [Mod K O] {a : Arr}
/-- **Adaptive corruption on an ordinary dealer**, which shares at the start the values of a source that fixes them at the start. -/
theorem adaptive_dealt (hv : a.validAdaptive = true) (E : Env a K X O) (Γ : Prg (Fin a.N) Pb In Sl X O HX HY) (uY : List HY)
    (g : Nat) {V : O → Prop} {co : List (O → K)} (hs : Separates K V co) {xs bs : List X} (h : Ad.Eng.Setup K E.pt E.inv xs bs)
    {S : Src (Fin a.N) Pb X A C} {val} (hS : Ad.Fixed S val) :
    Realizes 0 (Ad.schemeA Γ (Big a) uY (Ad.Eng.plain (Ad.Eng.shamir X O E.pt E.inv a.deg g) (parA a K g V)
        (Ad.Eng.uniform xs E.pt a.deg g) S val))
      ((((Ad.Eng.sim (Ad.Eng.shamir X O E.pt E.inv a.deg g) (Ad.Eng.solveK bs co g) (Ad.Eng.uniform xs E.pt a.deg g) A C).left
        HX HY).right _ _).comp (Ad.simA Γ (Big a) (parA a K g V) A C)) (Ad.idealA Γ (Big a) (·.length ≤ a.deg) 0 uY S) := by
  simp only [Arr.validAdaptive, Bool.and_eq_true, decide_eq_true_eq] at hv
  exact Ad.engine_adaptive Γ _ _ (parA a K g V) (fun _ _ h => h.1.1.reads) uY (Ad.Eng.plain_shamir h.hu h.hd (B := parA a K g V)
    (fun _ _ h => h.1) (fun _ h => ⟨h.1, Nat.le_trans hv.2 h.2⟩) h.hn h.hx
    (Ad.Eng.solveK_solves' (B := parA a K g V) h.hb hs.1 (fun _ _ k u v e => hs.2 _ _ (k.2 u) (k.2 v) e) fun _ _ k => k.1) hS)
end

section
variable {Pb In Sl X O HX HY A C : Type}
/-- The costs tri on the adversary's interface of a variant with openings on the layer p. -/
def weighOn : (a : Arr) → (w : World a) → (Γ : Prg (Fin a.N) Pb In Sl X O HX HY) → (uY : List HY) → ∀ B,
    (p : Pack _ _ (BN (Fin a.N) (Lab Sl In) X O ⊕ A) (BD (Fin a.N) (Lab Sl In) X O ⊕ C)) → Nat → Nat → (formOn a w Γ uY B p).A' → Nat
  | ⟨_, .echo, _, _, _, _, _, _, _, _⟩, _, _, _, _, _ => tri
  | ⟨_, .late, _, _, _, _, _, _, _, _⟩, _, _, _, _, _ => tri
  | ⟨_, .quorum _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _ => tri
  | ⟨_, .sum, _, _, _, _, _, _, _, _⟩, _, _, _, _, _ => tri
  | ⟨_, .gated, _, _, _, _, _, _, _, _⟩, _, _, _, _, _ => tri
theorem formOn_cost (a : Arr) (w : World a) {Γ : Prg (Fin a.N) Pb In Sl X O HX HY} {L : Nat} (hL : Γ.Calls L) (uY : List HY) (B)
    (p : Pack _ _ (BN (Fin a.N) (Lab Sl In) X O ⊕ A) (BD (Fin a.N) (Lab Sl In) X O ⊕ C)) (h b o : Nat) :
    (formOn a w Γ uY B p).σ.Cost (weighOn a w Γ uY B p (h * L + (b + o)) h) (iCost h b o fun _ => 0) := by
  obtain ⟨c, f, e, N, T, g, f', e', m, out⟩ := a
  cases f with
  | late =>
    exact (cost_below _ _ _ fun q => by rcases q with _ | (_ | _ | _) | _ <;> rfl).comp (Late.sim_cost hL _ _ _ h b o fun _ => 0)
  | _ => exact (cost_below _ _ _ fun q => by rcases q with _ | (_ | _) | _ <;> rfl).comp (simRun_cost hL _ _ h b o fun _ => 0)
end

section
open Frm.Sig
variable {K X Y In HX HY : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
/-- **Schnorr with a public R and a seed on any MPC layer for openings**. -/
theorem seed_on {a : Arr} (hv : a.valid = true) (ho : a.cls.once = true) (hd : a.cls.depthOne = false) (w : World a) (n : Nat)
    {uY : List HY} (hU : uY ≠ []) {pr δ : Rat} (F : S.Fit pr) {l} (hl : Pack.Ok l δ ((box (par a w K (Big a))).on (src S even n)))
    (T) {q s : Nat} :
    let p := formOn a w (seeded S) uY (par a w K (Big a)) l
    let c := weighOn a w (seeded S) uY (par a w K (Big a)) l
    Budget (hashes (c 1 1)) T q → Budget (Sum.elim (fun _ => 0) (c 1 0)) T s →
    forge (pol a w) true S.vf p.R T ≤ ko S uY (toKo S (pol a w) uY n (p.σ.absorb T)) + (s * (q + 1 + s) : Nat) * pr + δ := by
  intro p c bH bS
  have m := Ev.forge_mono (pol a w) true S.vf (formOn_ok (B := par a w K (Big a)) hv (seeded_fits S ho hd) rfl (reads a w _) hl) T
  rw [Ev.forge_absorb] at m
  have b1 : Budget cH (p.σ.absorb T) q := by
    refine Simu.Cost.absorb (c' := hashes (c 1 1)) ?_ (fun x => by cases x <;> exact Nat.le_refl _) bH
    rw [show (fun x => cH (Pt := Fin a.N) (In := In) (HX := HX) (.inr x)) = iCost 1 0 0 fun _ => 0 from
      funext fun x => by rcases x with (_ | _ | _ | _) | _ | _ <;> rfl]
    exact formOn_cost a w (seeded_calls S) uY _ l 1 0 0
  have b2 : Budget cS (p.σ.absorb T) s := by
    refine Simu.Cost.absorb (c' := Sum.elim (fun _ => 0) (c 1 0)) ?_ (fun x => Nat.le_refl 0) bS
    rw [show (fun x => cS (Pt := Fin a.N) (In := In) (HX := HX) (.inr x)) = iCost 0 0 1 fun _ => 0 from
      funext fun x => by rcases x with (_ | _ | _ | _) | _ | _ <;> rfl]
    exact formOn_cost a w (seeded_calls S) uY _ l 0 0 1
  exact Rat.le_trans m (Rat.add_le_add_right.2 (seeded_ko (P := pol a w) (n := n) F hU _ b1 b2))
/-- **The same with MAC openings on the ordinary dealer.** -/
theorem seed_macs {a : Arr} (hv : a.valid = true) (ho : a.cls.once = true) (hd : a.cls.depthOne = false) (w : World a)
    (E : Env a K X (Y × X)) {lam k : Nat} (he : a.eng = .macs lam k) (hV : Mac.Indep (E.keys lam) lam) (n : Nat) {uY : List HY}
    (hU : uY ≠ []) {pr : Rat} (F : S.Fit pr) {u : List X} (hn : u.Nodup) (hm : ∀ x, x ∈ u) (T) {q s : Nat} :
    let p := Dl.macsDealt w E _ (Dl.sigBorn S even n) (seeded S) uY u lam k
    let c : Nat → Nat → p.A' → Nat := weighOn a w (seeded S) uY _ _
    Budget (hashes (c 1 1)) T q → Budget (Sum.elim (fun _ => 0) (c 1 0)) T s →
    forge (pol a w) true S.vf p.R T ≤ ko S uY (toKo S (pol a w) uY n (p.σ.absorb T)) + (s * (q + 1 + s) : Nat) * pr + k * E.eps lam :=
  let ⟨v, _, z⟩ := Dl.macs_spec w E hv he
  seed_on S hv ho hd w n hU F (l := ⟨_, _, _, _⟩) (Mac.mac_dealer _ _ (par a w K (Big a)) (Dl.sigBorn S even n) (fun _ => rfl)
    (hides a w E (Arr.secure hv).1) (fun _ _ h => h) (E.mac v).1 hV ((E.mac v).2 lam).1 ((E.mac v).2 lam).2
    (Dl.fair_unif (sh a w E) hn hm) (Mac.flatB_unif (List.nodup_finRange _) List.mem_finRange
      (List.nodup_finRange _) List.mem_finRange hn hm lam) k z) T
end

section
variable {K X Y In HX HY : Type} [Field K] [Mod K X] [Mod K Y] (S : Sig.Sigma K X Y In HX HY) {a : Arr}
/-- **Schnorr on the ordinary dealer, with no premise left on the setting**: over a finite field with distinct nonzero points and
finite modules, forgery is at most EUF-CMA success, plus q |K|^-λ for MAC openings. -/
theorem sigma_field (hv : a.valid = true) (ho : a.cls.once = true) (hf : a.form ≠ .gated) (hd : a.cls.depthOne = false) (w : World a)
    (n : Nat) {pt : Fin a.N → K} (h0 : ∀ i, pt i ≠ 0) (h1 : ∀ i j, i ≠ j → pt i ≠ pt j) {uK : List K} (hK : Lists uK) {u : List X}
    (hX : Lists u) {uO : List (Y × X)} (hO : Lists uO) {uY : List HY} (hU : uY ≠ []) (T) :
    let E : Env a K X (Y × X) := fieldEnv a pt h0 h1 hK.1 hO.1 hO.2 (.pure (fun _ => none, none))
    let p := Dl.onDealer w E _ (Dl.stdBorn S.gen (S.alg (Pt := Fin a.N)).pub (fun _ => Dist.unif S.uX) Sig.mkSlot n) (Sig.late S) uY u
      (fun e => (hf e).elim) fun e => (hf e).elim
    forge (target a w) true S.vf p.R T ≤ cma S.alg S.vf uY
      (Ev.toCma ((p.σ.comp (Std.simStd (Sig.late S) (target a w) Sig.mkSlot some n (Sig.simLate (K := K)))).absorb T)) +
      match a.eng with | .macs lam q => q * ((uK.length : Rat)⁻¹) ^ lam | _ => 0 := by
  intro E p
  have := Ev.realizes_cma _ _ S.vf S.alg uY ((sigma_pick hv ho hf w n S E hd hU).2 (Dl.stdBorn ..) u hX.1 hX.2 fun lam _ _ =>
    Mac.indep_unif List.mem_finRange (List.ne_nil_of_mem (hK.2 0)) lam) T
  rw [Rat.add_zero] at this
  refine Rat.le_trans this (le_of_eq' (congrArg _ ?_))
  unfold err; cases a.eng <;> rfl
end

section
variable {K Pb In Sl X O HX HY A C : Type} [CommRing K] [Mod K X] [Mod K O] {a : Arr} {w : World a} {uY : List HY} {δ : Rat}
  {S : Src (Fin a.N) Pb X A C} (hv : a.valid = true)
include hv
/-- Openings that read no input published first, on any MPC layer l for openings. -/
theorem published_on {Γ : Prg (Fin a.N) (Pb × Option O) In Sl X O HX HY} (hΓ : Fits a K (Lin K) Γ) (Z : Pub.Par X O) {l}
    (hl : Pack.Ok l δ ((box (par a w K (Big a))).on S)) :
    (formOn a w Γ uY (par a w K (Big a)) ⟨_, _, (Pub.publish Z (par a w K (Big a))).on l.R,
      (l.σ.right _ _).comp (Pub.sim Z (par a w K (Big a)) A C)⟩).Ok δ (ideal Γ (pol a w) 0 uY ((Pub.shown Z 0).on S)) :=
  formOn_ok (B := par a w K (Big a)) hv hΓ rfl (reads a w _) (Pub.publish_of Z _ (reads a w _) hl)
/-- Affine maps, on any MPC layer l for openings. -/
theorem affine_on {Γ : Prg (Fin a.N) Pb In Sl X O HX HY} (hΓ : Fits a K (Key.Aff K) Γ) {l}
    (hl : Pack.Ok l δ ((box (par a w K (Big a))).on S)) :
    (formOn a w Γ uY (Key.affBox K (cor a w) (Big a)) ⟨_, _, (Key.affine K).on l.R, (l.σ.right _ _).comp (Key.simAff K A C)⟩).Ok (δ + 0)
      (ideal Γ (pol a w) 0 uY S) :=
  formOn_ok (B := Key.affBox K (cor a w) (Big a)) hv hΓ rfl (Key.aff_reads _ _)
    (Realizes.serial (Key.affine K) hl (Key.affine_realizes K _ _ S))
end
end Frm.Arr

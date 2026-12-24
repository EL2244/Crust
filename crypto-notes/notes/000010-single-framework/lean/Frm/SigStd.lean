import Frm.SigBip
import Frm.SigVer
import Frm.SigVrf
import Frm.SigPrime
import Frm.GameSec
namespace Frm.Sig
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
open Frm.Mod (smul)

section
variable {K X Y N In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)

/-- The verifier of signatures (c, z) accepts the signer's output with probability 1. -/
theorem short_correct (hX : S.uX ≠ []) {uY : List HY} (hY : uY ≠ []) (x : X) (m : In) (τ) :
    (S.short (Pt := Pt)).pass S.vfShort uY x m τ = 1 := by
  simp only [Alg.pass, Pr, Sigma.short, Prog.bind, Sigma.vfShort, E_ask, E_ret, E_coin, short_recover]
  refine (E_congr _ fun k => ?_).trans (mass_unif hX)
  rw [Ev.E_again τ _ fun h r => ind (decide (S.chal h = S.chal r.1))]
  exact (E_congr _ fun r => by simp).trans (Std.lazy_mass hY τ _)

/-- **The verifier as BIP 340 states it**, on (r, s): compute R = φ s − c y, and accept if R is even with abscissa r. -/
noncomputable def xVf (ε : Y → K) (ab : Y → N) (enc : Y → N → In → HX) (y : Y) (m : In) (o : N × X) : Prog HX HY Bool :=
  .ask (enc y o.1 m) fun h =>
    .ret (decide (ε (S.φ o.2 + smul (-S.chal h) y) = 1 ∧ ab (S.φ o.2 + smul (-S.chal h) y) = o.1))
/-- If H reads R through its abscissa and an abscissa has one even point at most, this verifier is bipVf at the even point, and it
rejects where there is none. -/
theorem bip_abscissa (ε : Y → K) (ab : Y → N) (enc : Y → N → In → HX) (he : ∀ y R m, S.enc y R m = enc y (ab R) m)
    (hab : ∀ R R', ε R = 1 → ε R' = 1 → ab R = ab R' → R = R') (y : Y) (m : In) (r : N) (s : X) :
    (∀ R, ε R = 1 → ab R = r → xVf S ε ab enc y m (r, s) = bipVf (Pt := Pt) S ε (.key y) m (R, s)) ∧
    ((¬ ∃ R, ε R = 1 ∧ ab R = r) → xVf S ε ab enc y m (r, s) = .ask (enc y r m) fun _ => .ret false) := by
  refine ⟨fun R e a => ?_, fun n => congrArg _ (funext fun h => congrArg _ (decide_eq_false fun v => n ⟨_, v⟩))⟩
  simp only [xVf, bipVf, e, if_true, Sigma.vf, he, a]
  refine congrArg _ (funext fun h => congrArg _ (decide_eq_decide.2 ⟨fun v => ?_, fun v => ?_⟩))
  · rw [← hab _ _ v.1 e (v.2.trans a.symm), Mac.mac_true]
  · rw [v, add_neg]; exact ⟨e, a⟩

variable (P : Pol Pt) (n : Nat) {uY : List HY} (hY : uY ≠ []) (x : X)
include hY
/-- **Key by key.** For each key x the program late realizes the signers with output (R, z) and (c, z), and bip the signer of
BIP 340, with simulators that do not depend on x. -/
theorem late_key (ε : Y → K) :
    let src := Std.stdSrc (.pure x) (S.alg (Pt := Pt)).pub (fun _ => unif S.uX) mkSlot n
    Realizes 0 (ideal (late S) P 0 uY src) (Std.simStd (late S) P mkSlot some n (simLate (K := K))) ((S.alg.at x).res P true uY) ∧
    Realizes 0 (ideal (late S) P 0 uY src) (Std.simStd (late S) P mkSlot some n (simShort S)) ((S.short.at x).res P true uY) ∧
    (Signs S ε → Realizes 0 (ideal (bip S ε) P 0 uY src) (Std.simStd (bip S ε) P mkSlot some n (simBip (K := K)))
      (((bipAlg S ε).at x).res P true uY)) :=
  let S' : Sigma K X Y In HX HY := { S with gen := .pure x }
  ⟨late_realizes S' P n hY,
   (Std.sim_realizes P 0 n hY Rat.le_refl (late_shape S') (short_sim S' uY)).mono (le_of_eq' (Rat.mul_zero _)),
   fun h => (Std.sim_realizes P 0 n hY Rat.le_refl (bip_shape S' ε) (bip_sim S' ε ⟨h.neg, h.sign, h.odd⟩ uY)).mono
     (le_of_eq' (Rat.mul_zero _))⟩
/-- The same for public commitments with one nonce and with two. -/
theorem early_key (enc₂ : Y → Y → Y → In → HX) :
    Realizes 0 (ideal (early S) P 0 uY (Pre.preSrc (S.shown.at x) (fun W r => .slot W (some r)) n))
      (Pre.simPre (early S) P (fun W r => .slot W (some r)) n (simOne fun z => (0, z))) (Pre.preRes (S.shown.at x) P uY) ∧
    ∀ x', Realizes 0 (ideal (pair S enc₂) P (0, 0) uY (Pre.preSrc ((S.two enc₂).at (x, x')) (fun W r => .inr (W, r)) n))
      (Pre.simPre (pair S enc₂) P (fun W r => .inr (W, r)) n (simOne id)) (Pre.preRes ((S.two enc₂).at (x, x')) P uY) :=
  ⟨early_realizes { S with gen := .pure x } P n hY, fun x' =>
   (Pre.pre_realizes (F := (S.two enc₂).at (x, x')) P (0, 0) n hY Rat.le_refl (pair_shape S enc₂) fun k z g W m τ _ _ G _ => by
    simp only [Std.trace, pair, Std.hbind, Sigma.two, Pre.Two.at, HP.prog, Std.two, simOne, Prog.bind, List.nil_append, Rat.add_zero, id]
    exact Rat.le_refl).mono (le_of_eq' (Rat.mul_zero _))⟩
end

section
variable {K G In HX HY : Type} [Field K] [Mod K G]
/-- 1 on points other than 0 with an even ordinate, −1 on the others. -/
noncomputable def parity (K : Type) [Field K] [Mod K G] (ord : G → Nat) (R : G) : K := if R ≠ 0 ∧ ord R % 2 = 0 then 1 else -1
/-- **The premises of BIP 340 hold on a curve of prime order over a field of odd size q**: nonces are uniform on the nonzero scalars,
and the ordinates of R and −R add up to q. The point 0 is not even, so the verifier rejects it. -/
theorem bip_signs (gen : Dist K) {u : List K} (hu : Inv.All u) (chal : HY → K) {g : G} (hg : g ≠ 0) (enc : G → G → In → HX)
    {ord : G → Nat} {q : Nat} (hq : q % 2 = 1) (ho : ∀ R, R ≠ 0 → ord R + ord (smul (-1 : K) R) = q) (h2 : (-1 : K) ≠ 1) :
    Signs (schnorr gen (Inv.nz u) chal g enc) (parity K ord) ∧ parity K ord 0 ≠ 1 := by
  have mem : ∀ k, k ∈ Inv.nz u ↔ k ≠ 0 := fun k => by simp [Inv.nz, hu.mem]
  have neg : ∀ k ∈ Inv.nz u, -1 * k ∈ Inv.nz u ∧ -1 * (-1 * k) = k := fun k hk =>
    ⟨(mem _).2 fun e => (mem k).1 hk (by grind), by grind⟩
  refine ⟨⟨Inv.unif_bij (hu.nodup.filter _) _ _ neg neg, fun r => ?_, fun k hk => ?_⟩, by simp [parity, h2]⟩
  · unfold parity; split <;> simp
  · have a : smul k g ≠ 0 := fun e => Inv.supp_nz hk (Inv.free hg e)
    have b : smul (-1 : K) (smul k g) ≠ 0 := fun e => by have := Inv.free a e; grind
    have := ho _ a
    show parity K ord (smul (-1 : K) (smul k g)) = -parity K ord (smul k g)
    simp only [parity, a, b, ne_eq, not_false_eq_true, true_and]
    split <;> split <;> first | omega | grind
end

section
variable {K G In HX HY Pt : Type} [CommRing K] [Mod K G] (V : Vrf K G In HX HY)
/-- **Pseudorandomness of the VRF**: the challenge on m is β = H(Γ) for Γ = x Q, or a uniform value, and m must not be evaluated. -/
def Vrf.game (encB : G → HX) (uY : List HY) : Sec K In In HY HX HY :=
  ⟨fun x b m => if b then .ask (V.encQ (smul x V.P) m) fun h => call (encB (smul x (V.point h))) else .coin (unif uY) .ret,
    fun q _ m => m = q⟩
/-- **Threshold ECVRF is as pseudorandom as the single-party prover**, on a layer that realizes F_open key by key with error δ and
answers within a budget, up to 2 δ. -/
theorem vrf_secret {A C : Type} {δ : Rat} (encB : G → HX) (P : Pol Pt) (B : BoxPar Pt K ((G × G × G) × K)) (hc : B.cor = P.cor)
    (hB : B.Reads) (n : Nat) {uY : List HY} (hY : uY ≠ []) (hδ : 0 ≤ δ)
    {E : K → Res (BH Pt (Lab Nat In) K ((G × G × G) × K)) (BB (Pub Pt G) ((G × G × G) × K)) A C} {σ okA c u}
    (hE : ∀ k, V.gen.Supp k → Realizes δ (E k) σ ((box B).on (Std.stdSrc (.pure k) (V.alg (Pt := Pt)).pub (fun _ => unif V.uK) mkSlot n)) ∧
      Live (E k) any anyA okA c u) {T}
    (t : Tot (Sum.elim any (Sum.elim any (Sum.elim any (Sum.elim okA any)))) anyA T fun _ => True)
    (v : Budget (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim c fun _ => 0)))) T u) (b b' : Bool) :
    let S := (((σ.left HX HY).right _ _).comp (simRun V.prg P B _ _)).comp (Std.simStd V.prg P mkSlot some n V.sim)
    let Z := (V.game encB uY).toSingle P true ((S.right _ _).absorb T)
    (V.game encB uY).real P true V.gen (fun k => scheme V.prg P uY (E k)) T b -
      (V.game encB uY).real P true V.gen (fun k => scheme V.prg P uY (E k)) T b' ≤
      (V.game encB uY).single V.alg uY Z b - (V.game encB uY).single V.alg uY Z b' + 2 * δ := by
  have := Sec.engine_secret (P := P) (F := V.alg) (V.game encB uY) B hc hB n hY hδ Rat.le_refl V.shape (V.outSim uY) hE (fun k b q => by
    cases b
    · exact ⟨mass_unif hY, fun _ _ => trivial⟩
    · exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩) t v b b'
  rwa [Rat.mul_zero, Rat.add_zero] at this
end

end Frm.Sig

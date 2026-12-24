import Frm.StdKeyAt
import Frm.ArrInst
namespace Frm.Sig
open Skel Skel.Dist Comp Classical Lean.Grind
open Frm.Mod (smul)

/-- The base point, the distribution of the key, the list on which nonces are uniform, and two uses of H: the point Q from
the key and the input, and the challenge from five points. -/
structure Vrf (K G In HX HY : Type) where
  P : G
  gen : Dist K
  uK : List K
  encQ : G → In → HX
  point : HY → G
  encC : G → G → G → G → G → HX
  chal : HY → K

variable {K G In HX HY Pt : Type}
section
variable [CommRing K] [Mod K G] (V : Vrf K G In HX HY)

/-- **The prover of ECVRF** with a uniform nonce. The proof is (Γ, c, s) with Γ = x Q, c = H(X, Q, Γ, k P, k Q), s = k + c x. -/
def Vrf.alg : Alg K (Pub Pt G) In (G × K × K) HX HY where
  gen := V.gen
  pub x := .key (smul x V.P)
  eval x m := .ask (V.encQ (smul x V.P) m) fun h => .coin (unif V.uK) fun k =>
    .ask (V.encC (smul x V.P) (V.point h) (smul x (V.point h)) (smul k V.P) (smul k (V.point h))) fun h' =>
      .ret (smul x (V.point h), V.chal h', k + V.chal h' * x)
/-- s B − c Y. -/
def commit (B Y : G) (c s : K) : G := smul s B + smul (-c) Y
/-- The verifier recomputes U = s P − c X and V = s Q − c Γ, and compares c with the challenge. -/
noncomputable def Vrf.vf : Pub Pt G → In → G × K × K → Prog HX HY Bool
  | .key y, m, (Γ, c, s) => .ask (V.encQ y m) fun h =>
      .ask (V.encC y (V.point h) Γ (commit V.P y c s) (commit (V.point h) Γ c s)) fun h' => .ret (decide (c = V.chal h'))
  | _, _, _ => .ret false

/-- Open (x Q, k P, k Q), then k + c x. -/
def Vrf.prg : Prg Pt (Pub Pt G) In Nat K ((G × G × G) × K) HX HY where
  once := true
  G a := [0, a + 1]
  W _ p := match p with | [_, .slot W _] => some W | _ => none
  next a p m vs := match p, vs with
    | [.key y, _], [] => .ask (V.encQ y m) fun h =>
        .ret (some fun v => ((smul (v 0) (V.point h), smul (v (a + 1)) V.P, smul (v (a + 1)) (V.point h)), 0))
    | [.key y, _], [r] => .ask (V.encQ y m) fun h => .ask (V.encC y (V.point h) r.1.1 r.1.2.1 r.1.2.2) fun h' =>
        .ret (some fun v => ((0, 0, 0), v (a + 1) + V.chal h' * v 0))
    | _, _ => .ret none
  o0 := ((0, 0, 0), 0)
/-- The simulator recomputes k P and k Q as the verifier does. -/
def Vrf.sim (_ : Nat) (p : List (Pub Pt G)) (m : In) (o : G × K × K) : Prog HX HY (List ((G × G × G) × K)) :=
  match p with
  | .key y :: _ => .ask (V.encQ y m) fun h =>
      .ret [((o.1, commit V.P y o.2.1 o.2.2, commit (V.point h) o.1 o.2.1 o.2.2), 0), ((0, 0, 0), o.2.2)]
  | _ => .ret []

theorem commit_eq (B : G) (x k c : K) : commit B (smul x B) c (k + c * x) = smul k B := by
  unfold commit; rw [← Mod.mul_smul, ← Mod.add_smul, show k + c * x + -c * x = k by grind]

theorem Vrf.shape : Std.Shape (V.prg (Pt := Pt)) some 2 where
  groups _ := rfl
  fresh _ _ h := ⟨rfl, fun _ h' => by cases h; cases h'; rfl⟩
  depth a p m vs h := by
    match vs, h with
    | _ :: _ :: _, _ => simp only [Vrf.prg]
  reads a p m vs := by
    simp only [Vrf.prg]
    split
    · intro _ φ h v v' e; cases h; show (_, _) = (_, _); rw [e (a + 1) (by simp), e 0 (by simp)]
    · intro _ _ φ h v v' e; cases h; show (_, _) = (_, _); rw [e (a + 1) (by simp), e 0 (by simp)]
    · intro φ h; cases h

theorem Vrf.outSim (uY : List HY) : Std.OutSim (V.prg (Pt := Pt)) V.alg (fun _ => unif V.uK) mkSlot some 2 uY V.sim 0 where
  key _ _ _ _ _ h := by cases h
  slot x a g W m τ _ _ := Close.of_eqv fun F => by
    simp only [Std.trace, Vrf.prg, Std.hbind, Vrf.alg, mkSlot, HP.prog, Std.two, Vrf.sim, Prog.bind, E_bind,
      List.nil_append, List.cons_append, Prog.run, E_pure, commit_eq]
    rw [E_comm]
    refine E_congr_supp fun r hr => E_congr _ fun k => ?_
    have h1 := (Inv.lazy_keep uY hr).1
    rw [E_lazy_some h1]
    refine E_congr_supp fun r' hr' => ?_
    rw [E_lazy_some ((Inv.lazy_keep uY hr').2 _ _ h1), commit_eq]

/-- The key and n uniform nonces. -/
noncomputable abbrev Vrf.src (n : Nat) := Std.stdSrc V.gen (V.alg (Pt := Pt)).pub (fun _ => unif V.uK) mkSlot n

/-- **ECVRF.** The ideal execution on n nonces realizes the prover with no error. -/
theorem vrf_realizes (P : Pol Pt) (n : Nat) {uY : List HY} (hY : uY ≠ []) :
    Realizes 0 (ideal V.prg P 0 uY (V.src n)) (Std.simStd V.prg P mkSlot some n V.sim) (V.alg.res P true uY) :=
  (Std.sim_realizes P 0 n hY Rat.le_refl V.shape (V.outSim uY)).mono (le_of_eq' (Rat.mul_zero _))
/-- The same holds key by key, with one simulator. -/
theorem vrf_realizes_key (P : Pol Pt) (n : Nat) {uY : List HY} (hY : uY ≠ []) {k : K} (hk : V.gen.Supp k) :
    Realizes 0 (ideal V.prg P 0 uY (Std.stdSrc (.pure k) (V.alg (Pt := Pt)).pub (fun _ => unif V.uK) mkSlot n))
      (Std.simStd V.prg P mkSlot some n V.sim) ((V.alg.at k).res P true uY) :=
  (Std.sim_realizes_key P 0 n hY Rat.le_refl V.shape (V.outSim uY) hk).mono (le_of_eq' (Rat.mul_zero _))

/-- On any MPC layer, a forgery is one against the single-party prover, up to the error δ. -/
theorem vrf_engine {A C : Type} {δ : Rat} (P : Pol Pt) (B : BoxPar Pt K ((G × G × G) × K)) (hc : B.cor = P.cor) (hB : B.Reads) (n : Nat)
    {uY : List HY} (hY : uY ≠ []) {R : Res (BH Pt (Lab Nat In) K ((G × G × G) × K)) (BB (Pub Pt G) ((G × G × G) × K)) A C} {σ}
    (hR : Realizes δ R σ ((box B).on (V.src n))) (T) :
    forge P true V.vf (scheme V.prg P uY R) T ≤ cma V.alg V.vf uY (Ev.toCma (((((σ.left HX HY).right _ _).comp
      (simRun V.prg P B _ _)).comp (Std.simStd V.prg P mkSlot some n V.sim)).absorb T)) + δ := by
  have := Ev.engine_cma (F := V.alg) P B hc hB n hY Rat.le_refl V.shape (V.outSim uY) hR V.vf T
  rwa [Rat.mul_zero, Rat.add_zero] at this

/-- **Correctness**: the verifier accepts the prover's output with probability 1. -/
theorem vrf_correct {uY : List HY} (hY : uY ≠ []) (hK : V.uK ≠ []) (x : K) (m : In) (τ : Table HX HY) :
    ((((V.alg (Pt := Pt)).eval x m).bind (V.vf ((V.alg (Pt := Pt)).pub x) m)).run (lazy uY) τ).Pr (·.1) = 1 := by
  simp only [Pr, Vrf.alg, Vrf.vf, Prog.bind, Prog.run, E_bind, E_pure, commit_eq]
  refine (E_congr_supp fun r hr => ?_).trans (Std.lazy_mass hY τ _)
  refine (E_congr _ fun k => ?_).trans (mass_unif hK)
  refine (E_congr_supp fun r' hr' => ?_).trans (Std.lazy_mass hY r.2 _)
  rw [E_lazy_some ((Inv.lazy_keep uY hr').2 _ _ (Inv.lazy_keep uY hr).1)]
  simp [commit_eq, E_lazy_some (Inv.lazy_keep uY hr').1]
end

end Frm.Sig

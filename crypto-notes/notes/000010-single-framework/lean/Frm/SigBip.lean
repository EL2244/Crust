import Frm.SigTop
import Frm.EvVer
namespace Frm.Sig
open Skel Skel.Dist Comp Classical Lean.Grind
open Frm.Mod (smul)
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (ε : Y → K)

/-- **The signer of BIP 340** with a uniform nonce, ε R is 1 if R is even and −1 if not, and the nonce
k is replaced by ε (φ k) k. An even point stands for its abscissa. -/
def bipAlg : Alg X (Pub Pt Y) In (Y × X) HX HY where
  gen := S.gen
  pub x := .key (S.φ x)
  eval x m := .coin (unif S.uX) fun k => .ask (S.enc (S.φ x) (smul (ε (S.φ k)) (S.φ k)) m) fun h =>
    .ret (smul (ε (S.φ k)) (S.φ k), smul (ε (S.φ k)) k + smul (S.chal h) x)
/-- The verifier accepts only an even R. -/
noncomputable def bipVf (p : Pub Pt Y) (m : In) (s : Y × X) : Prog HX HY Bool := if ε s.1 = 1 then S.vf p m s else .ret false
/-- Open R = φ k, then ε R k + c x for c = H(y, ε R R, m). -/
def bip : PG Pt X Y In HX HY := { late S with
  next a p m vs := match p, vs with
    | [.key _, _], [] => .ret (some fun v => (S.φ (v (a + 1)), 0))
    | [.key y, _], [r] => .ask (S.enc y (smul (ε r.1) r.1) m) fun h =>
        .ret (some fun v => (0, smul (ε r.1) (v (a + 1)) + smul (S.chal h) (v 0)))
    | _, _ => .ret none }
/-- The signature does not show the sign of R, so the simulator draws it. -/
def simBip (_ : Nat) (_ : List (Pub Pt Y)) (_ : In) (o : Y × X) : Prog HX HY (List (Y × X)) :=
  .coin (unif [(1 : K), -1]) fun b => .ret [(smul b o.1, 0), (0, o.2)]
/-- Nonces are symmetric under negation, ε is a sign, and R and −R have opposite signs. -/
structure Signs : Prop where
  neg : ∀ G : X → Rat, (unif S.uX).E (fun k => G (smul (-1 : K) k)) = (unif S.uX).E G
  sign : ∀ r, ε r = 1 ∨ ε r = -1
  odd : ∀ k, (unif S.uX).Supp k → ε (smul (-1 : K) (S.φ k)) = -ε (S.φ k)

theorem bip_shape : Std.Shape (bip (Pt := Pt) S ε) some 2 where
  groups _ := rfl
  fresh _ _ h := ⟨rfl, fun _ h' => by cases h; cases h'; rfl⟩
  depth a p m vs h := by
    match vs, h with
    | _ :: _ :: _, _ => simp only [bip]
  reads a p m vs := by
    simp only [bip, late]
    split
    · intro φ h v v' e; cases h; show (_, _) = (_, _); rw [e (a + 1) (by simp)]
    · intro y φ h v v' e; cases h; show (_, _) = (_, _); rw [e (a + 1) (by simp), e 0 (by simp)]
    · intro φ h; cases h
theorem E_two {α : Type} (x y : α) (f : α → Rat) : (unif [x, y]).E f = (f x + f y) / 2 := by
  rw [E_unif]; simp only [List.length, lsum]; grind
theorem half (a : Rat) : (a + a) * (2 : Rat)⁻¹ = a := by grind

theorem bip_sim (h : Signs S ε) (uY : List HY) :
    Std.OutSim (bip (Pt := Pt) S ε) (bipAlg S ε) (fun _ => unif S.uX) mkSlot some 2 uY (simBip (K := K)) 0 where
  key _ _ _ _ _ e := by cases e
  slot x a g W m τ _ _ := Close.of_eqv fun G => by
    let F : X → Rat := fun k => (lazy uY τ (S.enc (S.φ x) (smul (ε (S.φ k)) (S.φ k)) m)).E fun r =>
      G ([(S.φ k, 0), (0, smul (ε (S.φ k)) k + smul (S.chal r.1) x)], r.2)
    have L : ∀ k, ((Std.trace (bip (Pt := Pt) S ε) a [(bipAlg S ε).pub x, mkSlot W] m (Std.two x k) 2 []).prog.run (lazy uY) τ).E G = F k :=
      fun k => by simp only [Std.trace, bip, Std.hbind, bipAlg, mkSlot, HP.prog, Std.two, List.nil_append, List.cons_append, E_ask, E_ret, F]
    rw [E_bind, E_congr _ L]
    simp only [bipAlg, simBip, Prog.bind, E_coin, E_ask, E_ret, E_two]
    have one : ∀ {M : Type} [Mod K M] (v : M), smul (-1 : K) (smul (-1 : K) v) = v := fun v => by
      rw [← Mod.mul_smul, show (-1 : K) * -1 = 1 by grind, Mod.one_smul]
    refine Eq.trans ?_ (E_congr_supp (f := fun k => (F k + F (smul (-1 : K) k)) * (2 : Rat)⁻¹) fun k hk => ?_)
    · rw [E_mul_right, E_add, h.neg F, half]
    · simp only [F, phi_smul, h.odd k hk, Rat.div_def]
      rw [E_mul_right, E_add]
      rcases h.sign (S.φ k) with e | e <;> simp only [e, Mod.one_smul, one, show -(-1 : K) = 1 by grind]
      rw [Rat.add_comm]

/-- On any MPC layer, a forgery is an EUF-CMA forgery against BIP 340, up to the error of the layer. -/
theorem bip_engine {A C : Type} {δ : Rat} (h : Signs S ε) (P : Pol Pt) (B : BoxPar Pt X (Y × X)) (hc : B.cor = P.cor) (hB : B.Reads)
    (n : Nat) {uY : List HY} (hY : uY ≠ []) {R : Res (BH Pt (Lab Nat In) X (Y × X)) (BB (Pub Pt Y) (Y × X)) A C} {σ}
    (hR : Realizes δ R σ ((box B).on (Std.stdSrc S.gen (bipAlg (Pt := Pt) S ε).pub (fun _ => unif S.uX) mkSlot n))) (T) :
    forge P true (bipVf S ε) (scheme (bip S ε) P uY R) T ≤ cma (bipAlg S ε) (bipVf S ε) uY (Ev.toCma (((((σ.left HX HY).right _ _).comp
      (simRun (bip S ε) P B _ _)).comp (Std.simStd (bip S ε) P mkSlot some n (simBip (K := K)))).absorb T)) + δ := by
  have := Ev.engine_cma (F := bipAlg S ε) P B hc hB n hY Rat.le_refl (bip_shape S ε) (bip_sim S ε h uY) hR (bipVf S ε) T
  rwa [Rat.mul_zero, Rat.add_zero] at this
/-- The signature has an even point and meets the verifier's equation. -/
theorem bip_even (h : Signs S ε) (x : X) {k : X} (hk : (unif S.uX).Supp k) (c : K) : ε (smul (ε (S.φ k)) (S.φ k)) = 1 ∧
    S.φ (smul (ε (S.φ k)) k + smul c x) = smul (ε (S.φ k)) (S.φ k) + smul c (S.φ x) :=
  ⟨by rcases h.sign (S.φ k) with e | e
      · rw [e, Mod.one_smul, e]
      · rw [e, h.odd k hk, e]; grind, by rw [S.lin, phi_smul]⟩
/-- **Correctness**: the verifier accepts the signer's output with probability 1. -/
theorem bip_correct (h : Signs S ε) (hX : S.uX ≠ []) {uY : List HY} (hY : uY ≠ []) (x : X) (m : In) (τ) :
    (bipAlg (Pt := Pt) S ε).pass (bipVf S ε) uY x m τ = 1 := by
  simp only [Alg.pass, Pr, bipAlg, Prog.bind, E_ask, E_coin]
  refine (E_congr_supp fun k hk => ?_).trans (mass_unif hX)
  simp only [bipVf, (bip_even S ε h x hk 0).1, if_true, Sigma.vf, E_ask, E_ret]
  rw [Ev.E_again τ _ fun h r => ind (decide (S.φ (smul (ε (S.φ k)) k + smul (S.chal h) x) =
    smul (ε (S.φ k)) (S.φ k) + smul (S.chal r.1) (S.φ x)))]
  exact (E_congr _ fun r => by rw [(bip_even S ε h x hk _).2]; simp).trans (Std.lazy_mass hY τ _)

end Frm.Sig

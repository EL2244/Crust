import Sylvanite.Spec.Math.Uc.QHonestMain
import Sylvanite.Proof.Math.Quantum.PrfClaims
import Sylvanite.Proof.Math.Uc.QFreeIdeal
import Sylvanite.Proof.Math.Uc.QInst
import Sylvanite.Proof.Math.Uc.QNumbers
import Sylvanite.Proof.Math.Uc.QAlt
import Sylvanite.Proof.Math.Uc.TieLazy
import Sylvanite.Proof.Math.Uc.QMixFront
import Sylvanite.Proof.Math.Uc.QMixSwap
import Sylvanite.Proof.Math.Uc.QMixPeel
/-! From the real world to dummy sessions in front of the simulator for honest keys. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Model Bridge Consts Nizk Quantum Wrap Suite
variable {P : Params} {C : Consts P} {F : Type} [Field F] [Fintype F] [Algebra (ZMod P.q) F]
  {c : ClientCfg P F} {k : KeyCfg P} {T : Final.Setting C (proofs C.hashes c k)} (κ : T.PrfKit) (ok : c.Ok)
  {M : Reg Bytes} {α : Type}

variable [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] {K b b' cc cv : ℕ} (s : Std T) (ho : T.Outer b)
  (h : QPrf.PrfHyp T κ.Xk κ.Y κ.rs K cc cv)
  (hX : ∀ u, (κ.X u).Sound (C.suite _).RelCl (dl192 cc cv) (cm384 cv))
  (hη : (C.suite (proofs C.hashes c k)).η = cbdElt _) (ha : T.Apart)
  (hf : T.sch.FreshCore T.model (1 / 2 ^ num(digestBits - 23))) (hs : C.Spreads) (hb : P.blindTries ≤ 32)
include s ho h hX hη ha hf hs hb

omit ho h hX hη ha hf hs hb [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] s in
theorem rt_sq_add_le (p x η : ℝ≥0∞) : rt ((rt p + x) ^ 2 + η) ≤ rt (p + η) + x := by
  refine rt_le_of_le_sq ?_
  calc (rt p + x) ^ 2 + η = (p + η) + 2 * rt p * x + x ^ 2 := by rw [add_sq, rt_sq]; ring
    _ ≤ (p + η) + 2 * rt (p + η) * x + x ^ 2 := by gcongr; exact rt_mono le_self_add
    _ = _ := by rw [add_sq, rt_sq]

omit ho h hX hη ha hf hs hb [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] s in
/-- **The chain**, for any real parties `S` and any simulator `Y` of the honest keys; `J` is the law of
the final ideal world. -/
theorem glue_of {ε} (hV : (C.suite (proofs C.hashes c k)).ViewHides (ok.sim (H := C.hashes)) T.Good ε)
    {O} {Wd : World Bytes (RB Bytes Block) O} (Y : Simulator (Qrom M) Wd ℕ) {v lim}
    {E : Env (Qrom M) (None Bytes) ℕ α} {qH u qU qE qV qL qS qF} (hZ : Bound E qH u qU qE qV qL qS qF)
    {S : Scheme Bytes (RB Bytes Block) ℕ} {J : PMF α} {a d e x x' fl η e₀ e' : ℝ≥0∞}
    (front : ∀ G : α → Prop, Pr (real S lim E) G ≤
      Pr (real S ⊤ ((zOne T ok).env u lim E)) (fun o => G o.1 ∧ o.2.early = false) + e₀)
    (stage : ∀ G, Pr (real S ⊤ ((zOne T ok).env u lim E)) G ≤
      (rt (Pr (ideal (zS T) Y v ⊤ ((zOne T ok).env u lim E)) G + a) + d) ^ 2 + e)
    (back : ∀ G : α → Prop, Pr (ideal (zS T) Y v ⊤ (Swap.judged lim
        ((dummy T.W T.Good T.β (lazyRead T.β) (twoCode ok C.hashes)).inside (fgn T.β)) u E
        (unfitJ T.W T.Good (lazyRead T.β)))) (fun o => (G o.1.1 ∧ o.1.2 = false) ∨ o.2 = true) ≤
      (rt (Pr J G) + x) ^ 2 + fl)
    (hx : x ≤ x') (hη : fl + qS * (P.blindTries * ε) + a ≤ η) (he : e + e₀ ≤ e') (G : α → Prop) :
    Pr (real S lim E) G ≤ (rt (Pr J G + η) + (x' + d)) ^ 2 + e' := by
  refine (front G).trans ((add_le_add_left (stage _) _).trans ?_)
  rw [add_assoc, ← add_assoc (rt _) x']
  refine add_le_add (pow_le_pow_left' (add_le_add_left (le_trans (rt_mono ?_)
    ((rt_sq_add_le _ x η).trans (add_le_add_right hx _))) _) 2) he
  refine (add_le_add_left ((Swap.one_le_dummy (Swap.hyp_lazy T) hV Y v lim ⊤ hZ u
    fun o => G o.1 ∧ o.2 = false).trans (add_le_add_left (back G) _)) _).trans ?_
  rw [add_assoc, add_assoc, ← add_assoc fl]
  exact add_le_add_right hη _

omit ho h hX hη ha hf hs hb [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] in
theorem Std.glue {u₂ ε} (h₁ : KeysFirst T) (h₂ : OneClose T ok u₂)
    (hV : (C.suite (proofs C.hashes c k)).ViewHides (ok.sim (H := C.hashes)) T.Good ε)
    {O} {Wd : World Bytes (RB Bytes Block) O} (Y : Simulator (Qrom M) Wd ℕ) {v lim}
    {E : Env (Qrom M) (None Bytes) ℕ α} {qH u qU qE qV qL qS qF} (hZ : Bound E qH u qU qE qV qL qS qF)
    {J : PMF α} {a d e x x' fl η e' : ℝ≥0∞}
    (stage : ∀ G, Pr (real (zS T) ⊤ ((zOne T ok).env u lim E)) G ≤
      (rt (Pr (ideal (zS T) Y v ⊤ ((zOne T ok).env u lim E)) G + a) + d) ^ 2 + e)
    (back : ∀ G : α → Prop, Pr (ideal (zS T) Y v ⊤ (Swap.judged lim
        ((dummy T.W T.Good T.β (lazyRead T.β) (twoCode ok C.hashes)).inside (fgn T.β)) u E
        (unfitJ T.W T.Good (lazyRead T.β)))) (fun o => (G o.1.1 ∧ o.1.2 = false) ∨ o.2 = true) ≤
      (rt (Pr J G) + x) ^ 2 + fl)
    (hx : x ≤ x') (hη : fl + qS * (P.blindTries * ε) + a ≤ η)
    (he : e + errFront u₂ qH u qU qE qV qL qS qF ≤ e') (G : α → Prop) :
    Pr (real (zS T) lim E) G ≤ (rt (Pr J G + η) + (x' + d)) ^ 2 + e' :=
  glue_of ok hV Y hZ (s.front_le ok h₁ h₂ hZ) stage back hx hη he G

end Sylvanite.Final.Uc

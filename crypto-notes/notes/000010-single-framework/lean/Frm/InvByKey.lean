import Frm.InvSigners
import Frm.InvTwo
import Frm.PreDef
namespace Frm.Inv
open Skel Skel.Dist Comp Lean.Grind Classical
section key
variable {Pt Ky Pk Sp In X X' O Out HX HY : Type} {ε : Rat} {k : Ky}
/-- The class with the fixed key k. -/
def Cls.at (C : Cls Ky Pk Sp In X O HX HY) (k : Ky) : Cls Ky Pk Sp In X O HX HY := { C with gen := .pure k }
theorem go_at (C : Cls Ky Pk Sp In X O HX HY) (k k' : Ky) (e m h j vs) : (C.at k).go k' e m h j vs = C.go k' e m h j vs := by
  induction j generalizing vs with
  | zero => rfl
  | succ j ih => simp only [Cls.go, ih]; rfl
/-- **The inversion class, key by key**: one simulator serves every key that key generation can give. -/
theorem Plain.ideal_key {D : Cls Ky Pk Unit In X O HX HY} (L : Plain D Out) (P : Pol Pt) (n : Nat) (uY : List HY) (hε : 0 ≤ ε)
    (h : L.Hides ε) (hk : D.gen.Supp k) :
    Realizes (n * ε) (ideal D.prg P D.x0 uY ((D.at k).src n)) ((simA P n).comp (L.simB n))
      (((L.alg (Pt := Pt)).at k).res P true uY) :=
  ideal_plain (D := D.at k) ⟨L.ev, L.fake⟩ P n uY hε fun k' e m y => by
    simp only [go_at]; exact h k' (supp_pure e ▸ hk) m y
/-- The same for a class with public parts, against the scheme with presignatures. -/
theorem Behind.ideal_key {C : Cls Ky Pk Sp In X O HX HY} {F : Pre.Two X' (Pub Pt Pk Sp) Sp In Out HX HY} (L : Behind C F)
    (P : Pol Pt) (n : Nat) {uY : List HY} (hε : 0 ≤ ε) (h : L.Hides uY ε) (hk : C.gen.Supp k) :
    Realizes (n * ε) (ideal C.prg P C.x0 uY ((C.at k).src n)) ((simA P n).comp (L.simu n)) (Pre.preRes (F.at (L.put k)) P uY) :=
  ideal_pre (C := C.at k) (F := F.at (L.put k)) (L := ⟨L.put, L.key, L.ext, L.fake⟩) hε
    ⟨h.back, fun G => (E_pure _ _).trans ((E_map _ _ _).trans (E_pure _ _)).symm, h.pub, h.slot, fun j k' z m τ e hz => by
      simp only [go_at]; exact h.fin j k' z m τ (supp_pure e ▸ hk) hz⟩ P n
end key

variable {Pt K G In HX HY A C : Type} [Field K] [Mod K G] {u : List K} {g : G} (conv : G → K) (pt : In → HX) (hs : HY → K)
theorem supp_of_ne (hu : All u) {x : K} (hx : x ≠ 0) : (unif (nz u)).Supp x := by
  have m : x ∈ nz u := List.mem_filter.2 ⟨hu.mem x, by simpa using hx⟩
  refine ⟨_, List.mem_map.2 ⟨x, m, rfl⟩, ?_⟩
  have : (0 : Rat) < ((nz u).length : Nat) := by exact_mod_cast List.length_pos_of_mem m
  exact Rat.inv_pos.2 this
/-- **ECDSA key by key**: for each key x ≠ 0, with one simulator, the signer of the standards and the signer with re-randomized
presignatures. -/
theorem ecdsa_key (hu : All u) (hg : g ≠ 0) {t : Nat} (ht : Fibres u g conv t) (P : Pol Pt) (n : Nat) (uY : List HY) {x : K} (hx : x ≠ 0) :
    Realizes (n * (2 * slotErr u t)) (ideal (ecdsaLate u g conv pt hs).prg P z4 uY (((ecdsaLate u g conv pt hs).at x).src n))
      ((simA P n).comp ((ecdsaStd u g conv pt hs).simB n)) ((((ecdsaStd u g conv pt hs).alg (Pt := Pt)).at x).res P true uY) ∧
    Realizes 0 (ideal (ecdsaSeed u g conv pt hs).prg P z4 uY (((ecdsaSeed u g conv pt hs).at x).src n))
      ((simA P n).comp ((seedBehind u g conv pt hs).simu n)) (Pre.preRes ((ecdsaRe u g conv pt hs).at x) P uY) :=
  ⟨(ecdsaStd u g conv pt hs).ideal_key P n uY (Rat.mul_nonneg (by decide) (slotErr_nonneg u t))
      (ecdsaStd_hides u g conv pt hs ht) (supp_of_ne hu hx),
   zero_err n ((seedBehind u g conv pt hs).ideal_key P n Rat.le_refl (seed_hides conv pt hs hu hg uY) (supp_of_ne hu hx))⟩
/-- The same for the signer that does not draw again, with error t / (number of nonces) for each slot. -/
theorem ecdsa_late_key (hu : All u) {t : Nat} (ht : Fibres u g conv t) (P : Pol Pt) (n : Nat) (uY : List HY) {x : K} (hx : x ≠ 0) :
    Realizes (n * slotErr u t) (ideal (ecdsaLate u g conv pt hs).prg P z4 uY (((ecdsaLate u g conv pt hs).at x).src n))
      ((simA P n).comp ((ecdsa u g conv pt hs).simB n)) ((((ecdsa u g conv pt hs).alg (Pt := Pt)).at x).res P true uY) :=
  (ecdsa u g conv pt hs).ideal_key P n uY (slotErr_nonneg u t)
    (ecdsa_hides u g conv pt hs fun _ hx h => rare_zero u g conv ht hx (hs h)) (supp_of_ne hu hx)

/-- **The verifier accepts the signer's outputs and nothing else**: (r, s) passes under the key x g exactly if x ≠ 0, r ≠ 0, s ≠ 0
and (r, s) is the signature with some nonce k ≠ 0. -/
theorem ecdsa_ok_iff (hg : g ≠ 0) (x h r s : K) : EcdsaOk g conv (x •• g) h (r, s) ↔
    x ≠ 0 ∧ r ≠ 0 ∧ s ≠ 0 ∧ ∃ k : K, k ≠ 0 ∧ r = conv (k •• g) ∧ s = k⁻¹ * (h + r * x) := by
  refine ⟨fun ⟨y, a, b, c, d⟩ => ⟨fun z => y (z ▸ Mod.zero_smul g), a, b, h * s⁻¹ + r * s⁻¹ * x, ?_⟩, fun ⟨y, a, b, k, hk, e, e'⟩ => ?_⟩
  · dsimp only at a b c d
    rw [← Mod.mul_smul, ← Mod.add_smul] at c d
    have k0 : h * s⁻¹ + r * s⁻¹ * x ≠ 0 := fun z => c (by rw [z, Mod.zero_smul])
    refine ⟨k0, d.symm, ?_⟩
    have e : h * s⁻¹ + r * s⁻¹ * x = (h + r * x) * s⁻¹ := by grind
    rw [e] at k0 ⊢
    have : h + r * x ≠ 0 := fun z => k0 (by rw [z]; grind)
    generalize h + r * x = w at *; grind
  · subst e e'; exact (ecdsa_correct g conv hg x h hk).2 ⟨y, a, b⟩

/-- The probability that the verifier accepts (r, s), formed by sg from a presignature z and the output of fin. -/
noncomputable def finAccepts {X Out : Type} (F : Pre.Two X (Pub Pt G G) G In Out HX HY) (vf : Pub Pt G G → In → K × K → Prog HX HY Bool)
    (sg : G → Out → K × K) (uY : List HY) (x : X) (z : G × X) (m : In) (τ : Table HX HY) : Rat :=
  (((F.fin x z.1 z.2 m).bind fun o => vf (F.pub x) m (sg z.1 o)).run (lazy uY) τ).Pr (·.1)
/-- **The signers with presignatures sign ECDSA.** With public R = k g the output s gives the signature (conv R, s), and with
re-randomization the output (δ, s) gives (conv (R + δ g), s). The verifier rejects only where the nonce, r or s is 0. -/
theorem pre_correct (hg : g ≠ 0) (uY : List HY) {x : K} (hx : x ≠ 0) (k : K) (m : In) (τ) :
    (k ≠ 0 → finAccepts (ecdsaTwo (Pt := Pt) u g conv pt hs) (ecdsaVf g conv pt hs) (fun R s => (conv R, s)) uY (x, 0)
        (k •• g, (k⁻¹, k⁻¹ * x)) m τ =
      (lazy uY τ (pt m)).Pr fun y => decide (conv (k •• g) ≠ 0 ∧ hs y.1 + conv (k •• g) * x ≠ 0)) ∧
    finAccepts (ecdsaRe (Pt := Pt) u g conv pt hs) (ecdsaVf g conv pt hs) (fun R o => (conv (R + o.1 •• g), o.2)) uY x (k •• g, k) m τ =
      (lazy uY τ (pt m)).E fun y => (unif u).Pr fun δ =>
        decide (k + δ ≠ 0 ∧ conv ((k + δ) •• g) ≠ 0 ∧ hs y.1 + conv ((k + δ) •• g) * x ≠ 0) := by
  have key : ∀ {k : K} (h : K), k ≠ 0 → (EcdsaOk g conv (x •• g) h (conv (k •• g), k⁻¹ * (h + conv (k •• g) * x)) ↔
      conv (k •• g) ≠ 0 ∧ h + conv (k •• g) * x ≠ 0) := fun {k} h hk =>
    (ecdsa_correct g conv hg x h hk).trans ((and_iff_right hx).trans
      (and_congr_right fun _ => by unfold sig; generalize h + _ = w; grind))
  refine ⟨fun hk => ?_, ?_⟩ <;> unfold finAccepts Pr
  · simp only [ecdsaTwo, Prog.bind, ecdsaVf, E_ask]
    refine E_congr_supp fun r hr => ?_
    rw [E_lazy_some (lazy_keep uY hr).1, E_ret,
      show hs r.1 * k⁻¹ + conv (k •• g) * (k⁻¹ * x) = k⁻¹ * (hs r.1 + conv (k •• g) * x) by grind]
    simp only [key _ hk]
  · simp only [ecdsaRe, Prog.bind, ecdsaVf, E_ask, E_coin]
    refine E_congr_supp fun r hr => E_congr _ fun δ => ?_
    rw [E_lazy_some (lazy_keep uY hr).1, E_ret, ← Mod.add_smul]
    by_cases c : k + δ = 0
    · have : ¬ EcdsaOk g conv (x •• g) (hs r.1) (conv ((k + δ) •• g), (k + δ)⁻¹ * (hs r.1 + conv ((k + δ) •• g) * x)) :=
        fun e => e.2.2.1 (by rw [c]; dsimp only; grind)
      simp only [this]; simp [c]
    · simp only [key _ c]; simp [c]

/-- **The opened values are a signature.** From R and s of the program with a late nonce point, (conv R, s), and from δ, a and b
of the program with a seed, (conv (R + δ g), b / a), pass the test unless the mask, the nonce, r or s is 0. -/
theorem opened_correct (hg : g ≠ 0) {x : K} (hx : x ≠ 0) (k δ ρ : K) (m : In) (h : HY) :
    (k ≠ 0 → ∃ R s, (ecdsaLate u g conv pt hs).go x ((), (k, k⁻¹, k⁻¹ * x, 0)) m h 2 [] = [(0, 0, R), (s, 0, 0)] ∧
      (EcdsaOk g conv (x •• g) (hs h) (conv R, s) ↔ conv R ≠ 0 ∧ s ≠ 0)) ∧
    ∃ a b, (ecdsaSeed u g conv pt hs).go x (k •• g, (δ, ρ, ρ * k, ρ * x)) m h 2 [] = [(δ, 0, 0), (a, b, 0)] ∧
      (EcdsaOk g conv (x •• g) (hs h) (conv (k •• g + δ •• g), b * a⁻¹) ↔
        ρ ≠ 0 ∧ k + δ ≠ 0 ∧ conv ((k + δ) •• g) ≠ 0 ∧ hs h + conv ((k + δ) •• g) * x ≠ 0) := by
  refine ⟨fun hk => ⟨_, _, late_go u g conv pt hs x k m h, (ecdsa_correct g conv hg x _ hk).trans (and_iff_right hx)⟩, _, _,
    seed_go u g conv pt hs x k δ ρ m h, ?_⟩
  rw [← Mod.add_smul]
  generalize k + δ = w
  by_cases c : ρ = 0 ∨ w = 0
  · exact ⟨fun e => absurd (by dsimp only; grind) e.2.2.1, fun e => by grind⟩
  · have e : ρ * (hs h + conv (w •• g) * x) * (ρ * w)⁻¹ = sig g conv x w (hs h) := by unfold sig; generalize hs h + _ = v; grind
    rw [e, ecdsa_correct g conv hg x _ fun z => c (.inr z)]
    unfold sig; generalize hs h + _ = v; grind

/-- **Threshold ECDSA with re-randomized presignatures on any MPC layer** with error δ: a forgery is one in the game with
re-randomized presignatures, up to δ. -/
theorem ecdsa_rerand_engine (hu : All u) (hg : g ≠ 0) (P : Pol Pt) (n : Nat) (uY : List HY) (B : BoxPar Pt (V K) (W K G))
    (hc : B.cor = P.cor) (hB : B.Reads) (h0 : B.x0 = z4) {δ : Rat}
    {R : Res (BH Pt (Lab Nat In) (V K) (W K G)) (BB (Pub Pt G G) (W K G)) A C} {σ}
    (h : Realizes δ R σ ((box B).on ((ecdsaSeed u g conv pt hs).src n))) (T) :
    forge P true (ecdsaVf g conv pt hs) (scheme (ecdsaSeed u g conv pt hs).prg P uY R) T ≤
      Pre.preEuf (ecdsaRe u g conv pt hs) (ecdsaVf g conv pt hs) uY (Pre.toPre (((((σ.left HX HY).right _ _).comp
        (simRun (ecdsaSeed u g conv pt hs).prg P B _ _)).comp ((simA P n).comp ((seedBehind u g conv pt hs).simu n))).absorb T)) + δ := by
  have := Pre.pre_bound _ P uY (master _ P B hc hB uY h (h0 ▸ ecdsa_rerand conv pt hs hu hg P n uY)) (ecdsaVf g conv pt hs) T
  rwa [Rat.add_zero] at this

end Frm.Inv

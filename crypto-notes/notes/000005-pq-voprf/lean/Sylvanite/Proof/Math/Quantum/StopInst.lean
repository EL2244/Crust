import Sylvanite.Proof.Math.Quantum.ExpInst
import Sylvanite.Proof.Math.Quantum.SimMain
import Sylvanite.Proof.Math.Quantum.SimLazy
/-! Pseudorandomness and guessing on lists, for the settings of the suites. -/
open ENNReal
namespace Sylvanite.Final
open Nizk Consts QPrf Quantum Seeding Bridge Model
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (h : C.Fits) (f : ProofFits c k) (s : C.Small c k)
  (z : LazyFits c k) {T : Setting C (proofs C.hashes c k)} (eβ : T.β = bridge h (proofBytes h f))
  (eW : T.W = C.wire c k) {M : Reg Bytes} {a : ℕ} (ok : c.Ok) (hn : c.Norms num(level)) (ha : c.k + c.l ≤ a)
  (pk : c.Picks) (κ : T.PrfKit) (π) {K₁ K₂ K₃ : Type} [LinearOrder K₁] [LinearOrder K₂] [LinearOrder K₃]
  {Y cc pub} {n b : ℕ} [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)]
  (r : (κ.swap π (fun _ => (ok.thin C.hashes hn ha pk).qext _ _ _) fun _ =>
    ProofSys.Thin.qext_physical _).Ready (lazyTyped T.β) (ok.thin C.hashes hn ha pk) Y cc pub n b)
  (b' : ℕ) {Leak : Type} (g : ℕ → Leak) (good)
include s z eβ eW r

theorem stops_claims (y : LazySizes C c k) (hT : TS.Tags T)
    (hf : ∀ u, Pr (phase T u) (fun o => failed u o.1 ≠ []) ≤ u * (1 / 2 ^ 230))
    (κ₁ : ∀ u, (regE T (ok.thin C.hashes hn ha pk) (u + 1) M).D ↪ K₁) (κ₂ : ∀ u, domO C _ (u + 1) M ↪ K₂)
    (κ₃ : ∀ u, (M.on (TS.inD T (u + 1) (ok.thin C.hashes hn ha pk) M)).D ↪ K₃) :
    (T.thin (lazyTyped T.β) (ok.thin C.hashes hn ha pk) Y cc pub).Pseudorandom T π κ₁ κ₂
      (((T.sch.lower T.β.lower).mapLeak g).play good (Qrom M)) ((T.sch.lower T.β.lower).mapLeak g)
      ⟨n, b, b'⟩ g ((T.thin (lazyTyped T.β) (ok.thin C.hashes hn ha pk) Y cc pub).simulator T π g hT
        κ.pick κ₃) ∧
    (T.thin (lazyTyped T.β) (ok.thin C.hashes hn ha pk) Y cc pub).Guessing T π κ₁ κ₂
      (((T.sch.lower T.β.lower).mapLeak g).play good (Qrom M)) ⟨n, b, b'⟩ g :=
  have ⟨_, _, _, hX⟩ := r.prf
  have z₀ : SizesR (ok.thin C.hashes hn ha pk) (lazyTyped T.β) (lazySize T.β) 65 (2 ^ 23) (2 ^ 23) := by
    have : (c.μ + 3) * (2 * c.B + 1) ≤ 12 * (2 * 2 ^ 18 + 1) :=
      Nat.mul_le_mul (by have := y.cl.2.1; omega) (by have := y.cB; omega)
    rw [eβ]; exact lazy_sizes h f ok hn ha pk h.e (by have := y.cl.2.2; omega)
  ⟨r.pseudorandom _ κ₁ κ₂ g good (fun u _ => TS.thinSim_steady (κ₃ u))
      (fun u _ => TS.thin_cheap (κ₃ u) _ r.outer z₀ (light_lazy h f y eβ) (by norm_num) r.plain _) (fun u => hf _)
      (fun A u _ hu hq W => TS.thin_aim (κ₃ u) (eβ ▸ thin_single h f ok hn ha pk)
        (TS.singles_bridge h f eβ) (hX _) (det_lazyTyped _) (fun _ => rfl) hu hq (Nat.lt_succ_self _) W
        (congrFun (TS.gameM_lazy h f eβ s z eW ok hn ha pk (fun m => Setting.Lazy.slimRest h f s z T eβ eW
          (T.lazy_up h f s z eβ eW A) m) _ hT _ W).symm))
      (listed_prf h f s z eβ eW ok hn ha pk _ κ₁ κ₂ (fun _ => rfl) r g y),
    r.guessing _ κ₁ κ₂ g good (listed_pw h f s z eβ eW ok hn ha pk _ κ₁ κ₂ (fun _ => rfl) r g y)⟩

end Sylvanite.Final

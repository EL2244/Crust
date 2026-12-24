import Sylvanite.Proof.Math.Quantum.SeekMain
import Sylvanite.Proof.Math.Quantum.SeekLazy
import Sylvanite.Proof.Math.Quantum.PrfAtSearch
/-! The search with lazy reading, for the settings of the suites. -/
namespace Sylvanite.Final
open Nizk Consts QPrf Quantum Seeding Bridge Model
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (h : C.Fits) (f : ProofFits c k) (s : C.Small c k)
  (z : LazyFits c k) {T : Setting C (proofs C.hashes c k)} (eβ : T.β = bridge h (proofBytes h f))
  (eW : T.W = C.wire c k) {M : Reg Bytes} {a : ℕ} (ok : c.Ok) (hn : c.Norms num(level)) (ha : c.k + c.l ≤ a)
  (pk : c.Picks) (κ : T.PrfKit) {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂]
  (κ₁ : (carve T.β (ok.thin C.hashes hn ha pk)).dom M ↪ K₁) (κ₂ : M.D ↪ K₂)
include s z eβ eW

/-- The algorithm of `seekS` realizes the search on the `D i`, for `D i` that are tame under lazy reading
(`Setting.lazy_omu`, `Setting.lazy_pwPlain`) and for any program `pub` that publishes the key. -/
theorem seeks_lazy {u dl cm}
    (hE : (ok.thin C.hashes hn ha pk).Implements (κ.X (u + 1)))
    (hX : (κ.X (u + 1)).Sound (C.suite _).RelCl dl cm) (Y cc pub)
    {D : ℕ → (T.qmodel M).Adv Srv (Srv.Ans ℕ) Bool} (hD : ∀ i, T.Lazy (D i)) {V}
    (hV : ∀ key, (seekS T (standIn κ.π) (ok.thin C.hashes hn ha pk) (lazyTyped T.β)
      (fun i : Fin (u + 1) => T.restS (D i)) (· = true) key).Cost wQuery V) :
    κ.Seeks (lazyTyped T.β) (ok.thin C.hashes hn ha pk) Y cc pub u D fun key L =>
      Algo.den ((carve T.β _).algo (Carve.dom_dom _ M) κ₁ κ₂ (2 * V + 1) (2 * V + 1)
        (seekS T (standIn κ.π) (ok.thin C.hashes hn ha pk) (lazyTyped T.β)
          (fun i : Fin (u + 1) => T.restS (D i)) (· = true) key) L) :=
  seek_realizes T _ (eβ ▸ thin_single h f ok hn ha pk) hE hX κ₁ κ₂ (fun i => D i) _ rfl hV (ok := fun _ => True)
    (fun a m => by
      generalize pub a m = x
      induction x with
      | pure => exact .pure _ fun _ _ => trivial
      | query _ _ ih => exact .query _ _ ih
      | sample _ _ ih => exact .sample _ _ ih)
    fun key _ O G => val_seek_lazy h f s z T eβ eW ok hn ha pk
      (T.lazy_plain h f s z eβ eW key) _
      (fun n m => Setting.Lazy.slimRest h f s z T eβ eW (hD n) m) _ _ O G

end Sylvanite.Final

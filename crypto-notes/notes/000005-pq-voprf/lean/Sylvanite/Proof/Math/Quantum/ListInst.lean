import Sylvanite.Proof.Math.Quantum.SeekClaims
import Sylvanite.Proof.Math.Quantum.SeekInst
import Sylvanite.Proof.Math.Quantum.AimOps
/-! The claims on lists, for the settings of the suites. -/
namespace Sylvanite.Final
open Nizk Consts QPrf Quantum Seeding Bridge Model
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (h : C.Fits) (f : ProofFits c k) (s : C.Small c k)
  (z : LazyFits c k) {T : Setting C (proofs C.hashes c k)} (eβ : T.β = bridge h (proofBytes h f))
  (eW : T.W = C.wire c k) {M : Reg Bytes} {a : ℕ} {ok : c.Ok} {hn : c.Norms num(level)} {ha : c.k + c.l ≤ a}
  {pk : c.Picks} {κ : T.PrfKit} {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂] {Y cc pub} {n b : ℕ}
  [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)]
  (r : κ.Ready (lazyTyped T.β) (ok.thin C.hashes hn ha pk) Y cc pub n b) (b' : ℕ) {Leak : Type}
  (g : ℕ → Leak) (good)
include s z eβ eW r

theorem searches_lazy (y : LazySizes C c k) (hE : ∀ u, (ok.thin C.hashes hn ha pk).Implements (κ.X u))
    (κ₁ : (carve T.β (ok.thin C.hashes hn ha pk)).dom M ↪ K₁) (κ₂ : M.D ↪ K₂) :
    let U := T.thin (lazyTyped T.β) (ok.thin C.hashes hn ha pk) Y cc pub
    U.UnforgeableAll κ₁ κ₂ (((T.sch.lower T.β.lower).mapLeak g).play good (Qrom M))
      ((T.sch.lower T.β.lower).mapLeak g) ⟨n, b, b'⟩ (U.seekOmu T κ.π g) ∧
    U.GuessingOne κ₁ κ₂ (((T.sch.lower T.β.lower).mapLeak g).play good (Qrom M)) ⟨n, b, b'⟩
      (U.seekPw T κ.π g) :=
  have ⟨_, _, _, hX⟩ := r.prf
  have t := thrifty_lazy h f y eβ ok hn ha pk
  ⟨r.unforgeableAll κ κ₁ κ₂ g good (fun _ _ _ a hu _ _ _ _ _ x => x.withOps (t.seek_omu r.outer hu (a.seeing (Srv.relabel g)) (· = true) _)) fun u _ _ => seeks_lazy h f s z eβ eW ok hn ha pk κ κ₁ κ₂ (hE _)
      (hX _) Y cc pub fun i => T.lazy_omu h f s z eβ eW _ (u + 1) i,
    r.guessingOne κ κ₁ κ₂ g good (fun _ _ _ _ _ a hu hl _ _ _ _ _ x => x.withOps (t.seek_pw r.outer hu (a.seeing (Pw.relabel g)) (hl.seeing _) (· = true) _)) fun m u _ _ => seeks_lazy h f s z eβ eW ok hn ha pk κ κ₁ κ₂ (hE _)
      (hX _) Y cc pub fun i => T.lazy_pwPlain h f s z eβ eW m (u + 1) i⟩

end Sylvanite.Final

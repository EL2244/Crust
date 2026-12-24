import Sylvanite.Proof.Math.Leak.QRedSeek
import Sylvanite.Proof.Math.Leak.QRedLazy
import Sylvanite.Proof.Math.Leak.QAimOps
import Sylvanite.Proof.Math.Quantum.MakerOne
import Sylvanite.Proof.Math.Quantum.SeekInst
/-! The search claims with leakage, for the settings of the suites. -/
namespace Sylvanite.Final.QPrfL
open Nizk Consts QPrf Quantum Seeding Bridge Model Leak
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (h : C.Fits) (f : ProofFits c k) (s : C.Small c k)
  (z : LazyFits c k) {T : Setting C (proofs C.hashes c k)} (eβ : T.β = bridge h (proofBytes h f))
  (eW : T.W = C.wire c k)
include s z eβ eW

theorem lazy_makerL {key} (hk : ShortPk C k key.π) :
    T.LazyMaker (makerL (shows C.hashes c k) T (keptLazy C c k)) key := fun O _ _ =>
  have y := T.progAlikeL h f s z eβ eW O
  ⟨same_ownK T y (fun _ _ => rfl) (fun _ _ => rfl) key hk, fun n => by
    induction n with
    | zero => exact .pure _
    | succ n ih => exact ih.bind fun _ => (same_mkK T y (fun _ _ => rfl) fun _ _ => rfl).bind fun _ => .pure _⟩

variable {M : Reg Bytes} {a : ℕ} {ok : c.Ok} {hn : c.Norms num(level)} {ha : c.k + c.l ≤ a}
  {pk : c.Picks} {κ : T.PrfKit} {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂] {Y cc pub} {n b : ℕ}
  [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)]
  (r : ReadyL (shows C.hashes c k) (keptLazy C c k) κ (lazyTyped T.β) (ok.thin C.hashes hn ha pk) Y cc
    pub n b) (hp : ∀ a mat, (pub a mat).Ends fun o => ∀ key, o = some key → ShortPk C k key.π)
include r hp

theorem searchesL (y : LazySizes C c k) (b' : ℕ) (good) (hE : ∀ u, (ok.thin C.hashes hn ha pk).Implements (κ.X u))
    (κ₁ : (carve T.β (ok.thin C.hashes hn ha pk)).dom M ↪ K₁) (κ₂ : M.D ↪ K₂) :
    let U := T.thin (lazyTyped T.β) (ok.thin C.hashes hn ha pk) Y cc pub
    let L := shows C.hashes c k
    U.UnforgeableAllH κ₁ κ₂ (((T.SL L).lower T.β.lower).play good (Qrom M)) ((T.SL L).lower T.β.lower)
      ⟨n, b, b'⟩ (seekOmuT L T (keptLazy C c k) U κ.π) ∧
    U.GuessingOneH κ₁ κ₂ (((T.SL L).lower T.β.lower).play good (Qrom M)) ⟨n, b, b'⟩
      (seekPwT L T (keptLazy C c k) U κ.π) := by
  obtain ⟨_, _, -, hX, -⟩ := r.calm
  have w : ∀ u (D : ℕ → (T.qmodel M).Adv Srv (Srv.Ans Shown) Bool) V, (∀ i, T.Lazy (D i)) → _ →
      SeeksL _ (keptLazy C c k) κ (lazyTyped T.β) (ok.thin C.hashes hn ha pk) Y cc pub u D _ :=
    fun u D V hD hV => Maker.realizes_single T _ (makerL _ T _)
      (seek_realizesG T _ (makerL _ T _) (eβ ▸ thin_single h f ok hn ha pk) (hE _) (hX _) κ₁ κ₂
        (A := fun i : Fin (u + 1) => restSL _ T (D i)) (B := fun Λ i => restFromL _ T Λ (D i))
        (fun _ _ _ => rfl) (· = true) (V := V) hV hp fun key hk O G =>
          val_seek_lazy h f s z T eβ eW ok hn ha pk (lazy_makerL h f s z eβ eW hk) _
            (fun i m => (hD i).restSL h f s z T eβ eW m) _ _ O G)
  have t := thriftyL_lazy h f y eβ ok hn ha pk
  refine ⟨r.unforgeableAll κ κ₁ κ₂ good (fun _ _ _ a hu _ _ _ _ _ x => x.withOps (t.seek_omu r.outer hu a ..)) ?_,
    r.guessingOne κ κ₁ κ₂ good (fun _ _ _ _ _ a hu hl _ _ _ _ _ x => x.withOps (t.seek_pw r.outer hu a hl ..)) ?_⟩
  · rintro u _ V hV ⟨A, rfl⟩
    exact w u _ V (fun i => T.lazy_omuL h f s z eβ eW A _ i) hV
  · rintro u _ V hV ⟨g, A, rfl⟩
    exact w u _ V (fun i => T.lazy_pwFocusL h f s z eβ eW A g _ i) hV

end Sylvanite.Final.QPrfL

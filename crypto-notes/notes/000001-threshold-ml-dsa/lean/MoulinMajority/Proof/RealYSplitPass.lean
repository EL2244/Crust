import MoulinMajority.Proof.LinkMachBase
import MoulinMajority.Proof.RealYSplitBox
open Common.Hop
noncomputable section
namespace MoulinMajority.ByteMove.YPass
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (raise)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

abbrev XL (G : Setup) := (vault (G := G) false (Party G → Bytes) Bool).comp (core lastB)
abbrev YL := (safe k true).comp (kemGame k)
abbrev ZZ := Empty ⊕ (Empty ⊕ (XL G).Z) ⊕ (YL k).Z
abbrev VV : ZZ k → Type := Two Nothing (Two (Two Nothing (XL G).V) (YL k).V)
def serve2 {β : Type} (p : Prog (Vault G ⊕ Empty) (Two Vault.Reply Nothing) β) (z : (XL G).σ) (t : (YL k).σ) :
    Prog (ZZ k) (VV k) ((β × (XL G).σ) × (YL k).σ) :=
  (p.serve ((XL G).inner Nothing) z).serve ((YL k).inner (Two Nothing (XL G).V)) t
def pairStep (u : Bytes) (n1 n2 : ℕ) : Prog (Vault G ⊕ Empty) (Two Vault.Reply Nothing) Bool := do
  let τ ← askSec (.tag n1 [text "keyed", u]) rfl
  (!·) <$> askSec (.check n2 [text "keyed", u] τ) rfl
variable (gt : (y : ZZ k) → VV k y)
def valT (K u : Bytes) : Stream := gt (.inr (.inr (.inl (ptOf K u))))
theorem pair_fixed (u : Bytes) (n1 n2 : ℕ) (z : (XL G).σ) (t : (YL k).σ) :
    fixed gt (serve2 k (pairStep u n1 n2) z t) =
      PMF.pure ((!decide ((valT k gt (t.1.pairs.getD n1 []) u).read 0 32 = (valT k gt (t.1.pairs.getD n2 []) u).read 0 32), z), t) := by
  rfl
theorem serve2_bind {β γ : Type} (p : Prog (Vault G ⊕ Empty) (Two Vault.Reply Nothing) β)
    (f : β → Prog (Vault G ⊕ Empty) (Two Vault.Reply Nothing) γ) (z : (XL G).σ) (t : (YL k).σ) :
    serve2 k (p >>= f) z t = serve2 k p z t >>= fun r => serve2 k (f r.1.1) r.1.2 r.2 := by
  unfold serve2
  show Prog.serve _ (Prog.serve _ (p.bind f) z) t = _
  rw [Law.serve_bind, Law.serve_bind]
  rfl
abbrev Rc (G : Setup) := Party G × Bytes × KeyInfo × (Party G → ℕ)
theorem list_fixed (u : Bytes) (L : List (Rc G × Rc G)) (z : (XL G).σ) (t : (YL k).σ) :
    fixed gt (serve2 k (L.mapM fun p => pairStep u (p.1.2.2.2 p.2.1) (p.2.2.2.2 p.1.1)) z t) =
      PMF.pure ((L.map fun p => !decide ((valT k gt (t.1.pairs.getD (p.1.2.2.2 p.2.1) []) u).read 0 32 =
        (valT k gt (t.1.pairs.getD (p.2.2.2.2 p.1.1) []) u).read 0 32), z), t) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [List.mapM_cons, serve2_bind, fixed_bind, pair_fixed, PMF.pure_bind]
    dsimp only
    rw [serve2_bind, fixed_bind, ih, PMF.pure_bind]
    rfl
def fails (w : Wires G) (s : Safe G) (u : Bytes) : Bool :=
  (((w.stored ×ˢ w.stored).filter fun p => SameKey p.1 p.2).map fun p =>
    !decide ((valT k gt (s.pairs.getD (p.1.2.2.2 p.2.1) []) u).read 0 32 =
      (valT k gt (s.pairs.getD (p.2.2.2.2 p.1.1) []) u).read 0 32)).any id
theorem probe_fixed (w : Wires G) (z : (XL G).σ) (t : (YL k).σ) :
    fixed gt (serve2 k (probe w) z t) = (unif (Fin 64 → Fin 256)).map fun u => ((fails k gt w t.1 (List.ofFn u), z), t) := by
  unfold probe
  rw [serve2_bind, fixed_bind]
  have hf : fixed gt (serve2 k (fresh 64 : Prog (Vault G ⊕ Empty) (Two Vault.Reply Nothing) Bytes) z t) =
      (unif (Fin 64 → Fin 256)).map fun u => ((List.ofFn u, z), t) := rfl
  rw [hf, PMF.bind_map, ← PMF.bind_pure_comp]
  congr 1
  funext u
  show fixed gt (serve2 k ((List.mapM (fun (p : Rc G × Rc G) => pairStep (List.ofFn u) (p.1.2.2.2 p.2.1) (p.2.2.2.2 p.1.1)) ((w.stored ×ˢ w.stored).filter fun p => SameKey p.1 p.2)) >>= fun bs => pure (bs.any id)) z t) = _
  rw [serve2_bind, fixed_bind, list_fixed, PMF.pure_bind]
  rfl
theorem last_fixed (w : Wires G) (z : (XL G).σ) (t : (YL k).σ) :
    fixed gt ((Prog.serve ((XL G).inner Nothing) (probe w) z >>= fun r => right ((XL G).last r.1 r.2)).serve
      ((YL k).inner (Two Nothing (XL G).V)) t >>= fun r => right ((YL k).last r.1 r.2)) =
      (fixed gt (serve2 k (probe w) z t)).map fun r => r.1.1 := by
  rw [Linking.Mch.serve_bind', fixed_bind, fixed_bind, PMF.bind_bind]
  show _ = (fixed gt (serve2 k (probe w) z t)).bind (PMF.pure ∘ fun r => r.1.1)
  congr 1
  funext r
  exact PMF.pure_bind _ _
end MoulinMajority.ByteMove.YPass

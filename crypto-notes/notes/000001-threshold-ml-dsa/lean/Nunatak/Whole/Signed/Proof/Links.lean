import Nunatak.Whole.Signed.Statement
import Common.Tools.Encoding
import Common.Ladder.Proof.Ring
/-! # ML-DSA-65 with keys as bytes has the unforgeability of the stock game -/
noncomputable section
namespace Nunatak.Whole.Signed
open Classical Function Common Nunatak.Protocol Nunatak.Engine
variable (H : Bytes → Out) (expandA : Rho → Mat) (P : ℕ)
theorem encode_injective : Injective fun x => (expanded expandA x).encode := fun _ _ h =>
  Prod.ext (PK.encode_inj h).1 (PK.encode_inj h).2
/-- The verifier on the bytes of a key is the stock verifier under that key. -/
theorem verify_encode (rho : Rho) (t : Vec 6 Fq) : (mldsa H expandA P).verify (PK.of (rho, expandA rho) t).encode =
    accepts (World.plain H expandA).hash 55 (.of (rho, expandA rho) t) := by
  funext m σ
  exact congrArg (fun o : Option _ => o.elim (pure False) fun x => accepts (World.plain H expandA).hash 55 (expanded expandA x) m σ)
    (partialInv_left (encode_injective expandA) (rho, high t))
theorem verify_noDraw (k m σ) : NoDraw ((mldsa H expandA P).verify k m σ) := by
  dsimp only
  cases partialInv (fun x => (expanded expandA x).encode) k <;> exact trivial
theorem euf_bytes (B : (mldsa H expandA P).Forger (Bytes × Sig)) : (mldsa H expandA P).euf .closed B =
    (World.plain H expandA).euf65 false P (encoded B) := by
  refine congrArg Env.closed.Pr (congrArg (Prog.draw (unif Rho)) (funext fun rho => congrArg (Prog.draw Stock.key) (funext fun s => ?_)))
  let t := shown false (image (expandA rho) s)
  let run (h : (x : Empty ⊕ Bytes) → List (Bytes × Option Sig) →
      Prog Empty (fun _ => Unit) (Two (fun _ => Unit) (fun _ => Option Sig) x × List (Bytes × Option Sig)))
      (v : Bytes → Sig → Prog Empty (fun _ => Unit) Prop) : Prog Empty (fun _ => Unit) Prop :=
    (B (PK.of (rho, expandA rho) t).encode).serve h [] >>= fun r => v r.1.1 r.1.2 >>= fun a => pure (a ∧ r.1.1 ∉ r.2.map Prod.fst)
  have e : (mldsa H expandA P).oracle ((rho, expandA rho), s) =
      ((World.plain H expandA).mldsa false Stock.key P 55).oracle ((rho, expandA rho), s) := by
    funext x l; cases x <;> rfl
  show run _ ((mldsa H expandA P).verify (PK.of (rho, expandA rho) t).encode) =
    run _ (accepts (World.plain H expandA).hash 55 (.of (rho, expandA rho) t))
  exact congrArg₂ run e (verify_encode H expandA P rho t)
theorem atMldsa : AtMldsa := by
  intro _ H expandA G κ P F M e e' L L' C D nm Mac Fw prf c code pt strong B n d q hc inj dg link
  refine ⟨⟨verify_noDraw H expandA P, hc⟩, ?_⟩
  rw [binding, if_pos ⟨pt, inj, rfl⟩, forgeries, Keygen.Signed.forgeries, euf_bytes, euf_bytes]
end Nunatak.Whole.Signed

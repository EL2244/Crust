import Flurry.Proof.PathsBase
import Flurry.Proof.Base.BaseOra
import Flurry.Statement.Vectors
import ShortLived.Commit
import Common.OracleGames.Proof.Count
import Common.Prog
import Common.Oracle
import Common.OracleGames.Statement.Relay
import Common.OracleGames.Proof.RelayTop
import Common.Tools.Prog
import Common.Laws
/-! # Relays with no side oracle -/
noncomputable section
namespace Flurry.Paths
open Classical Finset Function
open Common hiding map_bind bind_assoc calls_mono calls_bind calls_map
variable {Q Gm α σ : Type} {R : Q → Type} {RG : Gm → Type} {w : ℕ}

abbrev Nothing : Empty → Type := fun _ => Unit
def inject (p : Prog Gm RG α) : Prog (Gm ⊕ Empty) (Two RG Nothing) α := p.via fun g => call (Sum.inl g)
/-- The relay of a host that calls the game alone. -/
def sideless (start : σ) (h : (x : Q) → σ → Prog Gm RG (R x × σ)) : Relay R RG :=
  ⟨σ, Empty, Nothing, fun _ => pure (), start, fun x s => inject (h x s)⟩
theorem down_inject (p : Prog Gm RG α) (T) : down (V := Nothing) (fun _ => pure ()) (inject p) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask g k ih => exact congrArg (Prog.ask g) (funext ih)
theorem sideless_run (start : σ) (h : (x : Q) → σ → Prog Gm RG (R x × σ)) (p : Prog Q R α) :
    (sideless start h).run p = Prod.fst <$> p.serve h start := by
  have e : (Prod.fst <$> p.serve (fun x s => inject (h x s)) start) = inject (Prod.fst <$> p.serve h start) := by
    rw [inject, Common.via_map, Common.via_serve]; rfl
  show Prod.fst <$> (Prod.fst <$> p.serve (fun x s => inject (h x s)) start).serve
    (keeps (V' := Nothing) fun _ => pure ()) (fun _ => none) = _
  rw [e, serve_keeps, down_inject, Functor.map_map]; exact id_map' _
theorem calls_inject {c : Gm → Bool} {p : Prog Gm RG α} {k : ℕ} (h : Law.Calls c p k) :
    Law.Calls (Sum.elim c fun _ => false) (inject p) k := by
  induction p generalizing k with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (h b hb)
  | ask g f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
end Flurry.Paths

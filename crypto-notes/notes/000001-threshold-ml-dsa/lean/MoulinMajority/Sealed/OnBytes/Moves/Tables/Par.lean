import MoulinMajority.Sealed.OnBytes.Moves.Tables.GamesLog
import MoulinMajority.Sealed.OnBytes.Moves.Tables.Pins
/-! # The game with given readings, as one program -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

variable (T : Site) (K : MoulinMajority.Kem) (win : Goal (layered (wire G)) α) {Z : Type} {V : Z → Type}
/-- The run after the set-up y, where w stands. -/
def parRun (w : Pinned G) (left : (z : Octet G) → Prog Z V (Octet.Ans G z)) (right : (z : Oracle G) → Tops → Prog Z V (Oracle.Ans G z × Tops))
    (A : Threshold.Adversary (onBytes T K G) α) (y : Dealt T K G) : Prog Z V Prop :=
  (A (begun (onBytes T K G) G.corrupt y).1).serve (answering T K w left right) (begun (onBytes T K G) G.corrupt y).2 >>= fun r => ending T K w left win r.1 r.2
theorem serve_par {Q σ τ : Type} {R : Q → Type} (H : τ → (x : Q) → σ → Prog Z V (R x × σ)) (w : τ) (p : Prog Q R β) (c : σ) :
    p.serve (fun x (s : σ × τ) => (fun y => (y.1, y.2, s.2)) <$> H s.2 x s.1) (c, w) = (fun y => (y.1, y.2, w)) <$> p.serve (H w) c := by
  induction p generalizing c with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b c)
  | ask x k ih =>
    show (((fun y : R x × σ => (y.1, y.2, w)) <$> H w x c) >>= fun y : R x × σ × τ => (k y.1).serve _ y.2) = _ <$> (H w x c >>= fun y => (k y.1).serve (H w) y.2)
    rw [bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun y => ih y.1 y.2)
theorem chance_run (ν : (z : Z) → PMF (V z)) (left : Pinned G → (z : Octet G) → Prog Z V (Octet.Ans G z))
    (right : Pinned G → (z : Oracle G) → Tops → Prog Z V (Oracle.Ans G z × Tops)) (A) : (parGame T K win ν left right).chance A =
    (lazy ν (drawn T K fun y w => parRun T K win w (left w) (right w) A y) (fun _ => none) True).toReal := by
  rw [parGame, chance_on, ← lazy_decide]
  refine congrArg (fun p => (lazy ν p (fun _ => none) true).toReal) ?_
  refine congrArg (Prog.draw _) (funext fun u => congrArg (Prog.draw _) (funext fun hedge => congrArg (Prog.draw _) (funext fun x =>
    congrArg (Prog.draw _) (funext fun c => ?_))))
  show (Prog.serve _ _ (_, _) >>= _) = _ <$> parRun T K win _ _ _ A _
  rw [serve_par (fun w => answering T K w (left w) (right w)), bind_map_left, parRun, _root_.map_bind]
section Via
variable {T K win} {Z' : Type} {V' : Z' → Type} {w : Pinned G} {left : (z : Octet G) → Prog Z V (Octet.Ans G z)}
  {right : (z : Oracle G) → Tops → Prog Z V (Oracle.Ans G z × Tops)} (r : (z : Z) → Prog Z' V' (V z))
theorem via_answering (x c) : (answering T K w left right x c).via r = answering T K w (fun z => (left z).via r) (fun z l => (right z l).via r) x c := by
  cases x with
  | oracle z => exact Hop.via_map ..
  | corrupt i => rfl
  | ideal b j => rfl
  | step i run x =>
    rw [answering, answering]; split_ifs
    · rw [Hop.via_bind, Common.via_via]
      exact congrArg _ (funext fun o => by rw [Hop.via_map, Hop.via_serve])
    · rfl
theorem via_ending (a c) : (ending T K w left win a c).via r = ending T K w (fun z => (left z).via r) win a c := by
  rw [ending, ending, Hop.via_map]; exact congrArg _ (Common.via_via ..)
theorem via_parRun (A y) : (parRun T K win w left right A y).via r = parRun T K win w (fun z => (left z).via r) (fun z l => (right z l).via r) A y := by
  simp only [parRun, Hop.via_bind, Hop.via_serve, via_answering, via_ending]
end Via
/-- Two hosts that answer alike while an invariant holds give the same runs. -/
theorem serve_same {Q σ : Type} {R : Q → Type} {g : (z : Z) → V z} {H H' : (x : Q) → σ → Prog Z V (R x × σ)} (Inv : σ → Prop)
    (same : ∀ x c, Inv c → fixed g (H x c) = fixed g (H' x c)) (keeps : ∀ x c, Inv c → Leaves (fun y => Inv y.2) (H' x c)) (p : Prog Q R β) (c) (h : Inv c) :
    fixed g (p.serve H c) = fixed g (p.serve H' c) := by
  induction p generalizing c with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b c h)
  | ask x k ih =>
    refine (fixed_bind ..).trans (Eq.trans ?_ (fixed_bind ..).symm)
    rw [same x c h]
    exact Common.bind_congr_support _ fun y m => ih y.1 y.2 (leaves_at (keeps x c h) y m)
theorem bind_le {p : PMF β} {f f' : β → PMF Prop} {ε : β → ℝ≥0∞} (h : ∀ b, f b True ≤ f' b True + ε b) : p.bind f True ≤ p.bind f' True + avg p ε := by
  rw [PMF.bind_apply, PMF.bind_apply, avg, ← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun b => (mul_le_mul_right (h b) _).trans_eq (mul_add ..)
end MoulinMajority.Sealed.OnBytes.Moves.Making

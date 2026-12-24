import Common.Hops.Proof.On
import Common.Tools.Prog
import Rime.Proof.OpenSessions.Plan
open Common Common.Hop
noncomputable section
namespace Rime.Sess
open Classical Function Shared.Games Common
variable {Q Q' Q'' Z α β : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type} {ℓ : Line}
theorem via_via (r : (x : Q) → Prog Q' R' (R x)) (r' : (x : Q') → Prog Q'' R'' (R' x)) (p : Prog Q R α) :
    (p.via r).via r' = p.via fun x => (r x).via r' := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact (Hop.via_bind r' (r x) _).trans (congrArg _ (funext ih))
theorem call_via (p : Prog Q R α) : p.via call = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
variable (r : (x : Q) → Prog Q' R' (R x))
theorem each_via {n : ℕ} (f : Fin n → Prog Q R α) : (each n f).via r = each n fun i => (f i).via r := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, Hop.via_bind, Hop.via_pure, ih]
theorem via_steer (f : Bytes → Prog Q R Out) (A t h mu w) : (steer f A t h mu w).via r = steer (fun y => (f y).via r) A t h mu w := by
  simp only [steer, Hop.via_bind, each_via, Hop.via_map, Hop.via_pure]
theorem via_pointOf (f : Bytes → Prog Q R Out) (k msg y) : (pointOf f k msg y).via r = pointOf (fun y => (f y).via r) k msg y := by
  unfold pointOf
  cases Strong.sigDecode y with
  | none => rfl
  | some s => simp only [Option.elim, verify, recompute, digest, Hop.via_bind, Hop.via_pure]
theorem via_twice (next : Prog Q R Strings) (P : Place) : (twice (ℓ := ℓ) next P).via r = twice (next.via r) P := by
  simp only [twice, Hop.via_map, each_via, Hop.via_bind]
  refine congrArg _ (congrArg _ (funext fun _ => congrArg _ (funext fun x => ?_)))
  cases gaussianSample (32 * P.V, 1) (P.V, 1) x with
  | none => exact Hop.via_map ..
  | some y => rfl
theorem via_boxAnswer (W : World ℓ.n) (f : Bytes → Prog Q R Out) (draw x s) :
    (boxAnswer W f draw x s).via r = boxAnswer W (fun y => (f y).via r) (fun P => (draw P).via r) x s := by
  obtain ⟨s, won⟩ := s
  cases x
  case bind =>
    simp only [boxAnswer]
    split
    · split
      · rw [Hop.via_bind]; congr; funext o
        cases o with
        | none => rfl
        | some x => simp only [Hop.via_bind, each_via, via_steer, Hop.via_pure]
      · rfl
    · rfl
  all_goals simp only [boxAnswer, Hop.via_map, via_via]
theorem via_boxLast (f : Bytes → Prog Q R Out) (weak o) (s : Tries.State ℓ × Bool) :
    (boxLast f weak o s).via r = boxLast (fun y => (f y).via r) weak o s := by
  unfold boxLast
  split; rfl
  cases s.1.key with
  | none => rfl
  | some t => simp only [Option.elim, Hop.via_map, via_pointOf]
def drawn' (μ : PMF β) (φ : β → α) : (c : Unit ⊕ Z) → Prog (Empty ⊕ Z) (Common.Two Nothing V) (Common.Two (fun _ => α) V c)
  | .inl _ => φ <$> sample μ | .inr z => call (Sum.inr z)
theorem via_keeps {γ : Type} (ν : (z : Z) → PMF (V z)) (μ : PMF β) (φ : β → α) (p : Prog (Unit ⊕ Z) (Common.Two (fun _ => α) V) γ) (T) :
    (p.serve (keeps ν) T).via (fun _ => (φ <$> sample μ : Prog Empty Nothing α)) = (p.via (drawn' μ φ)).serve (keeps ν) T := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b T)
  | ask y k ih =>
    rcases y with u | z
    · exact congrArg (Prog.draw μ) (funext fun b => ih (φ b) T)
    · show Prog.via _ ((keeps ν (.inr z) T).bind _) = (keeps ν (.inr z) T).bind _
      cases h : T z with
      | some v => simp only [keeps, h]; exact ih v T
      | none => simp only [keeps, h]; exact congrArg (Prog.draw (ν z)) (funext fun v => ih v _)
def boxBy (W : World ℓ.n) (weak : Bool) (draw : Place → P (Option (Fin ℓ.K → Pair))) :
    Game (Key × Mat) (Tries.Call.Reply (ℓ := ℓ)) (Bytes × Bytes) :=
  .on (V := fun _ => Out) fipsLaw boxFirst (boxAnswer W call draw) (boxLast call weak)
theorem odds_streams (W : World ℓ.n) (weak : Bool) (B) (μ : PMF β) (φ : β → Strings) :
    odds (((toStreams ℓ W weak).run B ()).via fun _ => φ <$> sample μ) = (boxBy W weak (twice (φ <$> sample μ))).chance B := by
  have l : (toStreams ℓ W weak).run B () = aside fipsLaw (play boxFirst (boxAnswer W (fun y => call (Sum.inr y)) (twice (above ())))
    (boxLast (fun y => call (Sum.inr y)) weak) B) := rfl
  have r : (boxBy W weak (twice (φ <$> sample μ))).run B () = aside fipsLaw (play (lower boxFirst)
    (fun x s => lower (boxAnswer W call (twice (φ <$> sample μ)) x s)) (fun a s => lower (boxLast call weak a s)) B) := rfl
  have f {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (r : (x : Q) → Prog Q' R' (R x)) : (boxFirst (ℓ := ℓ)).via r = boxFirst := rfl
  rw [Game.chance, l, r, aside, aside, Hop.via_map, via_keeps, via_play]
  simp only [lower, via_boxAnswer, via_boxLast, via_twice, f]
  rfl
end Rime.Sess

import Common.Hops.Proof.On
import Moulin.Proof.Gauss.Core.CallBase
open Common.Hop
noncomputable section
namespace Shared.Gauss.Core.Anew
open Classical Function Common
variable {S I Q α β σ : Type}
abbrev Low (S : Type) := Prog (Redraw.Call Bytes S ⊕ Empty) (Two (Redraw.Call.Reply Out) Nothing)
def askLow (y : Bytes) : Low S Out := call (Sum.inl (Redraw.Call.ask y))
variable (m : ℕ) (ε : ℝ) (new : Bool)
def low : (x : Redraw.Call Bytes S) → ℕ × Cover → P (Redraw.Call.Reply Out x × ℕ × Cover)
  | .ask x, s => (·, s) <$> (s.2 x).elim (call x) pure
  | .set p, s => if s.1 < m ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal ε then
      .draw p fun z => .draw (unif (Fin z.1.length → Out)) fun y => .ret (some z, s.1 + 1, if new then Redraw.write s.2 z.1 y else s.2)
    else .ret (none, s)
theorem game_eq : Redraw.game (X := Bytes) (S := S) Out new m ε = Game.on (fun _ : Bytes => unif Out)
    (pure ((), 0, fun _ => none)) (low m ε new) fun b _ => pure b := by
  unfold Redraw.game Hop.box; congr 1
  · funext x s; cases x <;> rfl
  · funext b s; simp
variable (g : (z : Empty ⊕ Bytes) → Two Nothing (fun _ => Out) z)
theorem fixed_second (q : P α) : fixed g (second q) = fixed (fun y => g (.inr y)) q := by
  induction q with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask y k ih => exact ih _
theorem fixed_route (q : P α) : fixed g (q.via fun z => id <$> call (Sum.inr z)) = fixed (fun y => g (.inr y)) q :=
  fixed_second g q
def down (p : Low S α) (t : ℕ × Cover) : PMF (α × ℕ × Cover) := fixed g (p.serve (under Nothing (low m ε new)) t)
theorem down_bind (p : Low S α) (f : α → Low S β) (t) :
    down m ε new g (p >>= f) t = (down m ε new g p t).bind fun r => down m ε new g (f r.1) r.2 :=
  (congrArg (fixed g) (Law.serve_bind p f t)).trans (fixed_bind ..)
theorem down_ask (x : Redraw.Call Bytes S) (k : Redraw.Call.Reply Out x → Low S α) (t) : down m ε new g (.ask (.inl x) k) t =
    (fixed (fun y => g (.inr y)) (low m ε new x t)).bind fun r => down m ε new g (k r.1) r.2 :=
  (fixed_bind ..).trans (congrArg (PMF.bind · _) (fixed_second ..))
theorem down_askLow (y : Bytes) (t) : down (S := S) m ε new g (askLow y) t = .pure (look (fun y => g (.inr y)) t.2 y, t) := by
  refine (down_ask ..).trans ((congrArg (PMF.bind · _) (?_ : _ = PMF.pure (look (fun y => g (.inr y)) t.2 y, t))).trans (PMF.pure_bind ..))
  exact (fixed_map ..).trans ((congrArg _ (fixed_peek _ t.2 y)).trans (PMF.pure_map ..))
instance (z : Empty ⊕ Bytes) : Countable (Two Nothing (fun _ => Out) z) := by cases z <;> infer_instance

abbrev asks : Redraw.Call Bytes S ⊕ Empty → Bool := onBelow (· matches .ask _)
end Shared.Gauss.Core.Anew

import Common.Laws
import Ml87.Glaze.Moulin.Engine.Simulator
-- A copy of `Moulin.Proof.Engine.BridgeUp`, cut to what is used here, with no constant changed.
open Common Common.Coin
noncomputable section
namespace Moulin.Engine.Bridge
open Classical Finset
variable {G : Setup} {F : Face G} {α β γ : Type}

abbrev More (F : Face G) (α : Type) := F.Q ⊕ PMF ℕ ⊕ α
abbrev More.Reply : More F α → Type | .inl x => F.R x | .inr (.inl _) => ℕ | .inr (.inr _) => Unit
def rename : Coin.Prog F.Q F.R β → Coin.Prog (More F α) More.Reply β
  | .ret b => .ret b
  | .coin n k => .coin n fun i => rename (k i)
  | .ask x k => .ask (.inl x) fun r => rename (k r)
abbrev more (F : Face G) (α : Type) : Face G :=
  ⟨More F α, F.W, F.I, F.T, More.Reply, Sum.elim F.outer fun _ => True, fun v x => rename (F.box v x)⟩
def up : Mid F β → Mid (more F α) β
  | .ret b => .ret b
  | .coin n k => .coin n fun i => up (k i)
  | .ask (.base x) k => .ask (.base (.inl x)) fun r => up (k r)
  | .ask (.draw e l) k => .ask (.draw e l) fun r => up (k r)
  | .ask (.enter v e) k => .ask (.enter v e) fun r => up (k r)
theorem up_pure (b : β) : up (α := α) (pure b : Mid F β) = pure b := rfl
theorem up_bind (p : Mid F β) (f : β → Mid F γ) : up (α := α) (p >>= f) = up p >>= fun b => up (f b) := by
  induction p with
  | ret b => rfl
  | coin n k ih => exact congrArg (Prog.coin n) (funext ih)
  | ask x k ih => cases x <;> exact congrArg (Coin.Prog.ask _) (funext ih)
theorem up_map (f : β → γ) (p : Mid F β) : up (α := α) (f <$> p) = f <$> up p := up_bind p _
theorem up_inTop (p : Coin.Prog F.Q F.R β) : up (α := α) (inTop F p) = inTop (more F α) (rename p) := by
  induction p with
  | ret b => rfl
  | coin n k ih => exact congrArg (Prog.coin n) (funext ih)
  | ask x k ih => exact congrArg (Coin.Prog.ask _) (funext ih)
theorem up_advance (e : Bool) (p : PartyProg G β) : up (α := α) (advance (F := F) e p) = advance e p := by
  induction p with
  | ret b => rfl
  | coin n k ih => exact congrArg (Prog.coin n) (funext ih)
  | ask x k ih =>
    cases x with
    | draw l => exact congrArg (Coin.Prog.ask _) (funext ih)
    | send m => rfl
theorem up_each {n : ℕ} (p : Fin n → Mid F β) : up (α := α) (each n p) = each n fun i => up (p i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, up_bind, up_pure, ih]
theorem up_family {ι : Type} [Fintype ι] (p : ι → Mid F β) : up (α := α) (family p) = family fun i => up (p i) := by
  simp only [family, up_map, up_each]
theorem up_plant : up (α := α) (trapdoor : Mid F _) = trapdoor := by
  simp only [trapdoor, up_family, up_bind, up_pure, elt, up_map, up_each]; rfl
theorem up_below (N : ℕ) : up (α := α) (below N : Mid F ℤ) = below N := rfl
theorem up_string : up (α := α) (crs : Mid F (Crs G)) = crs := by
  simp only [crs, up_family, up_bind, up_pure, elt, up_map, up_each, up_below]
def upMode (μ : Mode F) : Mode (more F α) := ⟨μ.code, μ.exact, μ.read, μ.stops, μ.points, fun w c a v => up (μ.pass w c a v)⟩
variable (ρ : Rules G) (s : Crs G) (μ : Mode F)
theorem up_real : upMode (α := α) (real ρ s : Mode F) = real ρ s := by
  unfold upMode real
  congr 1
  funext w c a v
  dsimp only
  cases w.entry ρ s a <;> rfl
theorem up_boxed (w : World G) (a : Run G) (v : F.W) : up (α := α) (w.finalCall ρ s a v) = w.finalCall (F := more F α) ρ s a v := by
  unfold World.finalCall
  rcases a.kept with _ | κ
  · rfl
  · dsimp only
    rcases κ.out with _ | out
    · rfl
    · exact up_inTop _
theorem up_hybrid (π : Trapdoor G) (i own back) : upMode (α := α) (hybrid ρ s π i own back : Mode F) = hybrid ρ s π i own back := by
  unfold upMode hybrid
  congr 1
  funext w c a v
  dsimp only
  split_ifs
  · exact up_boxed (F := F) ρ s w a v
  · exact congrFun (congrFun (congrFun (congrFun (congrArg Mode.pass (up_real (α := α) ρ s)) w) c) a) v
theorem up_settle (w : World G) (c a p) : up (α := α) (w.settle μ c a p) = w.settle (upMode μ) c a p := by
  unfold World.settle
  rw [up_bind, up_advance]
  refine congrArg _ (funext fun r => ?_)
  rcases r with (_ | _) | ⟨m, k⟩ <;> rfl
theorem up_four (w : World G) (d) : up (α := α) (w.four μ d) = w.four (upMode μ) d := by
  unfold World.four
  cases w.fours.lookup d.near
  · exact (up_map _ _).trans (congrArg _ (up_inTop _))
  · rfl
theorem up_base (x : F.Q) (w) : up (α := α) (answer ρ s μ (.base x) w) = answer ρ s (upMode μ) (.base (.inl x)) w := by
  simp only [answer, Sum.elim_inl, apply_ite up]; rfl
theorem up_start (j t w) : up (α := α) (answer ρ s μ (.start j t) w) = answer ρ s (upMode μ) (.start j t) w := by
  simp only [answer, apply_ite up, up_bind, up_advance, up_pure]
  congr 2
  funext r
  rcases r with x | _
  · exact up_settle μ _ _ _ _
  · rfl
theorem up_reply (c r h o w) : up (α := α) (answer ρ s μ (.reply c r h o) w) = answer ρ s (upMode μ) (.reply c r h o) w := by
  simp only [answer]
  rcases w.runs[c]? with _ | a
  · rfl
  dsimp only
  rcases a.wait with _ | ⟨e, k⟩
  · rfl
  simp only [apply_ite up, up_bind, up_pure, up_four, up_settle]
  rfl
theorem up_coin (e d w) : up (α := α) (answer ρ s μ (.coin e d) w) = answer ρ s (upMode μ) (.coin e d) w := by
  simp only [answer, apply_ite up, up_map, up_four, up_pure]
theorem up_gate (c v w) : up (α := α) (answer ρ s μ (.pass c v) w) = answer ρ s (upMode μ) (.pass c v) w := by
  simp only [answer]
  rcases w.runs[c]? with _ | a
  · rfl
  simp only [apply_ite up, up_map, up_pure]
  rfl
theorem up_audit (c w) : up (α := α) (answer ρ s μ (.audit c) w) = answer ρ s (upMode μ) (.audit c) w := rfl
theorem up_look (w) : up (α := α) (answer ρ s μ .look w) = answer ρ s (upMode μ) .look w := rfl
end Moulin.Engine.Bridge

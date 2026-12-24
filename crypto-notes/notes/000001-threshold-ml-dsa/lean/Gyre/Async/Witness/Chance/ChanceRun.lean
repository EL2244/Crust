import Gyre.Async.Proof.Arith.Wit1
import Gyre.Async.Proof.Keys.CoverText
import Gyre.Async.Witness.Chance.Spec
open Gyre.Async.Coupling Gyre.Async.Game Common Common.Coin
noncomputable section
namespace Gyre.Async.Digests.Witness
open Gyre.Async.Arith Gyre.Async.Arith.Witness Gyre.Async.Base Gyre.Async.Base.Cover Classical Filter
variable {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L) (H : Bytes → Common.Out)

def script (f : Forgery) : List (Act ℕ (V L)) → Coin.Prog (Call₂ (V L)) Call₂.Reply Forgery
  | [] => .ret f
  | a :: acts => .ask (.old (.act a)) fun _ => script f acts
omit [Algebra Fq L] in
theorem script_bounded (f : Forgery) (acts : List (Act ℕ (V L))) : Bounded (fun _ => script f acts) 0 acts.length := by
  intro u
  induction acts with
  | nil => exact ⟨trivial, trivial⟩
  | cons a acts ih => exact ⟨⟨le_rfl, fun _ => ih.1⟩, ⟨Nat.le_add_left 1 _, fun _ => ih.2⟩⟩
theorem accepted_eq (τ υ ς c σ a) :
    accepted p H τ υ ς c σ a = (named p (p.hide σ).procs a).bind (p.move τ ς (c.step .none) · σ) := by
  simp only [accepted, reply]
  cases (named p (p.hide σ).procs a).bind (p.move τ ς (c.step .none) · σ) <;> rfl
theorem under_script {h τ υ ς c} (f : Forgery) : ∀ (acts : List (Act ℕ (V L))) σ σ',
    acts.foldlM (accepted p H τ υ ς c) σ = some σ' →
    Under h ((script f acts).serve (fun x σ => pure (reply p H τ υ ς (c.step .none) x σ)) σ) (f, σ')
  | [], σ, σ', e => by cases e; exact .ret _
  | a :: acts, σ, σ', e => by
    obtain ⟨σ₁, e₁, e₂⟩ := Option.bind_eq_some_iff.1 (show (accepted p H τ υ ς c σ a).bind _ = some σ' from e)
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e₁
    exact under_script f acts _ σ' e₂

theorem run_loc (u : Public) (τ₀ υ ς π) (acts : List (Act ℕ (V L))) (σ) : Loc (near τ₀) τ₀ fun τ =>
    (acts.foldlM (accepted p H τ υ ς (p.game u H τ υ π)) σ).map fun σ' => (σ', p.keysIn u (p.game u H τ υ π) σ') := by
  refine Loc.omap ?_ fun σ' => Loc.comp (σ', ·) (Cover.keysIn_loc (τ := fun t => t) (υ := fun _ => υ)
    (π := fun _ => π) (H := fun _ => H) p u (read_near τ₀) (fun _ => .const _) (fun _ => .const _) (fun _ => rfl) σ')
  induction acts generalizing σ with
  | nil => exact .const _
  | cons a acts ih =>
    refine Loc.bind (o := fun τ => accepted p H τ υ ς (p.game u H τ υ π) σ a) ?_ ih
    simp only [accepted_eq]
    exact Loc.bind (.const _) fun a' => Cover.move_loc (τ := fun t => t) (υ := fun _ => υ) (ς := fun _ => ς)
      (π := fun _ => π) (H := fun _ => H) p u (read_near τ₀) (fun _ => .const _) (fun _ => .const _) (fun _ => .const _)
      (fun _ => rfl) a' σ
def cut (τ₀ : Place (V L) → V L) (S : Game.Inputs L) : Place (V L) → V L := plain (inField sidOf (table S.1.1 fun x => τ₀ x))
theorem cut_near {τ₀ : Place (V L) → V L} (h : inField sidOf τ₀ = τ₀) : Tendsto (cut τ₀) atTop (near (plain τ₀)) := by
  refine tendsto_pi.2 fun x => tendsto_pure.2 ?_
  filter_upwards [eventually_ge_atTop ((({x}, ∅, ∅), ∅) : Game.Inputs L)] with S hS
  have e : inField sidOf (table S.1.1 fun x => τ₀ x) x = τ₀ x := by
    have e : table S.1.1 (fun x => τ₀ x) x = τ₀ x := dif_pos (hS.1.1 (Finset.mem_singleton_self x))
    refine Eq.trans (funext fun c => ?_) (congrFun h x)
    exact congrArg (fun v : V L => (onto L (degree (sidOf x).committee) (v c) : L)) e
  cases x <;> first | rfl | exact e
theorem table_zero {X Y : Type} [Zero Y] (S : Finset X) : table S (0 : S → Y) = 0 := funext fun x => by
  unfold table
  split <;> rfl
theorem inField_zero {X : Type} (sid : X → Sid ℕ (V L)) : inField sid 0 = 0 := funext fun x => funext fun c => by
  simp [inField]

variable [Fintype L] (Ex : Game.Rho → Arith.Mat) (S : Game.Inputs L) (𝒜 : Adv L)
def played (last : Public → Ctx Fq (V L) ℕ → State ℕ (V L) → Forgery → Coin.P Bool) : Coin.P Bool := do
  let u : Public := (← Coin.unif Com, ← Coin.unif (Omega → Game.Rho), Ex)
  let τ := plain (inField sidOf (table S.1.1 (← Coin.unif (S.1.1 → V L))))
  let υ := inField (·.s) (table S.1.2.1 (← Coin.unif (S.1.2.1 → V L)))
  let ς := bytes S.1.2.2 (← Coin.unif (S.1.2.2 → Fin (2 ^ 256))); let π := table S.2 (← Coin.unif (S.2 → V L))
  let c := p.game u H τ υ π
  let (f, σ) ← (𝒜 u).serve (fun x σ => pure (reply p H τ υ ς (c.step .none) x σ)) .init
  last u c σ f
theorem played_pos {u : Public} {τ₀ acts σ f last} (he : u.2.2 = Ex)
    (run : List.foldlM (accepted p H (cut τ₀ S) 0 0 (p.game u H (cut τ₀ S) 0 0)) .init acts = some σ)
    (h : last u (p.game u H (cut τ₀ S) 0 0) σ f = pure true) : 0 < Coin.Pr (played p H Ex S (fun _ => script f acts) last) := by
  subst he
  refine Under.Pr_pos (h := H) ((Under.unif u.1).bind ((Under.unif u.2.1).bind ((Under.unif fun x : S.1.1 => τ₀ x).bind
    ((Under.unif 0).bind ((Under.unif 0).bind ((Under.unif 0).bind ?_))))))
  have e : bytes S.1.2.2 0 = 0 := funext fun x => by rw [bytes, table_zero]; rfl
  simp only [table_zero, inField_zero, e]
  refine (under_script p H f acts _ σ run).bind ?_
  exact h ▸ .ret _
theorem played_zero {f : Public → Forgery} {last} (h : ∀ u c, last u c .init (f u) = pure false) :
    Coin.Pr (played p H Ex S (fun u => pure (f u)) last) = 0 := Pr_zero fun l => by
  obtain ⟨_, -, l⟩ := leaf_bind.1 l
  obtain ⟨_, -, l⟩ := leaf_bind.1 l
  obtain ⟨_, -, l⟩ := leaf_bind.1 l
  obtain ⟨_, -, l⟩ := leaf_bind.1 l
  obtain ⟨_, -, l⟩ := leaf_bind.1 l
  obtain ⟨_, -, l⟩ := leaf_bind.1 l
  obtain ⟨r, l₁, l⟩ := leaf_bind.1 l
  obtain rfl := leaf_pure.1 l₁
  dsimp only at l
  rw [h] at l
  exact nomatch leaf_pure.1 l
end Gyre.Async.Digests.Witness

import Lang.Sem
/-! Runs in two monads are related if the monads, the oracles and the sinks are. -/
namespace Threshold.Lang
universe u v

/-- A relation between computations of two monads that is closed under pure and bind. -/
structure MRel (m : Type → Type u) (n : Type → Type v) [Monad m] [Monad n] where
  R : ∀ {α : Type}, m α → n α → Prop
  pure : ∀ {α : Type} (a : α), R (pure a : m α) (pure a : n α)
  bind : ∀ {α β : Type} {x : m α} {y : n α} {f : α → m β} {g : α → n β},
    R x y → (∀ a, R (f a) (g a)) → R (x >>= f) (y >>= g)

namespace MRel
variable {m : Type → Type u} {n : Type → Type v} [Monad m] [Monad n] (M : MRel m n)

/-- The relation on computations that may end early. -/
def opt : MRel (OptionT m) (OptionT n) where
  R x y := M.R x.run y.run
  pure a := M.pure (some a)
  bind := fun {_ _ _ _ _ _} hx hf => M.bind hx fun
    | none => M.pure none
    | some a => hf a

theorem lift {α : Type} {x : m α} {y : n α} (h : M.R x y) : M.opt.R (OptionT.lift x) (OptionT.lift y) :=
  M.bind h fun a => M.pure (some a)

theorem fail {α : Type} : M.opt.R (failure : OptionT m α) (failure : OptionT n α) := M.pure none

theorem mapM_loop {α β : Type} {f : α → m β} {g : α → n β} (h : ∀ a, M.R (f a) (g a)) (l : List α) (acc : List β) :
    M.R (List.mapM.loop f l acc) (List.mapM.loop g l acc) := by
  induction l generalizing acc with
  | nil => exact M.pure _
  | cons a l ih => exact M.bind (h a) fun b => ih (b :: acc)

theorem mapM {α β : Type} {f : α → m β} {g : α → n β} (h : ∀ a, M.R (f a) (g a)) (l : List α) :
    M.R (l.mapM f) (l.mapM g) := M.mapM_loop h l []

variable {ask : XQ → m Chunk} {ask' : XQ → n Chunk} {emit : Ev Store → m Unit} {emit' : Ev Store → n Unit}

theorem xof (ha : ∀ q, M.R (ask q) (ask' q)) (d : Dom) (x : Bytes) (k : Nat) : M.R (xof ask d x k) (xof ask' d x k) :=
  M.bind (M.mapM (fun _ => ha _) _) fun _ => M.pure _

variable (he : ∀ e, M.R (emit e) (emit' e))
include he

theorem check (b : Bool) : M.opt.R (check emit b) (check emit' b) := by
  cases b
  · exact M.opt.bind (M.lift (he _)) fun _ => M.fail
  · exact M.opt.pure _

theorem value (s : St) (e : Expr) : M.opt.R (value emit s e) (value emit' s e) := by
  refine M.opt.bind (M.lift (he _)) fun _ => ?_
  cases e.eval s
  · exact M.opt.bind (M.lift (he _)) fun _ => M.fail
  · exact M.opt.pure _

theorem shown (s : St) (e : Expr) : M.opt.R (shown emit s e) (shown emit' s e) :=
  M.opt.bind (M.value he s e) fun _ => M.opt.bind (M.lift (he _)) fun _ => M.opt.pure _

theorem region (s : St) (x : Slice) : M.opt.R (region emit s x) (region emit' s x) :=
  M.opt.bind (M.shown he _ _) fun _ => M.opt.bind (M.shown he _ _) fun _ => M.opt.bind (M.check he _) fun _ => M.opt.pure _

omit he in
theorem loop {f : Nat → St → OptionT m St} {g : Nat → St → OptionT n St} (h : ∀ k s, M.opt.R (f k s) (g k s))
    (c k : Nat) (s : St) : M.opt.R (loop f c k s) (loop g c k s) := by
  induction c generalizing k s with
  | zero => exact M.opt.pure _
  | succ c ih => exact M.opt.bind (h k s) fun t => ih _ t

theorem exec (ha : ∀ q, M.R (ask q) (ask' q)) (c : Stmt) (s : St) : M.opt.R (exec ask emit c s) (exec ask' emit' c s) := by
  induction c generalizing s with
  | skip => exact M.opt.pure _
  | seq a b iha ihb => exact M.opt.bind (iha s) fun t => ihb t
  | set x e => exact M.opt.bind (M.value he _ _) fun _ => M.opt.pure _
  | put a i e =>
    exact M.opt.bind (M.shown he _ _) fun _ => M.opt.bind (M.value he _ _) fun _ =>
      M.opt.bind (M.check he _) fun _ => M.opt.pure _
  | ite c a b iha ihb =>
    refine M.opt.bind (M.shown he _ _) fun v => ?_
    by_cases h : v = 0
    · simp only [h, if_true]; exact ihb s
    · simp only [h, if_false]; exact iha s
  | «for» i lo hi body ih =>
    exact M.opt.bind (M.shown he _ _) fun _ => M.opt.bind (M.shown he _ _) fun _ => M.loop (fun _ _ => ih _) _ _ _
  | call h body res x args arrs ih =>
    exact M.opt.bind (M.opt.mapM (M.value he s) _) fun _ => M.opt.bind (M.opt.mapM (M.region he s) _) fun _ =>
      M.opt.bind (M.check he _) fun _ => M.opt.bind (ih _) fun _ => M.opt.bind (M.value he _ _) fun _ => M.opt.pure _
  | xof d dst parts =>
    exact M.opt.bind (M.opt.mapM (M.region he s) _) fun _ => M.opt.bind (M.region he _ _) fun _ =>
      M.opt.bind (M.lift (he _)) fun _ => M.opt.bind (M.lift (M.xof ha _ _ _)) fun _ => M.opt.pure _
  | reveal x e => exact M.opt.bind (M.value he _ _) fun _ => M.opt.bind (M.lift (he _)) fun _ => M.opt.pure _
  | reveals dst src =>
    exact M.opt.bind (M.region he _ _) fun _ => M.opt.bind (M.region he _ _) fun _ => M.opt.bind (M.check he _) fun _ =>
      M.opt.bind (M.lift (he _)) fun _ => M.opt.pure _
  | commit a b c =>
    exact M.opt.bind (M.region he _ _) fun _ => M.opt.bind (M.region he _ _) fun _ => M.opt.bind (M.check he _) fun _ =>
      M.opt.bind (M.lift (he _)) fun _ => M.opt.pure _
  | reply a b =>
    exact M.opt.bind (M.region he _ _) fun _ => M.opt.bind (M.region he _ _) fun _ =>
      M.opt.bind (M.lift (he _)) fun _ => M.opt.pure _
  | stop => exact M.fail

theorem run (ha : ∀ q, M.R (ask q) (ask' q)) (p : Proc) (ins : List Bytes) : M.R (p.run ask emit ins) (p.run ask' emit' ins) :=
  M.bind (M.opt.bind (M.check he _) fun _ => M.exec he ha _ _) fun _ => M.pure _

end MRel
end Threshold.Lang

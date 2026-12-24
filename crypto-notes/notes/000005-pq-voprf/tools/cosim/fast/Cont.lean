/-! The continuation monad transformer, under the names that Aeneas's do elaborator imports from Mathlib. -/

universe u v w

/-- A computation that produces an `α` by handing it to a continuation, with final answer in `m r`. -/
def ContT (r : Type u) (m : Type u → Type v) (α : Type w) : Type (max v w) :=
  (α → m r) → m r

namespace ContT

variable {r : Type u} {m : Type u → Type v}

/-- Run the computation `c` with the continuation `k`. -/
def run {α : Type w} (c : ContT r m α) (k : α → m r) : m r :=
  c k

instance : Monad (ContT.{u, v, w} r m) where
  pure a := fun k => k a
  bind c f := fun k => run c (fun a => run (f a) k)

instance [Monad m] : MonadLift m (ContT.{u, v, u} r m) where
  monadLift action := fun k => action >>= k

end ContT

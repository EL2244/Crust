import Quantum.Statement.Model
/-! # Rime: the trees of lifted adversaries

A claim that makes a quantum adversary of another one names the new adversary's tree by one of two builders. The new
adversary has the registers, first vector and acts of the old one. Its classical calls change, and so do the routines
of its layers: each query runs the host's answer, or the renaming of the call and the reading of its answer, in
superposition. The gates for this are not counted.

Hosted.tree runs a layer classically, once for each input of the register, if one of its routines changes the host's
state. No reduction may do that, and shadows and counts alone do not exclude it. So each claim that names Hosted.tree
also states that its host is pointwise on oracle calls (Law.Pointwise), or a claim beside it does, apart from the claims Lifts of ties/Refine/Rime and of
ties/Refine/RimeOpen/Statement/Bound.lean, where the first case of the front shows it. Such a host keeps its state in every routine
that draws nothing and makes oracle calls alone, so each layer that the counts allow stays a layer. -/
open Quantum
noncomputable section
namespace Rime.Model.Hosted
open Classical Common Quantum
variable {Q Q' α β γ σ : Type} {R : Q → Type} {R' : Q' → Type} {S : Regs}
  (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (fin : α → σ → Prog Q' R' β)
/-- The routine f leaves the state s of the host h as it is. -/
def Kept (f : Prog Q R γ) (s : σ) : Prop := f.serve h s = (·, s) <$> (Prod.fst <$> f.serve h s)
/-- The tree t run under the host h from the state s, and then fin. A classical call x at the state s becomes the program
h x s, which gives the answer and the next state. An act stays an act. A layer whose routines all leave the state as
it is stays a layer, with each routine run under h. Any other layer is run classically, which a pointwise host
excludes for routines of oracle calls. -/
def tree : _root_.Quantum.Tree S Q R α → σ → _root_.Quantum.Tree S Q' R' β
  | .ret a, s => after (fin a s) .ret
  | .draw p k, s => .draw p fun b => tree (k b) s
  | .ask x k, s => after (h x s) fun r => tree (k r.1) r.2
  | .act m op k, s => .act m op fun i => tree (k i) s
  | .layer l f k, s => if ∀ x, Kept h (f x) s then .layer l (fun x => Prod.fst <$> (f x).serve h s) (tree k s)
      else after ((every f).serve h s) fun r => .layer l (fun x => .ret (r.1 x)) (tree k r.2)
end Rime.Model.Hosted

namespace Rime.Whole
open Classical Function Common Quantum
variable {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} (pt : Q → Q') (m : (x : Q) → R' (pt x) → R x) {S : Regs}
/-- The program with each call x renamed to pt x, whose answer r is read back as m x r. -/
def moved : Prog Q R α → Prog Q' R' α
  | .ret a => .ret a | .draw p k => .draw p fun b => moved (k b) | .ask x k => .ask (pt x) fun r => moved (k (m x r))
/-- The tree with each call renamed as in moved, in the tree and in the routines of its layers. -/
def movedTree : _root_.Quantum.Tree S Q R α → _root_.Quantum.Tree S Q' R' α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => movedTree (k b)
  | .ask x k => .ask (pt x) fun r => movedTree (k (m x r))
  | .act n op k => .act n op fun o => movedTree (k o)
  | .layer l f k => .layer l (fun x => moved pt m (f x)) (movedTree k)
end Rime.Whole

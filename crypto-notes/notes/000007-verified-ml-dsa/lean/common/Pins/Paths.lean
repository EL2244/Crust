import Prob.Dom
/-! The queries along a path of a program. -/
namespace Skel

/-- T can ask the queries l, in this order, as its first ones. -/
inductive Asks {Q A α : Type} : Prog Q A α → List Q → Prop
  | stop {T} : Asks T []
  | ask {q k a l} : Asks (k a) l → Asks (.ask q k) (q :: l)
  | coin {β : Type} {d : Dist β} {k b l} : d.Supp b → Asks (k b) l → Asks (.coin d k) l
end Skel

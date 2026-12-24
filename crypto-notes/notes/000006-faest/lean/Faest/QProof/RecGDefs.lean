import Faest.QProof.Rec
/-! Recording with programmed points: interface. A flagged query `(x, true)` is answered by a fresh
uniform value, which is recorded as the value of the database at `x`. -/
namespace Faest
variable {m d : Nat} {α : Type}

def QProg.eraseG (p : QProg (FRO m) m d α) : QProg (RO m) m d α :=
  p.lift fun q : Query × Bool => if q.2 then Prog.bits m else Prog.ask (S := RO m) q.1

def QProg.AllLogG (H : Fn m) :
    QProg (FRO m) m d α → Cache m → Cache m → (α → Cache m → Cache m → Prop) → Prop
  | .pure a, c, E, Q => Q a c E
  | .unif _ k, c, E, Q => ∀ i, AllLogG H (k i) c E Q
  | .query q k, c, E, Q =>
    if q.2 then ∀ a, AllLogG H (k a) c ((q.1, a) :: E) Q else AllLogG H (k (H q.1)) ((q.1, H q.1) :: c) E Q
  | .gate _ _ k, c, E, Q => AllLogG H k c E Q
  | .measure _ k, c, E, Q => ∀ r, AllLogG H (k r) c E Q
  | .qquery _ _ _ k, c, E, Q => AllLogG H k c E Q

/-- The newest programmed value of each programmed point, and the logged values elsewhere. -/
def eff (E c : Cache m) : Cache m :=
  (E.filter fun e => E.lookup e.1 == some e.2) ++ c.filter fun e => (E.lookup e.1).isNone

end Faest

import Model.RO.RGame
/-! The last calls of a play on disputes. -/
namespace E2E.RO
open Classical Skel E2E
variable {K : Kem1}

/-- A show on a claim of an honest party is answered. -/
def Opened (c : Cmt) : Hear → RAns K → Prop
  | .show st _, a => a ≠ .quiet ∧ ∀ w, st.i = oldId w → c.bad w = false
  | _, _ => False
/-- The fingerprint for l in a row of me. -/
def fpIn (c : Cmt) (me l : Fin 128) : RAns K → Bytes
  | .said (f :: _) => (f.drop (64 * (fellows c (oldId me)).idxOf (oldId l))).take 64
  | _ => []
/-- The call y at p, then the rows of p and of party l. The bit is set if y opens a key or the rows differ on the pair. -/
noncomputable def plead (U : Setup) (o : Party × Y × Hear × Fin 128) : Prog (RCmd K) (RAns K) Bool :=
  let p := o.1; let l := o.2.2.2; let c := U.com p.1
  .ask (.hear p o.2.1 o.2.2.1) fun a => if Opened c o.2.2.1 a then .ret true else
  .ask (.hear p o.2.1 .row) fun r => .ask (.hear (p.1, l) o.2.1 .row) fun r' =>
    .ret (decide (l ≠ p.2 ∧ r ≠ .quiet ∧ r' ≠ .quiet ∧ fpIn c p.2 l r ≠ fpIn c l p.2 r'))
def asSaid (_ : Env) (o : Bool) (_ : RWorld K) : BP K Bool := .ret o

end E2E.RO

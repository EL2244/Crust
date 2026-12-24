import Moulin.Wire
/-! The dispute as a function of the oracles, and its input as bytes. -/
namespace Threshold.Moulin.Spec
open E2E E2E.RO Fields MM Classical
noncomputable section

variable (o : Ops)
def runHash (k : Bytes) (rid : Y) (a b : Place) : Big := o.ro (.key (derive o k (.run rid (lo a b) (hi a b))) (.rkHash rid (lo a b) (hi a b)))
/-- tau is the value that st names, under the key k. -/
def Agrees (k : Bytes) (st : Claim) : Prop := match st.ty with
  | .view y w => st.tau = (o.ro (.key (derive o k (.vtag st.j st.i y w)) (.thash y st.j st.i))).take 64
  | .echo th nm x => st.tau = (o.ro (.key k (.echo nm st.j st.i th x))).take 32
  | .run rid => st.tau = (runHash o k rid st.i st.j).take 192
  | .term rid p h x => readTen st.tau = termIn (o.ro (.key k (.late rid (lo st.i st.j) (hi st.i st.j) false))) st.i st.j p h x
def Printed (k : Bytes) (st : Claim) : Prop := st.fp = (runHash o k st.name st.i st.j).take 64
def Ticketed (k : Bytes) (st : Claim) (tk : Bytes) : Prop := match st.ty with
  | .term rid p h x => tk = (o.ro (.key k (ticketCall rid st.i st.j p h (x :: readTen st.tau)))).take 32
  | _ => True
def noteOf (k : Bytes) (cx : Y) (a b who : Place) : Bytes := (o.ro (.key k (noteCall cx a b who))).take 32
/-- A call at index me of the committee c with the number d, on the stored share x. -/
def disputeCall (c : Cmt) (d : Nat) (me : Place) (x : File) (y : Hear) : RAns K :=
  let G := fellows c me; let cx := fun dg => pubH o (.ctx d x.name dg)
  let notes := fun dg who (L : List Place) => L.map fun l => noteOf o (x.pk l) (cx dg) me l who
  let held := fun dg i (slots : Place → Bytes) => Vouched c.f i (G.map fun l => (l, decide (slots l = noteOf o (x.pk l) (cx dg) l me i)))
  match y with
  | .row => let fps := G.map fun l => (runHash o (x.pk l) x.name me l).take 64
    .said [fps.flatten, (notes (pubH o (.rowd x.name me fps)) me G).flatten]
  | .accuse st tk => if (st.name = x.name ∧ st.i = me ∧ st.j ∈ G ∧ st.Form) ∧ Ticketed o (x.pk st.j) st tk ∧ ¬ Agrees o (x.pk st.j) st ∧
      Printed o (x.pk st.j) st then .msg {} [] (notes (pubH o (.claim st)) me G) else .quiet
  | .witness i j dg t => if ¬ (i ∈ G ∧ i ≠ j ∧ (j = me ∨ j ∈ G)) then .quiet
      else if t = noteOf o (x.pk i) (cx dg) i me i then .said [[1], (notes dg i (if j = me then [] else [j])).flatten] else .said [[0]]
  | .show st slots => if (st.name = x.name ∧ st.j = me ∧ st.i ∈ G ∧ st.Form) ∧ held (pubH o (.claim st)) st.i slots ∧
      Printed o (x.pk st.i) st ∧ Agrees o (x.pk st.i) st then .msg {} [] [x.pk st.i] else .quiet
  | .held i dg slots => if i ∈ G then .said [[(decide (held dg i slots)).toNat]] else .quiet

/-- At most six challenges in the name of an echo, and 2^15 values of each kind. -/
def Small : Ty → Prop
  | .echo _ nm x => (∀ cs, nm = .gv cs → cs.length ≤ 6) ∧ x.p.length ≤ 2 ^ 15 ∧ x.q.length ≤ 2 ^ 15
  | _ => True
def claimRead (b : Bytes) : Option Claim := if h : ∃ st, ClaimOk st ∧ Small st.ty ∧ encClaim st = b then some (choose h) else none
/-- The input holds the name, the own index, the kind and the rest. A ticket, or a slot of 32 bytes for each of the N parties, stands
last. Byte 131 of a claim is its type. -/
def hearRead (c : Com) (me : Nat) (inp : Bytes) : Option Hear :=
  let r := inp.drop 66; let n := 32 * c.N; let pl := fun k => (Fin.ofNat 256 (r.getD k 0) : Place)
  let slots := fun l : Place => cut r (r.length - n + 32 * l.val) 32
  if inp[64]? ≠ some me then none else match inp[65]? with
  | some 0 => if r = [] then some .row else none
  | some 1 => let m := r.length - if r.getD 131 0 = 3 then 32 else 0
    (claimRead (r.take m)).map (.accuse · (r.drop m))
  | some 2 => if r.length = 98 then some (.witness (pl 0) (pl 1) (yAt r 2) (r.drop 66)) else none
  | some 3 => (claimRead (r.take (r.length - n))).map (.show · slots)
  | some 4 => if r.length = 65 + n then some (.held (pl 0) (yAt r 1) slots) else none
  | _ => none
def hear (c : Com) (p : Party) (x : File) (inp : Bytes) : RAns K :=
  match hearRead c p.2 inp with
  | some y => disputeCall o (cmtOf c p.1) p.1 (oldId p.2) x y
  | none => .quiet
end
end Threshold.Moulin.Spec

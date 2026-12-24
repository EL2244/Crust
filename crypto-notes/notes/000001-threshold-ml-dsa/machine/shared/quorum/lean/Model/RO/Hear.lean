import Model.RO.Real
/-! Disputes on pairs: calls on a stored share that change nothing. -/
namespace E2E.RO
open Lean.Grind MM Fields Classical Skel E2E
variable {K : Kem1}

/-- The ticket of i on the eleven values ys of k for place j of phase number p, and a note from a to b on who. -/
def ticketCall (rid : Y) (i k : Id) (p j : Nat) (ys : List FP) : KCall K := .echo .acc i i rid ⟨nat k.val :: nat p :: nat j :: ys, []⟩
def noteCall (cx : Y) (a b who : Id) : KCall K := .echo .acc a b cx ⟨[nat who.val], []⟩
/-- The term of k on x at place h of the owner i, from the pair's stream b of pair values. -/
def termIn (b : Big) (i k : Id) (p h : Nat) (x : FP) : List FP :=
  let v := fun n => if c : rowNo i k p n < 2 ^ 22 then b.2.1 ⟨_, c⟩ else 0
  tab 10 fun e => v (20 * h + e) * x + v (20 * h + 10 + e)
noncomputable def readTen (b : Bytes) : List FP := if h : ∃ y : List FP, y.length = 10 ∧ packP y = b then choose h else []
def Claim.Form (st : Claim) : Prop := match st.ty with
  | .echo _ nm _ => nm ≠ .acc
  | .term _ p h _ => p < 24 ∧ h < 3 ∧ readTen st.tau ≠ []
  | _ => True
def runHash (k : Nat) (rid : Y) (a b : Id) : BP K Big :=
  (getH (.derive k (.run rid (lo a b) (hi a b)))).bind fun r => getBig (.eval r (.rkHash rid (lo a b) (hi a b)))
/-- tau is the value that st names, under the key k. -/
noncomputable def agrees (k : Nat) (st : Claim) : BP K Bool := match st.ty with
  | .view y w => (getH (.derive k (.vtag st.j st.i y w))).bind fun a =>
      (getBig (.eval a (.thash y st.j st.i))).map fun b => decide (st.tau = b.take 64)
  | .echo th nm x => getBit (.check k (.echo nm st.j st.i th x) 32 st.tau)
  | .run rid => (runHash k rid st.i st.j).map fun b => decide (st.tau = b.take 192)
  | .term rid p h x => (getBig (.eval k (.late rid (lo st.i st.j) (hi st.i st.j) false))).map fun b =>
      decide (readTen st.tau = termIn b st.i st.j p h x)
def printed (k : Nat) (st : Claim) : BP K Bool := (runHash k st.name st.i st.j).map fun b => decide (st.fp = b.take 64)
noncomputable def ticketed (k : Nat) (st : Claim) (tk : Bytes) : BP K Bool := match st.ty with
  | .term rid p h x => getBit (.check k (ticketCall rid st.i st.j p h (x :: readTen st.tau)) 32 tk)
  | _ => .ret true
def notes (pk : Id → Nat) (cx : Y) (me who : Id) (G : List Id) : BP K (List Bytes) :=
  each (fun l => (getBig (.eval (pk l) (noteCall cx me l who))).map (·.take 32)) G
/-- The slot of i holds a note on i, or more than f others do. -/
def Vouched (f : Nat) (i : Id) (l : List (Id × Bool)) : Prop := (i, true) ∈ l ∨ f < (l.filter fun x => x.1 ≠ i ∧ x.2 = true).length
noncomputable def vouched (pk : Id → Nat) (f : Nat) (cx : Y) (me i : Id) (G : List Id) (slots : Id → Bytes) : BP K Bool :=
  (each (fun l => getBit (.check (pk l) (noteCall cx l me i) 32 (slots l))) G).map fun bs => decide (Vouched f i (G.zip bs))
/-- The other parties of the committee c. -/
def fellows (c : Cmt) (me : Id) : List Id := (c.parties.map oldId).filter (· ≠ me)
def told (k : Nat) : BP K (RAns K) := .ask (.tell k) fun a => match a with | .bytes v => .ret (.msg {} [] [v]) | _ => .ret .cut
/-- A call at index me of committee number d, on the stored share with this name and the keys pk. -/
noncomputable def hearOn (agrees : Nat → Claim → BP K Bool) (c : Cmt) (d : Nat) (me : Id) (name : Y) (pk : Id → Nat) (x : Hear) : BP K (RAns K) :=
  let G := fellows c me; let cx := fun dg => hashP (K := K) (.ctx d name dg)
  match x with
  | .row => (each (fun l => (runHash (pk l) name me l).map (·.take 64)) G).bind fun fps =>
      (hashP (.rowd name me fps)).bind fun dg => (cx dg).bind fun y => (notes pk y me me G).map fun ns => .said [fps.flatten, ns.flatten]
  | .accuse st tk => if ¬ (st.name = name ∧ st.i = me ∧ st.j ∈ G ∧ st.Form) then .ret .quiet else
      (ticketed (pk st.j) st tk).bind fun a => if ¬ a then .ret .quiet else
      (agrees (pk st.j) st).bind fun a => if a then .ret .quiet else
      (printed (pk st.j) st).bind fun a => if ¬ a then .ret .quiet else
      (hashP (.claim st)).bind fun dg => (cx dg).bind fun y => (notes pk y me me G).map fun ns => .msg {} [] ns
  | .witness i j dg t => if ¬ (i ∈ G ∧ i ≠ j ∧ (j = me ∨ j ∈ G)) then .ret .quiet else
      (cx dg).bind fun y => (getBit (.check (pk i) (noteCall y i me i) 32 t)).bind fun a => if ¬ a then .ret (.said [[0]]) else
      (notes pk y me i (if j = me then [] else [j])).map fun ns => .said [[1], ns.flatten]
  | .show st slots => if ¬ (st.name = name ∧ st.j = me ∧ st.i ∈ G ∧ st.Form) then .ret .quiet else
      (hashP (.claim st)).bind fun dg => (cx dg).bind fun y => (vouched pk c.f y me st.i G slots).bind fun a => if ¬ a then .ret .quiet else
      (printed (pk st.i) st).bind fun a => if ¬ a then .ret .quiet else
      (agrees (pk st.i) st).bind fun a => if ¬ a then .ret .quiet else told (pk st.i)
  | .held i dg slots => if i ∉ G then .ret .quiet else
      (cx dg).bind fun y => (vouched pk c.f y me i G slots).map fun a => .said [[a.toNat]]
/-- The call at the honest party p, on its newest stored share of this name. -/
noncomputable def rhearBy (ag : Nat → Claim → BP K Bool) (U : Setup) (s : RWorld K) (p : Party) (name : Y) (x : Hear) : BP K (RAns K) :=
  match (s.disk p).find? (·.name = name) with
  | some d => if p.2.val < (U.com p.1).N ∧ (U.com p.1).cor p.2 = false then hearOn ag (U.com p.1) p.1 (oldId p.2) name d.pk x else .ret .quiet
  | none => .ret .quiet
noncomputable def rhear : Setup → RWorld K → Party → Y → Hear → BP K (RAns K) := rhearBy agrees

end E2E.RO

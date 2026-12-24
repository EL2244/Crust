import Model.S2.StmtG
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} [Tb K]

def hid : KCall K → Bool | .echo .. => true | .late .. => true | .strm .. => true | .dither .. => true | .wide => true | _ => false
abbrev GK (K : Kem1) := KN K × KCall K
def isVal : KN K → Bool | .val _ => true | _ => false
def readable (k : GK K) : Bool := isVal k.1 || match k.2 with | .echo .. => true | _ => false
abbrev Kx := Unit ⊕ (Id × Alt)
inductive Sl
  | p (k : Kx) (l : Lab) (a b : Id)
  | q (k : Kx) (l : Lab) (a b : Id)
  | b (i : Id) (c : Fin 64)
def blank : Sl → Big → Big
  | .p .., z => (z.1, fun _ => 0, z.2.2)
  | .q .., z => (z.1, z.2.1, fun _ => 0, z.2.2.2)
  | .b .., z => (z.1, z.2.1, z.2.2.1, fun _ => 0)
def fill (v : View) : Sl → Big → Big
  | .p _ l a b, z => (z.1, fun n => v.s.p l a b n, z.2.2)
  | .q _ l a b, z => (z.1, z.2.1, fun n => v.s.q l a b n, z.2.2.2)
  | .b _ c, z => (z.1, z.2.1, z.2.2.1, fun y => Fin.ofNat _ (v.blk c y.1 y.2))
inductive SQ (K : Kem1)
  | gam (k : GK K)
  | free (k : GK K)
  | learn (k : GK K) (v : Big)
  | idl (plan : List (GK K × Sl)) (c : Cmd)
inductive SA (K : Kem1)
  | big (b : Big)
  | ok
  | ans (a : Ans) (rest : List (GK K × Big))

abbrev SB (K : Kem1) := ISt K × RO.KSt K.toKem
def M (K : Kem1) (α : Type) := SB K → Prog (SQ K) (SA K) (α × SB K)
def M.ret {α : Type} (a : α) : M K α := fun x => .ret (a, x)
def M.fail {α : Type} : M K α := fun _ => Prog.fail
def M.bind {α β : Type} (T : M K α) (k : α → M K β) : M K β := fun x => (T x).bind fun r => k r.1 r.2
def M.get {α : Type} (k : ISt K → M K α) : M K α := fun x => k x.1 x
def gam (k : GK K) : M K Big := fun x => .ask (.gam k) fun a => match a with | .big b => .ret (b, x) | _ => Prog.fail
def free (k : GK K) : M K Unit := fun x => .ask (.free k) fun _ => .ret ((), x)
def learn (k : GK K) (v : Big) : M K Unit := fun x => .ask (.learn k v) fun _ => .ret ((), x)
def idlP (plan : List (GK K × Sl)) (c : Cmd) : M K (Ans × List (GK K × Big)) := fun x =>
  .ask (.idl plan c) fun a => match a with | .ans a r => .ret ((a, r), x) | _ => Prog.fail
def idl (c : Cmd) : M K Ans := (idlP [] c).bind fun r => .ret r.1
def idlMsg (plan : List (GK K × Sl)) (c : Cmd) : M K (Msg × List (GK K × Big)) :=
  (idlP plan c).bind fun a => match a.1 with | .out (.msg m) => .ret (m, a.2) | _ => .fail
def eachM {α β : Type} (f : α → M K β) : List α → M K (List β)
  | [] => .ret []
  | a :: l => (f a).bind fun b => (eachM f l).bind fun r => .ret (b :: r)
noncomputable def gkey (b : ISt K) (n : KN K) (c : KCall K) : GK K :=
  match n with | .val v => (((b.owner v c).getD (.val v)), c) | n => (n, c)
def look' (k : GK K) : M K Big := if readable k then gam k else (free k).bind fun _ => gam k
noncomputable def kst (K : Kem1) [Tb K] (cd : Codec) (nk cm : Nat) : Step (SB K) (BQ K) (BA K) := (boxGSys K cd nk cm true false).step
noncomputable def locImpl (cd : Codec) (nk cm : Nat) (_ : List (GK K)) (x : SB K) (q : BQ K) : Prog (SQ K) (SA K) (BA K × SB K) :=
  let same : Prog (SQ K) (SA K) (BA K × SB K) := .coin (kst K cd nk cm x q) .ret
  match q with
  | .hash b => ((idl (.hash b)).bind fun a => match a with | .y y => .ret (.y y) | _ => .fail) x
  | .ro (.key v c) => if hid c ∧ (x.1.owner v c).isSome then ((look' (gkey x.1 (.val v) c)).bind fun z => .ret (.big z)) x else same
  | .eval h c => if hid c then ((look' (gkey x.1 (x.1.name h) c)).bind fun z => .ret (.big z)) x else same
  | .check h c n tag =>
    if ¬ hid c then same else ((gam (x.1.name h, c)).bind fun z => .ret (.bit (decide (tag = z.take n)))) x
  | _ => same
noncomputable def kse (K : Kem1) [Tb K] (cd : Codec) (nk cm : Nat) : Step (SB K) (BQ K) (BA K) := (boxFSys K cd nk cm).step
noncomputable def agreesS (b : ISt K) (k : Nat) (st : Claim) : BP K Bool :=
  match st.ty with | .term .. => if isVal (b.name k) then agrees k st else .ret false | _ => agrees k st
noncomputable def patch (n : KN K) (m : Inner) : M K Unit := fun x =>
  .ret ((), ({ x.1 with pend := x.1.pend.map fun e => if e.sk = n then { e with m := m } else e }, x.2))

structure Rec (K : Kem1) where
  P : RProc K
  rid : Y
  x : Option Reply := none
  seed : Option Nat := none
  tl : List (Tn × Id) := []
abbrev Kap := Y × Y × List Nat × Bytes
structure PRec (K : Kem1) where
  P : RProc K
  κ : Kap
  th : Y
structure Sh (K : Kem1) where
  w : RWorld K := {}
  names : List (Y × Name × Nat) := []
  hs : List ((Y × Id) × Nat) := []
  two : List (RProc K) := []
  alts : List (Y × KN K) := []
  rest : List (GK K × Big) := []
  blk : List ((Y × Id) × List (GK K × Sl)) := []
  recs : List (KN K × Rec K) := []
  msgs : List (KN K × Inner) := []
  line : List ((Y × Nat) × Y) := []
  fin : List (Y × Id) := []
  marked : List (Y × Id) := []
  frecs : List (KN K × Y × Head) := []
  burnt : List Y := []
  shown : List (GK K) := []
  precs : List (KN K × PRec K) := []
  said : List (Y × Id × What × Vec) := []
abbrev SP (K : Kem1) := M K (RAns K × Sh K)
noncomputable def termOf (names : List (Y × Name × Nat)) : Option Y → Name
  | none => .nil
  | some y => ((look names y).map (·.1)).getD .nil
noncomputable def idxOf (names : List (Y × Name × Nat)) : Option Y → Nat
  | none => 0
  | some y => ((look names y).map (·.2)).getD 0
def code (cap : Caps) (d n : Nat) : Nat := d * (cap.run + 1) + n
noncomputable def hdI (cap : Caps) (names : List (Y × Name × Nat)) (hd : Head) (name : Option Y) (n : Nat) : Head :=
  { hd with desc := code cap hd.desc (if hd.kind = .keygen then n else idxOf names name), newDesc := code cap hd.newDesc n }
noncomputable def Sh.num (σ : Sh K) (rid : Y) : Nat := σ.w.rids.idxOf rid
noncomputable def Sh.rid (σ : Sh K) (cap : Caps) (hd : Head) (name : Option Y) (rid : Y) : Rid :=
  ⟨hdI cap σ.names hd name (σ.num rid), termOf σ.names name, fun _ => σ.num rid⟩
noncomputable def Sh.proc (σ : Sh K) (rid : Y) (i : Id) : Nat := (look σ.hs (rid, i)).getD 0
def S0 : Strm := ⟨fun _ _ _ _ => 0, fun _ _ _ _ => 0⟩
def J0 : Join := ⟨fun _ => true, S0, .nil⟩
def V0 : View := ⟨S0, fun _ _ _ => 0⟩
def holder (m : Msg) (tl : List (Tn × Id)) : Inner := (m, tl.map fun x => (x.2, List.replicate 32 0))
def tval (f : Nat) (nm : Tn) (v : Vec) (j : Id) : Vec :=
  match nm with | .Tz => syms f v j | .load => syms f v j | .w => syms f v j | _ => v

def fcalls (R : Par) (i : Id) (pk : Id → Nat) (rk : List (Id × Nat)) : List (Nat × Lab × Id × Id) :=
  rk.flatMap (fun x => (laneLabels.flatMap fun l => [(x.2, l, i, x.1), (x.2, l, x.1, i)]) ++
    padLabels.map fun l => (x.2, l, lo i x.1, hi i x.1)) ++
  if i ∈ R.S then (R.S.filter (· ≠ i)).map fun j => (pk j, .late, lo i j, hi i j) else []
def fcall (rid : Y) (m : Bool) (l : Lab) (a b : Id) : KCall K := if l = .late then .late rid a b m else .strm l a b m
def rd22 {F : Type} [Field F] (v : Fin (2 ^ 22) → F) (n : Nat) : F := if h : n < 2 ^ 22 then v ⟨n, h⟩ else 0
noncomputable def mkS (calls : List (Nat × Lab × Id × Id)) (bp bq : List Big) : Strm :=
  let find := fun (bs : List Big) (l : Lab) (a b : Id) => ((calls.zip bs).find? fun x => x.1.2 = (l, a, b)).map (·.2)
  ⟨fun l a b n => match find bp l a b with | some x => rd22 x.2.1 n | none => 0,
   fun l a b n => match find bq l a b with | some x => rd22 x.2.2.1 n | none => 0⟩
noncomputable def readS (b : ISt K) (rid : Y) (l : List (Nat × Lab × Id × Id)) : M K Strm :=
  (eachM (fun e => look' (gkey b (b.name e.1) (fcall rid false e.2.1 e.2.2.1 e.2.2.2))) l).bind fun bp =>
  (eachM (fun e => look' (gkey b (b.name e.1) (fcall rid true e.2.1 e.2.2.1 e.2.2.2))) l).bind fun bq => .ret (mkS l bp bq)
def far (i : Id) (e : Nat × Lab × Id × Id) : Id := if e.2.2.1 = i then e.2.2.2 else e.2.2.1
noncomputable def fetchK (U : Setup) (b : ISt K) (P : RProc K) (rid : Y) : M K Strm :=
  readS b rid ((fcalls (U.par P.hd) P.i P.pk P.rk).filter fun e => (U.par P.hd).C (far P.i e))
def altCode (n : Nat) : Alt := fun t => nat (n / 2 ^ (33 * t.val) % 2 ^ 33)
noncomputable def kix (alts : List (Y × KN K)) (b : ISt K) (P : RProc K) (j : Id) : Kx :=
  let k := (P.rid.getD fun _ => 0, b.name (P.pk j))
  if k ∈ alts then .inr (P.i, altCode (alts.idxOf k)) else .inl ()
noncomputable def planS (U : Setup) (alts : List (Y × KN K)) (b : ISt K) (P : RProc K) (rid : Y) : List (GK K × Sl) :=
  ((fcalls (U.par P.hd) P.i P.pk P.rk).filter fun e => !(U.par P.hd).C (far P.i e)).flatMap fun e =>
    let k := kix alts b P (far P.i e)
    [((b.name e.1, fcall rid false e.2.1 e.2.2.1 e.2.2.2), .p k e.2.1 e.2.2.1 e.2.2.2),
     ((b.name e.1, fcall rid true e.2.1 e.2.2.1 e.2.2.2), .q k e.2.1 e.2.2.1 e.2.2.2)]
def saltOf (P : RProc K) : Bytes := match ((P.t.tr P.i).headD .nil).com.word with | .salt b => b | _ => []
def planD (b : ISt K) (P : RProc K) (rid : Y) : List (GK K × Sl) :=
  P.seeds.zipIdx.map fun c => ((b.name c.1, .dither rid (saltOf P) P.i c.2), .b P.i (Fin.ofNat 64 c.2))
def planB (b : ISt K) (ρ : Rec K) : List (GK K × Sl) :=
  match ρ.seed with
  | some d => [((b.name d, .wide), .b ρ.P.i 0)]
  | none => if ρ.P.round = 3 then planD b ρ.P ρ.rid else []
def TrueCt (b : ISt K) (tk : Tk) (y : Y) (j i : Id) (p : Party) (ct : K.CT) : Prop :=
  ∃ dr e per z n, look b.priv (dr, .nonce e per) = some z ∧ z.y = y ∧ look b.encs ((.der dr (.sv e per), tk), j, i, .inl p) = some (ct, n)

end E2E.TR

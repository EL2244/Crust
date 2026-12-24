import Model.TR.SimR
namespace E2E.TS
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
open E2E.TR
variable {K : Kem1}

inductive SQ (K : Kem1)
  | gam (k : GK K)
  | free (k : GK K)
  | learn (k : GK K) (v : Big)
  | idl (plan : List (GK K × Sl)) (c : Cmd)
  | box (x : SB K) (q : BQ K)
inductive SA (K : Kem1)
  | big (b : Big)
  | ok
  | ans (a : Ans) (rest : List (GK K × Big))
  | res (r : BA K × SB K)

/-- Programs of the simulator, with the store as state. -/
def M (K : Kem1) (α : Type) := SB K → Prog (SQ K) (SA K) (α × SB K)
def M.ret {α : Type} (a : α) : M K α := fun x => .ret (a, x)
def M.fail {α : Type} : M K α := fun _ => Prog.fail
def M.bind {α β : Type} (T : M K α) (k : α → M K β) : M K β := fun x => (T x).bind fun r => k r.1 r.2
/-- Read the store. -/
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
/-- Read any key. -/
def look' (k : GK K) : M K Big := if readable k then gam k else (free k).bind fun _ => gam k
/-- The simulator's store. shown lists the echo tags under secret keys that have left in the clear or in an opened message. -/
noncomputable def locImpl (cd : Codec) (nk cm : Nat) (shown : List (GK K)) (x : SB K) (q : BQ K) : Prog (SQ K) (SA K) (BA K × SB K) :=
  let same : Prog (SQ K) (SA K) (BA K × SB K) := .ask (.box x q) fun a => match a with | .res r => .ret r | _ => Prog.fail
  match q with
  | .hash b => ((idl (.hash b)).bind fun a => match a with | .y y => .ret (.y y) | _ => .fail) x
  | .ro (.key v c) => if hid c ∧ (x.1.owner v c).isSome then ((look' (gkey x.1 (.val v) c)).bind fun z => .ret (.big z)) x else same
  | .eval h c => if hid c then ((look' (gkey x.1 (x.1.name h) c)).bind fun z => .ret (.big z)) x else same
  | .check h c n tag =>
    if ¬ hid c then same
    else if isVal (x.1.name h) ∨ (x.1.name h, c) ∈ shown then
      ((gam (x.1.name h, c)).bind fun z => .ret (.bit (decide (tag = z.take n)))) x
    else .ret (.bit false, x)
  | _ => same
/-- Write the true message into the seals under the name n. -/
noncomputable def patch (n : KN K) (m : Inner) : M K Unit := fun x =>
  .ret ((), ({ x.1 with pend := x.1.pend.map fun e => if e.sk = n then { e with m := m } else e }, x.2))

abbrev SP (K : Kem1) := M K (RAns K × Sh K)
/-- The streams of the calls l. -/
noncomputable def readS (b : ISt K) (rid : Y) (l : List (Nat × Lab × Id × Id)) : M K Strm :=
  (eachM (fun e => look' (gkey b (b.name e.1) (fcall rid false e.2.1 e.2.2.1 e.2.2.2))) l).bind fun bp =>
  (eachM (fun e => look' (gkey b (b.name e.1) (fcall rid true e.2.1 e.2.2.1 e.2.2.2))) l).bind fun bq => .ret (mkS l bp bq)
/-- The streams toward corrupt places. Their key has no bytes if the place forwarded a ciphertext of an honest party. -/
noncomputable def fetchK (U : Setup) (b : ISt K) (P : RProc K) (rid : Y) : M K Strm :=
  readS b rid ((fcalls (U.par P.hd) P.i P.pk P.rk).filter fun e => (U.par P.hd).C (far P.i e))
end E2E.TS

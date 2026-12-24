import Model.FunH
namespace E2E
open Lean.Grind MM Fields Classical Skel
open Sig.Assemble (toq coef)
attribute [local instance] Semiring.natCast Ring.intCast

abbrev FP' (α : Type) := Prog QH AH α
structure SSt where
  v : VSt := .init
  runs : List (Par × Om × RunSt × Option Fix) := []
  /-- key generations that have passed; sd and the visible secrets modulo q of the target; the shift with Ā s; the answer to Convert -/
  nk : Nat := 0
  sd : Nat → Nat := fun _ => 0
  vq : Nat → Fq := fun _ => 0
  te : Option ((Nat → Fq) × List Fq) := none
  d2 : Option (Nat → Int) := none
  /-- runs and disks that descend from the target -/
  lin : List Nat := []
  disks : List Party := []
  /-- for each disk, the corrupt places and the party's place in the run that wrote it -/
  own : Party → List Id × Id := fun _ => ([], 0)
  /-- batches so far, the number of each, its visible secrets modulo q, and the hidden parts of its commitments -/
  nb : Nat := 0
  blk : Nat → Nat := fun _ => 0
  yk : Nat → Nat → Fq := fun _ _ => 0
  ws : Nat → List Fq := fun _ => []
  /-- batches that were named ready; the messages of phases -/
  rdy : List Nat := []
  msgs : List Bytes := []
  out : Option (Bytes × Bytes) := none

def liftHH {α : Type} : Prog Bytes Y α → FP' α
  | .ret x => .ret x
  | .ask x k => .ask (.hash x) fun a => match a with | .y y => liftHH (k y) | _ => Prog.fail
  | .coin d k => .coin d fun b => liftHH (k b)
def askK {α : Type} (q : KQ) (k : KA → FP' α) : FP' α :=
  .ask (.kg q) fun a => match a with | .kg r => k r | _ => Prog.fail
def SSt.rho (s : SSt) : Rho := rhoOf (tab 12 fun n => (s.sd n : FP))

/-- The visible part of the new secrets of the target key generation, and the term of round 24. -/
def visK (a : Sec) (w x : Nat → Int) (sd : Nat → Nat) : New :=
  (⟨fun n => if n < 4480 then 0 else if n < 4482 then 1 else if n < 4494 then (sd (n - 4482) : FP)
      else if n < 4580 then a.p n - (w (2816 + (n - 4494)) : FP) else 0,
    fun n => if n < 2816 then a.q n - (w n : Fq) - (x n : Fq) else if n < 2902 then a.q n - (w n : Fq) else 0⟩,
   fun n => if n < 2816 then (x n : FP) - (a.p n - (w n : FP)) else 0, fun _ => 0)
/-- The visible part of the new secrets of a batch, for s̃ = st. -/
def visB (K : Nat) (yk : Nat → Fq) (st : Nat → Nat) : Sec :=
  ⟨fun n => if n < 2816 then - (st n : FP) else 0, fun n => if n / 2816 < K then yk n else 0⟩

section
variable (E : Env) (j : Nat)
/-- Keep what a step of run n gave. -/
def keep (s : SSt) (n : Nat) (i : Id) (R : Par) (ω : Om) (r : RunOut × RunSt × Option Fix) : VA × SSt :=
  let s' := { s with runs := s.runs.set n (R, ω, r.2) }
  match r.1 with
  | .pass o cs first => (.out (.pass Vec.nil.sec cs first), { s' with v := { s.v with out := upd2 s.v.out n i o } })
  | o => (.out o, s')
/-- A step of run n. The first pass of the target, or of a batch that descends from it, calls the functionality. -/
noncomputable def simAct (s : SSt) (n : Nat) (x : RunIn) : FP' (VA × SSt) :=
  match s.runs[n]? with
  | none => Prog.fail
  | some (R, ω, t, fx) =>
    let i := Par.actor x; let r := R.step ω t x
    let fin := fun (s : SSt) (law : List Common → Sec → Dist New) =>
      (.coin (R.stepKB ω t law fx x) fun y => .ret (keep s n i R ω y) : FP' (VA × SSt))
    if R.kind = .reshare then .coin (R.stepR ω t x) fun y => .ret (keep s n i R ω (y.1, y.2, fx)) else
    match r.1, fx with
    | .pass _ cs _, none =>
      let c0 := cs.take (R.k + 6); let a := secOf (R.hon R.S) (R.outAt ω r.2 c0)
      if R.kind = .keygen then
        if s.nk = j then askK .first fun ka => match ka with
          | .masked y sd => let w := Par.wide (R.viewAt ω r.2 R.i0)
            fin { s with nk := s.nk + 1, sd := sd, vq := (visK a w y sd).1.q, lin := n :: s.lin } fun _ a => .pure (visK a w y sd)
          | _ => Prog.fail
        else fin { s with nk := s.nk + 1 } (R.fresh ω r.2)
      else if n ∈ s.lin then
        .ask (.sample R.f R.K (R.hon R.S) (R.xkn ω r.2 c0 a)) fun x => match x with
          | .drawn st w => fin { s with nb := s.nb + 1, blk := upd s.blk n s.nb, yk := upd s.yk n (R.ykn ω r.2 c0 a), ws := upd s.ws n w }
              fun _ a => .pure (visB R.K (R.ykn ω r.2 c0 a) st, fun _ => 0, fun _ => 0)
          | _ => Prog.fail
      else fin s (R.fresh ω r.2)
    | _, _ => fin s (R.fresh ω r.2)

/-- w^kn = Ā y^kn + w^pub. -/
noncomputable def knAt (s : SSt) (R : Par) (cs : List Common) (n a m : Nat) : Fq :=
  (abar (E.xa s.rho) (polyQ (s.yk n) (2816 * a)) (m / 256)).coeff (m % 256) + wpub (E.xa s.rho) R cs a m
/-- The visible parts of batch n. -/
noncomputable def viewsOf (s : SSt) (R : Par) (cs : List Common) (n : Nat) : Views :=
  ⟨s.v.out n, fun i => (s.v.key n i).sec, R.cOld, R.S, R.valid cs, fun a => (R.cand cs a).isSome, R.inX,
    knAt E s R cs n⟩
/-- The value of the form on the hidden parts. -/
noncomputable def hidden (s : SSt) (n : Nat) : What → FP' (Vec × SSt)
  | .seed => .ret (⟨tab 12 fun _ => 0, []⟩, s)
  | .load .. => .ret (⟨tab 2816 fun _ => 0, s.ws n⟩, s)
  | .tz _ d => match s.te with
    | some x => .ret (⟨[], x.2⟩, s)
    | none => let e := fun n => if n < 2816 then s.vq n + dOf d n else 0
      askK (.shift e) fun a => match a with | .t t => .ret (⟨[], t⟩, { s with te := some (e, t) }) | _ => Prog.fail
  | .tee V =>
    let fin := fun (d : Nat → Int) => (.ret (⟨[0, 0] ++ tab 86 fun l => (d l : FP), tab 86 fun l => (d l : Fq)⟩, { s with d2 := some d }) : FP' _)
    match s.d2 with | some d => fin d | none => askK (.tie V) fun a => match a with | .ints d => fin d | _ => Prog.fail
  | _ => Prog.fail
def Vec.plus (a c : Vec) (C : List Id) (i : Id) : Vec :=
  ⟨List.zipWith (fun x y => x + y * ell ptP C (ptP i)) a.p c.p, List.zipWith (fun x y => x + y * ell ptQ C (ptQ i)) a.q c.q⟩

/-- The forms up to load are a visible part plus a hidden one; the functionality gives the others whole. -/
def What.lin : What → Bool | .seed => true | .tz .. => true | .tee _ => true | .load .. => true | _ => false
def What.job : What → Job
  | .psi I M => .psi I M | .v _ I L => .test I (L.map (·.2.2)) | .row _ I _ => .row I | .chk _ I j ys => .chk I j ys | .key I g x => .key I g x
  | _ => .row []
def Shut.job (I : List Nat) : Shut → Job | .encResp g _ => .encResp I g | .part _ _ j => .part I j
/-- The entry of place i with the visible part v in a run of the target's line. -/
noncomputable def entry (s : SSt) (R : Par) (cs : List Common) (n : Nat) (i : Id) (v : Vec) (w : What) : FP' (VA × SSt) :=
  if w.lin then (hidden s n w).map fun r => (.vec (v.plus r.1 R.cOld i), r.2) else
  let go : FP' (VA × SSt) := .ask (.job (s.blk n) i w.job) fun a => match a with
    | .vec z => .ret (.vec z, { s with rdy := n :: s.rdy, msgs := match w with | .psi _ M => M :: s.msgs | _ => s.msgs })
    | _ => Prog.fail
  if n ∈ s.rdy then go else .ask (.ready (s.blk n) (viewsOf E s R cs n)) fun _ => go

/-- A signature with the nonce 0 under the key x, on a message longer than all opened ones. -/
noncomputable def signZero (k : Key) (x : Nat → Int) (msgs : List Bytes) : Prog Bytes Y (Bytes × Bytes) :=
  let M := List.replicate ((msgs.map List.length).sum + 1) 0
  (muProg k M).bind fun μ => (askH (bytesOf μ ++ Sig.Encode.w1Encode fun _ _ => 0)).map fun y =>
    (M, Sig.Encode.sigEncode ((bytesOf y).take 48) (fun l n => (E.chal y * polys x l).coeff n) fun _ _ => false)
/-- The key from s_1: s_2 = t − A s_1, centred. -/
def complete (k : Key) (s1 : Nat → Int) (n : Nat) : Int :=
  if n < 1280 then s1 n else Sig.cmod (coef (polyQ (k.t.getD · 0) 0 ((n - 1280) / 256) -
    Sig.Assemble.matVec (E.xa k.ρ) (polysQ s1) ((n - 1280) / 256)) ((n - 1280) % 256)) 8380417
/-- The two candidates for the key from a guessed share g of the party at place i, whose visible share is u. -/
def candidates (k : Key) (C : List Id) (i : Id) (u g : Vec) : List (Nat → Int) :=
  [complete E k fun n => cenP ((g.p.getD n 0 - u.p.getD n 0) / ell ptP C (ptP i)),
   complete E k fun n => Sig.cmod ((g.q.getD n 0 - u.q.getD n 0) / ell ptQ C (ptQ i)).val 8380417]

/-- The corrupt parties of the committee that stores in R, at their places on the stored sharing. -/
def Par.cStore (R : Par) : List Id := if R.kind = .reshare then R.cNew else R.cOld
noncomputable def sim (s : SSt) (q : VQ) : FP' (VA × SSt) :=
  if s.out.isSome then Prog.fail else
  match q with
  | .hash x => (liftHH (askH x)).map fun y => (.y y, s)
  | .new R => if R.Ok then .coin (unifT Om) fun ω =>
      .ret (.out .quiet, { s with v := { s.v with kinds := s.v.kinds ++ [R.kind] }, runs := s.runs ++ [(R, ω, .init, none)] })
    else Prog.fail
  | .join n i link known src =>
    let k := match src with | some p => s.v.disk p | none => .nil
    simAct j { s with v := { s.v with key := upd2 s.v.key n i k }
                      lin := if src.any (· ∈ s.disks) then n :: s.lin else s.lin } n (.join i ⟨link, known, k⟩)
  | .reply n i x => simAct j s n (.reply i x)
  | .fin n i => simAct j s n (.fin i)
  | .peek n i link known => simAct j s n (.peek i ⟨link, known, .nil⟩)
  | .form n i w =>
    let v := form E (s.v.out n i) (s.v.key n i).sec w
    match s.runs[n]? with
    | some (R, _, _, some fx) => if n ∈ s.lin then entry E s R fx.cs n i v w else .ret (.vec v, s)
    | _ => .ret (.vec v, s)
  | .encResp n i I x => if n ∈ s.lin then .ask (.job (s.blk n) i (x.job I)) fun a => match a with | .bytes b => .ret (.bytes b, s) | _ => Prog.fail
    else (liftHH (shut (s.v.out n i) (s.v.key n i).sec I x)).map fun b => (.bytes b, s)
  | .store n i p _ d =>
    .ret (.bit true, { s with v := { s.v with disk := upd s.v.disk p (stored (s.v.kinds.getD n .batch) (s.v.out n i) d) }
                              disks := if n ∈ s.lin then p :: s.disks else s.disks
                              own := upd s.own p (((s.runs[n]?).map (·.1.cStore)).getD [], i) })
  | .forge _ _ M σ => .ret (.bit true, { s with out := some (M, σ) })
  | .guess _ p g =>
    match (candidates E g.k (s.own p).1 (s.own p).2 (s.v.disk p) g.v).find? fun x => Short x ∧ tOf (E.xa g.k.ρ) x = g.k.t with
    | some x => (liftHH (signZero E g.k x s.msgs)).map fun o => (.bit true, { s with out := some o })
    | none => Prog.fail
/-- **The adversary against the functionality.** -/
noncomputable def simAdv {α : Type} (T : Prog VQ VA α) : AdvH :=
  (T.via (sim E j) {}).bind fun r => match r.2.out with | some o => .ret o | none => Prog.fail
end

end E2E

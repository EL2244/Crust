import Model.Fun2
namespace E2E
open Lean.Grind MM Fields Classical Skel
open Sig.Assemble (toq coef)
attribute [local instance] Semiring.natCast Ring.intCast

abbrev FP' (α : Type) := Prog Q2 A2 α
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
  /-- late coins and terms of challenges by run and items; the messages of phases -/
  pz : Nat × List Nat → Option (List FP) := fun _ => none
  gz : Nat × List Nat → Option (Id → List FP) := fun _ => none
  cz : Nat × List Nat → List (Sig.NP Int) := fun _ => []
  msgs : List Bytes := []
  out : Option (Bytes × Bytes) := none

def liftH2 {α : Type} : Prog Bytes Y α → FP' α
  | .ret x => .ret x
  | .ask x k => .ask (.hash x) fun a => match a with | .y y => liftH2 (k y) | _ => Prog.fail
  | .coin d k => .coin d fun b => liftH2 (k b)
def askK {α : Type} (q : KQ) (k : KA → FP' α) : FP' α :=
  .ask (.kg q) fun a => match a with | .kg r => k r | _ => Prog.fail
def askP {α : Type} (q : Q2) (k : List FP → FP' α) : FP' α := .ask q fun a => match a with | .p v => k v | _ => Prog.fail
def SSt.rho (s : SSt) : Rho := rhoOf (tab 12 fun n => (s.sd n : FP))

/-- The visible part of the new secrets of the target key generation, and the term of round 24. -/
def visK (a : Sec) (w x : Nat → Int) (sd : Nat → Nat) : New :=
  (⟨fun n => if n < 5504 then 0 else if n < 5506 then 1 else if n < 5518 then (sd (n - 5506) : FP)
      else if n < 5567 then a.p n - (w (2048 + (n - 5518)) : FP) else 0,
    fun n => if n < 2048 then a.q n - (w n : Fq) - (x n : Fq) else if n < 2097 then a.q n - (w n : Fq) else 0⟩,
   fun n => if n < 2048 then (x n : FP) - (a.p n - (w n : FP)) else 0, fun _ => 0)
/-- The visible part of the new secrets of a batch, for s̃ = st. -/
def visB (K : Nat) (yk : Nat → Fq) (st : Nat → Nat) : Sec :=
  ⟨fun n => if n < 2048 then - (st n : FP) else 0, fun n => if n / 2048 < K then yk n else 0⟩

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
  (abar (E.xa s.rho) (polyQ (s.yk n) (2048 * a)) (m / 256)).coeff (m % 256) + wpub (E.xa s.rho) R cs a m
/-- The visible parts of a call chalIx on the kits with opened values L and the challenges c. -/
noncomputable def gateIn (s : SSt) (R : Par) (n : Nat) (I : List Nat) (L : List (Nat × FP)) (c : List (Sig.NP Int)) : ChalIxIn where
  m := R.S.length
  av i e := (s.v.out n i).p (xb + 8192 * phNo I + 10 + e)
  nv i j := 1 + nuOf (L.map (bShare (s.v.out n i))) j
  lam i := lag ptP R.S i 0
  ell i := ell ptP R.cOld (ptP i)
  pos i := R.S.idxOf i
  xv i e := (s.v.out n i).p (pv + 8192 * phNo I + 7680 + e)
  zv i j := zShare (s.v.out n i) (s.v.key n i).sec ((nonces I).getD (j / 2) 0) (c.getD j 0)
  elq i := ell ptQ R.cOld (ptQ i)
/-- The value of the form on the hidden parts. -/
noncomputable def hidden (s : SSt) (R : Par) (cs : List Common) (n : Nat) : What → FP' (Vec × SSt)
  | .seed => .ret (⟨tab 12 fun _ => 0, []⟩, s)
  | .load .. => .ret (⟨tab 2048 fun _ => 0, s.ws n⟩, s)
  | .tz _ d => match s.te with
    | some x => .ret (⟨[], x.2⟩, s)
    | none => let e := fun n => if n < 2048 then s.vq n + dOf d n else 0
      askK (.shift e) fun a => match a with | .t t => .ret (⟨[], t⟩, { s with te := some (e, t) }) | _ => Prog.fail
  | .tee V =>
    let fin := fun (d : Nat → Int) => (.ret (⟨[0, 0] ++ tab 49 fun l => (d l : FP), tab 49 fun l => (d l : Fq)⟩, { s with d2 := some d }) : FP' _)
    match s.d2 with | some d => fin d | none => askK (.tie V) fun a => match a with | .ints d => fin d | _ => Prog.fail
  | .psi I M => match s.pz (n, I) with
    | some ψ => .ret (⟨ψ, []⟩, s)
    | none => askP (.psi (s.blk n) I M (knAt E s R cs n) (R.kits cs I)) fun ψ =>
        .ret (⟨ψ, []⟩, { s with pz := upd s.pz (n, I) (some ψ), msgs := M :: s.msgs })
  | .v _ I L => askP (.test (s.blk n) I) fun v => .ret (⟨v, []⟩, { s with cz := upd s.cz (n, I) (L.map (·.2.2)) })
  | _ => Prog.fail
def Vec.plus (a c : Vec) (C : List Id) (i : Id) : Vec :=
  ⟨List.zipWith (fun x y => x + y * ell ptP C (ptP i)) a.p c.p, List.zipWith (fun x y => x + y * ell ptQ C (ptQ i)) a.q c.q⟩

/-- The entry of place i with the visible part v in a run of the target's line. -/
noncomputable def entry (s : SSt) (R : Par) (cs : List Common) (n : Nat) (i : Id) (v : Vec) : What → FP' (VA × SSt)
  | .gate I _ _ _ L =>
    let fin := fun (h : Id → List FP) => (.ret (.vec ⟨List.zipWith (· + ·) v.p (h i), []⟩, { s with gz := upd s.gz (n, I) (some h) }) : FP' _)
    match s.gz (n, I) with
    | some h => fin h
    | none => .ask (.chalIx (s.blk n) I (gateIn s R n I L (s.cz (n, I)))) fun a => match a with | .terms h => fin h | _ => Prog.fail
  | .key I j x => .ask (.key (s.blk n) I i j x) fun a => match a with
    | .bit b => .ret (.vec (if b then ⟨[1], []⟩ else .nil), s)
    | _ => Prog.fail
  | w => (hidden E s R cs n w).map fun r => (.vec (v.plus r.1 R.cOld i), r.2)

/-- A signature with the nonce 0 under the key x, on a message longer than all opened ones. -/
noncomputable def signZero (k : Key) (x : Nat → Int) (msgs : List Bytes) : Prog Bytes Y (Bytes × Bytes) :=
  let M := List.replicate ((msgs.map List.length).sum + 1) 0
  (muProg k M).bind fun μ => (askH (bytesOf μ ++ Sig.Encode.w1Encode fun _ _ => 0)).map fun y =>
    let z := fun l n => (E.chal y * polys x l).coeff n
    (M, Sig.Encode.sigEncode ((bytesOf y).take 32) z
      (Sig.Assemble.hOf (E.xa k.ρ) (fun i => Sig.Assemble.ofInts fun j => k.t1 i j) (Sig.Assemble.toq (E.chal y)) z fun _ _ => 0))
/-- The key from s_1: s_2 = t − A s_1, centred. -/
def complete (k : Key) (s1 : Nat → Int) (n : Nat) : Int :=
  if n < 1024 then s1 n else Sig.cmod (coef (polyQ (k.t.getD · 0) 0 ((n - 1024) / 256) -
    Sig.Assemble.matVec (E.xa k.ρ) (polysQ s1) ((n - 1024) / 256)) ((n - 1024) % 256)) 8380417
/-- The two candidates for the key from a guessed share g of the party at place i, whose visible share is u. -/
def candidates (k : Key) (C : List Id) (i : Id) (u g : Vec) : List (Nat → Int) :=
  [complete E k fun n => cenP ((g.p.getD n 0 - u.p.getD n 0) / ell ptP C (ptP i)),
   complete E k fun n => Sig.cmod ((g.q.getD n 0 - u.q.getD n 0) / ell ptQ C (ptQ i)).val 8380417]

/-- The corrupt parties of the committee that stores in R, at their places on the stored sharing. -/
def Par.cStore (R : Par) : List Id := if R.kind = .reshare then R.cNew else R.cOld
noncomputable def sim (s : SSt) (q : VQ) : FP' (VA × SSt) :=
  if s.out.isSome then Prog.fail else
  match q with
  | .hash x => (liftH2 (askH x)).map fun y => (.y y, s)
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
  | .encResp n i I l c => if n ∈ s.lin then .ask (.encResp (s.blk n) I i l) fun a => match a with | .bytes b => .ret (.bytes b, s) | _ => Prog.fail
    else (liftH2 (encRespProg (keyOf (s.v.out n i) (phNo I) l) (zShare (s.v.out n i) (s.v.key n i).sec ((nonces I).getD (l / 2) 0) c))).map
      fun b => (.bytes b, s)
  | .store n i p _ d =>
    .ret (.bit true, { s with v := { s.v with disk := upd s.v.disk p (stored (s.v.kinds.getD n .batch) (s.v.out n i) d) }
                              disks := if n ∈ s.lin then p :: s.disks else s.disks
                              own := upd s.own p (((s.runs[n]?).map (·.1.cStore)).getD [], i) })
  | .forge _ _ M σ => .ret (.bit true, { s with out := some (M, σ) })
  | .guess _ p g =>
    match (candidates E g.k (s.own p).1 (s.own p).2 (s.v.disk p) g.v).find? fun x => Short x ∧ tOf (E.xa g.k.ρ) x = g.k.t with
    | some x => (liftH2 (signZero E g.k x s.msgs)).map fun o => (.bit true, { s with out := some o })
    | none => Prog.fail
/-- **The adversary against the functionality.** -/
noncomputable def simAdv {α : Type} (T : Prog VQ VA α) : Adv2 :=
  (T.via (sim E j) {}).bind fun r => match r.2.out with | some o => .ret o | none => Prog.fail
end

end E2E

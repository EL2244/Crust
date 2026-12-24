import Model.AB.EngV
import Model.AL.Stmt
import Model.PB.Flat
import Model.PB.Eng
/-! The adversary against the functionality with families of shares. -/
namespace E2E.AB
open Lean.Grind MM Fields Classical Skel E2E.AD E2E.AL E2E.PB
open AW (QS AS kindOf)
attribute [local instance] Semiring.natCast Ring.intCast

/-- The vault, the runs, and the number of key generations that have passed. -/
structure S1 where
  v : VSt := .init
  runs : List VS := []
  nk : Nat := 0
def First (b : LR) (x : RunIn) : Prop := b.R.kind = .keygen ∧ b.cs = none ∧ IsPass (b.go (fun _ => .nil) x).1
def LR.w0 (b : LR) : Nat → Int := Par.wide (b.R.viewAt b.v b.t b.R.i0)
/-- A step of run n; key generation number j takes the key k, if one is given. -/
noncomputable def act1 (k : Option FKey) (j : Nat) (s : S1) (n : Nat) (x : RunIn) : Dist (VA × S1) :=
  match s.runs[n]? with
  | none => .zero
  | some r => (actV (match k with
      | some k => if First r.1 x ∧ s.nk = j then fun b cs => lawK k b.w0 (b.a0 cs) else lawV
      | none => lawV) r x).map fun y => let u := kept s.v n (Par.actor x) y.1
      (u.1, ⟨u.2, s.runs.set n y.2, if First r.1 x then s.nk + 1 else s.nk⟩)
noncomputable def new1 (s : S1) (R : Par) : Dist (VA × S1) :=
  (startV R).map fun r => (.out .quiet, { s with v := { s.v with kinds := s.v.kinds ++ [R.kind] }, runs := s.runs ++ [r] })
def S1.src (s : S1) (src : Option Party) : Vec := match src with | some p => s.v.disk p | none => .nil
def S1.join (s : S1) (n : Nat) (i : Id) (src : Option Party) : S1 := { s with v := { s.v with key := upd2 s.v.key n i (s.src src) } }
def S1.store (s : S1) (n : Nat) (i : Id) (p : Party) (d : Vec) : S1 :=
  { s with v := { s.v with disk := E2E.upd s.v.disk p (stored (s.v.kinds.getD n .batch) (s.v.out n i) d) } }
/-- The places are corrupted in turn; T gives the share and the late values of each. -/
noncomputable def moves (X : Explain) (T : Nat → VS → Id → Sec × (Ix → FP)) : List (Nat × Id) → List VS → List Om × List VS
  | [], l => ([], l)
  | x :: pl, l => match l[x.1]? with
    | some r => let y := r.1.corruption X x.2 (T x.1 r x.2).1 (T x.1 r x.2).2; let z := moves X T pl (l.set x.1 (y.2, r.2)); (y.1 :: z.1, z.2)
    | none => moves X T pl l
def trueT (_ : Nat) (r : VS) (i : Id) : Sec × (Ix → FP) := (tgt r i, AW.slice i r.2.lt)

abbrev FS' (α : Type) := Prog (QS Job) AS α
/-- c: true outside the line lin of the target. ix, blk: the sharing or batch of a run; par, own: sharing and Sum of a run that loads
and of a disk; C, sh, got: corrupted places by sharing, with their shares and their values in batches. -/
structure SE where
  c : S1 := {}
  sd : Nat → Nat := fun _ => 0
  vq : Nat → Fq := fun _ => 0
  e : Option (Nat → Fq) := none
  tied : Bool := false
  lin : List Nat := []
  ns : Nat := 0
  nb : Nat := 0
  ix : Nat → Option Nat := fun _ => none
  blk : Nat → Option Nat := fun _ => none
  par : Nat → Nat × Vec := fun _ => (0, .nil)
  own : Party → Option ((Nat × Vec) × Id) := fun _ => none
  C : Nat → List Id := fun _ => []
  sh : Nat → Id → Sec := fun _ _ => .zero
  got : Nat → Id → (Nat → Sec) × List (Ix → FP) := fun _ _ => (fun _ => .zero, [])
  out : Option (Bytes × Bytes) := none
def liftS {α : Type} : Prog Bytes Y α → FS' α
  | .ret x => .ret x
  | .ask x k => .ask (.hash x) fun a => match a with | .a (.y y) => liftS (k y) | _ => Prog.fail
  | .coin d k => .coin d fun b => liftS (k b)
def shiftS (e : Nat → Fq) : Sec := ⟨fun _ => 0, fun n => if n < 1280 then e n else 0⟩
def Stores (R : Par) (i : Id) : Prop := R.kind = .reshare ↔ 128 ≤ i.val
noncomputable def knOf (A : Mat) (yk : Nat → Fq) (R : Par) (cs : List Common) (a m : Nat) : Fq :=
  (abar A (polyQ yk (2816 * a)) (m / 256)).coeff (m % 256) + wpub A R cs a m
namespace SE
variable (s : SE)
def disk (x : Nat × Vec) (c : Id) : Vec := stored (kindOf x.1) (s.sh x.1 c) x.2
def put (n : Nat) (r : VS) : SE := { s with c := { s.c with runs := s.c.runs.set n r } }
def share {α : Type} (n f : Nat) (C : List Id) (a : Id → Sec) (k : SE → FS' α) : FS' α := .ask (.share f C a) fun _ =>
  k { s with ns := s.ns + 1, ix := E2E.upd s.ix n (some s.ns), C := E2E.upd s.C s.ns C, sh := E2E.upd s.sh s.ns a }
/-- The first pass of a run of the line, on the common parts c0. -/
noncomputable def fix {α : Type} (E : Env) (n : Nat) (b : LR) (c0 : List Common) (k : SE → LR → FS' α) : FS' α :=
  match b.R.kind with
  | .keygen => .ask (.kg .first) fun a => match a with
    | .a (.kg (.masked y sd)) => let x := visK (b.a0 c0) b.w0 y sd
      share { s with c := { s.c with nk := s.c.nk + 1 }, sd := sd, vq := x.1.q, lin := n :: s.lin } n b.R.f b.R.cOld (b.vis c0 x.1)
        fun s => k s (b.fixK c0 x.2.1)
    | _ => Prog.fail
  | .batch => .ask (.sample b.R.f b.side (b.R.xkn b.v b.t c0 (b.a0 c0))) fun a => match a with
    | .a (.drawn st _) => let yk := b.R.ykn b.v b.t c0 (b.a0 c0)
      .ask (.ready s.nb (s.par n).1 (s.par n).2 ⟨fun j => (b.vis c0 (visB b.R.K yk st) j).add (b.own j), fun _ => .zero, s.C (s.par n).1, b.R.S,
          b.R.valid c0, liveOf b.R c0, b.R.inX, knOf (E.xa (FKey.rho ⟨fun _ => 0, s.sd⟩)) yk b.R c0⟩) fun _ =>
        k { s with nb := s.nb + 1, blk := E2E.upd s.blk n (some s.nb) } (b.fixK c0 fun _ => 0)
    | _ => Prog.fail
  | .reshare => s.share n b.R.f' (b.R.cNew.map (· - 128))
      (fun j => (b.ext [] (j + 128)).add ((shiftS (s.e.getD fun _ => 0)).at b.R.cNew (j + 128))) fun s => k s b.fixR
noncomputable def act (E : Env) (j n : Nat) (x : RunIn) : FS' (VA × SE) :=
  match s.c.runs[n]? with
  | none => Prog.fail
  | some (b, y) => if ¬ (n ∈ s.lin ∨ (First b x ∧ s.c.nk = j)) then .coin (act1 none j s.c n x) fun r => .ret (r.1, { s with c := r.2 }) else
    let b := if b.Turn x then b.arm fun c => (s.disk (s.par n) c).sec else b
    let r := b.go (keys (b, y)) x
    match r.1 with
    | .pass _ cs f =>
      let done := fun (s : SE) (b : LR) => (.ret (.out (.pass Vec.nil.sec cs (if b.R.kind = .reshare then f else b.F (Par.actor x))), s.put n (b, y)) : FS' _)
      if r.2.cs.isSome then done s r.2 else s.fix E n r.2 (cs.take (b.R.k + 6)) done
    | o => .ret (.out o, s.put n (r.2, y))
def getV (q : QS Job) : FS' (VA × SE) := .ask q fun a => match a with
  | .a (.vec v) => .ret (.vec v, s) | .a (.bytes z) => .ret (.bytes z, s) | _ => Prog.fail
/-- The entry of place i in run n of the line. -/
def entry (n : Nat) (i : Id) (w : What) : FS' (VA × SE) :=
  match w with
  | .seed => s.getV (.lin none i w)
  | .tz _ d => if s.e.isSome then s.getV (.lin none i w) else
      .ask (.kg (.shift (shiftOf s.vq d))) fun _ => getV { s with e := some (shiftOf s.vq d) } (.lin none i w)
  | .tee V => if s.tied then s.getV (.lin none i w) else .ask (.kg (.tie V)) fun _ => getV { s with tied := true } (.lin none i w)
  | .load .. => s.getV (.lin (s.blk n) i w)
  | _ => s.getV (.job ((s.blk n).getD 0) i w.job)
/-- The corruptions on the sharings of the line. -/
noncomputable def asks : List (Nat × Id) → SE → FS' SE
  | [], s => .ret s
  | x :: pl, s => match s.ix x.1, s.c.runs[x.1]? with
    | some m, some r => if ¬ Stores r.1.R x.2 then asks pl s else let c := down r.1.R x.2
      .ask (.corruption m c) fun a => match a with
        | .opened o l t => asks pl { s with C := E2E.upd s.C m (c :: s.C m), sh := upd2 s.sh m c o, got := upd2 s.got m c (l, t) }
        | _ => Prog.fail
    | _, _ => asks pl s
def seen (n : Nat) (r : VS) (i : Id) : Sec × (Ix → FP) :=
  if n ∉ s.lin then trueT n r i else match r.1.R.kind with
  | .batch => let g := s.got (s.par n).1 i; let b := (s.blk n).getD 0; (g.1 b, g.2.getD b fun _ => 0)
  | .keygen => (s.sh 0 i, fun _ => 0)
  | .reshare => (if i.val < 128 then (s.disk (s.par n) i).sec else s.sh ((s.ix n).getD 0) (i - 128), fun _ => 0)
end SE
noncomputable def simQ (E : Env) (j : Nat) (s : SE) : VQ → FS' (VA × SE)
  | .hash x => (liftS (askH x)).map fun y => (.y y, s)
  | .new R => .coin (new1 s.c R) fun r => .ret (r.1, { s with c := r.2 })
  | .join n i link known src => SE.act (match src.bind s.own with
      | some o => { s with lin := n :: s.lin, par := E2E.upd s.par n o.1 }
      | none => { s with c := s.c.join n i src }) E j n (.join i ⟨link, known, s.c.src src⟩)
  | .reply n i x => s.act E j n (.reply i x)
  | .fin n i => s.act E j n (.fin i)
  | .peek n i link known => s.act E j n (.peek i ⟨link, known, .nil⟩)
  | .form n i w => if n ∈ s.lin then s.entry n i w else .ret (.vec (form E (s.c.v.out n i) (s.c.v.key n i).sec w), s)
  | .encResp n i I x => if n ∈ s.lin then s.getV (.job ((s.blk n).getD 0) i (x.job I))
      else (liftS (shut (s.c.v.out n i) (s.c.v.key n i).sec I x)).map fun b => (.bytes b, s)
  | .store n i p _ d => .ret (.bit true, match s.ix n with
      | some m => { s with own := E2E.upd s.own p (some ((m, d), if i.val < 128 then i else i - 128)) }
      | none => { s with c := s.c.store n i p d })
  | .forge _ _ M σ => .ret (.bit true, { s with out := some (M, σ) })
  | .guess .. => Prog.fail
noncomputable def simE (X : Explain) (E : Env) (j : Nat) (s : SE) (q : VQA) : FS' (VAA × SE) :=
  if s.out.isSome then Prog.fail else match q with
  | .q x _ => (simQ E j s x).map fun r => (.a r.1, r.2)
  | .corruption pl ps => (SE.asks pl s).map fun s => let z := moves X s.seen pl s.c.runs
      (.opened z.1 (ps.map fun p => match s.own p with | some o => s.disk o.1 o.2 | none => s.c.v.disk p), { s with c := { s.c with runs := z.2 } })
/-- **The adversary against funS.** -/
noncomputable def simA (X : Explain) (E : Env) (j : Nat) {α : Type} (T : Prog VQA VAA α) : AW.AdvS Job (Bytes × Bytes) :=
  (T.via (simE X E j) {}).bind fun r => match r.2.out with | some o => .ret o | none => Prog.fail

end E2E.AB

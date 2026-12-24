import Model.Stmt
namespace E2E.PB
open Lean.Grind MM Fields Classical Skel
attribute [local instance] Semiring.natCast Ring.intCast

abbrev PH (α : Type) := Prog Bytes Y α
abbrev Tb := Table Bytes Y
noncomputable abbrev lz : Step Tb Bytes Y := lazy (univ Y)
noncomputable def val {σ α : Type} (impl : σ → VQ → PH (VA × σ)) (g : σ → Tb → Rat) (T : Prog VQ VA α) (s : σ) (τ : Tb) : Rat :=
  ((T.via impl s).run lz τ).E fun r => g r.1.2 r.2
def ofD {α : Type} (d : Dist α) : PH α := .coin d .ret

noncomputable def lawK (k : FKey) (w0 : Nat → Int) (a : Sec) : Dist New :=
  (draws wideL 0 2865).map fun w => (newK a w0 ⟨k.s, k.sd, w⟩, leadK a w0 ⟨k.s, k.sd, w⟩, fun _ => 0)
noncomputable def act1 (k : Option FKey) (j : Nat) (s : SSt) (n : Nat) (x : RunIn) : Dist (VA × SSt) :=
  match s.runs[n]? with
  | none => .zero
  | some (R, ω, t, fx) =>
    let i := Par.actor x; let r := R.step ω t x
    let fin := fun (s : SSt) (law : List Common → Sec → Dist New) =>
      (R.stepKB ω t law fx x).map (keep s n i R ω)
    if R.kind = .reshare then (R.stepR ω t x).map fun y => keep s n i R ω (y.1, y.2, fx) else
    match r.1, fx with
    | .pass .., none =>
      if R.kind = .keygen then
        match k with
        | some k => if s.nk = j then fin { s with nk := s.nk + 1 } fun _ a => lawK k (Par.wide (R.viewAt ω r.2 R.i0)) a
            else fin { s with nk := s.nk + 1 } (R.fresh ω r.2)
        | none => fin { s with nk := s.nk + 1 } (R.fresh ω r.2)
      else fin s (R.fresh ω r.2)
    | _, _ => fin s (R.fresh ω r.2)
noncomputable def newRun (s : SSt) (R : Par) : Dist (VA × SSt) := (unifT Om).map fun ω =>
  (.out .quiet, { s with v := { s.v with kinds := s.v.kinds ++ [R.kind] }, runs := s.runs ++ [(R, ω, .init, none)] })
def loadKey (s : SSt) (src : Option Party) : Vec := match src with | some p => s.v.disk p | none => .nil
noncomputable def encRespOf (o key : Sec) (I : List Nat) (l : Nat) (c : Sig.NP Int) : PH Bytes :=
  encRespProg (keyOf o (phNo I) l) (zShare o key ((nonces I).getD (l / 2) 0) c)
noncomputable def core1 (E : Env) (k : Option FKey) (j : Nat) (s : SSt) : VQ → PH (VA × SSt)
  | .hash x => (askH x).map fun y => (.y y, s)
  | .new R => ofD (newRun s R)
  | .join n i link known src =>
    ofD (act1 k j { s with v := { s.v with key := upd2 s.v.key n i (loadKey s src) } } n (.join i ⟨link, known, loadKey s src⟩))
  | .reply n i x => ofD (act1 k j s n (.reply i x))
  | .fin n i => ofD (act1 k j s n (.fin i))
  | .peek n i link known => ofD (act1 k j s n (.peek i ⟨link, known, .nil⟩))
  | .form n i w => .ret (.vec (form E (s.v.out n i) (s.v.key n i).sec w), s)
  | .encResp n i I l c => (encRespOf (s.v.out n i) (s.v.key n i).sec I l c).map fun b => (.bytes b, s)
  | .store n i p _ d =>
    .ret (.bit true, { s with v := { s.v with disk := upd s.v.disk p (stored (s.v.kinds.getD n .batch) (s.v.out n i) d) } })
  | .forge _ k M σ => (verifyProg E k M σ).map fun b => (.bit b, s)
  | .guess _ p g => .ret (.bit (decide (g.Ok E s.v.disk p)), s)
noncomputable def guarded {σ : Type} (E : Env) (cap : Caps) (c : σ → VQ → PH (VA × σ)) (s : VH × σ) (q : VQ) :
    PH (VA × (VH × σ)) :=
  if Legal E s.1 cap q then (c s.2 q).map fun r => (r.1, ((q, r.1) :: s.1, r.2)) else Prog.fail
noncomputable def won {σ : Type} (j : Nat) (s : VH × σ) (_ : Tb) : Rat := ind (decide (Won j s.1))

/-- The hidden part of every stored share in the line of the target: s and Γ modulo P, s_1 modulo q. -/
def hk (k : FKey) : Sec :=
  ⟨fun n => if n < 2816 then (k.s n : FP) else if n < 2944 then (((rowL.Gam k.s).coeff (n - 2816) : Int) : FP) else 0,
   fun n => if n < 1280 then (k.s n : Fq) else 0⟩
def hidK (k : FKey) (w : Nat → Int) : Sec where
  p n := if n < 2944 then (hk k).p n else if n < 4480 then 0 else if n < 4482 then testSum k.s (n - 4480) - 1
    else if n < 4494 then 0 else if n < 4543 then (w (2816 + (n - 4494)) : FP) else 0
  q n := if n < 2816 then (k.s n : Fq) else if n < 2865 then (w n : Fq) else 0
/-- The draw with ŝ = s − s̃, when d.sh holds s̃. -/
def flip (k : FKey) (d : BatchDraw) : BatchDraw := { d with sh := fun n => ((k.s n - d.sh n) % 16291530649).toNat }
def hidB (k : FKey) (f K : Nat) (live ins : Nat → Bool) (xk : Nat → FP) (d : BatchDraw) : Sec :=
  ⟨fun n => if n < 2816 then (k.s n : FP) else (newB f K live ins xk (fun _ => 0) (flip k d)).p n,
   (newB f K live ins xk (fun _ => 0) (flip k d)).q⟩
/-- The first answer of the key part, and the shift for the visible secrets vq and the Sum d. -/
def xOf (k : FKey) (w : Nat → Int) (n : Nat) : Int := if n < 2816 then k.s n - w n else 0
def shiftOf (vq : Nat → Fq) (d : Vec) (n : Nat) : Fq := if n < 2816 then vq n + dOf d n else 0
structure G2 where
  s : SSt := {}
  w : Nat → Int := fun _ => 0
  d : Nat → BatchDraw := fun _ => ⟨fun _ => 0, (fun _ => 0, fun _ => 0), fun _ _ => (fun _ => 0, fun _ => 0), fun _ => ⟨0, fun _ => 0, fun _ => 0⟩, fun _ => 0⟩
  xk : Nat → Nat → FP := fun _ _ => 0
  lt : Nat → Ix → FP := fun _ _ => 0
noncomputable def liveOf (R : Par) (cs : List Common) (a : Nat) : Bool := (R.cand cs a).isSome
noncomputable def G2.hid (k : FKey) (g : G2) (n : Nat) : Sec :=
  match g.s.runs[n]? with
  | some (R, _, _, fx) => (match R.kind, fx with
    | .keygen, _ => hidK k g.w
    | .batch, some x => hidB k R.f R.K (liveOf R x.cs) R.inX (g.xk n) (g.d n)
    | .batch, none => .zero
    | .reshare, _ => hk k)
  | none => .zero
/-- The batch n as the functionality holds it, and the hidden parts of its commitments. -/
def G2.bat (g : G2) (R : Par) (n : Nat) : HBat := ⟨R.f, R.K, R.hon R.S, g.xk n, g.d n, g.lt n⟩
noncomputable def wsOf (E : Env) (k : FKey) (B : HBat) : List Fq := (List.range B.K).flatMap fun a => tab 1536 (B.w E k a)
/-- The private values of place i on the table lt, less those on the table 0. -/
def dpr (R : Par) (ω : Om) (t : RunSt) (lt : Ix → FP) (i : Id) : Sec :=
  (R.priv (R.viewAt (lt, ω.2) t i) i).sub (R.priv (R.viewAt (fun _ => 0, ω.2) t i) i)
noncomputable def act2 (E : Env) (k : FKey) (j : Nat) (g : G2) (n : Nat) (x : RunIn) : Dist (VA × G2) :=
  match g.s.runs[n]? with
  | none => .zero
  | some (R, ω, t, fx) =>
    let i := Par.actor x; let r := R.step ω t x
    let fin := fun (g : G2) (law : List Common → Sec → Dist New) =>
      (R.stepKB ω t law fx x).map fun y => ((keep g.s n i R ω y).1, { g with s := (keep g.s n i R ω y).2 })
    if R.kind = .reshare then (R.stepR ω t x).map fun y =>
      ((keep g.s n i R ω (y.1, y.2, fx)).1, { g with s := (keep g.s n i R ω (y.1, y.2, fx)).2 }) else
    match r.1, fx with
    | .pass _ cs _, none =>
      let c0 := cs.take (R.k + 6); let a := secOf (R.hon R.S) (R.outAt ω r.2 c0)
      if R.kind = .keygen then
        if g.s.nk = j then (draws wideL 0 2865).bind fun w =>
          fin { g with w := w, s := { g.s with nk := g.s.nk + 1, sd := k.sd, lin := n :: g.s.lin
                                               vq := (visK a (Par.wide (R.viewAt ω r.2 R.i0)) (xOf k w) k.sd).1.q } }
            fun _ a => .pure (visK a (Par.wide (R.viewAt ω r.2 R.i0)) (xOf k w) k.sd)
        else fin { g with s := { g.s with nk := g.s.nk + 1 } } (R.fresh ω r.2)
      else if n ∈ g.s.lin then (batchDraw R.f R.K).bind fun d => (unifT (Ix → FP)).bind fun lt =>
        fin { g with d := upd g.d n d, xk := upd g.xk n (R.xkn ω r.2 c0 a), lt := upd g.lt n lt
                     s := { g.s with nb := g.s.nb + 1, blk := upd g.s.blk n g.s.nb, yk := upd g.s.yk n (R.ykn ω r.2 c0 a)
                                     ws := upd g.s.ws n (wsOf E k ⟨R.f, R.K, R.hon R.S, R.xkn ω r.2 c0 a, d, lt⟩) } }
          fun _ a => .pure (visB R.K (R.ykn ω r.2 c0 a) d.sh, fun _ => 0, fun _ => 0)
      else fin g (R.fresh ω r.2)
    | _, _ => fin g (R.fresh ω r.2)
noncomputable def G2.disk (k : FKey) (g : G2) (p : Party) : Vec :=
  if p ∈ g.s.disks then (g.s.v.disk p).plus (hk k).vec (g.s.own p).1 (g.s.own p).2 else g.s.v.disk p
/-- The true outputs and the true key of place i in run n, once it has passed. -/
noncomputable def G2.tout (k : FKey) (g : G2) (n : Nat) (i : Id) : Sec :=
  match g.s.runs[n]? with
  | some (R, ω, t, some _) => if n ∈ g.s.lin then ((g.s.v.out n i).add ((g.hid k n).at R.cOld i)).add (dpr R ω t (g.lt n) i) else g.s.v.out n i
  | _ => g.s.v.out n i
noncomputable def G2.tkey (k : FKey) (g : G2) (n : Nat) (i : Id) : Sec :=
  match g.s.runs[n]? with
  | some (R, _, _, some _) => if n ∈ g.s.lin then (g.s.v.key n i).sec.add ((hk k).at R.cOld i) else (g.s.v.key n i).sec
  | _ => (g.s.v.key n i).sec
/-- Forms that are linear in the shares, and those that read no private value. -/
def _root_.E2E.What.lin : What → Bool | .gate .. => false | .key .. => false | _ => true
def _root_.E2E.What.low : What → Prop
  | .psi I _ => phNo I < 32
  | .v _ _ L => ∀ x ∈ L, x.1 < 100 ∧ x.2.1 < 200
  | _ => True
noncomputable def G2.entry (E : Env) (k : FKey) (g : G2) (n : Nat) (i : Id) (w : What) : Vec :=
  let v := form E (g.s.v.out n i) (g.s.v.key n i).sec w
  if w.lin then (match g.s.runs[n]? with
    | some (R, _, _, some _) => if n ∈ g.s.lin then v.plus (form E (g.hid k n) (hk k) w) R.cOld i else v
    | _ => v)
  else form E (g.tout k n i) (g.tkey k n i) w
noncomputable def joinS (s : SSt) (n : Nat) (i : Id) (src : Option Party) : SSt :=
  { s with v := { s.v with key := upd2 s.v.key n i (loadKey s src) }, lin := if src.any (· ∈ s.disks) then n :: s.lin else s.lin }
noncomputable def storeS (s : SSt) (n : Nat) (i : Id) (p : Party) (d : Vec) : SSt :=
  { s with v := { s.v with disk := upd s.v.disk p (stored (s.v.kinds.getD n .batch) (s.v.out n i) d) }
           disks := if n ∈ s.lin then p :: s.disks else s.disks
           own := upd s.own p (((s.runs[n]?).map (·.1.cStore)).getD [], i) }
noncomputable def core2 (E : Env) (k : FKey) (j : Nat) (g : G2) : VQ → PH (VA × G2)
  | .hash x => (askH x).map fun y => (.y y, g)
  | .new R => ofD ((newRun g.s R).map fun r => (r.1, { g with s := r.2 }))
  | .join n i link known src => ofD (act2 E k j { g with s := joinS g.s n i src } n (.join i ⟨link, known, loadKey g.s src⟩))
  | .reply n i x => ofD (act2 E k j g n (.reply i x))
  | .fin n i => ofD (act2 E k j g n (.fin i))
  | .peek n i link known => ofD (act2 E k j g n (.peek i ⟨link, known, .nil⟩))
  | .form n i w => .ret (.vec (g.entry E k n i w), g)
  | .encResp n i I l c => (encRespOf (g.tout k n i) (g.tkey k n i) I l c).map fun b => (.bytes b, g)
  | .store n i p _ d => .ret (.bit true, { g with s := storeS g.s n i p d })
  | .forge _ k' M σ => (verifyProg E k' M σ).map fun b => (.bit b, g)
  | .guess _ p x => .ret (.bit (decide (x.Ok E (g.disk k) p)), g)

abbrev FS := St2
noncomputable def coreF (E : Env) (cap : Caps) (k : FKey) (j : Nat) (s : SSt × FS) (q : VQ) : PH (VA × (SSt × FS)) :=
  ((sim E j s.1 q).via (fun2 E k cap.blk) s.2).map fun r => (r.1.1, (r.1.2, r.2))
noncomputable def winF (E : Env) (k : FKey) (s : SSt × FS) (τ : Tb) : Rat :=
  match s.1.out with
  | some o => (match s.2.kr.e with
    | some e => if o.1 ∈ s.2.msgs then 0 else ((verifyProg E (k.key E e) o.1 o.2).run lz τ).Pr (·.1)
    | none => 0)
  | none => 0

end E2E.PB

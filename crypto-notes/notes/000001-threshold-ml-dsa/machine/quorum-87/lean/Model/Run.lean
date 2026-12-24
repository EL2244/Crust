import Model.Pre
namespace E2E
open Lean.Grind MM MM.Pg Fields Classical
attribute [local instance] Semiring.natCast Ring.intCast

/-- Shares in both moduli, by place. -/
structure Sec where
  p : Nat → FP
  q : Nat → Fq
def Sec.add (a b : Sec) : Sec := ⟨fun n => a.p n + b.p n, fun n => a.q n + b.q n⟩
/-- The places of the late coins and of the private values (keys and key polynomials), 8,192 for each phase number. -/
def xb : Nat := 411520
def pv : Nat := 673664
def pd : Nat := 935808

namespace Par
variable (R : Par)
/-- The number of kits; the places that hold uniform values, and the numbers of these values. -/
def T : Nat := nKit R.K
def inX (_ : Par) (n : Nat) : Bool := decide (xb ≤ n ∧ (n - xb) / 8192 < nPh ∧ (n - xb) % 8192 < 10)
def xNo (_ : Par) (n : Nat) : Nat := 10 * ((n - xb) / 8192) + (n - xb) % 8192
/-- Kit a takes slot a mod κ of coin ⌊a/κ⌋, and is empty unless both masks are below P. The value is the number of its first side. -/
noncomputable def candP (cs : List Common) (a : Nat) : Option Nat :=
  let t := 2 * (a / R.kap)
  if a < R.T ∧ R.opened cs t (a % R.kap) = 1 ∧ R.opened cs (t + 1) (a % R.kap) = 1 then some t else none
noncomputable def cand (cs : List Common) (a : Nat) : Option Nat := R.candP cs a
/-- The outputs of a batch at a signer with the shares b on W and u of deal 2. Modulo P: ŝ (3,840), then 4,734 places for each number
a: x (3,840) and the slots of u' (648) of nonce a < K, and for each side E + r with the 122 cells of kit a < T; from xb on the uniform
values. Modulo q: ŷ by nonce. Places of empty kits hold 0. -/
noncomputable def outP (cs : List Common) (b : Nat → FP) (u : Nat → Fq) : Sec where
  p n :=
    let L := R.lay cs; let T := R.task; let ev := fun φ : Packed.Aff FP => φ.fn (fun m _ => b m) 0
    let a := (n - 3840) / 4734; let m := (n - 3840) % 4734
    if n < 3840 then b (Packed.Lay.oS T + n)
    else if xb ≤ n then (if R.inX n then b (Packed.Lay.oX T + R.xNo n) else 0)
    else if m < 4488 then (if ¬ a < R.K then 0 else if m < 3840 then ev (L.ncA (T.crd a m).1 (T.crd a m).2)
        else b (Packed.Lay.oU T + (648 * a + (m - 3840))) + uSum cs (648 * a + (m - 3840)))
    else match R.candP cs a with
    | none => 0
    | some t => ev (L.tdA (2 * T.G + 123 * t + (m - 4488)) (a % R.kap))
  q n := if n / 3840 < R.K then u (3840 * R.live cs (n / 3840) + n % 3840) else 0
/-- s, Γ, the two values of the key test, sd and b̂ modulo P from the places 0, 3840, 5504, 5506 and 5518 on. Modulo q: ŝ_q and b̂_q. -/
noncomputable def outK (cs : List Common) (s : Val → FP) (u : Val → Fq) : Sec where
  p n :=
    let o := (keygen realC).out (R.zp cs); let ev := fun w : A FP => w.eval fun x => s (R.plc cs x)
    if n < 3840 then ev (o.s n) else if n < 3968 then ev (gam realC o.γ (n - 3840)) else if n < 5504 then 0
    else if n < 5506 then ev (o.bit (n - 5504)) else if n < 5518 then s (.inr (86 + (n - 5506)))
    else if n < 5604 then s (.inr (n - 5518)) else 0
  q n := if n < 3926 then u (.inr n) else 0
/-- The shares of k̂ of a new party. -/
def outR (s : Val → FP) (u : Val → Fq) : Sec := ⟨fun n => if n < 3968 then s (.inr n) else 0, fun n => if n < 1792 then u (.inr n) else 0⟩
/-- Value n of the key of i among G: the sum of its late streams, in a range of its own. -/
def _root_.E2E.keyAmong (st : Lab → Id → Id → Nat → FP) (G : List Id) (i : Id) (n : Nat) : FP :=
  lsum G fun j => if i < j then st .late i j (262144 + n) else if j < i then st .late j i (524288 + n) else 0
/-- The number of pair value e of phase number p in the rows of the owner l toward k, and this value. -/
def _root_.E2E.rowNo (l k : Id) (p e : Nat) : Nat := (if l < k then 262144 else 524288) + 8192 * p + 7740 + e
def _root_.E2E.rowAt (st : Lab → Id → Id → Nat → FP) (l k : Id) (p e : Nat) : FP :=
  if l < k then st .late l k (rowNo l k p e) else st .late k l (rowNo l k p e)
/-- The values of place i among G that are no shares, in three windows: the keys; 60 values of its own rows for each peer k; and those
of the rows of k. -/
def _root_.E2E.privAt (st : Lab → Id → Id → Nat → FP) (G : List Id) (i : Id) (n : Nat) : FP :=
  let m := n - pd; let k : Id := Fin.ofNat 256 (m % 8192 / 60); let p := m % 262144 / 8192; let e := m % 8192 % 60
  if n < pv then 0 else if n < pd then keyAmong st G i (n - pv)
  else if m < 524288 ∧ k ∈ G ∧ k ≠ i then (if m < 262144 then rowAt st i k p e else rowAt st k i p e) else 0
def priv (v : View) (i : Id) : Sec where
  p n := if R.kind = .batch then privAt v.s.p R.S i n else 0
  q _ := 0
noncomputable def out (v : View) (i : Id) (tr : List Reply) : Sec :=
  match R.kind with
  | .batch => (R.outP (tr.map (·.com)) (R.onW v i tr) (R.onQ v i tr)).add (R.priv v i)
  | .keygen => R.outK (tr.map (·.com)) (R.shP v i tr) (R.shQ v i tr)
  | .reshare => outR (R.shP v i tr) (R.shQ v i tr)
/-- The wide integers (wm, wb) of a party (specs/moulin-majority.md, section 6; specs/moulin-majority-bytes.md, section 5). -/
def wide (v : View) (n : Nat) : Int := wideOf fun k => Sig.gauss gaussM (v.blk 0 (n % 3840) (k + 10 * (n / 3840)))
/-- Round 24, which leaves in the step that passes the commit point: L_i (s, b̂) − (wm, wb) modulo P and (wm, wb) − L_i (ŝ_q, b̂_q)
modulo q, under pads over S. Empty in other runs. -/
def conv (v : View) (i : Id) (o : Sec) : Vec :=
  if R.kind = .keygen then
    ⟨addPad v.s.p .late R.S i (tab 3926 fun n => R.wt ptP i * o.p (if n < 3840 then n else 5518 + (n - 3840)) - (wide v n : FP)),
     addPad v.s.q .late R.S i (tab 3926 fun n => (wide v n : Fq) - R.wt ptQ i * o.q n)⟩
  else .nil
end Par

/-- A tag that an honest party formed under the true key of the pair: name, sender, receiver, the common parts that its th
hashes after rid and the nonces, and the entry. -/
structure Tag where
  nm : Tn
  i : Id
  j : Id
  cs : List Common
  x : Vec

/-- The state of the honest parties of a run. -/
structure RunSt where
  join : Id → Option Join
  tr : Id → List Reply
  dead : Id → Bool
  tags : List Tag
def RunSt.init : RunSt := ⟨fun _ => none, fun _ => [], fun _ => false, []⟩

inductive RunIn
  /-- the reply to round 1 has passed Own -/
  | join (i : Id) (J : Join)
  | reply (i : Id) (x : Reply)
  /-- End -/
  | fin (i : Id)
  /-- the message of round 2 that place i would send under other keys; it changes nothing -/
  | peek (i : Id) (J : Join)
inductive RunOut
  | quiet
  | msg (m : Msg)
  | complaint (j : Id)
  | disclose (v : View)
  /-- the outputs, the common parts so far, and the entry of round 24 -/
  | pass (o : Sec) (cs : List Common) (first : Vec)

namespace Par
variable (R : Par) (ω : Om)
/-- The tags that go with the message m of party i on tr. A tag under a key that only i holds is valid for nobody. -/
def newTags (J : Join) (i : Id) (tr : List Reply) (m : Msg) : List Tag :=
  match R.lst tr.length with
  | some ⟨some nm, snd, rcv, _⟩ =>
    if i ∈ snd then (rcv.filter fun j => j ≠ i ∧ J.link j).map fun j => ⟨nm, i, j, tr.map (·.com), m.ent⟩ else []
  | _ => []
/-- Own: the party's own entry of each list stands unchanged. -/
def Own (J : Join) (i : Id) (tr : List Reply) (x : Reply) : Prop :=
  ∀ L, R.lst tr.length = some L → i ∈ L.snd → x.com.ents i = (R.send (view R.C ω i J) J.key i tr).ent
/-- The tag of j for i is valid on i's own th: it is delivered as valid, and j is corrupt or formed it under the key that i holds. -/
def Valid (tags : List Tag) (J : Join) (i : Id) (tr : List Reply) (x : Reply) (nm : Tn) (j : Id) : Prop :=
  x.prv.ok j = true ∧ (R.C j = true ∨ (J.link j = true ∧ ⟨nm, j, i, tr.map (·.com), x.com.ents j⟩ ∈ tags))
/-- Auth: each tag for the party is valid on its own th. The senders whose tag is false, by rising place. -/
noncomputable def falseTags (tags : List Tag) (J : Join) (i : Id) (tr : List Reply) (x : Reply) : List Id :=
  match R.lst tr.length with
  | some ⟨some nm, snd, rcv, _⟩ => if i ∈ rcv then snd.filter fun j => j ≠ i ∧ ¬ R.Valid tags J i tr x nm j else []
  | _ => []
noncomputable def emit (s : RunSt) (J : Join) (i : Id) (tr : List Reply) : RunOut × RunSt :=
  let v := view R.C ω i J
  if tr.length = R.stop i ∧ R.keeps i then
    (.pass (R.out v i tr) (tr.map (·.com)) (R.conv v i (R.out v i tr)), { s with tr := upd s.tr i tr })
  else (.msg (R.send v J.key i tr), { s with tr := upd s.tr i tr, tags := R.newTags J i tr (R.send v J.key i tr) ++ s.tags })
/-- One step of an honest party. Before it uses a reply, a party makes Form and Own, then Auth on each tag, then Fit on each
list of shares, and it drops the run if one fails (specs/moulin-majority.md, section 2). A complaint after a failed Auth in a batch;
a party discloses once it has taken the reply to round 1 and until it sends locked (specs/moulin-majority-bytes.md, section 10). -/
noncomputable def step (s : RunSt) : RunIn → RunOut × RunSt
  | .join i J =>
    if i ∈ R.places ∧ R.C i = false ∧ (s.join i).isNone then R.emit ω { s with join := upd s.join i (some J) } J i []
    else (.quiet, s)
  | .reply i x =>
    match s.join i with
    | none => (.quiet, s)
    | some J =>
      let tr := s.tr i; let drop := { s with dead := upd s.dead i true }
      if s.dead i ∨ R.stop i ≤ tr.length then (.quiet, s)
      else if ¬ (R.Form i tr.length x ∧ R.Own ω J i tr x) then (.quiet, drop)
      else match R.falseTags s.tags J i tr x with
        | j :: _ => (if R.kind = .batch then .complaint j else .quiet, drop)
        | [] => if R.test (tr.map (·.com)) x.com then R.emit ω s J i (tr ++ [x]) else (.quiet, drop)
  | .fin i =>
    match s.join i with
    | none => (.quiet, s)
    | some J =>
      if R.kind = .batch ∧ ¬ s.dead i ∧ (s.tr i).length < R.k + 6 then
        (.disclose (view R.C ω i J).early, { s with dead := upd s.dead i true })
      else (.quiet, s)
  | .peek i J => if i ∈ R.places ∧ R.C i = false then (.msg (R.send (view R.C ω i J) .nil i []), s) else (.quiet, s)
end Par

/-- A run as a system: the first call fixes its setting and draws its randomness. -/
inductive EngQ
  | init (R : Par)
  | act (x : RunIn)
noncomputable def eng : Skel.Sys EngQ RunOut where
  σ := Option (Par × Om × RunSt)
  init := .pure none
  step s q := match s, q with
    | none, .init R => if R.Ok then (unifT Om).map fun ω => (.quiet, some (R, ω, .init)) else .zero
    | some (R, ω, t), .act x => .pure ((R.step ω t x).1, some (R, ω, (R.step ω t x).2))
    | _, _ => .zero

end E2E

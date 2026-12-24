import Gyre.Async.Statement.Game.DigestMaps
import Gyre.Async.Statement.Model.Step
/-! # Moving all keys between honest positions at once: definitions

This module defines a move that changes, at once, every key between honest positions in the sessions chosen by `ok`.
The key of dealing b of dealer i toward position l moves by the lag times `d s b i l`. Each leaf on these names moves
with it. A leaf at place h moves by the lag at h times `d`. The key hash, at place 0, moves by the lag at 0 times `d`.
Hashes of totals, at place n + 1, read items alone and stay. The module lifts this move to the contents of frames and
to public outputs. It also lifts it to facts, processes, messages, states and acts of the second run. -/
namespace Gyre.Async.Rename
open Classical
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

/-- The data of a move: the parameters of the first run, the sessions whose keys move, the values of the polynomial lag,
and the amounts. -/
structure Mv (K A P : Type) [CommRing K] [CommRing A] [Algebra K A] where
  /-- The parameters of the first run. -/
  c : Ctx K A P
  /-- The sessions whose keys move. -/
  ok : Sid P A → Prop
  /-- The value `lag s x` of the polynomial lag of session `s` at place `x`. -/
  lag : Sid P A → ℕ → K
  /-- The amount `d s b i l` by which the key of dealing `b` of dealer `i` toward position `l` in session `s` moves. -/
  d : Sid P A → ℕ → ℕ → ℕ → A

noncomputable section
namespace Mv
variable (m : Mv K A P)
/-- The key from dealer `i` toward position `l` in session `s` moves. This holds when `s` satisfies `ok` and both `i` and
`l` are honest in `s`. -/
def At (s : Sid P A) (i l : ℕ) : Prop := m.ok s ∧ m.c.honest s i = true ∧ m.c.honest s l = true
/-- A moved key. If `At s i l` holds, the entry at index x gains `lag s x • d s b i l`. Otherwise the key stays. -/
def key (s : Sid P A) (b i l : ℕ) (k : List A) : List A :=
  if m.At s i l then k.mapIdx fun x a => a + m.lag s x • m.d s b i l else k
/-- Moves the keys that dealer `i` deals in dealing `b` of session `s`. The key at index n goes toward position n + 1. -/
def keys (s : Sid P A) (b i : ℕ) (ks : List (List A)) : List (List A) := ks.mapIdx fun n k => m.key s b i (n + 1) k
/-- The value k_l(0) of a moved key. It gains `lag s 0 • d s b i l` when `At s i l` holds and stays otherwise. -/
def k0 (s : Sid P A) (b i l : ℕ) (k : A) : A := if m.At s i l then k + m.lag s 0 • m.d s b i l else k
/-- A moved leaf. Its part gains `lag h • d` when `At` holds for its session, dealer and target, and its place h is 0 or a
position of the session. Other leaves, such as hashes of totals, stay. -/
def leaf (lf : Leaf P A) : Leaf P A := if m.At lf.sid lf.i lf.l ∧ (lf.h = 0 ∨ lf.h ∈ lf.sid.positions) then
  { lf with part := lf.part + m.lag lf.sid lf.h • m.d lf.sid lf.b lf.i lf.l } else lf
def neg : Mv K A P := { m with d := fun s b i l => -m.d s b i l }
/-- A leaf that a frame carries as content moves only if the frame's sender is honest, which `ex` records. -/
def whole (ex : Bool) (lf : Leaf P A) : Leaf P A := if ex then m.leaf lf else lf
/-- The content of a frame of session `s` from position `src` to position `dst`, in the second run. Deals move their key,
and helps move their k(0). Leaves carried as content in answers, forwards, complaints and helps move only when `ex`
holds. -/
def pay (ex : Bool) (s : Sid P A) (src dst : ℕ) : Pay P A → Pay P A
  | .deal H k it => .deal (onHd m.leaf H) (m.key s H.b src dst k) it
  | .answer b D ls => .answer b (onSts m.leaf D) (ls.map (m.whole ex))
  | .forward j H lf => .forward j (onHd m.leaf H) (m.whole ex lf)
  | .complaint j b ls => .complaint j b (ls.map (m.whole ex))
  | .help j b k lf => .help j b (m.k0 s b j src k) (m.whole ex lf)
  | y => onPay m.leaf y
/-- A public output whose deals have their leaves moved. -/
def pub (y : Pub P A) : Pub P A := { y with deals := y.deals.map (onSts m.leaf) }
/-- The position of the party `q` in the session `s`, or 0 if `q` is not in the committee of `s`. -/
def position (q : P) (s : Sid P A) : ℕ := (positionIn s.committee q).getD 0
/-- A fact of a process of the party `q`, in the second run. The content of a frame that `q` received from position h
moves as from an honest sender only if h is honest. -/
def fact (q : P) : Fact P A → Fact P A
  | .made s l y => .made s l (m.pay true s (position q s) l y)
  | .sent s l y => .sent s l (m.pay true s (position q s) l y)
  | .got s h y => .got s h (m.pay (m.c.honest s h) s h (position q s) y)
  | .dealt s ks H => .dealt s (m.keys s H.b (position q s) ks) (onHd m.leaf H)
  | .first s i H => .first s i (onHd m.leaf H)
  | .good s i H k it => .good s i (onHd m.leaf H) (m.key s H.b i (position q s) k) it
  | .keyed s i H k => .keyed s i (onHd m.leaf H) (m.k0 s H.b i (position q s) k)
  | .pts s i H xs => .pts s i (onHd m.leaf H) xs
  | .said st => .said (onStmt m.leaf st)
  | .echoed e => .echoed (onEntry m.leaf e)
  | .held e => .held (onEntry m.leaf e)
  | .used s st run y => .used s st run (m.pub y)
  | .digestEchoed dg => .digestEchoed (onDigest m.leaf dg)
  | .digestHeld dg => .digestHeld (onDigest m.leaf dg)
  | .proved s st run j pf => .proved s st run j (onProof m.leaf pf)
  | .proofEchoed s st run j pf => .proofEchoed s st run j (onProof m.leaf pf)
  | .proofHeld s st run j pf => .proofHeld s st run j (onProof m.leaf pf)
  | .endsOn s st run j pf => .endsOn s st run j (onProof m.leaf pf)
  | .tookSums dg => .tookSums (onDigest m.leaf dg)
  | .tookCheck s st j pf => .tookCheck s st j (onProof m.leaf pf)
  | .took s st j k D pf xs => .took s st j k (D.map (onSts m.leaf)) (onProof m.leaf pf) xs
  | .obj q b => .obj q (onSigned m.leaf b)
  | y => y
/-- A process in the second run. Its logs move, and the facts in its memory move as facts of its own party. -/
def proc (x : Proc P A) : Proc P A :=
  { x with logs := fun w => (x.logs w).map (onEntry m.leaf), mem := x.mem.map (m.fact x.party) }
/-- A message in the second run. The content of a frame moves as content from an honest sender, and other messages move
their leaves. -/
def msg : Msg P A → Msg P A
  | .frame fr => .frame { fr with pay := m.pay true fr.sid fr.src fr.dst fr.pay }
  | y => onMsg m.leaf y
def res (q : P) (r : Res P A) : Res P A :=
  { facts := r.facts.map (m.fact q), posts := r.posts.map fun y => (y.1, m.msg y.2), sigs := r.sigs.map (onSigned m.leaf) }
/-- A state in the second run. Its processes, the messages on its network and its signed objects move. -/
def state (σ : State P A) : State P A :=
  ⟨σ.procs.map m.proc, σ.net.map fun y => ⟨y.pid, y.p, (y.x.1, m.msg y.x.2)⟩,
    σ.sigs.map fun y => ⟨y.pid, y.p, onSigned m.leaf y.x⟩⟩
/-- An act of a process of the party q in the second run. -/
def «local» (q : P) : Local P A → Local P A
  | .deal (.deal s b ks N) => .deal (.deal s b (m.keys s b (position q s) ks) N)
  | .deal (.good s i H) => .deal (.good s i (onHd m.leaf H))
  | .send s l y => .send s l (m.pay true s (position q s) l y)
  | b => b
/-- An act in the second run, taken in the state `σ`. A local act of a running process moves as an act of its party. A
local act of a process that is not running stays. -/
def act (σ : State P A) : Act P A → Act P A
  | .loc pid b => .loc pid ((σ.running pid).elim b fun x => m.local x.party b)
  | .inject pid q y => .inject pid q (onMsg m.leaf y)
  | .read pid w e => .read pid w (onEntry m.leaf e)
  | a => a
end Mv
end

/-- The parameters `c` with the streams, chains and weights of `o`. -/
def withCalls (c o : Ctx K A P) : Ctx K A P :=
  { c with strm := o.strm, masked := o.masked, forms := o.forms, digestW := o.digestW, chkMasked := o.chkMasked
           chkForms := o.chkForms, weight := o.weight, mulMasked := o.mulMasked, mulForms := o.mulForms, colW := o.colW
           coefW := o.coefW }

structure Rel (m : Mv K A P) (c' : Ctx K A P) : Prop where
  same : c' = withCalls m.c c'
  ok : ∀ s, m.c.committeeOk s.committee = true → m.ok s
  zero : ∀ s, m.ok s → m.lag s 0 = 1
  corrupt : ∀ s h, m.ok s → h ∈ s.positions → m.c.honest s h = false → m.lag s h = 0
  poly : ∀ s (hs : List ℕ) x (a : A), m.ok s → hs.Nodup → hs.length = s.f + 1 → (∀ h ∈ hs, h ≤ s.n) → x ≤ s.n →
    m.c.I.interp hs (fun h => m.lag s h • a) x = m.lag s x • a
  small : ∀ s, m.ok s → s.f < s.n
  strm : ∀ s b i l κ, m.ok s → c'.strm s b i l (if m.At s i l then κ + m.d s b i l else κ) = m.c.strm s b i l κ
  tag : ∀ D, m.c.dealTag (onSts m.leaf D) = m.c.dealTag D
  masked : ∀ s i prev N ro, c'.masked s i prev N (ro.map (·.map m.leaf)) = m.c.masked s i prev N ro
  forms : ∀ s i prev N ro, c'.forms s i prev N (ro.map (·.map m.leaf)) = m.c.forms s i prev N ro
  colW : ∀ s i prev N ro, c'.colW s i prev N (ro.map (·.map m.leaf)) = m.c.colW s i prev N ro
  coefW : ∀ s i prev N ro, c'.coefW s i prev N (ro.map (·.map m.leaf)) = m.c.coefW s i prev N ro
  digestW : ∀ dg, c'.digestW (onDigest m.leaf dg) = m.c.digestW dg
  chkMasked : ∀ s η y st j dg, c'.chkMasked s η (m.pub y) st j (onDigest m.leaf dg) = m.c.chkMasked s η y st j dg
  chkForms : ∀ s η y st j pf, c'.chkForms s η (m.pub y) st j (onProof m.leaf pf) = m.c.chkForms s η y st j pf
  weight : ∀ s ds, c'.weight s (ds.map (onSts m.leaf)) = m.c.weight s ds
  mulMasked : ∀ s ys y, c'.mulMasked s ys (m.pub y) = m.c.mulMasked s ys y
  mulForms : ∀ s ys y st j pf, c'.mulForms s ys (m.pub y) st j (onProof m.leaf pf) = m.c.mulForms s ys y st j pf

structure Here (m : Mv K A P) (x : Proc P A) : Prop where
  position : ∀ s y, x.joinedAt s = some y → Mv.position x.party s = y.1
  honest : ∀ s y, x.joinedAt s = some y → m.c.honest s y.1 = true
  ok : ∀ s y, x.joinedAt s = some y → m.ok s
  committee : ∀ s y, x.joinedAt s = some y → m.c.committeeOk s.committee = true ∧ s.t ≤ s.m ∧ y.1 ∈ s.members
  dealt : ∀ s ks H, .dealt s ks H ∈ x.mem → (x.joinedAt s).isSome ∧ ks.length = s.n ∧ ∀ k ∈ ks, k.length = s.f + 1
  good : ∀ s i H k it, .good s i H k it ∈ x.mem → Mv.position x.party s = i ∨ k.length = s.f + 1
end Gyre.Async.Rename

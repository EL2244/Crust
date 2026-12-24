import Gyre.Async.Proof.Digests.Move
import Gyre.Async.Quantum.Statement.HashedActs
/-! # Opening roots and proof entries: the maps and their effect on the acts

An opening sends each root to a list of leaves or totals, each stub to a leaf, and each entry of a proof of box M to a
vector with its bytes. This module defines these maps on headers, statements, digests, proofs, frames, facts,
processes, states and acts.

`Keeps` states that every act of the protocol on plain objects commutes with the opening, except nine acts. `Turns`
states that each of these nine acts in the game with digests equals the plain act on the opened state, provided that
its tests of paths pass and the opening fits what the act hashes.

The parameters with ideal digests hide each entry of a proof between honest positions, while the game with real digests hashes each
entry as it stands. `Rel` therefore relates them to intermediate parameters. The witness
specification supplies these parameters. -/
open Gyre.Async.Rename
namespace Gyre.Async.Hashed
open Gyre.Async Gyre.Async.Ctx
open Gyre.Async.Rename (withCalls)
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

/-- An opening has three maps. `G` sends a root to its list of leaves or totals. `V` sends each entry of a proof to a
vector with its bytes. `S` sends a stub to a leaf. -/
structure Opn (P A : Type) where
  /-- Opens a root into its list of leaves or totals. -/
  (G : List (Leaf P A) → List (Leaf P A))
  /-- Opens entry k of the hashes of prover j at step st of session s into a vector with its bytes. -/
  (V : Sid P A → Step → ℕ → ℕ → List A × ℕ → List A × ℕ)
  /-- Opens a stub into a leaf. -/
  (S : Leaf P A → Leaf P A)
namespace Opn
variable (O : Opn P A)
/-- Opens each root of a header by `G`. -/
def hd (H : Header P A) : Header P A := { H with roots := H.roots.map O.G }
/-- Opens the headers that a statement is about. -/
def stmt (st : Stmt P A) : Stmt P A := { st with about := st.about.map (·.map fun y => { y with hd := O.hd y.hd }) }
/-- Opens each statement of a list and keeps the key that goes with it. -/
def sts (D : Stmts P A) : Stmts P A := D.map fun y => (y.1, O.stmt y.2)
/-- Opens the statements of the dealings in a digest. -/
def dg (d : Digest P A) : Digest P A := { d with deal := O.sts d.deal }
/-- Opens the entries of a proof of prover j at step st of session s. It numbers the entries from 1. -/
def hashes (s : Sid P A) (st : Step) (j : ℕ) (hs : List (List A × ℕ)) : List (List A × ℕ) :=
  hs.mapIdx fun k e => O.V s st j (k + 1) e
/-- Opens the digests of a check or proof of prover j. A check, which has run 1, keeps its entries. For other runs,
`hashes` opens the entries. -/
def pf (s : Sid P A) (st : Step) (run j : ℕ) (y : Proof P A) : Proof P A :=
  { y with dg := y.dg.map O.dg, hashes := if run = 1 then y.hashes else O.hashes s st j y.hashes }
/-- Opens the statements of a dealing entry. Other entries stay as they are. -/
def entry : Entry P A → Entry P A | .deal s b D => .deal s b (O.sts D) | e => e
/-- Opens a signed statement. Other signed objects stay as they are. -/
def signed : Signed P A → Signed P A | .stmt st => .stmt (O.stmt st) | b => b
/-- Opens the content of a frame of session s sent from position src. `S` opens the stubs of a complaint. A check opens as
run 1, and a proof opens as run 2. -/
def pay (s : Sid P A) (src : ℕ) : Pay P A → Pay P A
  | .deal H k it => .deal (O.hd H) k it | .stmt st => .stmt (O.stmt st) | .ask H hs => .ask (O.hd H) hs
  | .answer b D lvs => .answer b (O.sts D) lvs | .forward i H lf => .forward i (O.hd H) lf
  | .complaint i b zs => .complaint i b (zs.map O.S)
  | .echo e => .echo (O.entry e) | .digest d => .digest (O.dg d) | .check st y => .check st (O.pf s st 1 src y)
  | .proof st y => .proof st (O.pf s st 2 src y) | .proofEcho st run j y => .proofEcho st run j (O.pf s st run j y) | y => y
/-- Opens the content of a frame by its session and source, and opens a signed object. Other messages stay as they are. -/
def msg : Msg P A → Msg P A
  | .frame fr => .frame { fr with pay := O.pay fr.sid fr.src fr.pay } | .obj q b => .obj q (O.signed b) | m => m
/-- Opens the statements of the dealings in public data. -/
def pub (y : Pub P A) : Pub P A := { y with deals := y.deals.map O.sts }
/-- Opens a fact of a process of the party q. For frames that the party made or sent, it uses the position `Mv.position q
s` as the source. -/
def fact (q : P) : Fact P A → Fact P A
  | .made s l y => .made s l (O.pay s (Mv.position q s) y) | .sent s l y => .sent s l (O.pay s (Mv.position q s) y)
  | .got s h y => .got s h (O.pay s h y) | .dealt s ks H => .dealt s ks (O.hd H) | .first s i H => .first s i (O.hd H)
  | .good s i H k it => .good s i (O.hd H) k it | .pts s i H xs => .pts s i (O.hd H) xs | .said st => .said (O.stmt st)
  | .keyed s i H k => .keyed s i (O.hd H) k
  | .echoed e => .echoed (O.entry e) | .held e => .held (O.entry e) | .used s st run y => .used s st run (O.pub y)
  | .digestEchoed d => .digestEchoed (O.dg d) | .digestHeld d => .digestHeld (O.dg d) | .tookSums d => .tookSums (O.dg d)
  | .proved s st run j y => .proved s st run j (O.pf s st run j y)
  | .proofEchoed s st run j y => .proofEchoed s st run j (O.pf s st run j y)
  | .proofHeld s st run j y => .proofHeld s st run j (O.pf s st run j y)
  | .endsOn s st run j y => .endsOn s st run j (O.pf s st run j y)
  | .tookCheck s st j y => .tookCheck s st j (O.pf s st 1 j y)
  | .took s st j k D y xs => .took s st j k (D.map O.sts) (O.pf s st 2 j y) xs
  | .obj q b => .obj q (O.signed b) | y => y
/-- Opens the log entries and the memory facts of a process. -/
def proc (x : Proc P A) : Proc P A :=
  { x with logs := fun w => (x.logs w).map O.entry, mem := x.mem.map (O.fact x.party) }
/-- Opens the facts, the posted messages and the signed objects of a result of the party q. -/
def res (q : P) (r : Res P A) : Res P A :=
  { facts := r.facts.map (O.fact q), posts := r.posts.map fun y => (y.1, O.msg y.2), sigs := r.sigs.map O.signed }
/-- Opens the processes, the messages on the network and the signed objects of a state. -/
def state (σ : State P A) : State P A := ⟨σ.procs.map O.proc, σ.net.map fun y => ⟨y.pid, y.p, (y.x.1, O.msg y.x.2)⟩,
  σ.sigs.map fun y => ⟨y.pid, y.p, O.signed y.x⟩⟩
/-- Opens a local act of the party q. It opens the header of a good dealing and the content of a sent frame. Other local
acts stay as they are. -/
def «local» (q : P) : Local P A → Local P A
  | .deal (.good s i H) => .deal (.good s i (O.hd H))
  | .send s l y => .send s l (O.pay s (Mv.position q s) y)
  | b => b
/-- Opens an act in the state σ. It opens a local act by the party of its running process, an injected message and a read
entry. Other acts stay as they are. -/
def act (σ : State P A) : Act P A → Act P A
  | .loc pid b => .loc pid ((σ.running pid).elim b fun x => O.local x.party b)
  | .inject pid q y => .inject pid q (O.msg y)
  | .read pid w e => .read pid w (O.entry e)
  | a => a
/-- The maps are one to one, and `G` keeps the empty list. The parameters c' equal c except for the calls and the deal
tag, and they share its stream. The parameters c' read opened objects as c reads the objects. -/
structure Rel (c c' : Ctx K A P) : Prop where
  inj : Function.Injective O.G
  nil : O.G [] = []
  injV : ∀ s st j k, Function.Injective (O.V s st j k)
  injS : Function.Injective O.S
  same : c' = { withCalls c c' with dealTag := c'.dealTag }
  strm : c'.strm = c.strm
  tag : ∀ D, c'.dealTag (O.sts D) = c.dealTag D
  colW : ∀ s i prev N ro, c'.colW s i prev N (ro.map O.G) = c.colW s i prev N ro
  coefW : ∀ s i prev N ro, c'.coefW s i prev N (ro.map O.G) = c.coefW s i prev N ro
  masked : ∀ s i prev N ro, c'.masked s i prev N (ro.map O.G) = c.masked s i prev N ro
  forms : ∀ s i prev N ro, c'.forms s i prev N (ro.map O.G) = c.forms s i prev N ro
  digestW : ∀ d, c'.digestW (O.dg d) = c.digestW d
  chkMasked : ∀ s η y st j d, c'.chkMasked s η (O.pub y) st j (O.dg d) = c.chkMasked s η y st j d
  chkForms : ∀ s η y st j z, c'.chkForms s η (O.pub y) st j (O.pf s st 1 j z) = c.chkForms s η y st j z
  weight : ∀ s ds st j hs, c'.weight s (ds.map O.sts) st j (O.hashes s st j hs) = c.weight s ds st j hs
  mulMasked : ∀ s ys y st j hs, c'.mulMasked s ys (O.pub y) st j (O.hashes s st j hs) = c.mulMasked s ys y st j hs
  mulForms : ∀ s ys y st j z, c'.mulForms s ys (O.pub y) st j (O.pf s st 2 j z) = c.mulForms s ys y st j z
end Opn

/-- A process sits at its party's position in each session that it joined. -/
def Positioned (x : Proc P A) : Prop := ∀ s y, x.joinedAt s = some y → Mv.position x.party s = y.1
/-- The nine local acts that change in the game with digests. They are the dealing acts other than state, ask, help and
helped, and the multiplication acts `mulSend` and `mulKing`. -/
def Changed : Local P A → Prop
  | .deal (.state ..) | .deal (.ask ..) | .deal (.help ..) | .deal (.helped ..) => False
  | .deal _ | .arith (.mulSend ..) | .arith (.mulKing ..) => True
  | _ => False
variable (c : Ctx K A P) (x : Proc P A) (way : Way A) (D : Digs P A)
/-- The leaves that a forward, a rebuild or a relay tests, each with its session, dealer, header and position. A rebuild
and a relay take at most f + 1 leaves. -/
def tested : Local P A → List (Sid P A × ℕ × Header P A × ℕ × Leaf P A)
  | .deal (.forward s b i l) => ((x.firstHd s b i).bind fun H => (x.frame s i (18, none, b, 0)).bind fun
      | .answer _ _ lvs => (lvs.find? fun lf => decide (lf.l = l)).map (s, i, H, l, ·) | _ => none).toList
  | .deal (.rebuild s b i hs) => ((c.live x s).bind fun y => (countedHere .none x s b i).map fun H =>
      ((hs.filterMap fun h => (x.frame s h (3, none, b, i)).bind fun
        | .forward _ _ lf => if lf.h = h then some lf else none | _ => none).take (s.f + 1)).map (s, i, H, y.1, ·)).getD []
  | .deal (.relay s b i _ hs) => ((countedHere .none x s b i).map fun H => (hs.take (s.f + 1)).filterMap fun h =>
      (x.frame s h (6, none, b, i)).bind fun | .help _ _ _ lf => some (s, i, H, h, lf) | _ => none).getD []
  | _ => []
/-- The stubs that the test of a complaint reads, each with its session, dealer, header and position. The test reads at
most f + 1 stubs. -/
def stubs : Local P A → List (Sid P A × ℕ × Header P A × ℕ × Leaf P A)
  | .deal (.confirm s b i l) => ((countedHere .none x s b i).bind fun H =>
      (complaintOf .none x s b i H l).map fun zs => (zs.take (s.f + 1)).map (s, i, H, l, ·)).getD []
  | _ => []
/-- The positions whose named totals an act tests. They are the positions of `tested` and `stubs`, and for a good dealing
also the process's own position. -/
def summed (b : Local P A) : List (Sid P A × ℕ × Header P A × ℕ) :=
  (tested c x b ++ stubs x b).map (fun z => (z.1, z.2.1, z.2.2.1, z.2.2.2.1)) ++ match b with
    | .deal (.good s i H) => ((c.live x s).map fun y => (s, i, H, y.1)).toList
    | _ => []
/-- The values whose key hashes an act computes. Each value comes with its position and the place of the path that it
reads. -/
def keyed : Local P A → List (Sid P A × ℕ × Header P A × ℕ × ℕ × A)
  | b@(.deal (.rebuild s ..)) | b@(.deal (.confirm s ..)) => let zs := tested c x b ++ stubs x b
      let lvs := zs.map (·.2.2.2.2)
      ((zs.head?.filter fun _ => placesOk .none s lvs).map fun z =>
        (s, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.h, (c.keyFrom s lvs).headD 0)).toList
  | .deal (.relay s b i _ hs) => ((countedHere .none x s b i).map fun H => (hs.take (s.f + 1)).filterMap fun h =>
      (x.frame s h (6, none, b, i)).bind fun | .help _ _ k lf => some (s, i, H, h, lf.h, k) | _ => none).getD []
  | _ => []
/-- The test of paths and named totals. A forward needs a leaf at the process's own place. The act tests a key and an item
under the header of their frame or the counted header, with the item's own total. -/
def guard (b : Local P A) : Prop := (∀ z ∈ tested c x b, valid D c way z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.h z.2.2.2.2) ∧
  (∀ z ∈ stubs x b, leads D way z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) ∧
  (∀ z ∈ summed c x b, rooted D c way z.1 z.2.1 z.2.2.1 z.2.2.2) ∧
  (∀ s n i l, b = .deal (.forward s n i l) → ∃ z ∈ tested c x b, ∃ y ∈ c.live x s, z.2.2.2.2.h = y.1) ∧
  ∀ s i H y H' key item, b = .deal (.good s i H) → c.live x s = some y → x.frame s i (1, none, H.b, 0) = some (.deal H' key item) →
    (H = H' ∨ countedHere .none x s H.b i = some H) ∧
      way.total y.1 = c.total (c.weighs s i H) s H.prev (c.itemAt s i H.prev H.N y.1 item)
/-- The trees of leaves that an act hashes, each with its names. A dealing that is refused hashes no tree. -/
def trees : Local P A → List (Sid P A × ℕ × ℕ × ℕ × List (Leaf P A))
  | .deal (.deal s b keys N) => (((c.live x s).filter fun _ => (c.actDeal .none x s b keys N).isSome).bind fun y =>
      (c.prevFor .none x s b).map fun prev => (s.members.filter (· ≠ y.1)).map fun l =>
        (s, prev.length + 1, y.1, l, c.mkRoot s y.1 prev N l (keyOf keys l) (c.mkItem s y.1 prev N keys y.2 l))).getD []
  | .deal (.good s i H) => ((c.live x s).bind fun y => (x.frame s i (1, none, H.b, 0)).bind fun
      | .deal _ key item => some (s, H.b, i, y.1, c.mkRoot s i H.prev H.N y.1 key item) | _ => none).toList
  | _ => []
/-- The tree of totals that a dealing hashes, with its names. A dealing that is refused hashes no tree. -/
def sums : Local P A → List (Sid P A × ℕ × ℕ × ℕ × List (Leaf P A))
  | .deal (.deal s b keys N) => (((c.live x s).filter fun _ => (c.actDeal .none x s b keys N).isSome).bind fun y =>
      (c.prevFor .none x s b).map fun prev => (s, prev.length + 1, y.1, sumName c s y.1 prev N,
        totals c (c.weighs s y.1 (header D c s y.1 prev N keys y.2)) s y.1 prev N keys y.2)).toList
  | _ => []
/-- The vectors with their bytes that an act hashes, each with its names. A king step reads at most 2f + 1 vectors. -/
def vecs : Local P A → List (Sid P A × Step × ℕ × ℕ × List A × ℕ)
  | .arith (.mulSend s st salts) => (((c.live x s).filter fun _ => (c.actMulSend .none x s st salts).isSome).bind fun y =>
      (c.gate .none x s st 2).map fun pub => s.positions.map fun k =>
      (s, st, y.1, k, vecFor (c.colsOn .none s pub st y.1 (c.myPt x s)) (c.masksOn .none s pub st y.1 (c.myPt x s)) k,
        salts.getD (k - 1) 0)).getD []
  | .arith (.mulKing s st js _) => ((c.live x s).map fun y => (js.take (2 * s.f + 1)).filterMap fun j =>
      (x.frame s j (12, some st, 2, 0)).bind fun | .mulVec _ xs salt => some (s, st, j, y.1, xs, salt) | _ => none).getD []
  | _ => []
variable (O : Opn P A)
/-- Each object opens to the digest it came from. If a root opens to a made root, it is that root's digest. If a digest
opens to a nonempty vector, it is the digest of that vector. `Turns` uses this as a premise. -/
structure Sound : Prop where
  root : ∀ r s i prev N l key item, l ∈ s.members → O.G r = c.mkRoot s i prev N l key item →
    r = rootOn D s (prev.length + 1) i l (c.mkRoot s i prev N l key item)
  vec : ∀ s st j k d xs salt, xs ≠ [] → O.V s st j k ([], d) = (xs, salt) → d = D.vec s st j k (xs, salt)
/-- Everything that the act hashes is opened, and so are the trees of the process's own dealings. The entries of the run 2
proofs that the process holds are digests with empty vectors. A process sits at a position numbered 1 or higher. -/
structure Fit (b : Local P A) : Prop where
  tree : guard c x way D b → ∀ z ∈ trees c x b, z.2.2.2.1 ∈ z.1.members →
    O.G (rootOn D z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) = z.2.2.2.2
  sum : ∀ z ∈ sums c x D b,
    O.G (root z.1 z.2.1 z.2.2.1 z.2.2.2.1 (Hashed.tree D (Plan.lg z.1.m) (totalDigs D z.2.2.2.2))) = z.2.2.2.2
  leaf : ∀ z ∈ tested c x b, valid D c way z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.h z.2.2.2.2 →
    leafAt z.1 (O.hd z.2.2.1) z.2.2.2.1 z.2.2.2.2.h = some z.2.2.2.2 ∧ O.S (stub D z.2.2.2.2) = z.2.2.2.2
  stub : ∀ z ∈ stubs x b, leads D way z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 →
    leafAt z.1 (O.hd z.2.2.1) z.2.2.2.1 z.2.2.2.2.h = some (O.S z.2.2.2.2) ∧
      { O.S z.2.2.2.2 with frag := [] } = { z.2.2.2.2 with b := z.2.2.1.b }
  total : ∀ z ∈ summed c x b, z.2.2.2 ∈ z.1.members → z.2.2.2 ≠ z.2.1 → rooted D c way z.1 z.2.1 z.2.2.1 z.2.2.2 →
    c.totalAt z.1 z.2.1 (O.hd z.2.2.1) z.2.2.2 = some (way.total z.2.2.2)
  key : guard c x way D b → ∀ z ∈ keyed c x b, let w := keyLeaf z.1 z.2.2.1.b z.2.1 z.2.2.2.1 z.2.2.2.2.2
    ((way.leaf z.2.2.2.1 z.2.2.2.2.1).getLast? = some (D.leaf w 0) ↔ (rootOf (O.hd z.2.2.1) z.2.2.2.1)[z.1.m]? = some w)
  vec : ∀ z ∈ vecs c x b, z.2.2.2.2.1 ≠ [] → O.V z.1 z.2.1 z.2.2.1 z.2.2.2.1 ([], D.vec z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) = z.2.2.2.2
  own : ∀ s keys H y l, .dealt s keys H ∈ x.mem → x.joinedAt s = some y → l ∈ s.members → l ≠ y.1 →
    rootOf (O.hd H) l = c.mkRoot s y.1 H.prev H.N l (keyOf keys l) (c.mkItem s y.1 H.prev H.N keys y.2 l)
  position : ∀ s y, x.joinedAt s = some y → 1 ≤ y.1
  bare : ∀ s st j y, .proofHeld s st 2 j y ∈ x.mem → ∀ e ∈ y.hashes, e.1 = []
variable (K A P)
/-- An opening `O` commutes with every step of the game with digests except the nine changed acts. For positions `x`, an
act with no flag, or with the simulator's flag `joinAnyShare` at a join, gives the opened result when authentication
agrees under `O`. `auth`, `add` and every flag-free step that is not a local act also commute with `O`. -/
def Keeps : Prop := ∀ (O : Opn P A) (c c' : Ctx K A P), O.Rel c c' →
  (∀ F au au' x b, (F = .none ∨ F = .only .joinAnyShare ∧ ∃ s, b = .join s) → (∀ q y, au' q (O.signed y) = au q y) → Positioned x → ¬ Changed b →
    c'.act F au' (O.proc x) (O.local x.party b) = (c.act F au x b).map (O.res x.party)) ∧
  (∀ σ q y, c'.auth (O.state σ) q (O.signed y) = c.auth σ q y) ∧
  (∀ (σ : State P A) pid x r, (O.state σ).add pid (O.proc x) (O.res x.party r) = O.state (σ.add pid x r)) ∧
  ∀ σ a, (∀ pid b, a ≠ .loc pid b) → c'.step .none (O.act σ a) (O.state σ) = (c.step .none a σ).map O.state
/-- Each of the nine changed acts, at a position `x` with a sound opening `O` that fits the act, returns `none` when its
`guard` (the tests of its paths) fails. When the guard passes, the flag-free act of the related context on the opened
process and opened input gives the opened result of the act. -/
def Turns : Prop := ∀ (O : Opn P A) (c c' : Ctx K A P) D F au au' x way b, O.Rel c c' → Sound c D O →
  (∀ q y, au' q (O.signed y) = au q y) → Positioned x → Changed b → Fit c x way D O b →
    (¬ guard c x way D b → act D c F au x way b = none) ∧ (guard c x way D b →
      c'.act .none au' (O.proc x) (O.local x.party b) = (act D c F au x way b).map (O.res x.party))
end Gyre.Async.Hashed

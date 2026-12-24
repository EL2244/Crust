import Potluck.Spec.QuantumProbe
/-!
# The three tests of the quantum bound for many presignatures

Each is an adversary for the assumption on the tree. It makes all presignatures classically, and then runs the forger
once, with one more qubit. Lists stand for dictionaries. Nothing here searches a key space.
-/
namespace Faest.Tight
open Prog hiding pure bind
open Quantum
open Single (openingOf lastOf)
variable (C : Ctx) {S : Sig} {d : Nat} {α : Type}

/-! ## Offsets and decoys. Throughout, `s` is the sum of the two challenges. -/

abbrev Offset := BitVec (10 * C.P.nD)

/-- The part of `ξ` for mask `m` and group `i`. -/
def piece (ξ : Offset C) (m i : Nat) : Nat := C.idx (ξ.extractLsb' (m * C.P.nD) _) i

def addOffset (ξ : Offset C) (o : C.TreeOut) : C.TreeOut :=
  { o with hid := .ofFn fun i => o.hid[i] ^^^ .ofNat _ (xorNat 10 fun m => piece C ξ m i <<< (C.P.ell + m * C.P.d 0)) }

def phi (s : C.Chal) (ξ : Offset C) : Vector C.K 10 := .ofFn fun m =>
  ⟨matVec C.T.Wtree (C.concatBlocks fun i => pmod (clmul (C.idx s i) (piece C ξ m i)) (C.T.Mi i))⟩

def decoyOf (s : C.Chal) (ξ : Offset C) (a : Vector C.K 7) : Vector C.K 7 :=
  .ofFn fun j => a[j] + if j.val = 6 then 0 else (phi C s ξ).getD j 0

/-- Gaussian elimination: a matrix whose columns span the common kernel of some linear forms. -/
def kernel {n : Nat} (forms : List (BitVec n → Bool)) : Vector (BitVec n) n :=
  forms.foldl (init := .ofFn fun i => .twoPow n i) fun G f =>
    match G.toList.find? f with
    | none => G
    | some v => G.map fun g => if f g then g ^^^ v else g

/-- A silent offset, which is uniform if `x` is. -/
def silent (ch1 : C.Ans) (s : C.Chal) (x : Offset C) : Offset C :=
  matVec (kernel ((List.range (4 * C.P.lam)).map fun t ξ =>
    (bitsK (C.voleHash (ch1.setWidth _) (.replicate _ 0) (phi C s ξ)).toList).getD t false)) x

def far (s : C.Chal) : Bool :=
  3 * C.P.lam ≤ 5 * ((List.range C.P.tau).map fun i => if C.idx s i = 0 then 0 else C.P.d i).sum

/-- Search for an admissible challenge that is far from `δ`. If that fails, take `δ`. -/
def second (δ : C.Chal) : Nat → Prog S C.Chal
  | 0 => .pure δ
  | fuel + 1 => (bits C.P.lam).bind fun y =>
    if C.admissible y && far C (δ ^^^ y.setWidth _) then .pure (y.setWidth _) else second δ fuel

def partner (ans : List C.Ans) : Prog S C.Chal :=
  if C.admissible (lastOf C ans) then second C (openingOf C ans) (2 ^ 32) else .pure (openingOf C ans)

/-! ## Making the presignatures -/

/-- Run `p` with `ch1` as the answer of `H₂¹`, and note the point to overwrite. -/
def early (ch1 : C.Ans) (p : Prog C.O α) : Prog C.O (α × Cache C.P.M) :=
  p.simulate (fun (q : Query) tb =>
    if q.tag = .H21 then .pure (ch1, (q, ch1) :: tb) else (ask (S := C.O) q).bind fun a => .pure (a, tb)) []

structure Card (C : Ctx) where
  ses : Session C
  /-- the overwritten point of `H₂¹` -/
  first : Cache C.P.M
  /-- `none` if the session is not chosen. Test 1 has no decoys, and repeats `a` here. -/
  decoy : Option (Vector C.K 7)

def chosen (k : C.Key) (pk : PK C.P) (ch1 : C.Ans) (ans : List C.Ans) (offset : C.TreeOut → C.TreeOut)
    (decoy : Vector C.K 7 → Vector C.K 7) : Prog C.TreeSig (Card C) :=
  ((C.label pk).lift (treeRO C)).bind fun lbl =>
  (ask (S := C.TreeSig) (.tree lbl (openingOf C ans))).bind fun o =>
  ((early C ch1 (treeDraft C k pk lbl (openingOf C ans) (offset o))).lift (treeRO C)).bind fun r =>
    .pure ⟨fixed C (r.1, ans), r.2, some (decoy r.1.a)⟩

/-- A session is chosen with probability `2^-level`. The others are finished as in Game 1 or (`fresh`) Game 2. -/
def card (fresh : Bool) (level : Nat) (decoys : Bool) (k : C.Key) (pk : PK C.P) : Prog C.TreeSig (Card C) :=
  (bits C.P.M).bind fun ch1 => (bits level).bind fun coin =>
    if coin = 0 then
      (C.sampleUntil (2 ^ 32)).bind fun ans =>
        if decoys then
          (partner C ans).bind fun δ' => (bits _).bind fun x =>
            let s := openingOf C ans ^^^ δ'
            let ξ := silent C ch1 s x
            chosen C k pk ch1 ans (addOffset C ξ) (decoyOf C s ξ)
        else chosen C k pk ch1 ans id id
    else ((early C ch1 (C.freshPresig k pk)).lift (treeRO C)).bind fun r => .pure ⟨session C fresh r.1, r.2, none⟩

def clash (pubs : List C.Pub) : Bool := !(decide (pubs.map (·.c)).Nodup && decide (pubs.map (·.ch2)).Nodup)

/-- The distinguisher that looks for a clash. It does not run the forger. -/
def clashAdv (qp : Nat) : QProg C.TreeSig C.P.M 1 Bool := .ofProg <|
  C.keyGen.bind fun kp => (vec (treeToken C kp.1 kp.2) qp).bind fun ts => .pure (clash C (ts.toList.map (·.1.pub)))

/-! ## Running the forger -/

/-- `q` lies in the decoy block (`b`) or the true block (`!b`) of a chosen session. -/
def Card.has {C : Ctx} (c : Card C) (b : Bool) (q : Query) : Bool :=
  c.decoy.any fun a' => block C c.ses.pub.ch2 (if b then a' else c.ses.a) q

def pending (cs : List (Card C)) (used : List Nat) : List (Card C) := (cs.zipIdx.filter (·.2 ∉ used)).map (·.1)

/-- A prefix splits the test's own `H₂³` into the forger's `H₂³` (00), `T₀` (10) and `T₁` (11). -/
def prefixed (b c : Bool) (q : Query) : Query := if q.tag = .H23 then ⟨.H23, b :: c :: q.inp⟩ else q

/-- Where a query goes if the qubit is `c` and the sessions `cs` are not finished. -/
def divert (onDecoy : Bool) (cs : List (Card C)) (c : Bool) (q : Query) : Query :=
  if cs.any (·.has onDecoy q) then prefixed true c q else prefixed (cs.any (·.has (!onDecoy) q)) false q

/-- Run the forger, undo the reflection and measure the qubit. The answer to a classical hash query is measured,
which measures the qubit exactly if the two possible answers differ. -/
def watch (onDecoy : Bool) (pk : PK C.P) (cs : List (Card C)) :
    QProg C.PreSig C.P.M d α → Live C → QProg C.O C.P.M (d + d) Bool
  | .pure _, _ => .gate reflect reflect_short (.measure qubit .pure)
  | .unif n k, s => .unif n fun i => watch onDecoy pk cs (k i) s
  | .gate U h k, s => .gate (onRest U) (onRest_short h) (watch onDecoy pk cs k s)
  | .measure b k, s => .measure (fun w => b (rest w)) fun r => watch onDecoy pk cs (k r) s
  | .qquery x put h k, s => .qquery (fun w => divert C onDecoy (pending C cs s.used) (qubit w) (x (rest w)))
      (fun y w => join (qubit w) (put ((s.prog.lookup (x (rest w))).getD y) (rest w)))
      (fun y w => by simp [h _ (rest w)]) (watch onDecoy pk cs k s)
  | .query (.ro q) k, s =>
    .query (divert C onDecoy (pending C cs s.used) false q) fun y0 =>
    .query (divert C onDecoy (pending C cs s.used) true q) fun y1 =>
      let y (c : Bool) : C.Ans := (s.prog.lookup q).getD (if c then y1 else y0)
      if y false = y true then watch onDecoy pk cs (k (y false)) s
      else .measure qubit fun c => watch onDecoy pk cs (k (y c)) s
  | .query q k, s =>
    (QProg.ofProg ((oracles C pk (cs.map (·.ses)) q s).lift (S := C.O) fun x => ask (S := C.O) (prefixed false false x))).bind
      fun r => watch onDecoy pk cs (k r.1) r.2

def runOn (onDecoy : Bool) (A : C.QPreForger) (pk : PK C.P) (cs : List (Card C)) : QProg C.O C.P.M (A.d + A.d) Bool :=
  if clash C (cs.map (·.ses.pub)) then .pure false
  else .gate reflect reflect_short (watch C onDecoy pk cs (A.run pk) { prog := cs.flatMap (·.first) })

/-- Tests 1, 2 and 3 have `(decoys, onDecoy)` = `(false, false)`, `(true, false)` and `(true, true)`. -/
def tester (A : C.QPreForger) (qp : Nat) (fresh : Bool) (level : Nat) (decoys onDecoy : Bool) :
    QProg C.TreeSig C.P.M (A.d + A.d) Bool :=
  (QProg.ofProg C.keyGen).bind fun kp => (QProg.ofProg (vec (card C fresh level decoys kp.1 kp.2) qp)).bind fun cs =>
    (runOn C onDecoy A kp.2 cs.toList).lift (treeRO C)

end Faest.Tight

namespace Faest

/-- The moduli `M_i` are irreducible, as §6.2 of the specification requires: there are no zero divisors modulo them. -/
def Ctx.ModuliIrreducible (C : Ctx) : Prop :=
  ∀ i < C.P.tau, ∀ a < 2 ^ C.P.d i, ∀ b < 2 ^ C.P.d i, pmod (clmul a b) (C.T.Mi i) = 0 → a = 0 ∨ b = 0

end Faest

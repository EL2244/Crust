import Mathlib.Tactic.Eval
import LedgerRules.GameFreeEnd
/-! Data for the examples: a small non-injective hash on Nat, a scenario run with the ledger model's wallet code,
    and a certificate check for NC. The kernel runs the scenarios; only the certificate (an untrusted table) comes from eval%. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits List Lean

def mix (t : Nat) (xs : List Nat) : Nat :=
  xs.foldl (fun a x => (a * 7 + x + 11) ^ 5 % (2 ^ 254 - 245)) ((t + 12345678901234567) ^ 5 % (2 ^ 254 - 245))
theorem mix_collides : mix 5 [0] = mix 5 [2 ^ 254 - 245] := by decide +kernel
def P0 : Par := { C := 2, lgE := 1, L := 1, dI := 4, room := 16, dH := 4, MAX := 1000, maxN := 6 }
theorem P0_ok : P0.Ok := by constructor <;> first | exact fun _ => rfl | decide
/-- a small virtual action: a write-once key c = H(kappa, n), born at the signed index n; row = ([th, kappa], [n]) -/
def lockC {W N B} (A : Alg W N B) (r : Row W N B) : List W := [r.ws.getD 1 A.z, A.n (r.ns.getD 0 (A.cN 0))]
def lock : Virt := { Virt.empty with
  on := true, shape := (2, 1, 0, 0), a := fun A h r => A.H 128 [r.ws.getD 0 A.z, h, A.H 129 (lockC A r)]
  key := fun A _ _ r => (A.cB true, A.H 129 (lockC A r), r.ns.getD 0 (A.cN 0))
  chk := fun A _ e r => [(.slot 1, .isT A.tt (A.le (r.ns.getD 0 (A.cN 0)) e))] }
def PV : Par := { P0 with vt := lock }
def lockSlot {W} [DecidableEq W] {o : Ops W} {P Hs} (e : P.vt = lock) (N : Sound o P Hs) : Slot o P Hs :=
  ⟨N, fun h r => [(128, [r.ws.getD 0 (zero o), h, o.H 129 (lockC (val o) r)])], fun _ _ r => [(129, lockC (val o) r)],
    fun _ _ _ => e ▸ ⟨128, by decide, _, .head _, rfl⟩, fun _ _ _ _ => e ▸ ⟨129, by decide, _, .head _, rfl⟩⟩
/-- words with the two laws asked of them, a number for each word, dials, the slot's duties, virtual actions to add -/
structure Kit (W : Type) [DecidableEq W] where
  o : Ops W
  nat : W → Nat
  num : NumInj o
  ord : Gap.Ord o.lt
  P : Par
  ok : P.Ok
  two : Bool   -- the window: false one word an action, true both words
  hl : two = true → P.lag = 0
  slot : {Hs : Hist} → Sound o P Hs → Slot o P Hs
  vs : List (W × Row W U Bool) := []
  split : Bool := false   -- the payment is pressed in two ranges
def kitN (H : Nat → List Nat → Nat) (two := true) : Kit Nat := ⟨⟨H, Int.toNat, Nat.blt⟩, id, fun _ _ _ _ e => by simpa using e,
  ⟨fun a => by simp [Nat.blt_eq, ← Bool.not_eq_true], fun a b c => by simp only [Nat.blt_eq]; omega, fun a b => by simp only [Nat.blt_eq]; omega⟩,
  P0, P0_ok, two, fun _ => rfl, fun N => .plain N rfl, [], false⟩
/-- longer epochs, a lagging index (for the one-word window) -/
def kitL : Kit Nat := { kitN mix with
  P := { P0 with lgE := 2, lag := 1, dH := 5 }, ok := by constructor <;> first | exact fun _ => rfl | decide
  two := false, hl := nofun, slot := fun N => .plain N rfl }
/-- the same with the lock (the last payment carries one, born two epochs back) and with two ranges -/
def kitV : Kit Nat := { kitN mix with
  P := PV, ok := { P0_ok with }, hl := fun _ => rfl, vs := [(8, ⟨[9, 10], [1], [], []⟩)], split := true
  slot := lockSlot rfl }
/-- 32-byte words under tagged BLAKE3 -/
def kitB (two : Bool) : Kit W4 := ⟨opsB 1 .z, W4.toNat, fun _ _ => num_inj 1 .z, ⟨lt_irr 1 .z, lt_tr 1 .z, lt_tot 1 .z⟩, P0, P0_ok, two,
  fun _ => rfl, fun N => .plain N rfl, [], false⟩
/-- 32-byte words under mix -/
def kit4 : Kit W4 := ⟨{ opsB 1 .z with H := fun t xs => .ofNat (mix t (xs.map W4.toNat)) }, W4.toNat, (kitB true).num, (kitB true).ord, P0, P0_ok,
  true, fun _ => rfl, fun N => .plain N rfl, [], false⟩

variable {W : Type} [DecidableEq W] (k : Kit W) (Hs : Hist)
deriving instance ToExpr for W4
/-- an untrusted table from outputs to calls -/
inductive BT (W : Type) | nil | node (l : BT W) (k : Nat) (v : Call W) (r : BT W) deriving ToExpr
def BT.get (y : Nat) : BT W → Option (Call W)
  | nil => none | node l k v r => if Nat.blt y k then l.get y else if Nat.blt k y then r.get y else some v
def BT.put (y : Nat) (a : Call W) : BT W → BT W
  | nil => node nil y a nil
  | node l k v r => if y < k then node (l.put y a) k v r else if k < y then node l k v (r.put y a) else node l k v r
def BT.of (D : List (Call W)) : BT W := D.foldl (fun t a => t.put (k.nat (k.o.H a.1 a.2)) a) .nil
def BT.ok (t : BT W) (D : List (Call W)) : Bool := D.all fun a => k.o.H a.1 a.2 != zero k.o && t.get (k.nat (k.o.H a.1 a.2)) == some a
theorem BT.nc {k : Kit W} {t : BT W} {D} (h : t.ok k D = true) : NC k.o.H (zero k.o) D := by
  simp only [BT.ok, all_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  exact ⟨fun a p b q e => Option.some.inj ((h a p).2.symm.trans (e ▸ (h b q).2)), fun a p => (h a p).1⟩

abbrev Tb (W : Type) := List (ChainCircuits.Fact W × Wit W)
def lk (X : Tb W) : Look W := fun f => (X.find? (·.1 == f)).map (·.2)
def steps (X : Tb W) (st : List (Stp W)) : Option (Tb W) := st.foldlM (fun X s => match s with
  | .own f w => some ((f, w) :: X)
  | .via op ps => do pure ((← post k.o k.P op (← ps.mapM fun f => (lk X f).map (f, ·))) :: X)) X
def runCh : List (Blk W) → Option (St W (Hs.S W))
  | [] => some (genesis k.o k.P Hs)
  | b :: ch => (runCh ch).bind fun s => (apply k.o k.P Hs s b).toOption
theorem runCh_ok {ch} (h : (runCh k Hs ch).isSome = true) : ∃ s, Chain k.o k.P Hs ch s := by
  suffices ∀ s, runCh k Hs ch = some s → Chain k.o k.P Hs ch s from (Option.isSome_iff_exists.1 h).imp this
  clear h; induction ch with
  | nil => intro s e; cases e; exact .nil
  | cons b ch ih =>
    intro s e; obtain ⟨s0, a, e⟩ := Option.bind_eq_some_iff.1 e
    refine .cons (ih _ a) ?_
    cases q : apply k.o k.P Hs s0 b <;> rw [q] at e <;> cases e; rfl
def trueLog (log : List (W × W)) (y : ChainCircuits.Fact W × Wit W) : Bool := (R k.o k.P Hs box y.1 y.2).isSome && match y with
  | (.s x, .s s) => log.contains (s.au, s.msg (val k.o) k.P x) | _ => true
theorem trueLog_ok {log y} (h : trueLog k Hs log y = true) : True1 k.o k.P Hs box (· ∈ log) y := by
  obtain ⟨f, w⟩ := y
  simp only [trueLog, Bool.and_eq_true] at h
  refine ⟨h.1, fun x s a b => ?_⟩
  cases a; cases b; simpa using h.2
def key (sd j : Nat) : PK W := pak k.o box (k.o.num sd) j
def nks (sd j : Nat) : W := (key k sd j).nk

structure Scn (W : Type) where
  ch : List (Blk W) := []
  X : Tb W := []
  log : List (W × W) := []
  reqs : List (W × SReq W) := []
def Scn.mine (s : Scn W) (b : Blk W) : Scn W := { s with ch := b :: s.ch }
def Scn.idle (s : Scn W) (n : Nat) : Scn W := { s with ch := replicate n [] ++ s.ch }
/-- Build (in the order given, or shuffled) and press; a one-plan account is signed by the host -/
def Scn.plan (s : Scn W) (sd : Nat) (q : Req (Note W) W) (ord : List Nat := [])
    (vs : List (W × Row W U Bool) := []) : Option (Plan W × Scn W) := do
  let d ← draft k.o k.P (fun _ => true) (fun a => key k sd a.2) (k.P.x s.ch.length) q (k.o.num 77) vs
  let p ← d.close k.o k.P box (fun x => .ofNat (k.nat x)) (if ord.isEmpty then d.shuffle k.o else ord)
  let d ← sign k.o k.P box (fun _ _ => true) (k.o.num sd) p.q
  pure (p, { s with log := d.2 ++ p.q.tau.toList.map (·, p.q.msg k.o k.P) ++ s.log, reqs := (k.o.num sd, p.q) :: s.reqs })
/-- Prove at the tip -/
def Scn.prove (s : Scn W) (nk : Nat → W) (p : Plan W) (fee : Nat) : Option (Pack W × Scn W) := do
  let r ← ChainCircuits.prove k.o k.P Hs (arch k.o k.P Hs s.ch) nk p [] fee s.ch.length
  pure (r.1, { s with X := ← steps k s.X r.2 })
/-- A two-cell plan in two ranges, one press each. -/
def Scn.split (s : Scn W) (sd : Nat) (p : Plan W) : Option (Scn W × (Scn W → Nat → Option (Pack W × Scn W))) := do
  let c0 ← p.q.cells[0]?; let c1 ← p.q.cells[1]?
  let l0 := c0.link k.o k.P p.au 0 1; let l1 := c1.link k.o k.P p.au 1 2
  let hd := { p.q.hd with As := [l0, l1].map (·.cell (val k.o) k.P) }
  let p0 := { p with q := { p.q with hd, cells := [c0] }, hx := p.hx.take 1, prev := l1 }
  let p1 := { p with q := { p.q with hd, lo := 1, cells := [c1] }, hx := p.hx.drop 1, prev := l0, nw := false }
  let d ← [p1, p0].mapM fun y => sign k.o k.P box (fun _ _ => true) (k.o.num sd) y.q
  pure ({ s with log := d.flatMap (·.2) ++ s.log, reqs := [p1, p0].map (k.o.num sd, ·.q) ++ s.reqs }, fun s fee => do
    let a := arch k.o k.P Hs s.ch; let an ← a.ancs.getLast?; let x := an.word k.o k.P
    let w (p : Plan W) := p.wits k.o k.P (nks k sd) an (a.find k.o k.P an.n) (Hs.build k.o a.views) []
    let ws := (← w p0) ++ (← w p1)
    let b := p1.body k.o k.P Hs (k.P.x an.n) fee ws
    pure ([(b, an.n, x)], { s with X := ws.zipIdx.flatMap (fun (y, j) =>
      [(.v (b.vpub k.o k.P x j), .v [] y.1), (.s (b.spub k.o k.P j), .s y.2)]) ++ s.X }))
def Scn.lift (s : Scn W) (p : Pack W) : Option (Pack W × Scn W) := do
  let r ← agg k.o k.P (arch k.o k.P Hs s.ch) (.lift 0) [p]
  pure (r.1, { s with X := ← steps k s.X r.2 })
def Scn.wb (s : Scn W) : List (WBlk W) := s.ch.map (·, lk s.X, 0)
/-- one extracted leaf for each cell of the chain -/
def Scn.lfs (s : Scn W) : List (Lf W) := s.ch.flatMap (·.flatten.flatMap fun y => (range y.1.As.length).filterMap fun j =>
  let x := y.1.vpub k.o k.P y.2.2 j
  match lk s.X (.v x), lk s.X (.s (y.1.spub k.o k.P j)) with
  | some (.v ls w), some (.s u) => (unlift k.o k.P y.2.2 ls).map fun a => ⟨.ofWits { x with anc := a } (.ofNat j) (y.1.m k.o k.P) w u, ls, y.2.2⟩
  | _, _ => none)
def pay (ins : List (Nat × Note W)) (outs : List (W × Nat)) (pub : Int) (cap : Nat) (chg : W) (coin : Nat) : Req (Note W) W :=
  { ins := ins.map fun y => ((0, y.1), y.2), outs := outs.map fun y => (y.1, y.2, k.o.num y.2), pub, cap, chg, memo := [k.o.num 42],
    ext := { coin } }

structure Story (W : Type) extends Scn W where
  ver : Pack W := []         -- a second version of the payment, never mined
  old : List (Note W) := []  -- the two notes that the payment spends
/-- Seeds 1 (A) and 2 (B). A deposit; empty blocks; A pays B from an output and a fee change note of epoch 0 at index 2
    (outputs in cell 0, spends in cell 1, or a range a cell); a stranger lifts; mined at the last height allowed; B withdraws twice,
    under one merged stamp. -/
def story : Option (Story W) := do
  let pk (sd j : Nat) := (key k sd j).pk k.o k.P
  let (p, s) ← Scn.plan k {} 1 (pay k [] [(pk 1 1, 60), (pk 1 2, 30)] (-100) 10 (pk 1 0) 2)
  let (b, s) ← s.prove k Hs (nks k 1) p 3
  let old := [← p.dr.outs[0]?, atFee (← p.q.chg k.o k.P) 3]
  let (p, s) ← ((s.mine [b]).idle (2 * k.P.E + k.P.lag)).plan k 1 (pay k ([1, 0].zip old)
    ([pk 2 1, pk 2 2, pk 1 0].zip (if k.split then [60, 2, 0] else [30, 20, 12])) 0 5 (pk 1 0) 0) (if k.split then [0, 2, 1, 3, 4] else [2, 3, 0, 1, 4])
  let (s, pr) ← if k.split then s.split k Hs 1 p else some (s, fun s => s.prove k Hs (nks k 1) p)
  let (b, s) ← pr s 2
  let (ver, s) ← pr (s.idle 1) 1
  let (b, s) ← (s.idle (Hs.exp 2 - s.ch.length)).lift k Hs b
  let n ← p.dr.outs[0]?; let m ← p.dr.outs[1]?
  let (q, s) ← (s.mine [b]).plan k 2 (pay k [(1, n)] [] (n.v.toNat - 1) 1 (pk 2 0) 0) (vs := k.vs)
  let (b, s) ← s.prove k Hs (nks k 2) q 1
  let (q, s) ← s.plan k 2 (pay k [(2, m)] [] m.v.toNat 0 (pk 2 0) 0)
  let (c, s) ← s.prove k Hs (nks k 2) q 0
  pure { s.mine [(← agg k.o k.P (arch k.o k.P Hs s.ch) .merge [b, c]).1] with ver, old }

/-- H reads only the first n words under tag t -/
def weak (t n : Nat) (u : Nat) (xs : List Nat) : Nat := mix u (if u = t then xs.take n else xs)
/-- A deposit of 60; a withdrawal. mint: at value 900. twice: again under another nk. late: again three epochs on, with rows whose
    gap is (end, end). -/
def theft (how : Nat) : Option (Scn W) := do
  let pk (j : Nat) := (key k 1 j).pk k.o k.P
  let (p, s) ← Scn.plan k {} 1 (pay k [] [(pk 1, 60)] (-60) 0 (pk 0) 2)
  let (b, s) ← s.prove k Hs (nks k 1) p 0
  let n ← p.dr.outs[0]?; let n := if how = 0 then { n with v := 900 } else n
  let q := pay k [(1, n)] [] n.v.toNat 0 (pk 0) 0
  let (p, s) ← (s.mine [b]).plan k 1 q
  let (b, s) ← s.prove k Hs (nks k 1) p 0
  let s := s.mine [b]
  if how = 0 then pure s else if how = 1 then
    let (p, s) ← s.plan k 1 { q with memo := [] }
    let (b, s) ← s.prove k Hs (fun _ => k.o.num 5) p 0
    pure (s.mine [b])
  else
    let (p, s) ← (s.idle 5).plan k 1 { q with memo := [] }
    let a := arch k.o k.P Hs s.ch; let mk := (key k 1 1).mkk k.o k.P n
    let r ← proveWith k.o k.P Hs (← a.ancs[7]?) (a.find k.o k.P 7) (fun ps => (Hs.build k.o a.views (ps.map fun y => (y.1, k.o.num 5, y.2.2))).map
      (·.map fun r => { r with ws := [zero k.o, zero k.o, mk], bs := true :: true :: r.bs.drop 2 })) (fun _ => true) (nks k 1) p [] 0
    pure ({ s with X := ← steps k s.X r.2 }.mine [r.1])
end LedgerRules.Safe.Demo

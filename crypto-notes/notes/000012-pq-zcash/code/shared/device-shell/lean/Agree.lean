import LedgerRules.SingleDevice
/-! The Lean device on the shell's requests. agree IN OUT [slh] [2] [proof]: a record of IN is a length (4), the request and the seed; a record of OUT is
a flag (1), and the screen and the reply, each after its length (4). ML-KEM-1024 and KMAC256 come from glue.c. -/
open LedgerRules LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.ChainCircuits.SingleDevice

@[extern "glue"] opaque glue (op : UInt32) (a b : @& ByteArray) : ByteArray
def bytes (l : List W4) : ByteArray := ⟨(l.flatMap (·.bytes)).toArray⟩
def words (b : ByteArray) : List W4 := grp (b.size / 32) b.toList
def badKey : Bytes → Bool
  | a :: b :: c :: r => 3329 ≤ a.toNat + 256 * (b.toNat % 16) || 3329 ≤ b.toNat / 16 + 16 * c.toNat || badKey r | _ => false
def kem : PS W4 := ⟨0, 0, 0, 0, fun s => words (glue 0 (bytes [s.1, s.2]) .empty), fun ek => ek.length == 49 && !badKey ((ek.take 48).flatMap (·.bytes)),
  fun ek m => let y := words (glue 1 (bytes ek) (bytes [m])); (y.take 49, y.getD 49 .z), fun k _ => k.1, W4.xr, W4.toNat, fun _ _ => true⟩
def par : Par := { lag := 511, L := 0, win := 2, C := 4, own := false }   -- Par.stdFour
def table (r : Nat) : Table W4 := ⟨[{ par, au := if r < 16 then .spread else .recSig, r, tmax := 16, cc := false, shares := false, memo := [(vsDf kem, true)], pin := .z }], ps1 kem, 8⟩
def chain := par.chid 1
def o := opsB 1 chain
def toy : Prim := { id := 1, keygen := fun a b => b ++ a, sign := fun _ _ pk cx m _ => pk ++ cx ++ m }

abbrev Rd := StateT Bytes Option
def get {α} (c : Codec α) : Rd α := fun s => c.dec s
def num (k : Nat) : Rd Nat := get (.le k)
def word : Rd W4 := get w4
def flag : Rd Bool := get .bool
def many {α} (n : Nat) (x : Rd α) : Rd (List α) := (List.range n).mapM fun _ => x
def list {α} (k : Nat) (x : Rd α) : Rd (List α) := do many (← num k) x
def opt {α} (x : Rd α) : Rd (Option α) := do if ← flag then some <$> x else pure none
def card : Rd (Card W4 × W4) := do
  let single ← flag; let label ← word; let t ← get .u64; let n ← num 2; let place ← num 2
  pure (⟨single, label, t, n, place, ← word, ← word, ← word, ← word⟩, ← word)
def terms : Rd Text := do pure ⟨← num 8, ← num 8, ← num 8, ← num 8, ← list 1 (num 32)⟩
def lq : Rd Lq := do
  let vin ← num 8; let exp ← num 4; let memo ← num 32; let ids ← list 2 (num 32); let outs ← list 2 (get outC)
  pure ⟨0, ⟨vin, exp, memo, ids.map (⟨·, 0, ⟨0, 0, 0⟩, [], []⟩), outs⟩, ← list 2 (get .byte), ← opt terms, ← list 1 (num 1), ← many 16 (get .byte)⟩
def act : Rd (ChainCircuits.Act W4) := do
  let k ← num 1; let nt : Note W4 := ⟨← word, ← word, ← word, ← get .u64⟩
  pure ⟨k == 1, nt, ← word, if k < 2 then none else some ⟨[], [], [], []⟩⟩
def cell : Rd (Cell W4) := do
  let z ← word; let rho ← word; let s ← get .u64; let x1 ← get .u64; let owed ← flag
  let fee ← opt (do pure (← word, ← word, ← get .u64, ← get .u64)); let blinds ← list 1 word
  pure ⟨← list 1 act, blinds, z, rho, s, x1, owed, fee⟩
def roster : Rd (Roster W4) := do pure ⟨← word, ← word, ← get .u64, ← list 1 (do pure (← word, ← word)), ← list 1 word⟩
/-- With kp, a bundle request ends with cid, a' and nu for a proving device. -/
def ask (kp : Bool) : Rd (U × SingleDevice.Ask × List W4) := do
  let kind ← num 1; let br : U := .ofNat (← num 4); let tail := (← MonadState.get)
  let a : SingleDevice.Ask ← match kind with
    | 0 => do
      let (k, e) ← card; let hd ← get (hdC par); let lo ← num 2; let n ← num 2; let tau ← opt word
      let ys ← (vsDf kem).s.getYs o (← list 1 (many 56 word)).flatten
      let cells ← many n cell; let l ← opt lq; let _ ← many (if kp then 3 else 0) word; let _ ← list 2 (get .byte)
      pure (.press k e ys ⟨hd, lo, cells, [], tau⟩ l)
    | 1 => do let (k, e) ← card; pure (.lane k e (← lq))
    | 2 => do let (k, e) ← card; pure (.shw k e (← num 16))
    | 3 => do let (k, e) ← card; pure (.shwM k e (← num 16))
    | 4 => do let (k, e) ← card; let z ← opt terms; pure (.shwL k e z (← num 16))
    | 5 => do let (k, e) ← card; pure (.view k e)
    | 6 => do pure (.leaf (← word) (← list 1 (num 32)))
    | 7 => .share <$> roster
    | 8 => .one <$> num 2
    | 9 => do pure (.join (← roster) (← opt terms))
    | _ => failure
  pure (br, a, grp 3 (tail.drop (tail.length - 98)))   -- the tests of a proving device send no aux
/-- the name under which the token key is derived -/
def named : SingleDevice.Ask → Nat × W4
  | .leaf l _ => (1, l) | .share R | .join R _ => (1, R.label) | .one i => (0, .ofNat i)
  | a => (a.card.map fun k => ((!k.1.single).toNat, k.1.label)).getD (0, .z)
def flat (l : List W4) : Bytes := l.flatMap (·.bytes)
def reply : Ans → Bytes
  | .sigs p l => p.flatMap (fun y => flat [y.1, y.2]) ++ l.flatMap fun y => Codec.toLE 32 y.1.1 ++ Codec.toLE 32 y.1.2 ++ y.2
  | .adr a => flat ((vsDf kem).s.putA o a)
  | .words l => flat l
  | .card (k, e) => .ofNat k.single.toNat :: k.label.bytes ++ Codec.toLE 8 k.t.toNat ++ Codec.toLE 2 k.n ++ Codec.toLE 2 k.place ++ flat [k.root, k.vr, k.key, k.lz, e]
def run (net : Prim) (r : Nat) (kp : Bool) (req : Bytes) (seed : Nat) : Option (Bytes × Bytes) := do
  let ((br, a, x), []) ← ask kp req | none
  let (kind, label) := named a
  let m := Codec.toLE 8 0 ++ chain.bytes ++ Codec.toLE 8 kind ++ Codec.toLE 8 1 ++ label.bytes
  let t := words (glue 3 (bytes [net.H 307 [.ofNat seed]]) ⟨m.toArray⟩)
  let KL := leafK o (fun s => ByteBridge.hash [s]) fun _ => (t.headD .z, t.getD 1 .z)
  let (s, y) ← (device net o (table r) KL (cfNet net 0 []) (fun _ _ _ => false) seed br a).filter (·.1.fit)
  match kp, a, x with
  | true, .press _ _ _ q _, [cid, a', nu] =>   -- as DevicePermit.stmU: the message, u, cid, nu and a
    let al := o.H 1073 [a', q.hd.As.headD .z, .z, .ofNat 1]
    guard (q.tau.isNone && cid == .ofNat 7)
    pure ((s.draw par).map .ofNat, flat [itemS (val o) (q.hd.spub o par 0), o.H 202 [al, o.H 201 [t.headD .z, t.getD 1 .z]], cid, nu, al] ++ (reply y).drop 64)
  | _, _, _ => pure ((s.draw par).map .ofNat, reply y)
def main (args : List String) : IO Unit := do
  let d ← IO.FS.readBinFile args[0]!; let h ← IO.FS.Handle.mk args[1]! .write; let mut p := 0
  let net : Prim := if args.contains "slh" then { id := 1 } else toy; let r := if args.contains "2" then 2 else 16
  while p < d.size do
    let n := Codec.ofLE (d.extract p (p + 4)).toList
    let y := run net r (args.contains "proof") (d.extract (p + 4) (p + 4 + n)).toList (Codec.ofLE (d.extract (p + 4 + n) (p + 36 + n)).toList); p := p + 36 + n
    let (a, b) := y.getD ([], [])
    h.write ⟨(.ofNat y.isSome.toNat :: Codec.toLE 4 a.length ++ a ++ Codec.toLE 4 b.length ++ b).toArray⟩

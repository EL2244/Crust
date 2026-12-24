import LedgerRules.QuadSlotBytes
import LedgerRules.WireForms
/-! The history check of section 13, on bytes. A note born in epoch 0 was spent in epoch 1, and is spent again at epoch 3.
    Each attack gives evidence for it that fails exactly one check, so it passes once that check is deleted. -/
open LedgerRules LedgerRules.ChainCircuits

def P : Par := { C := 1 }
def o : Ops W4 := opsQuad 1 (P.chid 1) (P.chid 1)
def A := val o
def d := 2
def m := 2
abbrev Rw := Row W4 U Bool
def spent : W4 := o.H 99 [o.num 0]
def clean : W4 := o.H 99 [o.num 1]
def ka (mk : W4) : W4 := kaOf A true mk
def nf (mk : W4) (f : Nat) : W4 := finOf A P true (ka mk) (.ofNat f)
def files (f : Nat) : List W4 := (List.range 8).map (fun i : Nat => o.H 98 [o.num f, o.num i]) ++ if f = 1 then [nf spent 1] else []
def hist : W4 := chQuad o false files 3
def below (f : Nat) (g : W4) : Nat := ((sortW o (files f)).takeWhile (o.lt · g)).length
/-- a read of epoch f's tree at the gap i -/
def at' (mk : W4) (f i : Nat) (go out : Bool) : Rw :=
  mkRowQuad o d m (chQuad o false files f) (ka mk) (.ofNat f) (.ofNat f) go (if out then some 0 else none) (sortW o (files f)) i
def read (mk : W4) (f : Nat) (go out : Bool) : Rw := at' mk f (below f (nf mk f)) go out
def idle : Rw := idleQuad o d m
def setW (r : Rw) (l : List (Nat × W4)) : Rw := { r with ws := l.foldl (fun w y => w.set y.1 y.2) r.ws }
def setB (r : Rw) (l : List (Nat × Bool)) : Rw := { r with bs := l.foldl (fun w y => w.set y.1 y.2) r.bs }
def port (mk : W4) (lo : U) (use := true) : Rw := ⟨[ka mk], [lo], [use], []⟩
def failing (mk : W4) (p : Rw) (pick : Bool) (rs : List Rw) : List Ck :=
  let ev := [p, ⟨[.z], [0], [false], []⟩, ⟨[], [], [pick, false], []⟩] ++ rs ++ .replicate (4 - rs.length) idle
  (((chkQuad A P false true d m hist 3 [(true, mk, 0)] ev).filter (!·.2.ok)).map (·.1)).eraseDups
def run (mk : W4) : List Rw := [read mk 2 false false, read mk 1 true false, read mk 0 true true]
def mid (r : Rw) : List Rw := [read spent 2 false false, r, read spent 0 true true]
/-- a leaf with one gap that covers every word -/
def wide : List (Nat × W4) := let t := oneQuad A; [(1, .z), (2, t), (3, t), (4, t)]
def fake : Rw := setB (setW (read spent 1 true false) wide) [(1, false), (2, false)]
def far : Nat := 2 + 2 * 2 ^ 24

def attacks : List (String × Ck × Rw × Bool × List Rw) := [
  ("no port is picked", .cover, port spent 0 false, false, []),
  ("the port is not in use", .slot 16, port spent 0 false, true, []),
  ("the port has another note's key", .slot 17, port clean 0, true, run clean),
  ("the port stops after the spend", .slot 18, port spent 2, true, [read spent 2 false true]),
  ("no read feeds the port", .slot 12, port spent 0, true, []),
  ("an idle read feeds the port", .slot 13, port spent 0, true, [setB (setW idle [(4*d+9, ka spent)]) [(3*d+6, true)]]),
  ("another note's run feeds the port", .slot 14, port spent 0, true, run clean),
  ("a short run feeds the port", .slot 15, port spent 0, true, [read spent 2 false true]),
  ("a run goes on from an idle read", .slot 11, port spent 0, true, [setW idle [(0, chQuad o false files 1), (4*d+9, ka spent)], read spent 0 true true]),
  ("the key changes within a run", .gapMk, port spent 0, true, [read clean 2 false false, read clean 1 true false, read spent 0 true true]),
  ("a run starts at an old record", .gapAt, port spent 0, true, [read spent 0 false true]),
  ("the gap starts at the nullifier", .gapLo, port spent 0, true, mid (at' spent 1 (below 1 (nf spent 1) + 1) true false)),
  ("the gap ends at the nullifier", .gapHi, port spent 0, true, mid (read spent 1 true false)),
  ("the leaf is not in the tree", .gapIn, port spent 0, true, mid fake),
  ("a skipped level changes its block", .slot 10, port spent 0, true,
    mid (setB (setW fake [(5, o.H DomainTagNumber.leaf (wide.map (·.2)))]) [(3, false), (4, false), (2*d+5, true)])),
  ("the epoch overflows into lo", .slot 19, port spent 0, true, [{ at' spent 2 (below 2 (nf spent far)) false true with ns := [0, .ofNat far, 0] }])]

def name (c : Ck) : String := match c with | .slot i => s!"[{i}]" | c => s!"[{((toString (repr c)).splitOn ".").getLast!}]"
def main : IO UInt32 := do
  IO.println s!"an unspent note fails {(failing clean (port clean 0) true (run clean)).map name}"
  let mut bad := 0
  for (s, c, p, k, rs) in attacks do
    let f := failing spent p k rs
    IO.println s!"{s}: fails {f.map name}"
    if f != [c] then bad := bad + 1
  IO.println s!"{attacks.length} attacks, {bad} unexpected"
  return if bad = 0 then 0 else 1

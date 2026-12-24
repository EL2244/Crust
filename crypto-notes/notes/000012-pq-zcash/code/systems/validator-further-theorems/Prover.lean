import Witness
/-! prover TABLE DIR relation | altered GROUP | prove | simulate OUT | fresh OUT: the groups' prover and simulator of theB, on a release that tape.cpp opened in DIR;
altered flips bits in a witness, its ports and its statement, and lists the clauses of RelFull that never fail; fresh reads only statements and witnesses, and proves on coins of its own. -/
open ByteValidator hiding IO
open Native Mk
/-- The rows' bits, from their values at the first 8,192 places: bit (j, c, i) at 2^17 j + 2^11 c + i. -/
def tapeOf (T : Tables) (cols : ByteArray) : ByteArray := Id.run do
  let w := cols.size / 8192; let mut o := ByteArray.mk (.replicate (2 ^ 17 * T.ns) 0)
  let rows := ptab T.ns fun j => (ifft (tab 8192 fun p => sy (natAt cols (w * p + 2 * j) 2)) 13 0).map (phiInv · |>.toNat)
  for j in [0:T.ns] do
    for I in [0:6496] do
      for t in [0:16] do if rows[j]![I]!.testBit t then o := o.set! (2 ^ 17 * j + 2 ^ 11 * (16 * (I % 4) + t) + I / 4) 1
  return o
def bitsAt (b : ByteArray) : Fin (2 ^ 28) → Fin 2 := fun q => if q.1 < b.size ∧ b.get! q.1 = 1 then 1 else 0
def noAns : Ans := fun _ => wdOf 64 []
/-- Coins from a seed: a tape of bits, words, and seven points of G whose answers serve as challenges. -/
def seeded (seed : Str) (g : Log) : Lot × List Pt :=
  let h := fun (k i : Nat) => blake2b 0 0 (pack (seed ++ le 1 k ++ le 8 i)); let pts := (List.range 7).map fun i => gpt 1 3 40 0 (role "test") (seed ++ le 8 i)
  let tape := tab 16 fun k => (List.range (2 ^ 16)).foldl (fun (a : ByteArray) i => a ++ h k i) .empty
  (⟨fun j => wdOf 32 (unpack (h 16 j)), fun j e q => let t := tape[2 * j.1 + e.1]!; if q.1 / 8 < t.size ∧ (t.get! (q.1 / 8)).toNat.testBit (q.1 % 8) then 1 else 0,
    fun j p => wdOf 32 (unpack (h (17 + j.1) p)), fun j p => wdOf 64 (unpack (h (25 + j.1) p)), wdOf 32 (unpack (h 33 0)), fun i _ => (g pts[i.1]!).getD noAns⟩, pts)
def main (a : List String) : IO UInt32 := do
  let t :: d :: cmd :: rest := a | return 2
  let g ← getOracle; let heads ← rd s!"{d}/heads"; let records ← rd s!"{d}/records"; let net ← rd s!"{d}/net"; let n := heads.size / 784
  let pid := slice net 0 31; let hm := slice net 32 144; let fl := tableFiles pid hm (← rd t); let T := tbOf fl 0 0
  let c : Cfg := ⟨pid, natAt net 176 4, natAt net 180 4, natAt net 184 4, natAt net 188 4, ⟨0, [], 2, 0⟩, []⟩
  let bodies ← (List.range n).mapM fun j => if cmd = "fresh" then pure .empty else rd s!"{d}/body.{j}"
  let J ← (List.range n).mapM fun j => do
    let y := grpOf (stmtAt heads records j) (natAt bodies[j]! 32 1808) (← rd s!"{d}/wit.{j}"); return if cmd = "fresh" then {y with po := portsFor c hm y} else y
  let packs := fun g (J : List Grp) y => (List.range n).map fun j => (runP g (theB.pack fl (J.map fun z => (z.x, z.po)) y j)).getD ([], [])
  let checks := fun g (J : List Grp) (b : List (Str × Str)) => (J.zip b).map fun (z, u) => (runP g (theB.check fl {z.x with stub := u.1} u.2)).getD false
  let write := fun (out : String) (b : List (Str × Str)) => do
    IO.FS.createDirAll out; IO.FS.writeBinFile s!"{out}/stub" (pack b[0]!.1)
    for (u, j) in b.zipIdx do IO.FS.writeBinFile s!"{out}/body.{j}" (pack u.2)
  match cmd, rest with
  | "relation", _ =>
    for z in J do IO.println s!"group {z.x.g} of {z.x.n} actions, e {z.x.e}, p {z.x.p}: clauses of RelFull that fail {((relFull c hm z).filter (!·.2)).map (·.1)}"
    return if J.all fun z => (relFull c hm z).all (·.2) then 0 else 1
  | "altered", [k] =>
    let flip := fun (b : ByteArray) (i : Nat) => b.set! i (b.get! i ^^^ (1 <<< (i % 8).toUInt8))
    for (z, j) in J.zipIdx.filter (toString ·.2 = k) do
      let w ← rd s!"{d}/wit.{j}"
      let tries := [("witness", ((List.range 58).map (16 * ·) ++ [216, 231, 808, 856, 858] ++ [0, 4, 10, 16, 24, 32, 64, 96, 128, 160, 224].map (928 + ·) ++
          [4, 8, 13, 16, 48, 80, 144].map (3712 + ·)).map fun i => grpOf z.x z.po (flip w i)),
        ("ports", (List.range 29).map fun i => {z with po := z.po ^^^ 2 ^ (500 * i)}),
        ("statement", ((List.range 12).map (4 * ·) ++ (List.range' 3 46).map (16 * ·)).map fun i => grpOf (stmtAt (flip heads (784 * j + i)) records j) z.po w)]
      let r : List (String × List (List String)) := tries.map fun (k, l) => (k, (l.map fun y => Task.spawn fun _ => ((relFull c hm y).filter (!·.2)).map (·.1)).map Task.get)
      IO.println s!"group {z.x.g} of {z.x.n} actions, flips (noticed, tried): {r.map fun u => (u.1, u.2.countP (· ≠ []), u.2.length)}; clauses that never fail {((relFull c hm z).map (·.1)).filter fun k => r.all fun u => u.2.all (k ∉ ·)}"
    return 0
  | "prove", _ =>
    let tapes := (← (List.range n).mapM fun j => return tapeOf T (← rd s!"{d}/cols.{j}")).toArray; let salts := (← (List.range n).mapM fun j => rd s!"{d}/salt.{j}").toArray
    let L : Lot := ⟨fun j => wdOf 32 (slice bodies[j.1]! 0 32), fun j _ => bitsAt tapes[j.1]!, fun j p => wdOf 32 (slice salts[j.1]! (32 * p.1) 32),
      fun _ _ => wdOf 64 [], wdOf 32 [], fun _ _ => noAns⟩
    let (y, ms) ← timed fun _ => ((runQ g ∅ (release theB 0 c fl L J .done)).map (·.1)).getD []
    let b := packs g J y; let stub := unpack (← rd s!"{d}/stub")
    let same := (b.zip bodies).map fun u => pack u.1.2 == u.2
    IO.println s!"{n} groups: ok {theB.ok fl [0, 0, T.K]}, stub equal {b.all (·.1 = stub)}, bodies equal {same}"
    IO.eprintln s!"{ms} ms"; return if b.all (·.1 = stub) && same.all id then 0 else 1
  | "simulate", [out] =>
    let (L, pts) := seeded (ascii "simulate") g
    let blank := J.map fun z => grpOf z.x z.po .empty      -- no witness
    let (r, ms) ← timed fun _ => runQ g ∅ (release theB 3 c fl L blank .done)
    let some (y, s) := r | return 1
    let g' := programmed g s; let b := packs g' blank y; write out b; IO.FS.writeBinFile s!"{out}/points" (pack pts.flatten)
    IO.println s!"simulated: Lean's check passes on the programmed oracle {checks g' blank b}, on the real one {checks g blank b}"
    IO.eprintln s!"{ms} ms"; return 0
  | "fresh", [out] =>      -- the prover on coins of its own
    let L := (seeded (ascii "fresh") g).1
    let (y, ms) ← timed fun _ => ((runQ g ∅ (release theB 0 c fl L J .done)).map (·.1)).getD []
    let b := packs g J y; write out b
    IO.println s!"fee {(J.map (·.x.fee)).headD 0}: clauses that fail {J.map fun z => ((relFull c hm z).filter (!·.2)).map (·.1)}, Lean's check passes {checks g J b}"
    IO.eprintln s!"{ms} ms"; return 0
  | _, _ => return 2

import FreeLane.ValueLaneBoolean
/-! The lane's interface is fixed: section 14 of the image, whose first word selects the layout (one-message or many-message signature), is read as data. The theorems hold for any lane J. The heuristic that joins levels also needs that J does not compute the batch's own hash as code. -/
namespace TowerProofs.ByteImages
open SlotProgramsModel ReferenceVerifier
def g7 (a b : Nat) : Nat := (List.range 128).foldr (fun i r => let r := r <<< 1 % 2 ^ 128; let r := if b.testBit i then r ^^^ a else r; if r.testBit 127 then r ^^^ (2 ^ 127 + 3) else r) 0
def apm (m : Array Q) (x : Q) : Q := Q.apl (m.getD · 0) x 128
def crt : Array Q × Array Q × Array Q := let ph := ((List.range 127).scanl (fun x _ => x ^^^ x <<< 1 % 2 ^ 128) 1).toArray.map Q.of; let di := (Q.of 0x86 + apm ph (Q.of 0x87))⁻¹
  let c2 := fun y => Q.of (g7 0x81 (BitVec.toNat (apm ph (y * di)))); (ph, mat fun i => Q.of (g7 1 (2 ^ i)) + c2 ph[i]!, mat fun i => c2 (Q.of (2 ^ i)))
abbrev SM := StateM (Nat × Array Sop)
def em (o : Sop) : SM Nat := modifyGet fun s => (s.1, s.1 + 1, s.2.push o)
-- the first argument of kt bounds the depth of its recursion; adL passes 9
def kt : Nat → Nat → List (Nat × Nat) → Nat → SM (Array Nat)
 | 0, _, _, _ => pure #[]
 | fu + 1, z, a, n => do
  let k := a.length; if k < 2 then return #[a.head!.1, a.head!.2]
  let l ← kt fu z (a.take (k / 2)) (2 ^ (k / 2)); let h ← kt fu z (a.drop (k / 2)) (2 ^ (k - k / 2))
  (Array.range n).mapM fun i => do
    let x := l[i % 2 ^ (k / 2)]!; let y := h[i / 2 ^ (k / 2)]!; let p ← em (.dot [(x, y)] z); let q ← em (.dot [(← em (.view crt.1 x), ← em (.view crt.1 y))] z)
    em (.sum [← em (.view crt.2.1 p), ← em (.view crt.2.2 q)])
def eqS (z one : Nat) : Nat → List Nat → Nat → SM (Array Nat)
 | 0, _, _ => pure #[]
 | fu + 1, r, c => do
  let n := r.length; let c := min c (2 ^ n); if n < 2 then return #[← em (.sum [r.head!, one]), r.head!].extract 0 c
  let lo := n / 2; let a ← eqS z one fu (r.take (n - lo)) ((c + 2 ^ lo - 1) / 2 ^ lo); let b ← eqS z one fu (r.drop (n - lo)) c
  (Array.range c).mapM fun i => em (.dot [(a[i / 2 ^ lo]!, b[i % 2 ^ lo]!)] z)
/-- s = lane section, G = ground bits of the text's draws, D = draws of the lane, n, c0, h0 = calls of S, calls and hints before S. The word 0x65646977, which selects the layout, is "wide" in ASCII. -/
def adL (s : ByteArray) (G : List Nat) (D LN X n c0 h0 : Nat) : Lnx := Id.run do
  let T := min (r32 s 4) 2; let mt : Bool := r32 s 0 = 0x65646977; let xN := if mt then 1856 else 1664; let NW := xN * T + if mt then 144 else 96; let LA := 16 + T; let nv := (506 + 126 * LN) / 128; let G := G.toArray; let no := 2 ^ 32 - 1
  let th := ((List.range D).reverse.find? fun i => G[i]! = X + if 16 < nv then 12 else 11).getD 0; let kb := if LN < 9 then LN - 3 else 6; let b0 := th - LA - 1 - (LN + LA - 1)
  let dr := fun i => if i < 3 then b0 + kb + LA - 1 + i else if i < 3 + kb then b0 + i - 3 else b0 + LA - 1 + i
  let a := (List.range th).map fun j => (⟨0, G[j]!, ((List.range LN).find? (dr · = j)).map (LN - 1 - ·)⟩ : Dr)
  let t0 := D + 23 + nv; let xw := fun i => let j := i % xN; if xN * T ≤ i ∨ (if mt then 1816 else 1655) < j then none else some (if mt then i / xN * 1824 + (if j < 1024 ∨ 1800 ≤ j then j else if j < 1152 then j + 648 else if j < 1504 then j + 152 else if j < 1696 then j - 392 else if j < 1784 then j - 672 else j - 128) else i / xN * 1656 + if j < 448 ∨ 1648 ≤ j then j else if j < 960 then j + 112 else if j < 1280 then j + 368 else if j < 1392 then j - 832 else j - 320)
  let un := fun l => let y := h0 + (l / 50 - n) * 12 + l % 50 / 4; if l = no then l else if l < 50 * n then l + 50 * c0 else 50 * (n + c0 + y / 12) + y % 12 * 4 + l % 50 % 4
  let ml := fun k i => match xw i with | some j => un (r32 s (if mt then 69696 + 4 * (k * 1824 * T + j) else 57376 + 4 * (k * 1656 * T + j))) | none => no
  let go : SM _ := do
    let z ← em (.con 0); let one ← em (.con 1)
    let ph := fun (a k : Nat) => (if k = 1 then em (.view canM a) >>= fun x => em (.dot [] x) else pure a) >>= fun a => ((List.range (128 - k)).mapM fun i => (·, t0 + i) <$> em (.view bitM[i]! a)) >>= fun q => em (.dot q z)
    let f7 ← em (.frb (th + 23 + nv) 7); let v ← (List.range nv).reverse.foldlM (fun v i => do em (.dot [(v, f7)] (← ph (th + 23 + i) 0))) z
    let eqs := fun o k => (List.range' o k).mapM fun j => do pure (← em (.sum [th - 1 - j, one]), th - 1 - j)
    let mz ← (← kt 9 z (← eqs 0 6) 64).mapM (ph · 1); let u ← (← kt 9 z (← eqs 6 6) 64).mapM (ph · 1); let w ← (← kt 9 z (← eqs 12 (LA - 12)) ((NW + 63) / 64)).mapM (ph · 1)
    let mut nb := #[]
    for i in [0:256] do nb := nb.push (← if i % 16 = 0 then pure z else do em (.dot [] (← em (.sum [nb[i &&& (i - 1) ||| i &&& 240]!, mz[i / 16 * 4 + (i ^^^ (i - 1)).log2]!]))))
    let e ← if mt then eqS z one 9 (List.range' (t0 + 128 + LN - 7) 7) 128 else eqS z one 9 (List.range' (t0 + 128 + LN - 6) 6) 56
    let A := fun j i => ((if mt then if j % 8 < 6 ∧ j < 88 then r32 s (64 + 1024 * (11 * (j % 8) + j / 8) + 4 * i) else 0 else r32 s (32 + 1024 * j + 4 * i)) + 4190208) % 2 ^ 32
    let vw := fun j i => ((List.range (if i < 64 then 4 else if i < 96 then 8 else 64)).map fun e => if i < 64 then (A j (4 * i + e) % 65536) <<< (16 * e) else if i < 96 then (A j (8 * i - 512 + e) >>> 16) <<< (8 * e) else
      ((r32 s (67648 + 4 * (((i - 96) / 12 * 64 + e) * (2 * j + 1) % 512)) + 1024) >>> ((i - 96) % 12) % 2) <<< e).foldl (· ||| ·) 0
    let q := if mt then Vk.grp ((List.range 256).map fun j => ((List.range' (j % 2 * 96) (96 - j % 2 * 48)).map (vw (j / 2)), e[j / 2]!)) else (List.range 56).map fun j => ((List.range 96).map (vw j), [e[j]!])
    let d ← q.mapM fun x => x.1.mapM fun y => em (.sum ((List.range 16).map fun e => nb[16 * e + y >>> (4 * e) % 16]!))
    let e ← q.mapM fun x => em (.sum x.2)
    pure (v, mz, u, w, e, d)
  let ((v, mz, u, w, e, d), _, o) := go.run (t0 + 128 + LN, #[]); let m0 := 1 + w.size
  return ⟨a, ⟨23 + nv, G[th]!, none⟩, (List.range' (th + 1) (D - th - 1)).map fun j => ⟨0, G[j]!, none⟩, o.toList,
    w.toList.map (fun x => [(0, x)]) ++ (List.range NW).map (fun i => [(1 + i / 64, u[i % 64]!)]) ++ d.map (fun r => r.zipIdx.map fun x => (m0 + xN * T + x.2 + 2 * (96 - r.length), x.1)) ++ [e.zipIdx.map (fun x => (m0 + NW + x.2, x.1)) ++ [(0, v)]],
    m0 + NW + e.length, fun k => (List.range NW).filterMap fun i => if ml k i = no then none else some (ml k i, m0 + i), mz.toList⟩
namespace FTwoLanes.OneAttackerJoin
open SliceQuantum
variable {σ τ ρ : Type} (I : Im) (a : ListProofImage.Ad σ) (f : ℕ → AdF) (aL : AdL τ ρ) (row : ℕ → ℕ) (GC : List ℕ × List ℕ)
def lane : Option Lnx := let k := (t1 I a (pinF I f)).vk 0; if hw I.m 38 = 0 then none else
  some (adL (sec I.m 14) GC.1 (GC.1.length - (k.ref.filter fun | .coin .. => true | _ => false).length) (k.f.gg + 3) k.f.X I.S.P.ncall I.V.P.ncall (r32 (sec I.m 16) 4))
/-- THE ADMISSION TEST: okL at the lane's own text (okL_all applies directly) -/
def okM (pin : Rows.D) : Bool := okL I a f aL row GC (lane I a f GC) pin
end FTwoLanes.OneAttackerJoin
end TowerProofs.ByteImages

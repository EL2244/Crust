import FreeLane.ValueLaneTest
/-! ONE Boolean for an image with a lane: head and ranges (hdLanes with the odd lane's words free, section 14 allowed, 2^21 entries; read by no proof), set-up calls, okW, okI. -/
set_option synthInstance.maxSize 4000
namespace TowerProofs.ByteImages
def rawW (m : ByteArray) : Bool := raw (sec m 2) [sec m 4, sec m 15, sec m 16] (sec m 5) [sec m 7] [shpLane m 0]
def rngW (b : ByteArray) (R : ByteImages.Raw) : Bool := let h := (R.hd.getD · 0); let o := pg0 b; let u := fun s i => r32 b (o[s]! + 4 * i); let a := fun n (p : Nat → Bool) => (List.range n).all p
  (a 16 (fun i => h i = r32 b (4 * i)) ∧ R.len + 4096 = b.size ∧ h 0 ≤ 32 ∧ h 1 ≤ 128 ∧ h 2 = 9 ∧ h 3 = h 0 + (h 1 + 1) / 2 + 1 ∧ h 3 ≤ 64 ∧ h 4 ≤ 20 ∧ h 5 ≤ 2 ^ h 4 ∧ h 6 ≤ h 5 ∧ h 7 ≤ 4096 ∧ h 8 ≤ 65536 ∧ h 11 < 2 ^ 21 ∧ h 12 ≤ 2 ^ 20 ∧ h 13 ≤ 3 ∧
    (18 :: 19 :: 20 :: List.range' 36 9).all (h · = 0) ∧ b.size < 2 ^ 27 ∧ u 4 0 = 0 ∧ u 4 (h 10) = h 11 ∧ rq b o[1]! 16 = 1 ∧
    (R.P.view.foldl (fun (s : Std.HashSet (Array Nat)) v => s.insert (v.map BitVec.toNat)) {.replicate 128 0}).size = h 7 + 1) && -- views are nonzero and distinct
  a (h 8) (fun i => u 2 (2 * i) < 52 + h 13 ∧ u 2 (2 * i + 1) < h 7) && a (h 9) (fun i => u 3 (3 * i + 1) < h 8 ∧ R.loc[u 3 (3 * i + 2)]? = some (u 3 (3 * i) * 4096 + u 2 (2 * u 3 (3 * i + 1)))) &&
  a (h 10) (fun i => u 4 i ≤ u 4 (i + 1)) && a (h 11) (fun i => u 5 (2 * i) < h 9 ∧ u 5 (2 * i + 1) < h 12) && [R.P.sa, R.P.sb, R.P.sc, R.P.sx].all (fun s => s.all (· < h 10) && s.foldl (fun n f => n + (u 4 (f + 1) - u 4 f)) 0 < 2 ^ 26) && R.loc.all (fun x => x / 4096 < 512 * h 3 ∧ x % 4096 < 52 + h 13) &&
  R.op.all fun | .row p n _ e => p + n ≤ h 5 ∧ p < h 5 ∧ e ≤ h 10 | .dv _ _ _ e | .mx _ _ _ _ e => e ≤ h 10 | .cl p _ _ => p < 1024 * h 0 | .rd .. => true | _ => false
def hdW (m : ByteArray) (R : ByteImages.Raw) (U V S : KeccakPrograms.ByteWires.Raw) (fd : Q × Q) (f : ℕ → ReferenceVerifier.Fmt) : Bool := let h := hw m; let s := r32 (sec m 0); let t := r32 (sec m 1); let r := sec m 3; let p := (R.hd.getD · 0)
  rawW m && ([0, 1, 2, 3, 4, 5, 6, 7, 10, 15, 24, 25].map h = [0x6567616d692d7170, 0, 0, 19, 0, 0, 0, 1, 1, 2, 240 * h 12, 448 * h 13] ∧ h 12 + h 13 ≤ 16 ∧ m.size = 1024 + ((List.range' 24 19).map fun j => (h j + 63) / 64 * 64).sum ∧
    (List.range' 35 3 ++ 43 :: List.range' 45 10 ++ List.range' 57 23 ++ List.range' 88 20 ++ List.range' 121 7).all (h · = 0) ∧ [44].all (fun i => h i = 15 * h (i + 12) ∧ h (i + 12) ≤ 1 ∧ h (i + 11) < 2 ^ 32) ∧
    if h 13 = 0 then h 11 + h 14 + h 26 + h 27 = 0 else rngW (sec m 2) R ∧ h 11 ≤ 13 ∧ h 27 = 1088 ∧ [35, 44, 45, 46, 56, 57, 58].map p = [4 * 2 ^ h 11, 0, 16 * 2 ^ h 11, 936, h 14, 0, 1] ∧
      r32 r 0 = 1 ∧ r32 r 4 + 4 = h 11 ∧ r32 r 88 ≤ 8 ∧ (rq r 432 16, rq r 448 16) = fd ∧ d32 r r.size 360 = hash ((sec m 10).extract 32 (32 + r32 (sec m 10) 24))) &&
  (((List.range' 24 19).scanl (fun o j => o + (h j + 63) / 64 * 64) 1024).zipIdx.all fun x => (List.range' (x.1 + h (24 + x.2)) ((64 - h (24 + x.2) % 64) % 64)).all (m.get! · = 0)) &&
  ([(4, U, 8), (16, V, 4), (15, S, 4)].all fun x => r32 (sec m x.1) 8 = x.2.2 && rngK (sec m x.1) (sec m 5) x.2.1) &&
  ((fmtK r :: ((List.range (h 12 + h 13)).filter fun i => h 12 ≤ i ∨ s (240 * i + 16) = 0).map f).all fun f => (f.X ≤ 8 ∧ f.LN ≤ 24 ∧ f.nU ≤ 256 ∧ f.mf ≤ 65536) && f.lv.all fun q => q.lk ≤ 30 && rngL q.fb q.nco q.t q.gq q.gf) &&
  ((List.range (h 12)).all fun i => let u := fun j => s (240 * i + 4 * j); ([0, 1, 2].map u = [1818322291, 1, 4] ∧ u 5 ≤ 6 ∧ ws (sec m 0) (240 * i + 32) 2 = ws m 64 2) &&
    if u 4 = 0 then [u 3, u 6] = [2 ^ ((f i).gg + 3), 130] && (List.range 48).all fun j => j / 8 < u 5 ∧ j % 8 < 6 ∨ u (12 + j) = 0 else -- small seals: option word 3 or 7, the last level seeded
    (u 3 = 2 ^ (u 3).log2 ∧ 128 ≤ u 3 ∧ u 3 ≤ 8192 ∧ 2 ≤ u 4 ∧ u 4 ≤ 6 ∧ 2 ≤ u 5 ∧ u 6 ≤ 4096 ∧ u 7 < 2 ^ 20 ∧ u 19 % 4 = 3 ∧ 0 < u (10 + 8 * u 5)) &&
      (List.range 48).all fun j => u (12 + j) ≤ if j / 8 < u 5 then [5, 65536, 600, 30, 26, 16, if j / 8 + 1 = u 5 then 64 else 0, if j = 7 then 7 else 0].getD (j % 8) 0 else 0) &&
  (List.range (h 13)).all fun i => let u := fun j => t (448 * i + 4 * j); let g := min (u 0) 6; let c := 2 ^ min (u 7 - 3) 32
    ([0, 1, 2, 3, 4, 5, 6, 10, 11].map u = [g, 3, 1, min (t 12) 1, 4, ((4 * p 0 + p 1 + 3 >>> g + 1) * 2 ^ g + c) / c, 1, g, 1] ∧ u 8 ≤ 9) && (List.range 72).all fun j => j / 8 < u 8 ∧ j % 8 < 7 ∨ u (12 + j) = 0
namespace FTwoLanes.OneAttackerJoin
open TowerProofs.BlakeCipher Rows SliceQuantum
variable {σ τ ρ : Type} (I : Im)
/-- the digest by calls: the lane section, if any, is hashed behind the digest of the slot program -/
def fdW : OP In Out D := let r := sec I.m 3; let p := fun (b : ByteArray) (k : D → OP In Out D) => treeP b 32 0 true b.size k
  let e := fun x : D => p (sec I.m 5) fun y => b3 false IV (ws "pq/proof/node/fmt-k".toUTF8 0 4 ++ ws I.m 64 2 ++ ws r 72 40 ++ ws r 0 8 ++ x.l ++ y.l)
  p (sec I.m 4) fun x => if (sec I.m 14).size = 0 then e x else p (ser [(SlotProgramsModel.q2 x.a x.b, 16), (SlotProgramsModel.q2 x.c x.d, 16)] ++ sec I.m 14) e
/-- setB for this digest and V's cid -/
def setW : Bool := let l := (fdW I).callT E []; let u := (cdP I 0).callT KeccakPerm.kL []; let y := (fdW I).run E
  (l.all fun c => c.1.ct.d ≠ 0x1B00000040#64 ∧ (c.1.ct.d.getLsbD 35 = false ∨ c.1.ct.c = 0) ∧ (low c.2).a ≠ 0) && asc ((l.map fun c => (low c.2).a.toNat <<< 64 + (low c.2).b.toNat).mergeSort Nat.ble) &&
  (u.all fun c => (c.1.getD 20 0).toNat / 2 ^ 32 % 2 ^ 8 = 0 ∨ 4 < (c.1.getD 20 0).toNat / 2 ^ 32 % 2 ^ 8) && asc ((u.map fun c => ky fun i => c.1.getD i 0).mergeSort Nat.ble) && asc ((u.map fun c => ky fun i => c.2.getD i 0).mergeSort Nat.ble) &&
  decide (l.length ≤ 2 ^ 32 ∧ u.length ≤ 2 ^ 32 ∧ (nlOf (shpLane I.m 0) (sec I.m 7)).NI ≤ 13 ∧ fdR I = (SlotProgramsModel.q2 y.a y.b, SlotProgramsModel.q2 y.c y.d))
variable (a : ListProofImage.Ad σ) (f : ℕ → AdF) (aL : AdL τ ρ) (row : ℕ → ℕ) (GC : List ℕ × List ℕ) (J : Option ReferenceVerifier.Lnx)
/-- THE TEST; the pin is its one parameter, all else is advice. J = none: no lane. -/
def okL (pin : D) : Bool := (hw I.m 56 = 1 && hdW I.m I.R I.K I.V I.S (fdR I) I.f0) && tasks [fun _ => okW I a f aL row GC pin, fun _ => J.elim (okR I a f) (okI I a f), fun _ => setW I, fun _ => I.disj]
end FTwoLanes.OneAttackerJoin
end TowerProofs.ByteImages

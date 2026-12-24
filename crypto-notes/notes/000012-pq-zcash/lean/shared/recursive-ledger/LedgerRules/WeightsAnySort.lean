import LedgerRules.OmTestHomomorphism
/-! omG with its sorting functions and its factoring of sums as parameters. -/
namespace CompiledCircuits.WeightIdentity
open CompiledCircuits.SignatureRow (R)
open CompiledCircuits.OmTransport TowerField
open HiddenChild (sl p2 RHO fams src mpos Sh srt)
variable {α : Type} [Ops α] (s1 : List (List Nat) → List (List Nat)) (s2 : List (List (List Nat)) → List (List (List Nat)))
def pjK (T : List (List Nat)) (m : Nat) := s1 (T.map (·.zipIdx.map fun x => if m.testBit x.2 then x.1 else 0))
def prtK (val : Nat → Nat → α) : Nat → List (List Nat) → List (α × α)
  | 0, _ => []
  | f + 1, T => let ev := fun T => fin T (prtK val f T); let act := (List.range 9).filter fun i => T.any (·[i]! ≠ 0); let var := act.filter fun i => 1 < (pjK s1 T (2 ^ i)).length
    let bits := fun (l : List Nat) => (l.map (2 ^ ·)).sum; let v := bits var
    if act.length ≤ 1 then [(sumF (T.map fun t => if t.sum = 0 then 1 else val act[0]! (t.sum - 1)), 1)] else
    let m := if v = 0 then bits (act.take (act.length / 2)) else if act ≠ var then v else ((List.range' 1 (v - 1)).reverse.find? fun q => q &&& v = q && (pjK s1 T q).length * (pjK s1 T (v - q)).length = T.length).getD 0
    if m ≠ 0 then [(ev (pjK s1 T m), ev (pjK s1 T (bits act - m)))] else
    let g := var.map fun i => let c := (pjK s1 T (2 ^ i)).map fun u => (pjK s1 (T.filter (·[i]! = u[i]!)) (511 - 2 ^ i), u); (s2 (c.map (·.1))).map fun k => ((c.filter (·.1 = k)).map (·.2), k)
    (g.foldl (fun b x => if x.length < b.length then x else b) g[0]!).map fun x => (ev x.1, ev x.2)
def omK (P : (Nat → Nat → α) → List (List Nat) → List (α × α)) (S : Sh) (c1 nx iv h y0 k u0 p0 p6 p7 c : α) (th el et Q El zl z2 e5 ll lh T a8 a4 ey fl fh : List α) : α :=
  let c2 : α := c1 * c1; let h1 : α := h + 1; let La := tens et el; let TE := (fams S).flatten; let zh := tens e5 z2; let xl := mat (pw2 1 zl)
  let ks := ((TE.filter (0 ≤ ·.w)).map fun e => (e.ka, e.co)).eraseDups; let tb := [[c1, c2, 0, nx, iv, u0 + 1, u0], Q, La ++ El, ks.map fun e => kv e th[e.1 / 3]!, T, lh, ll, zl ++ [xl], zh ++ [p0 + 1, p0]]
  let pr := fun T => P (fun s i => if i < 256 then tb[s]![i]! else pw2 8 (R 8 fun j => nb (i.testBit j) * zh[j]!)) T; let dp := fun n (p : List (α × α)) => dt p.unzip.1 p.unzip.2 0 n; let ev := fun T => fin (s1 T) (pr T)
  let at' := fun (w : Nat) => [w / 16 + 1, w / 4 % 4 + 1, w % 4 + 1]; let lw := R 21 fun l => ev (R 15 fun a => [0, 0, 17 + a, 0] ++ at' (src a l) ++ [0, 0]); let cl := mats (R 5 fun x => sumF (R 5 fun y => lw.getD (x + 5 * y) 0))
  let fam := fun wd => (fams S).flatMap fun f => let T := f.filter fun e => 0 ≤ e.w ∧ (e.vw = 0 && e.j = 255) = wd; if T.isEmpty then [] else pr (T.map fun e =>
    [if e.t < 2 then e.t + 1 else if e.rf = 0 then 0 else 3 + e.rf, e.q + 1, e.lam + 1, ks.idxOf (e.ka, e.co) + 1] ++ at' e.w.toNat ++ if wd then [0, 0] else if e.vw = 1 then [e.j % 8 + 1, e.j / 8 + 1] else [9, 257 + e.j])
  let om := ml h1 (dp 0 (fam false ++ [(dp 0 (fam true), xl * pw2 8 zh)])) (c * tab0 c ey fl fh (R 25 fun l => lw.getD l 0 + cl[(l + 4) % 5]!) cl zl zh)
  -- bit rows: adders of the tag's call, borrows
  let aq : α := c1 + 1; let aP : α := c2 + 1; let L0 := R 8 fun j => dt a8 (zl.drop j); let L1 := R 8 fun j => dt (a8.drop (8 - j)) zl; let H := R 4 fun j => dt a4 (z2.rotateLeft j)
  let e0 := a8[0]! * a4[0]!; let tp := e0 * zl[7]! * z2[3]!; let c0 := L0[0]! * H[0]!; let cS := dt [L0[7]!, L1[7]!] [H[3]!, H[0]!] tp
  let cq := R 32 fun j => let i := (j + 31) % 32; dt [L0[j % 8]!, L1[j % 8]!, aq * L0[i % 8]!, aq * L1[i % 8]!, aq * e0 * zl[i % 8]!] [H[j / 8]!, H[(j / 8 + 1) % 4]!, H[i / 8]!, H[(i / 8 + 1) % 4]!, z2[i / 8]!]
  let w0 := u0 * p0; let s1 := y0 + p6; let kk := k * p7; let eh : α := u0 + p0 + 1; let g0 : α := eh * (s1 + 1); let g1 := ml s1 (u0 + p0) (w0 + p0); let cg := [g0, g1, g0 + eh, g1 + u0 + p0]
  let T1 := R 8 fun j => dt (sl Q j (7 - j)) (T.drop 18); let T0 := R 8 fun j => ml Q[7]! T[25 - j]! T1[j]!
  let ch := R 2 fun d => dt et (R 4 fun e =>
    let y := R 5 fun s => dp e ((List.range (8 - min e 1)).filterMap fun D => if s = 4 ∨ D ≠ 0 ∨ s < e + d then let g := if d = 1 then [0, 16, 24, 40, 48] else [0, 12, 19, 31, 38]
      some ((if s = 4 then Q else if e = 0 then T0 else T1)[D]!, cq[(g[4]! * D + g[e + d]! + 64 - g[s % 4]!) % 32]!) else none)
    dt [cg[(1 + 2 * d) * (e / 2) % 4]!, cg[(1 + 2 * d) * (e / 2 + 3) % 4]!] [dt [y[0]!, y[1]!, y[4]!] [lh[0]!, lh[1]!, T[17]! * lh[2]!], dt (sl y 2 2) (lh.drop 2)])
  let ek : α := k + p7 + 1; let g := g0 * ek; let q7 := Q[7]! * T[25]!; let lo := dt (et.take 2) lh; let hi := dt (et.drop 2) (lh.drop 2); let ss := g * dt [T1[0]!, q7] [lo + hi, lo]
  let we := fun i => ev [[6 + i % 2, i / 32 + 1, i / 2 % 16 + 1, 0, 0, 0, 0, 0, 0]]; let wp := fun i => ev [[0, 0, 0, 0] ++ at' (240 + i / 2) ++ [0, 9 + i % 2]]
  let pp := dp 0 ((g * T1[0]!, dt [et[1]!, et[3]!] [lh[0]!, lh[2]!]) :: (dt [ek + kk, kk] [g0, g0 + eh], dt [T1[0]! * et[2]!, dt (Q.take 7) (T.drop 17) * et[0]!] [lh[1]!, lh[3]!]) ::
    (R 7 fun j => [(we (mpos j) + we (232 + j), wp (88 + mpos j)), (we (mpos j), wp (328 + j))]).flatten)
  let e2 : α := (s1 + 1) * ek; let ZE := c0 * eh * e2; let ZS := dt [e2 * eh, tp] [cS, dt [e2, dt el.tail ll] [u0 + w0, p0 + w0]]
  ml h (dt [p7 + kk, k + kk, c0, cS, cq[0]!] [ch[0]!, ch[1]!, ss + pp, dt [aq + c2, aP] [ss, pp], dt (R 2 fun i => sumF (R (4 - i) fun j => we (232 + i + 2 * j))) [wp 62, wp 63]]
    (dt [q7 * hi, Q[7]! * T[15]! * ZE] [ml (c1 + c2) ZS ZE, dt [c1, aP] [dt (et.drop 2) [lh[1]!, lh[0]!], dt (et.drop 2) [lh[0]!, lh[2]!]]])) om
theorem prts_eq (v : Nat → Nat → α) : ∀ f, prts v f = prtK srt srt v f
  | 0 => rfl
  | f + 1 => funext fun T => by rw [prts, prtK, prts_eq v f]; rfl
theorem omG_eq : omG (α := α) = omK srt fun v T => prts v 20 (srt T) := rfl
theorem omK_hom {β} [Ops β] {φ : α → β} (h : Hom φ) {P P'} (p : ∀ v T, (P v T).map (Prod.map φ φ) = P' (fun s i => φ (v s i)) T) (S c1 nx iv x y0 k u0 p0 p6 p7 c th el et Q El zl z2 e5 ll lh T a8 a4 ey fl fh) : φ (omK s1 P S c1 nx iv x y0 k u0 p0 p6 p7 c th el et Q El zl z2 e5 ll lh T a8 a4 ey fl fh) =
    omK s1 P' S (φ c1) (φ nx) (φ iv) (φ x) (φ y0) (φ k) (φ u0) (φ p0) (φ p6) (φ p7) (φ c) (th.map φ) (el.map φ) (et.map φ) (Q.map φ) (El.map φ) (zl.map φ) (z2.map φ) (e5.map φ) (ll.map φ) (lh.map φ) (T.map φ) (a8.map φ) (a4.map φ) (ey.map φ) (fl.map φ) (fh.map φ) := by
  simp (config := { maxSteps := 4000000 }) only [omK, h.ml, h.mul, h.dt, h.ad, h.o, h.i, h.g1, Hom.g2, h.gD, h.sumF, h.tens, h.pw2, h.nb, h.kv, h.fin, p, h.tab0, h.mat, h.mats, Hom.u1, Hom.u2, mR, mrot, sl, List.map_cons, List.map_nil, List.map_append, List.map_drop, List.map_take,
    List.map_tail, List.map_flatMap, List.map_flatten, List.map_filterMap, List.map_map, Function.comp_def, Prod.map_apply, apply_ite φ, apply_ite (List.map φ), apply_ite (List.map (Prod.map φ φ)), apply_ite (Option.map (Prod.map φ φ)), Option.map_some, Option.map_none]
/-- terms over the entries of the tables -/
inductive Tm | v (s i : Nat) | o | i | ad (a b : Tm) | ml (a b : Tm) | y (a : Tm) | sk (c : K) (a : Tm)
instance : Ops Tm := ⟨.ad, fun a b c _ => (a.zip b).foldr (fun p s => .ad (.ml p.1 p.2) s) c, id, .y, id, .sk, .o, .i, .o⟩
/-- the sums that omK asks P to factor -/
def asked (S : Sh) : List (List (List Nat)) := let z := (List.replicate · []); (@omK _ ⟨(· ++ ·), fun a b c _ => a.flatten ++ b.flatten ++ c, id, id, id, fun _ a => a, [], [], []⟩ srt (fun _ T => [([T], [])]) S
  [] [] [] [] [] [] [] [] [] [] [] (z 3) (z 4) (z 4) (z 8) (z 16) (z 8) (z 4) (z 2) (z 4) (z 4) (z 32) (z 8) (z 4) (z 5) (z 8) (z 8)).eraseDups
def factored (S : Sh) : List (List (List Nat) × List (Tm × Tm)) := (asked S).map fun T => (T, prts Tm.v 20 (srt T))
end CompiledCircuits.WeightIdentity

import LedgerRules.OmTestHomomorphism
import Lean
/-! The test omOk does not read the chain id. -/
namespace CompiledCircuits.OmTransport
open TowerField SignatureRow
open HiddenChild (sl p2 RHO pj srt fams src mpos Sh pinned)
variable {α : Type} [Ops α]
def omH (X : List (Nat × Nat)) (Y : Bool → (List HiddenChild.Te → List (α × α)) → List (α × α)) (c1 nx iv h y0 k u0 p0 p6 p7 c : α) (th el et Q El zl z2 e5 ll lh T a8 a4 ey fl fh : List α) : α :=
  let c2 : α := c1 * c1; let h1 : α := h + 1; let La := tens et el; let zh := tens e5 z2; let xl := mat (pw2 1 zl)
  let ks := X.eraseDups; let tb := [[c1, c2, 0, nx, iv, u0 + 1, u0], Q, La ++ El, ks.map fun e => kv e th[e.1 / 3]!, T, lh, ll, zl ++ [xl], zh ++ [p0 + 1, p0]]
  let pr := fun T => prts (fun s i => if i < 256 then tb[s]![i]! else pw2 8 (R 8 fun j => nb (i.testBit j) * zh[j]!)) 20 (srt T); let dp := fun n (p : List (α × α)) => dt p.unzip.1 p.unzip.2 0 n; let ev := fun T => fin (srt T) (pr T)
  let at' := fun (w : Nat) => [w / 16 + 1, w / 4 % 4 + 1, w % 4 + 1]; let lw := R 21 fun l => ev (R 15 fun a => [0, 0, 17 + a, 0] ++ at' (src a l) ++ [0, 0]); let cl := mats (R 5 fun x => sumF (R 5 fun y => lw.getD (x + 5 * y) 0))
  let fam := fun wd => Y wd fun T => if T.isEmpty then [] else pr (T.map fun e =>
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
theorem omG_eq (S : Sh) : omG (α := α) S = omH (((fams S).flatten.filter (0 ≤ ·.w)).map fun e => (e.ka, e.co)) fun wd G => (fams S).flatMap fun f => G (f.filter fun e => 0 ≤ e.w ∧ (e.vw = 0 && e.j = 255) = wd) := rfl
theorem omG_congr {S S' : Sh} (h : (fams S).map (·.filter (0 ≤ ·.w)) = (fams S').map (·.filter (0 ≤ ·.w))) : omG (α := α) S = omG S' := by
  have k : ∀ (S : Sh) wd (G : _ → List (α × α)), ((fams S).flatMap fun f => G (f.filter fun e => 0 ≤ e.w ∧ (e.vw = 0 && e.j = 255) = wd)) = ((fams S).map (·.filter (0 ≤ ·.w))).flatMap fun f => G (f.filter fun e => (e.vw = 0 && e.j = 255) = wd) := fun S wd G => by
    simp only [List.flatMap_map, List.filter_filter, Bool.decide_and, Bool.and_comm]
  simp only [omG_eq, k, List.filter_flatten, h]
local elab "krfl'" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (_, a, _) := (← Lean.instantiateMVars (← g.getType)).eq? | failure
  g.assign (← Lean.Meta.mkEqRefl a)
theorem pos_eq (a b c d) : (fams (pinned [a, b, c, d])).map (·.filter (0 ≤ ·.w)) = (fams (pinned [0, 0, 0, 0])).map (·.filter (0 ≤ ·.w)) := by krfl'
end CompiledCircuits.OmTransport

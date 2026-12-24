import LedgerRules.SessionHeaderChecks
import LedgerRules.QuadSlotBytes
/-! Toy on real hashes (E = 4, lag 1): receipts 0, 1, 2; one bundle spends 0 and 1 with change 3; 3 is spent with change 4. -/
open LedgerRules LedgerRules.ChainCircuits LedgerRules.ReadSession
def P : Par := { C := 2, lgE := 2, L := 0, lag := 1, dI := 3, dH := 8, maxN := 3, room := 8 }
example : P.Ok := by constructor <;> first | (intro _; rfl) | decide
def o := opsQuad 1 ⟨5, 6, 7, 8⟩ ⟨1, 2, 3, 4⟩
def r (a b : Nat) : W4 := o.H 1 [⟨.ofNat a, .ofNat b, 0, 0⟩]
def k : Keys Nat := ⟨r 0, r 1, (· < 5), fun _ => [3, 4], fun c => (c.getLast?.map fun B => [0, 1, 2].filter (r 0 · ∈ B.lv)).getD [],
  fun h n a => a == [o.H 2 [h, r 0 n]], fun c n => (c.getLast?.map fun B => [o.H 2 [(B.hd o P).2.2, r 0 n]]).getD []⟩
def nf (n x : Nat) := (nfAt o P (r 1 n) x, nfAt o P (r 1 n) (x+1))
def blk (br t : Nat) : Bk := let x := P.x t
  let b (ps : List (W4 × W4)) (f : W4) : Body W4 × Nat × W4 := (⟨⟨2, [r 9 t], 0, 0, 0, 0, .z, []⟩, .ofNat x, ps, 0, f⟩, t, .z)
  let u (i : Nat) := (r (20 + br) (10*t+i), r (30 + br) (10*t+i))
  ⟨[b [u 0, u 1] (r (40 + br) t) :: match t, br with
    | 1, _ => [b [(r 0 0, r 7 0), u 2] (r 8 1)] | 5, _ => [b [(r 0 1, r 7 1), (r 0 2, r 7 2)] (r 8 5)]
    | 9, _ => [b [nf 0 x, nf 1 x] (r 0 3)] | 21, 0 => [b [nf 3 x, u 2] (r 0 4)] | _, _ => []], [], [r 50 t], r (60 + br) t⟩
def nc (D : List (Nat × List W4)) : Bool := let D := D.eraseDups; let v := D.map fun c => o.H c.1 c.2
  v.eraseDups.length == D.length && !v.contains .z
def main : IO Unit := do
  let c := (List.range 22).map (blk 0); let c' := c.take 21 ++ [blk 1 21, blk 1 22]
  let H := hQuad P false true 1 2 12
  let env (c : List Bk) (be : Bool) := envK o P true 1 2 0 k c be (1, 21); let srv := srvK o P true 1 2 0 k
  let sh (c : List Bk) (s : ReadSession.St Nat (Body W4) ReadSession.Ev) := s!"creds {creds s.F} marked {(List.range 5).filter (marked (env c false) s.F)} rows {(rows s.F).length} a {s.a} dc {s.dc} bad {s.bad} stop {s.stop}"
  let st := (vsK o P c).zipIdx.foldlM (fun s y => H.step o s y.2 y.1) H.init
  let z := session (env c false) (srv c) {}
  IO.println s!"true {sh c z}\nbeta {sh c (session (env c true) (srv c) {})}"
  IO.println s!"fit {c.all fun B => B.txs.all (decide <| ·.wf P) && B.lv.length ≤ 8} NC1 {nc (chainC1 o P c ++ z.F.flatMap (factC1 o P k))} NC2 {nc (chainC2 o P c ++ z.F.flatMap (factC2 o 1))}"
  let x := P.x 22; let ps : Ps W4 := [(true, r 1 2, 1), (true, r 1 4, 5)]
  let rs := feed o true 1 2 12 (fun j => getK z.F (2*j+2)) x ps
  if let .ok s := st then IO.println s!"run ok; fed rows pass {P.ok (H.chk (val o) (H.root o s) (.ofNat x) ps rs)}, equal build {(H.build o (vsK o P c) ps).map (·.map fun r => (r.ws, r.ns, r.bs)) == some (rs.map fun r => (r.ws, r.ns, r.bs))}, opens {opens o (H.root o s) x ((List.range x).reverse.map fun e => (chQuad o false (filesK o P c) e, topQuad o (sortW o (filesK o P c e))))}"
  IO.println s!"reorg {sh c' (session (env c' false) (srv c') z)}"
  -- a liar relabels true evidence of another note, and answers from the other branch
  let re (n : Nat) : ReadSession.Fact Nat (Body W4) ReadSession.Ev → ReadSession.Fact Nat (Body W4) ReadSession.Ev
    | .own _ t y x => .own n t y x | .row _ e x => .row n e x | .mem _ e x => .mem n e x | .cred _ t x => .cred n t x | f => f
  let liar : Srv Nat (Body W4) ReadSession.Ev := ⟨fun _ => false, fun τ q => match q with
    | .spend n e => if n = 2 then ((srv c).ans τ (.spend 0 e)).map (re 2) else [] | .file n e => ((srv c).ans τ (.file 2 e)).map (re n) | q => (srv c').ans τ q⟩
  let y := session (env c false) liar {}
  IO.println s!"liar {sh c y}\nthen true {sh c (session (env c false) (srv c) y)}"

import LedgerRules.Device
import LedgerRules.DefaultMemoExample
/-! The press on the toy KEM: an honest payment, and one bad request for each check, with the check on and off. -/
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.PS LedgerRules.Safe.Demo List
def tale (till : Nat) (cc : Bool := false) : Option (Plan Nat × List (Payee Nat)) := do
  let s := (← sendC {} ⟨[], [], -100, 10, 90, { coin := 2 }, 0, 77⟩ 3).1
  let r ← DefaultFormat.build kS.o kS.P box (.inr td) .ofNat (fun _ => true) (au 1) (vr 1) (kS.P.x s.ch.length)
    ⟨(DefaultFormat.found kS.o kS.P tE s.ch [] (au 1) (vr 1)).map fun g => ((0, g.j), g.nt), [(adB 5, 30, [7])], 0, 5, 42, { till }, 0, 78⟩ [20]
  pure (if cc then ({ r.1 with q.hd := r.1.q.hd.put (r.1.q.hd.As.map (· + 1)) }, r.2) else r)
def go (off : Nat) (till : Nat) (A := tE) (r := 1) (cc := (false, false)) (br : U := 0) (en := 0) (f : FReq Nat → FReq Nat := id) (g : List (Payee Nat) → List (Payee Nat) := id) :=
  (tale till cc.1).bind fun y => (pressK kS.o A 1 1 R0 (fun _ => true) (fun _ => true) [⟨{ kS.P with branch := kS.P.branch + br, off := (· == .slot off) }, r, cc.2, 16⟩]
    (g y.2) [] (cd 1) ((cd 1).tag kS.o 1 1 + en) none false (f ⟨y.1.q, [], none, false⟩) none).map (·.2)
-- honest: approved, and the first letters of the page titles in order
#guard (go 0 64).any fun ps => approvesK [mB.pg kS.o kS.P] none [] ps && !approvesK [] none [] ps && (DefaultFormat.cutAt [] (drawK kS.P id ps)).length == ps.length
#guard ((go 0 64).map fun ps => String.ofList ((DefaultFormat.cutAt [] (drawK kS.P id ps)).map fun l => .ofNat (l.headD 0))) == some "BKATKKFVDIL"
#guard (go 0 64 (cc := (true, true))).isSome      -- the tail is ignored by the memo check; own cc: Table.press
-- no switch: unknown branch, version not live, other layout
#guard (go 0 64 (br := 1)).isNone && (go 0 64 { tE with rows := [] }).isNone && (go 0 64 { tE with rows := [(kS.P.branch, [(.inr td, false)])] }).isNone
-- (check, refused when on, passes when off)
def bad : List (Nat × (Nat → Option (List (Pg Nat)))) := [(77, (go · 0)), (103, (go · 64 { tE with cap := 0 })), (78, (go · 64 (r := 0))), (69, (go · 64 (en := 1))),
  (75, (go · 64 (f := ({ · with op := [(1, [])] })))), (73, (go · 64 (f := fun F => { F with q.hd.lane := 9 })))]
#guard bad.all fun y => (y.2 0).isNone && (y.2 y.1).isSome
#guard (enrolK kS.o kS.P tE (fun s => (s, s)) 1 1 [] id (fun _ _ => true) (.inl 1)).isSome && (enrolK kS.o kS.P tE (fun s => (s, s)) 1 1 [] id (fun _ _ => true) (.inl 2)).isNone
/-! A lie for each page, against the user's test; split: the payee's output moved to the host's range. -/
namespace Lie
abbrev oo := kS.o
abbrev PP := kS.P
def VV : Vs Nat := .inr td
def s0 := (sendC {} ⟨[], [], -100, 10, 90, { coin := 2 }, 0, 77⟩ 3).map (·.1)
def tale (z tx : Nat) : Option (Plan Nat × List (Payee Nat)) := do
  let s ← s0
  DefaultFormat.build oo PP box VV .ofNat (fun _ => true) (au 1) (vr 1) (PP.x s.ch.length)
    ⟨(DefaultFormat.found oo PP tE s.ch [] (au 1) (vr 1)).map fun g => ((0, g.j), g.nt), [(adB 5, 30, [tx])], 0, 5, 42, { till := 64 }, 0, z⟩ [20]
def pr (cc : Bool) (ys gs) (F : FReq Nat) (ln : Option Nat := none) (own := false) (x : Option Unit := none) :=
  pressK oo tE 1 1 R0 (fun _ => true) (fun _ => true) [⟨PP, 1, cc, 1⟩] ys gs (cd 1) ((cd 1).tag oo 1 1) ln own F x
def split (z : Nat) : Option (FReq Nat × List (Payee Nat) × List (Payee Nat × Nat) × List (Cell Nat)) := do
  let (p, ys) ← tale z 7
  let c0 ← p.q.cells.head?
  guard (c0.acts.all (fun a => !a.sp && (a.nt.v == 30 || a.nt.v == 0)) && c0.acts.any (·.nt.v == 30))
  let tb (n : Note Nat) : Sh := if n.v == 30 then [(1, 30, 0)] else []
  let cells := p.q.cells.map (·.wrap oo PP tb []); let n := cells.length
  let lks := cells.zipIdx.map fun c => if c.2 = 0 then c.1.link oo PP (au 3) 0 1 else c.1.link oo PP (au 1) 1 (.ofNat n)
  let q := { p.q with cells, hd.As := lks.map (·.cell (val oo) PP) }
  let j := (← td.s.mine oo PP (au 1) (vr 1) p.q.hd).1
  let m ← VV.memo oo PP (vr 1) j 42 (fun i k => i + 9 * k + 5) (ys.filter (·.own)) q
  let y ← ys.find? (!·.own); let c ← cells.head?; let a ← c.acts.zipIdx.find? (·.1.nt.v == 30)
  let ovk := td.s.key oo (vr 3) 1 0
  let e := VV.entry oo ovk q.hd y a.1.nt a.2
  let own ← (q.outsAt PP).findSome? fun x => ((ys.filter (·.own)).find? (td.s.fits oo x.1)).map (VV.entry oo (td.s.key oo (vr 1) 1 0) q.hd · x.1 x.2)
  let hd := { q.hd with memo := m.take 3 ++ e ++ own ++ VV.filler (· + 3) }
  pure (⟨{ q with hd, lo := 1, cells := cells.tail, conds := [⟨0, a.2, ← lks.head?, c.as oo PP (au 3), a.1.nt, a.1.th⟩] }, p.opens tb [], none, false⟩,
    ys.filter (·.own), [(y, oo.H DomainTagNumber.sm [ovk, td.lab oo hd, td.s.fp oo y.a, a.1.nt.cm oo, oo.num a.2])], cells)
def sp := (List.range 200).findSome? split
def M0 : Means Nat := { src := au 1, pay := [((mB.pg oo PP).1, 30, [7])], cells := 3, cap := 5, out := 0, tip := 0, till := 64, last := 0, lane := 0 }
def solo (tx : Nat) (ln : Option Nat := none) (own := false) (lane := 0) := (tale 78 tx).bind fun y =>
  (pr false y.2 [] ⟨{ y.1.q with hd.lane := lane }, [], none, false⟩ ln own (if lane = 0 then none else some ())).map (·.2)
#guard (solo 7).any (consents M0)
-- B, A (payee, value), T, F, V (part, section), D, L: signed by the device, refused by the user
#guard [{ M0 with src := 9 }, { M0 with pay := [] }, { M0 with pay := [(1, 30, [7])] }, { M0 with pay := M0.pay.map fun y => (y.1, 29, y.2.2) }, { M0 with cap := 4 }, { M0 with out := 1 },
  { M0 with cells := 1 }, { M0 with lane := 1 }, { M0 with tip := -1 }, { M0 with till := 63 }, { M0 with keys := [-1] }].all fun M => (solo 7).any (!consents M ·)
#guard (solo 666).any (!consents M0 ·) && (solo 7 (lane := 1)).any fun ps => !consents M0 ps && consents { M0 with lane := 1 } ps
#guard [(none, true), (some 1, false)].all (fun k => (solo 7 k.1 k.2 1).any fun ps => !consents { M0 with lane := 1 } ps && consents { M0 with lane := 1, keys := laneKeys k.1 k.2 } ps) &&
  (solo 7 (some 200) false 1).isNone
-- H and I: refused as a plain payment; passes only if both are meant
def hd : Pg Nat := .inf .held (mB.pg oo PP).1 [30]
#guard sp.any fun y => (pr false y.2.1 y.2.2.1 y.1).any fun r => !consents M0 r.2 && !consents { M0 with rest := 9, seat := 1 } r.2 && !consents { M0 with seat := 1, parts := [hd] } r.2 &&
  !consents { M0 with rest := 9, parts := [hd] } r.2 && consents { M0 with rest := 9, seat := 1, parts := [hd] } r.2 && !consents { M0 with rest := 9, seat := 1, parts := [hd], lane := 1 } r.2
#guard (showK oo PP tE 1 2 (cd 2) ((cd 2).tag oo 1 2) mB.j).any fun y => y.2.head? == some (banner oo 1 2 (cd 2))
#guard tabOk [⟨PP, 2, false, 2⟩, ⟨{ PP with branch := 9 }, 2, false, 16⟩] && !tabOk [⟨PP, 2, false, 16⟩, ⟨{ PP with branch := 9 }, 2, false, 2⟩] && !tabOk [⟨PP, 2, false, 2⟩, ⟨PP, 2, false, 2⟩]
end Lie

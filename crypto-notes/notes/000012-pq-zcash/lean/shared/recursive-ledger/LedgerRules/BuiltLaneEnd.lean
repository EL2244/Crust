import LedgerRules.NodeChains
import LedgerRules.BuiltLaneNode
/-! The end of the chain with the built lane: Fresh is discharged. No probability. -/
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe List LedgerRules.ChainCircuits.TransparentLane
variable {c : Cfg} (d : AdTop) (n : c.ts = 1) (s : c.ok = true)
/-- true units X of W, the V ones with tables decoded from D: for all honest holdings and runs no event on words, or a break of TurboSHAKE128 or BLAKE3 -/
def FinSeal (D : Lg) (ch : List (Blk W4 × List (Mt W4))) (W : List (Bool × Asg)) : Prop := let I := c.instQ n c.chid QuadByteHash.p12; let N := slot (fitInst n s c.chid QuadByteHash.p12) s
  let M := Fam.const c.Au N (c.ok_P s); let J := c.P.x ch.length + 2
  ∃ tb : Asg → ℕ → ℕ → UInt64, ∃ X ⊆ W, (∀ w, (true, w) ∈ X → c.DecC D (ev w (d.gh.2.var 247)) (tb w)) ∧ let un := .inr ∘ unit2 c.P c.Au d.L' (unitP c.cut d.L fun w => (c.tab QuadByteHash.p12 (fun i => ev w (d.gh.2.var i)) (tb w)).rows)
    (∀ w ∈ X, ∃ y, UOk I c.P c.Hs c.Au c.G true y (un w) (sigs d.gs w.2)) ∧ ∃ B ⊆ liftB I c.P c.Hs ch, B.length ≤ (c.lgE + 4) * cellsN ch ∧ ∀ B' (hon : Hon W4), B ⊆ B' → Tg B' → hon.Ok c.d M → Brk ch true N un (rowsQ I.o c.d 1) c.nt c.chid QuadByteHash.p12 (lanes c.chid) (B' ++ hon.calls c.d M J) X
      (hon.Safe I.o c.P c.Hs c.d (fun y => ∃ w ∈ X, ∃ σ ∈ sigs d.gs w.2, c.Ver σ y) J ch)
variable {d n s} in
theorem EndD.fin {D ch W} (r : c.r ≠ 0) (f : Fresh ch) : EndD d n s D ch W → FinSeal d n s D ch W := fun ⟨tb, _, a, b, B, e, l, _, g⟩ =>
  have ⟨X, u, o, v⟩ := g r; ⟨tb, X, fun _ m => a (u m), fun w m => b w (u m), o, B, e, l, fun B' hon x y z => v B' hon x y (fun _ => f) z⟩
/-- for all screens Sh and further lane calls Bx: LaneSafe and FinSeal, or a break of SHA-256 -/
theorem end_lane {E ln ls ch D W} {q : TransparentLane.Cf W4 E} {z} (r : c.r ≠ 0) (g : LaneTies q (shaH ln)) : let o := (c.instQ n c.chid QuadByteHash.p12).o; LaneRun o c.P (laneBuilt o q) ls ch z → EndD d n s D ch W →
    ∀ Sh Bx, Sm Bx → let BL := laneB o q Sh Bx (lblks o c.P ls ch)
      OrBreak shaW (shaIn ln) (shaH ln) (zero o) (BL.map toW) ([] : List Unit) (fun _ => []) (LaneSafe o c.P q (q.lim BL) Sh ls ch z ∧ FinSeal d n s D ch W) :=
  fun l e Sh _ b => (lane_break g (c.ok_P s).on Sh b l).imp fun k => ⟨k.2, e.fin r k.1⟩
#print axioms end_lane
end CompiledCircuits.Cfg

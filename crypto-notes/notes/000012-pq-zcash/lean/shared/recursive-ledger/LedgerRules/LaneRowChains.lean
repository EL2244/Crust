import LedgerRules.LaneEnrolReader
/-! Caps, and the row chains G1 (mints) and G0 (open outputs, spent ids). A wrapper: all that is proved of laneBuilt carries over by rows_run. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.TransparentLane
open _root_.Lane
/-- inner bytes: the wire, then the clear memos (one for each section whose memo word is not 0, by place) -/
def wireM := wireC.prod (Codec.list 4 (Codec.list 2 .byte))
def memoW (H : Nat → List W4 → W4) (m : Bytes) : Nat := (H 256 (toWords m)).toNat
def wordM (H : Nat → List W4 → W4) (lb : Bytes) : W4 := match wireM.parse lb with
  | some (b, m) => H 228 [H 229 (toWords (wireM.enc ({ b with cnt := 0, st := 0 }, m))), H 230 [.ofNat b.cnt], .ofNat b.st] | none => .z
def place (p : List (Bool × Nat)) : Nat := (p.foldl (fun a b => 2 * a + b.1.toNat) 0) * 2 ^ (7 - p.length)
/-- the cap rule; due = count of the coinbase's outputs to fixed payees; size = inner bytes -/
def capB (v0 : Nat) (b : Wire Bytes) (due size : Nat) : Bool :=
  let xs := b.tied.filterMap id ++ b.free; let ms := (xs.flatMap (·.outs) ++ b.cb.drop due).filter (·.kind != 0)
  let ev := ((xs.flatMap (·.ins)).flatMap (·.tris.map (·.ev.length))).sum
  let os := (xs.flatMap (·.outs) ++ b.cb.drop due).filter (·.kind == 0)
  os.length ≤ 512 && (xs.flatMap (·.outs) ++ (b.cb.drop due).dropLast).all (v0 ≤ ·.v) && ms.length ≤ 512 && ms.all (v0 ≤ ·.v) && ev ≤ 2000000 && (size - ev - 53 * due) / 64 + ev / 256 + 16 * ms.length ≤ 40000
/-- listed kinds (1 to kinds y, never falling), memos, and the one form of a witness, on the model's wire (witnesses inline). -/
def decB (H : Nat → List W4 → W4) (kinds : Nat → Nat) (lb : Bytes) : Option (Wire Bytes) := ((wireM.parse lb).filter fun (b, mm) =>
  let xs := b.tied.filterMap id ++ b.free
  (xs.flatMap (·.outs) ++ b.cb).all (·.kind ≤ kinds b.y) && mm.map (memoW H) == (xs.map (·.memo)).filter (· != 0) && mm.all (!·.isEmpty) &&
    (xs.flatMap (·.ins)).all fun i => i.leaf.th ≤ 100 && i.path.length ≤ 4 && rising (i.tris.map (place ·.path))).map (·.1)
variable {W E : Type} [DecidableEq W] (o : Ops W) (c : Cf W E)
def rows (y : LBlk W) : List (Nat × Out Nat) := ((reads c).secs y).flatMap (idsX c)
def rows1 (y : LBlk W) := (rows c y).filter (·.2.kind != 0)
def rows0 (y : LBlk W) := (rows c y).filter (·.2.kind == 0) ++ ((reads c).ins y).map (·, (⟨0, 0, 0, 0⟩ : Out Nat))   -- value 0 marks a spend
def gNext (g n : Nat) (l : List (Nat × Out Nat)) : Option Nat := (c.P.h tL (l.flatMap fun m => [m.2.kind, m.2.d, m.2.w % 2 ^ 24])).bind fun a =>
  (c.P.h tL (l.flatMap fun m => [m.2.w / 2 ^ 24, m.2.v, m.1])).bind fun b => c.P.h 20 [g, n, a, b]
/-- cut: inner bytes and the last two words; j joins them to the inner header word -/
def laneG (cut : Bytes → Bytes × Nat × Nat) (j : W → Nat × Nat → W) (cap : Wire E → Nat → Nat → Bool) : LaneB W :=
  { S := (laneBuilt o c).S × Nat × Nat, Un := (laneBuilt o c).S × Nat × Nat, init := ((laneBuilt o c).init, 0, 0), word := fun lb => j (c.word (cut lb).1) (cut lb).2
    mark := id, undo := fun _ u => u
    block := fun s n lb hs ms => (block o c s.1 n (cut lb).1 hs ms).bind fun t =>
      if (gNext c s.2.1 n (rows1 c ((cut lb).1, hs, ms)) = some (cut lb).2.1 ∧ gNext c s.2.2 n (rows0 c ((cut lb).1, hs, ms)) = some (cut lb).2.2) ∧
        (c.dec (cut lb).1).all (fun b => cap b (c.P.must b.y).length (cut lb).1.length) then .ok (t, (cut lb).2)
      else .error (.slot 9) }
def gOf : List (List (Nat × Out Nat)) → Option Nat
  | [] => some 0 | l :: r => (gOf r).bind (gNext c · r.length l)
variable {o c}
theorem rows_run {cut j cap ch s} (h : (laneG o c cut j cap).Run ch s) : let ch' := ch.map fun y => ((cut y.1).1, y.2)
    (laneBuilt o c).Run ch' s.1 ∧ gOf c (ch'.map (rows1 c)) = some s.2.1 ∧ gOf c (ch'.map (rows0 c)) = some s.2.2 := by
  induction h with
  | nil => exact ⟨.nil, rfl, rfl⟩
  | @cons ch s y s' _ a ih =>
    simp only [laneG, Except.bind] at a
    split at a; · cases a
    split at a <;> cases a
    exact ⟨.cons ih.1 (by rw [List.length_map]; exact ‹block o c _ _ _ _ _ = _›), by simp only [List.map_cons, gOf, ih.2, List.length_map, Option.bind_some]; exact (‹(_ ∧ _) ∧ _›).1⟩
/-- A server cannot drop, add or change a row of any block under the G of the tip. -/
theorem g_binds (N : NoCol c.P) {a b : List (List (Nat × Out Nat))} {g} (e : a.length = b.length) (h : gOf c a = some g) (h' : gOf c b = some g) : a = b := by
  induction a generalizing b g with
  | nil => exact (List.eq_nil_of_length_eq_zero e.symm).symm
  | cons l r ih =>
    obtain _ | ⟨l', r'⟩ := b; · cases e
    simp only [gOf, gNext, Option.bind_eq_some_iff] at h h'
    obtain ⟨g1, h1, x, h2, z, h3, h4⟩ := h; obtain ⟨g2, k1, x', k2, z', k3, k4⟩ := h'
    have := (N.h h4 k4).2; simp at this; obtain ⟨rfl, _, rfl, rfl⟩ := this
    rw [ih (by simpa using e) h1 k1]; congr 1
    have p := (N.h h2 k2).2; have q := (N.h h3 k3).2
    clear h2 k2 h3 k3 e
    induction l generalizing l' with
    | nil => cases l' <;> simp_all
    | cons m l ih2 =>
      obtain _ | ⟨m', l'⟩ := l'; · cases p
      obtain ⟨_, _, _, _, _⟩ := m; obtain ⟨_, _, _, _, _⟩ := m'
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at p q
      rw [ih2 _ p.2.2.2 q.2.2.2]; simp only [List.cons.injEq, Prod.mk.injEq, Out.mk.injEq, and_true]; omega
/-- the message that lane keys sign, from the txid m that pressL gives (no bundle: the digest); lam = leaf word -/
def laneMsg (c : Cf W E) (y : Nat) (x : Sec E) (m : W) (vbal : Int) (lam : Nat) : Option Nat :=
  (x.dig c).bind fun _ => (x.ctx c y m).bind fun _ => (hMu c.P (x.tx c y m vbal 0).eff).bind fun mu => c.P.h tMsg [mu, lam]
#print axioms rows_run
#print axioms g_binds
end LedgerRules.ChainCircuits.TransparentLane

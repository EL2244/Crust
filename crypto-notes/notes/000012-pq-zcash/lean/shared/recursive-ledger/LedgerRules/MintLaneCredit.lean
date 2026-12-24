import LedgerRules.StaticMemoBytesEnd
import LedgerRules.StaticWalletStream
import LedgerRules.LaneMintRows
/-! Mints on the mint lane: what its press marks as own is credited from keys and the lane's rows. -/
namespace LedgerRules.ChainCircuits.PS
open List TransparentLane
/-- The test that the lane's press takes: own, at kind 1 only (the host holds vr) -/
def ownRow (o : Ops W4) (P : Par) (X : PS W4) (au vr : W4) (m : Nat × Nat × W4 × U) : Bool := m.1 / 2 ^ 96 == 1 && (X.minted o P au vr m).isSome
/-- output q has a row among rs, and the mint of EACH such row is the account's note and meets Cr -/
def Minted (o : Ops W4) (P : Par) (X : PS W4) (au vr : W4) (rs : List (Nat × Nat × W4 × U)) (q : Lane.Out Nat) (Cr : Note W4 → Prop) : Prop :=
  let row (i : Nat) : Nat × Nat × W4 × U := (q.d + 2 ^ 96 * q.kind, i, .ofNat q.w, .ofNat q.v)
  (∃ i, row i ∈ rs) ∧ ∀ i, row i ∈ rs → (X.mint o P au vr (row i)).nt.cm o = mintCm o (row i).2 ∧ Cr (X.mint o P au vr (row i)).nt
theorem marked_found {net Xs ch rows} {o : Ops W4} {P : Par} {Hs : Hist} {c : Cf W4 Bytes} {X : PS W4} {au vr : W4} {a : Arch W4 (Hs.S W4)} (on : ∀ c, P.off c = false) (off : c.off = 0)
    (dn : c.dn = W4.ofNat) {s n lb hs ms s' x l} {q : Lane.Out Nat} (h : (laneNet net o c).block s n lb hs ms = .ok s') (hx : x ∈ (TransparentLane.reads c).secs ((cutG lb).1, hs, ms))
    (hq : q ∈ TransparentLane.marks (ownRow o P X au vr) x.1.2.2) (mx : X ∈ Xs) (r : mintRows c lb hs ⊆ rows) (ml : l ∈ a.leaves)
    (f : ms.map (mintCm o) ⊆ l) : q.kind = 1 ∧ Minted o P X au vr (mintRows c lb hs) q (Has o P Hs Xs a ch rows au vr) := by
  obtain ⟨hq, t⟩ := mem_filter.1 hq
  simp only [ownRow, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Option.isSome_iff_exists, minted_iff on] at t
  obtain ⟨k, u, _, rfl, t⟩ := t
  refine ⟨by omega, out_row off h hx hq k, fun i m => ?_⟩
  let g := X.mint o P au vr (q.d + 2 ^ 96 * q.kind, i, .ofNat q.w, .ofNat q.v)
  have t : kOf (val o) g.nt.rcm g.nt.pk = .ofNat q.w := t
  refine ⟨congrArg (cmOf (val o) · g.nt.psi g.nt.v) t, ?_⟩
  have lf : g.nt.cm o ∈ l := f (by rw [Note.cm, t, ← rows_ms off dn h]; exact mem_map.2 ⟨_, mem_map_of_mem m, rfl⟩)
  cases e : a.live o P Hs ((pakV o au vr g.j).mkk o P g.nt)
  · exact .inr ⟨g, mem_found.2 ⟨X, mx, .inr ⟨_, r m, (minted_iff on).2 ⟨rfl, t⟩⟩⟩, rfl, mem_flatten.2 ⟨l, ml, lf⟩, e⟩
  · refine .inl (mem_eraseDups.2 (mem_map_of_mem (a := g) (mem_filter.2 ⟨mem_found.2 ⟨X, mx, .inr ⟨_, r m, (minted_iff on).2 ⟨rfl, t⟩⟩⟩, ?_⟩)))
    simp only [accept, on, e, Bool.false_or, Bool.and_true, Bool.and_eq_true, beq_iff_eq, any_eq_true, contains_iff_mem]
    exact ⟨rfl, l, ml, lf⟩
/-- an output to a mint address that the device showed is a mint and is marked -/
theorem shown_marked {o : Ops W4} {P : Par} {X : PS W4} (on : ∀ c, P.off c = false) {d sd c en k} {x : Sec Bytes} {q : Lane.Out Nat}
    (h : X.shwM o P d sd c en k = some (q.kind, q.d, .ofNat q.w)) (m : q ∈ x.outs) :
    q ∈ TransparentLane.marks (ownRow o P X (c.avk o d sd) (c.view o sd)) x := by
  obtain ⟨g, h⟩ := Option.ite_none_right_eq_some.1 h
  simp only [Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq] at g h
  refine mem_filter.2 ⟨m, Bool.and_eq_true_iff.2 ⟨bne_iff_ne.2 (by omega), Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 (by dsimp only; omega),
    Option.isSome_iff_exists.2 ⟨_, (minted_iff on).2 ⟨rfl, ?_⟩⟩⟩⟩⟩
  rw [← h.1, ← h.2.1, Nat.mod_add_div]; exact h.2.2
/-- SHOWN, PAID, FOUND -/
theorem shown_found {net Xs ch rows} {o : Ops W4} {P : Par} {Hs : Hist} {c : Cf W4 Bytes} {X : PS W4} {a : Arch W4 (Hs.S W4)} (on : ∀ c, P.off c = false)
    (off : c.off = 0) (dn : c.dn = W4.ofNat) {s n lb hs ms s' x l d sd cd en k} {q : Lane.Out Nat}
    (h : (laneNet net o c).block s n lb hs ms = .ok s') (hx : x ∈ (TransparentLane.reads c).secs ((cutG lb).1, hs, ms)) (m : q ∈ x.1.2.2.outs)
    (sh : X.shwM o P d sd cd en k = some (q.kind, q.d, .ofNat q.w)) (mx : X ∈ Xs) (r : mintRows c lb hs ⊆ rows) (ml : l ∈ a.leaves) (f : ms.map (mintCm o) ⊆ l) :
    Minted o P X (cd.avk o d sd) (cd.view o sd) (mintRows c lb hs) q (Has o P Hs Xs a ch rows (cd.avk o d sd) (cd.view o sd)) :=
  (marked_found on off dn h hx (shown_marked on sh m) mx r ml f).2
/-- the stream's second test: the block's lane bytes parse and give the header's third word -/
def laneOk (net : Prim) (o : Ops W4) (c : Cf W4 Bytes) (lb : Bytes) (w : W4) : Bool := (wireM.parse (cutG lb).1).isSome && (laneNet net o c).word lb == w
def laneC (net : Prim) (lb : Bytes) : List HeaderBytes.Cl := (wireM.parse (cutG lb).1).toList.flatMap fun p =>
  let x := toWords (wireM.enc ({ p.1 with cnt := 0, st := 0 }, p.2)); let y := [net.H 229 x, net.H 230 [.ofNat p.1.cnt], .ofNat p.1.st]
  [(257, [net.H 228 y, .ofNat (cutG lb).2.1, .ofNat (cutG lb).2.2]), (228, y), (229, x)]
/-- One word, one list of rows, d included, or a clash of net.H on the lane calls -/
theorem lane_bind {net o k lb lb' w hs} {c : Cf W4 Bytes} (cw : c.word = wordM net.H) (cd : c.dec = decB net.H k) (a : laneOk net o c lb w = true)
    (b : laneOk net o c lb' w = true) : mintRows c lb hs = mintRows c lb' hs ∨
    ∃ x ∈ laneC net lb, ∃ y ∈ laneC net lb', x ≠ y ∧ net.H x.1 x.2 = net.H y.1 y.2 := HeaderBytes.or_clash (o := { o with H := net.H }) fun h => by
  simp only [laneOk, laneNet, laneG, cw, wordM, Bool.and_eq_true, Option.isSome_iff_exists, beq_iff_eq] at a b
  obtain ⟨⟨⟨u, m⟩, p⟩, a⟩ := a; obtain ⟨⟨⟨v, n⟩, q⟩, b⟩ := b
  simp only [laneC, p, q, Option.toList, flatMap_singleton] at a b h
  have ok {x u m} (p : wireM.parse x = some (u, m)) : wireM.ok ({ u with cnt := 0, st := 0 }, m) :=
    let ⟨⟨⟨a, b, c, d, e, _⟩, _⟩, g⟩ := (Codec.enc_parse _ p).1
    ⟨⟨⟨a, b, c, d, e, Codec.le_ok.2 (Nat.pow_pos (by decide)), Codec.le_ok.2 (Nat.pow_pos (by decide))⟩, rfl⟩, g⟩
  have e := HeaderBytes.words_inj (h.tl.tl.hd (cons.inj (h.tl.hd (cons.inj (h.hd (a.trans b.symm))).1)).1)
  have e := (wireM.enc_inj (r := []) (s := []) (ok p) (ok q) (by rw [e])).1
  obtain ⟨⟩ := u; obtain ⟨⟩ := v
  simp only [Prod.mk.injEq, Wire.mk.injEq] at e
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, _⟩, rfl⟩ := e
  simp only [mintRows, rows1, TransparentLane.rows, Reads.secs, TransparentLane.reads, readB, cd, decB, p, q, Option.filter]
  split <;> rfl
end LedgerRules.ChainCircuits.PS
#print axioms LedgerRules.ChainCircuits.PS.shown_found
#print axioms LedgerRules.ChainCircuits.PS.lane_bind

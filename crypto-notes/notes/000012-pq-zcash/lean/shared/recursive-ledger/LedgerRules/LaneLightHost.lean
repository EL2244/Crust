import LedgerRules.LaneMintRows
/-! A light host tests one block's rows, d included, on the header's third word. -/
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.TransparentLane
open _root_.Lane
variable {net : Prim} {o : Ops W4} {c : Cf W4 Bytes}
def cG (c : Cf W4 Bytes) (g n : Nat) (l : List (Nat × Out Nat)) : List (Cl Nat) := ask c.P tL (l.flatMap fun m => [m.2.kind, m.2.d, m.2.w % 2 ^ 24]) fun a =>
  ask c.P tL (l.flatMap fun m => [m.2.w / 2 ^ 24, m.2.v, m.1]) fun b => [(20, [g, n, a, b])]
/-- w, g: the server's opening of the header word; prev: G1 of the block before; l: the mint rows -/
def lightG (net : Prim) (c : Cf W4 Bytes) (word w : W4) (g : W4 × W4) (prev n : Nat) (l : List (Nat × Out Nat)) : Bool :=
  net.H 257 [w, g.1, g.2] == word && gNext c prev n l == some g.1.toNat
theorem g_step {g n l g' n' l' x} (h : gNext c g n l = some x) (h' : gNext c g' n' l' = some x)
    (inj : ∀ a ∈ cG c g n l, ∀ b ∈ cG c g' n' l', ∀ w, c.P.h a.1 a.2 = some w → c.P.h b.1 b.2 = some w → a = b) : g = g' ∧ l = l' := by
  simp only [gNext, Option.bind_eq_some_iff] at h h'
  obtain ⟨a, h2, b, h3, h4⟩ := h; obtain ⟨a', k2, b', k3, k4⟩ := h'
  simp only [cG, ask, th, h2, h3, k2, k3, Option.toList, List.flatMap_singleton, List.forall_mem_cons] at inj
  have := inj.2.2.1.2.2.1 _ h4 k4; simp at this; obtain ⟨rfl, _, rfl, rfl⟩ := this
  have p := (Prod.mk.inj (inj.1.1 _ rfl rfl)).2; have q := (Prod.mk.inj (inj.2.1.2.1 _ rfl rfl)).2
  refine ⟨rfl, ?_⟩
  clear h2 k2 h3 k3 inj
  induction l generalizing l' with
  | nil => cases l' <;> simp_all
  | cons m l ih =>
    obtain _ | ⟨m', l'⟩ := l'; · cases p
    obtain ⟨_, _, _, _, _⟩ := m; obtain ⟨_, _, _, _, _⟩ := m'
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at p q
    rw [ih p.2.2.2 q.2.2.2]; simp only [List.cons.injEq, Prod.mk.injEq, Out.mk.injEq, and_true]; omega
/-- On a block that nodes accepted, rows that pass are the block's rows, and prev is the true G1; or two of the listed calls collide. -/
theorem light_rows {s n lb hs ms s' w g prev n' l} (h : (laneNet net o c).block s n lb hs ms = .ok s') (t : lightG net c ((laneNet net o c).word lb) w g prev n' l = true)
    (j : net.H 257 [w, g.1, g.2] = (laneNet net o c).word lb → g.1 = .ofNat (cutG lb).2.1) (r : (cutG lb).2.1 < 2 ^ 256)
    (inj : ∀ a ∈ cG c prev n' l, ∀ b ∈ cG c s.2.1 n (rows1 c ((cutG lb).1, hs, ms)), ∀ w, c.P.h a.1 a.2 = some w → c.P.h b.1 b.2 = some w → a = b) :
    prev = s.2.1 ∧ l.map (fun m => (m.2.d + 2 ^ 96 * m.2.kind, m.1, W4.ofNat m.2.w, UInt64.ofNat m.2.v)) = mintRows c lb hs := by
  simp only [lightG, Bool.and_eq_true, beq_iff_eq] at t
  simp only [laneNet, laneG, Except.bind] at h
  split at h; · cases h
  split at h <;> cases h
  rename_i k
  have := g_step t.2 (by rw [j t.1, W4.toNat_ofNat r]; exact k.1.1) inj
  exact ⟨this.1, this.2 ▸ rfl⟩
#print axioms light_rows
end LedgerRules.ChainCircuits.TransparentLane

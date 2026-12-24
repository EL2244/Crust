import KernelBlake3.Tactic
import DigestLedgerStamps.EvidenceExists
import DigestLedgerStamps.BranchUpgrades
import DigestLedgerStamps.PaddedTieredTree
/-! The transactions of the witness chains: one cell under a policy with one key, on network "test". An accepted proof is a witness
for the cell relation (Acc is Accept2), and every signature passes (Vf is True). -/
set_option linter.deprecated false
namespace Link.Witness
open TowerField Leaf
def av (i : Nat) : K := n64 (0x9e3779b97f4a7c15 * (i + 1))
/-- a note tree of depth d, a subsidy of 1,000 in block 0 if the least price b is not 0; the circuit lists algorithm 1, and also 2 at depths over 48 -/
def env (d b : Nat) : CEnv := ⟨"test", av, 7, d, fun t => if t = 0 ∧ b ≠ 0 then 1000 else 0, b, b,
  (1, 1) :: if 48 < d then [(2, 1)] else [], fun _ _ _ _ _ => True,
  fun g id => Cell.PerCellCircuits.Accept2 ⟨"test", 7, g.1, d, id, av⟩ ⟨"test", 7, g.2, d, id, av⟩ (fun _ _ _ => True) fun _ _ _ => True⟩
theorem env_ok (d b) : (env d b).ok := ⟨by simp only [env]; split <;> simp, fun _ _ _ _ _ a => a⟩
def par (d : Nat) : Cell.Par := ⟨"test", 7, 1, d, 1, av⟩
def k (n : Nat) : Dg := ⟨n64 n, 5, 6, 7⟩
def zm : Cell.Mask := (Z, Z, Z)
def scp (h phi : Nat) : Cell.Scope := ⟨0, 1, h + 64, phi⟩
def blank : CAct := ⟨1, Z, k 1, k 2, 0, Z, k 4, false, 0, 0, 0, fun _ => (false, Z), 0, k 5, k 6, scp 0 0, false, false, k 7, k 8, Z,
  fun _ => false, fun l => k (10 + l), fun _ => 0, zm, zm, zm, zm⟩
/-- a zero-value note with rho = k r -/
def dummy (d r : Nat) : CAct := { blank with kr := blank.knode (par d) 4, rho := k r }
/-- action 0 opens the scope and carries the signature. It spends the mint of 1,000, or a zero-value note. -/
def first (d r h phi : Nat) (mint : Bool) (p : Cell.Path2) : CAct :=
  { dummy d r with mode := mint, amt := if mint then 1000 else 0, v' := if mint then 1000 else 0, path := p, sc := scp h phi,
                   sw := true, act := true, msg := Cell.H (par d) "msg" ((k 20).l ++ (scp h phi).l) }
def shut : Cell.State := ⟨2 ^ 62, false, ⟨0, 0, 0, 0⟩, Z, 0, 0⟩
def outCm (d : Nat) (v : K) (nf : Dg) : Dg := Cell.cmOf (par d) v nf (k 5) zm (k 6)
structure Spec where
  (d r0 r1 h phi : Nat)
  mint : Bool
  path : Cell.Path2
  (root nf0 nf1 : Dg)
namespace Spec
variable (s : Spec)
def a0 := first s.d s.r0 s.h s.phi s.mint s.path
def x : Cell.Stmt K := ⟨n64 7, n64 0, n64 1, n64 s.h, n64 s.phi, 0, s.root, k 20, s.nf0, s.nf1, outCm s.d s.a0.v' s.nf0, outCm s.d 0 s.nf1, Z, Z, 3, 4⟩
def u : Cell.Wit := ⟨shut, ⟨2 ^ 62, true, scp s.h s.phi, s.a0.pol (par s.d), 0, 1⟩, shut, s.a0, dummy s.d s.r1, zm, zm, Z, Z⟩
def cell : CC := ⟨s.nf0, s.nf1, s.x.cm0, s.x.cm1, Z, Z, (1, 1), 1, (([0] ++ (Cell.Hstmt (par s.d) s.x.l).l ++ [1]).getD · 0), s.x, s.u⟩
def tx : CTx := ⟨[s.cell], k 20, 0, 0, 0, s.h, 3, 4⟩
structure Ok : Prop where
  h : s.h < 1000
  phi : s.phi ≤ if s.mint then 1000 else 0
  nf0 : s.a0.nf (par s.d) = s.nf0
  nf1 : (dummy s.d s.r1).nf (par s.d) = s.nf1
  mem : s.mint → Cell.Member (par s.d) s.d (s.a0.lam (par s.d)) s.path s.root
variable {s}
local macro "dec" : tactic => `(tactic| exact of_decide_eq_true rfl)
/-- the root of the key path reads the key, the upgrade word and the path alone -/
theorem knode_congr {P} {A B : Cell.Act} (a : A.ak = B.ak) (u : A.uw = B.uw) (b : A.bit = B.bit) (c : A.sib = B.sib) : ∀ l, A.knode P l = B.knode P l
  | 0 => by rw [Cell.Act.knode, Cell.Act.knode, a, u]
  | l + 1 => by rw [Cell.Act.knode, Cell.Act.knode, b, c, knode_congr a u b c l]
theorem pol_congr {P} {A B : Cell.Act} (t : A.t = B.t) (r : A.kr = B.kr) : A.pol P = B.pol P := by rw [Cell.Act.pol, Cell.Act.pol, t, r]
theorem first_knode (d r h phi m p) : (first d r h phi m p).knode (par d) 4 = (first d r h phi m p).kr :=
  knode_congr (A := first d r h phi m p) (B := blank) (.refl (k 7)) (.refl (k 8)) (.refl fun _ => false) (.refl fun l => k (10 + l)) 4
theorem dummy_pol (d r r' h phi m p) : (dummy d r').pol (par d) = (first d r h phi m p).pol (par d) := pol_congr (.refl 1) (.refl (blank.knode (par d) 4))
theorem words (x : Dg) : let y := (([0] ++ x.l ++ [1]).getD · 0); (⟨y 1, y 2, y 3, y 4⟩ : Dg) = x := rfl
theorem Ok.acc (o : s.Ok) (b) : (env s.d b).Acc (1, 1) 1 s.cell.y s.x s.u := by
  obtain ⟨d, r0, r1, h, phi, mint, p, rt, n0, n1⟩ := s
  obtain ⟨o1, o2, o3, o4, o5⟩ := o
  dsimp only at o1 o2 o5
  have eh : (n64 h).toNat = h := nn (by omega)
  have ep : (n64 phi).toNat = phi := nn (by split at o2 <;> omega)
  have p1 : phi ≤ 1000 := by split at o2 <;> omega
  have b1 : (n64 h).toNat < 2 ^ 32 - 64 := by omega
  have b2 : (n64 phi).toNat < 2 ^ 51 := by omega
  have b3 : h + 64 < 2 ^ 32 := by omega
  have b4 : phi < 2 ^ 51 := by omega
  have b5 : (n64 h).toNat + 64 ≤ h + 64 := by omega
  have b6 : h + 64 ≤ (n64 h).toNat + 64 + 1152 := by omega
  have c1 : ((2 ^ 62 : Nat) : Int) = 2 ^ 62 - BitVec.toInt (0 : K) := by decide
  have c2 : 2 ^ 62 < 2 ^ 63 := by decide
  cases mint <;>
  exact ⟨⟨⟨rfl, by dec, by dec, b1, b2, by dec⟩, ⟨rfl, c1, rfl⟩,
    ⟨⟨by dec, by dec, o3, by dec, by dec, by dec⟩, by first | exact .inr (o5 rfl) | exact .inl rfl, ⟨rfl, by dec⟩,
      ⟨fun _ => ⟨⟨by dec, by dec, b3, b4⟩, rfl, rfl⟩, by dec, b5, b6, fun _ => ⟨ep.le, o2⟩⟩,
      rfl, ⟨trivial, fun _ => ⟨by dec, rfl, first_knode d r0 h phi _ p, by dec⟩⟩, rfl, ⟨rfl, c2⟩⟩,
    ⟨⟨by dec, by dec, o4, by dec, by dec, by dec⟩, .inl rfl, ⟨rfl, by dec⟩, ⟨nofun, by dec, b5, b6, nofun⟩, dummy_pol d r0 r1 h phi _ p, ⟨trivial, nofun⟩,
      ⟨rfl, rfl⟩, ⟨.refl (2 ^ 62 + 0), c2⟩⟩, ⟨rfl, rfl, rfl⟩⟩, .inl (words _), rfl, rfl, rfl⟩
/-- the statement that the validator computes is x, under the context (root, b) with phi = 2b -/
theorem stmt_eq (b) (e : s.phi = 2 * b) : s.tx.stmt (env s.d b) (s.root, b) 0 s.cell = s.x := by
  have : s.tx.phi (env s.d b) b = s.phi := by show 2 * (1 * b) + 0 * b = _; omega
  simp only [CTx.stmt, this]; rfl
theorem cell_Y : s.cell.Y = Cell.Hstmt (par s.d) s.x.l := words _
theorem Ok.cells (o : s.Ok) (b) (e : s.phi = 2 * b) : s.tx.Cells (env s.d b) (s.root, b) 0 s.tx.cells := by
  show s.tx.Cells (env s.d b) (s.root, b) 0 [s.cell]
  unfold CTx.Cells
  rw [stmt_eq b e]
  exact ⟨⟨⟨.head _, .head _⟩, o.acc b, cell_Y⟩, fun _ h => (nomatch h), trivial⟩
end Spec
fast_copies Cell.Act.nf Cell.Hstmt ev tree pad Zt evQ CTx.cellsQ Cell.node RR ClearedLeafRows.reroot ClearedLeafRows.newSub ClearedLeafRows.E
  ClearedLeafRows.wit ClearedLeafRows.hon ClearedLeafRows.Hcl ClearedLeafRows.HU ClearedLeafRows.Hkd dummy first outCm Spec.tx
  env ClearedLeafRows.hL ClearedLeafRows.lvI
/-- depth 48 below height A, and 57 from there on, at least price b -/
def Up (A b t : Nat) : CEnv := env (if t < A then 48 else 57) b
open ClearedLeafRows in
theorem empty_clean_up : ∀ D ∈ [48, 57], ∀ c ∈ [5, 8], ∀ d < 8, ∀ a ∈ lfI (Z, Z, Z) :: lvI (env D 0).G d (Z, Z, Z) (hL (env D 0).G (Z, Z, Z)),
    ∀ b ∈ hon (env D 0).G (85 - c) c d [], ¬ Clash (env D 0).G a b := by unfold Clash; fast_hash; decide +kernel
open ClearedLeafRows in
theorem no_coll_up {A b t c} (hc : c ∈ [5, 8]) (y) : ¬ CollL (Up A b t).G c y [] u00 := by
  rintro ⟨j, hj, a, ha, b, hb, cl⟩
  obtain rfl : j = 0 := Nat.le_zero.1 hj
  exact empty_clean_up (if t < A then 48 else 57) (by split <;> simp) c hc _ (dlt y c) a ha b hb cl
end Link.Witness

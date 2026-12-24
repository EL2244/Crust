import RowVerifier.RowLineColumns
import RowVerifier.RowLineTests
import RowVerifier.SafeLines
import RowVerifier.RowCheck
import LedgerRules.RowsToNodeStep
/-! Rows of the checked bytes, filled on logged calls, decode, but for the bound. -/
set_option maxRecDepth 4000
namespace CompiledCircuits.BlakeRowVerifier
open TowerField Leaf TowerProofs TowerProofs.SqueezeOracle TowerProofs.SlotPrograms LedgerRules.ChainCircuits List Classical
attribute [local irreducible] TowerProofs.SqueezeOracle.fK fD instFintypeQ
attribute [-instance] TowerProofs.BlakeCipher.finK
def Sl (t lf : K) : Prop := lf = LF ∧ t.toNat / 2 ^ 44 = 0xe0b10
/-- calls on the slice are entries of the log; all others are real -/
def Hy (D : Finset (TowerProofs.SqueezeOracle.In × Cell)) : Calls := fun t lf k p q lo hi => if Sl t lf then ∃ y, ((t, k, p, q), y) ∈ D ∧ y.1 = (lo, hi) else realC t lf k p q = (lo, hi)
variable (c : Par) (net : UInt64) (chw : W4) (m : ℕ)
/-- the log holds a line of row g whose first block is x = (label, u), accepted with output z, and the table under its cap opens u -/
def Dec (D : Finset (TowerProofs.SqueezeOracle.In × Cell)) (g : ℕ) (x : List K) : Prop := ∃ L u y z, let N := c.ln g; let r := N.rs (u :: L.map (·.1)); N.Tx (· ∈ D) L u ∧ (u, y) ∈ D ∧ Ln.stm r = x ∧
  Run (N.Opn (· ∈ D) r) (eQ.row c g x).V (N.past ((u, y) :: L)) z ∧ Opens net chw m x (c.wit x [N.fmt.tab (· ∈ D) x 0 r] z)
/-- every assignment that fills the bytes b on the log; pc = columns of (label, u), row by row -/
def Down (b : ByteArray) (cap : ℕ) (pc : List ℕ) (D : Finset (TowerProofs.SqueezeOracle.In × Cell)) : Prop := ∀ w : ℕ → K, w 168 = 1#64 → (∀ i < cap, BK (Hy D) (RowChecker.blk w i)) → (∀ r ∈ tableC b, r.Holds w) →
  ∀ g < c.G, Dec c net chw m D g (((pc.map w).drop (8 * g)).take 8)
variable {c net chw m}
variable (o : c.ok = true) (y : c.lay = true) (v : c.okV = true) (h : c.P.checkB m (tagCv net chw 201) (tagCv net chw 202) = true) {b cap pc ch vx p L} (k : BlakeRowVerifier.check c b cap pc ch vx p L = true)
include o y v k
theorem down {f} {D : Finset (TowerProofs.SqueezeOracle.In × Cell)} (gr : ∀ e ∈ D, SQ.cell f e.1 = e.2) (K : ∀ g < c.G, (c.ln g).Know (α := c.RowOut) (fun x => (eQ.row c g x).V) (fun x T z => Opens net chw m x (c.wit x T z)) D) : Down c net chw m b cap pc D := by
  intro w one bk rows g l
  let cf : Cf := fun t lf k p q => if Sl t lf then f (t, k, p, q) else realC t lf k p q
  have hL : ∀ t lf k p q lo hi, Hy D t lf k p q lo hi → cf t lf k p q = (lo, hi) := fun t lf k p q lo hi e => by
    unfold Hy at e; split at e; swap; exact (if_neg ‹_›).trans e
    obtain ⟨y, a, e⟩ := e; exact (if_pos ‹_›).trans ((congrArg (·.1) (gr _ a)).trans e)
  simp only [BlakeRowVerifier.check, Bool.and_eq_true, beq_iff_eq] at k
  have s := k.1 ▸ check_sat hL (fun _ _ => []) one bk k.2 rows
  have i := check_in hL (fun _ _ => []) one bk k.2 rows
  generalize hρ : L.env w cf (fun _ _ => []) = ρ at s i
  have ef : ∀ z : TowerProofs.SqueezeOracle.In, z.1.toNat / 2 ^ 44 = 0xe0b10 → ω ρ z = f z := fun z e => by subst hρ; exact if_pos ⟨rfl, e⟩
  have mono : ∀ t : Tm, t.In ρ (Lgd (Hy D)) → t.In ρ (BL ρ (· ∈ D)) := fun t => by
    induction t with
    | nil => exact id
    | cons _ _ a b => exact And.imp a b
    | out _ _ a => exact a
    | app _ _ a =>
      refine And.imp a fun h z m e1 e2 => ?_
      obtain ⟨lo, hi, u⟩ := h z m; obtain ⟨y, u, -⟩ := (if_pos ⟨e1, e2⟩).mp u
      have q : ∀ d, ∀ j < 3, ω ρ (SQ.sq (z.1, z.2.2) d j) = f (SQ.sq (z.1, z.2.2) d j) := fun d j l => ef _ (by simp only [SQ, tg, BitVec.toNat_ofNat]; omega)
      have : ce ρ (z.1, z.2.2) = y := by rw [← show _ = y from gr _ u]; simp only [ce, Sq.cell, ef (z.1, z.2.2) e2, q _ 0, q _ 1, q _ 2, Nat.reduceLT]
      exact this ▸ u
  obtain ⟨U, u, y0, ys, yj, t, a, st, pa, c0, F1, F2, op⟩ := line eQ o y l fun t m => ⟨s.1 t m, mono t (i t m)⟩
  obtain ⟨n1, n2, n3⟩ := test eQ o y v l s.1 c0 F1 F2
  have ex : ((pc.map w).drop (8 * g)).take 8 = vl ρ (R 8 (vars vx g 0)) := by
    rw [← s.2.2]; refine ext_getElem? fun j => ?_
    by_cases e : j < 8; swap; rw [getElem?_eq_none (by rw [length_take]; omega), getElem?_eq_none (by rw [vl, length_map, R_len]; omega)]
    rw [getElem?_take_of_lt e, getElem?_drop, stm, getElem?_map, flat e _ _ fun _ _ => R_len .., getElem?_range l, vl, getElem?_map]; rfl
  have r := Row.run_V n1 n2 op n3
  rw [← fl, ← pa] at r
  have := K g l U u _ _ t a (st ▸ r)
  rw [ex]; rw [st] at this; exact ⟨U, u, _, _, t, a, st, r, this⟩
include h
theorem row_end {β : Type} {Q : ℕ} (A : OP TowerProofs.SqueezeOracle.In (TowerProofs.SqueezeOracle.In × Cell) β) (hQ : ∀ ω, (A.calls (SQ.ideal.ans ω)).length ≤ Q) :
    SQ.ideal.Pr (fun ω => ¬ Down c net chw m b cap pc (SQ.ideal.log ω A ∅)) ≤ Q * (c.G * (1 / 2 ^ (128 + c.s.x))) + 3 / 2 * Q ^ 2 / 2 ^ 256 :=
  (SQ.ideal.Pr_mono fun f => mt (down o y v k (SQ.ideal.log_gr f A ∅ fun _ m => (Finset.notMem_empty _ m).elim))).trans (know c.ln (row_safe o y h) (by positivity) A hQ)
omit o y v k h
/-- at these numbers: below 1 up to 2^127.3 calls -/
theorem bits : (63 * 2 ^ 128 / 100 : ℝ) * (10 * (1 / 2 ^ 132)) + 3 / 2 * (63 * 2 ^ 128 / 100) ^ 2 / 2 ^ 256 < 1 := by norm_num
#print axioms row_end
end CompiledCircuits.BlakeRowVerifier

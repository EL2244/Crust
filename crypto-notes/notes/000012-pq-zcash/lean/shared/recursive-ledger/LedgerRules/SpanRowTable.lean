import LedgerRules.SpanBranchTable
import LedgerRules.BranchRecord
/-! The branch table of devices and readers is the table of tested rows: one record a row. -/
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits List
/-- what a branch names beside its dials -/
structure Ex where
  au : Signer
  tmax : ℕ
  (cc shares : Bool)
  memo : List (Vs W4 × Bool)
def toBranch (c : Cfg) (pin : TowerProofs.Rows.D) (e : Ex) : Branch W4 := ⟨c.P, e.au, c.r, e.tmax, e.cc, e.shares, e.memo, decW ⟨pin.a, pin.b, pin.c, pin.d⟩, 1, c.d, 2, 1024, fun _ => rfl⟩
/-- The coinbase's leading outputs (cbLn of them at most) and the 512 mints that capB lets pass fit the space and the body cap (72 B a mint); a roster has at most 2^d places; alg 1 names signer sc (= 3); au is tied to a test only by spanRows and its twins. Numbers only. -/
def exOk (c : Cfg) (au : Signer) (cbLn body : ℕ) (e : Ex) : Bool := e.au = au ∧ (2 ^ 10 ≤ cbLn ∧ cbLn + 512 ≤ c.room) ∧ 72 * (cbLn + 512) + 6 ≤ body ∧ e.tmax ≤ 2 ^ c.d ∧ c.sc = 3
variable {σ τ ρ : Type} (b : Ln3 σ τ ρ) (l : List (Ln3 σ τ ρ)) (ex : TowerProofs.Rows.D → Ex) (m : PS W4) (cap : ℕ)
def Rw.br (r : Rw τ ρ) : Branch W4 := { r.c.toBranch r.pin (ex r.pin) with cap := r.cap, nst := if (ex r.pin).au = .recSig ∨ (ex r.pin).au = .e then 32 else 2 }
/-- ex = the extras of the row with a given pin -/
def tableOf : Table W4 := ⟨(b :: l).map (·.2.1.br ex), m, cap⟩
/-- the record of the block on a chain of length t -/
def brAt (t : ℕ) : Branch W4 := (rw b l (idx l t)).br ex
/-- the test beside the tests; never alone -/
def rowsOk (au : Signer) (cbLn body : ℕ) : Bool := tabOk b l && (tableOf b l ex m cap).ok && (b :: l).all fun x => x.2.1.c.exOk au cbLn body (ex x.2.1.pin)
/-- The test for plain S files (a twin test covers spread files) -/
def spanRows (cbLn : ℕ) (L : Lim) : Bool := spanOk b l && (rowsOk b l ex m cap .sc cbLn L.body && (tableOf b l ex m cap).live)
variable {b l ex m cap} {au cbLn body}
theorem spanRows_ok {L} (o : spanRows b l ex m cap cbLn L = true) : spanOk b l = true ∧ rowsOk b l ex m cap .sc cbLn L.body = true ∧ (tableOf b l ex m cap).live = true := by simpa only [spanRows, Bool.and_eq_true, decide_eq_true_eq] using o
theorem brAt_mem (t) : brAt b l ex t ∈ (tableOf b l ex m cap).rows := mem_map_of_mem (row_mem b l _)
theorem find_own {W} : ∀ {l : List (Branch W)} {x}, LedgerRules.ChainCircuits.tabOk (l.map (·.row)) = true → x ∈ l → l.find? (·.par.branch == x.par.branch) = some x
  | y :: l, x, k, u => by
    have k := pairwise_cons.1 (of_decide_eq_true k)
    obtain rfl | u := mem_cons.1 u; · exact find?_cons_of_pos (by simp)
    exact (find?_cons_of_neg (p := fun y : Branch W => y.par.branch == x.par.branch) (fun z => (k.1 _ (mem_map_of_mem u)).1 (beq_iff_eq.1 z))).trans (find_own (decide_eq_true k.2) u)
variable (o : rowsOk b l ex m cap au cbLn body = true)
include o
theorem rows_tab : tabOk b l = true ∧ (tableOf b l ex m cap).ok = true := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 o).1
/-- a device or reader that looks up the branch of height t (which mined bodies name: SafeS) finds the dials, r and pin of the node's row -/
theorem rows_at (t) : let c := cfg b l t; let B := brAt b l ex t; let p := (rw b l (idx l t)).pin
    (tableOf b l ex m cap).at? c.P.branch = some B ∧ (B.par = c.P ∧ B.r = c.r ∧ encW B.pin = ⟨p.a, p.b, p.c, p.d⟩) ∧ B.ok = true ∧
      B.au = au ∧ (2 ^ 10 ≤ cbLn ∧ cbLn + 512 ≤ c.P.room) ∧ 72 * (cbLn + 512) + 6 ≤ body ∧ B.tmax ≤ 2 ^ c.d ∧ c.sc = 3 :=
  have k := (rows_tab o).2; have z := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 k).1
  ⟨Option.filter_eq_some_iff.2 ⟨find_own z.2 (brAt_mem t), k⟩, ⟨rfl, rfl, rfl⟩, all_eq_true.1 z.1 _ (brAt_mem t), of_decide_eq_true (all_eq_true.1 (Bool.and_eq_true_iff.1 o).2 _ (row_mem b l _))⟩
/-- a roster enrolled under any earlier state T0 of the table has a t that the row of every height can meet: within r, or over the cells of one bundle -/
theorem rows_strand {T0 : Table W4} (p : T0.rows <+: (tableOf b l ex m cap).rows) {op KL sd br LZ lz Ro y} (h : T0.enrol op KL sd br LZ lz (.inr Ro) = some y) (t) : let c := cfg b l t
    y.1.t.toNat ≤ (brAt b l ex t).tmax ∧ y.1.t.toNat ≤ c.r * c.P.cells c.maxN ∧ (au = .sc ∨ au = .recSig → y.1.t.toNat ≤ c.r) := by
  obtain ⟨s, e⟩ := p; have e' : T0.dev ++ s.map (·.row) = (tableOf b l ex m cap).dev := by rw [Table.dev, Table.dev, ← e, map_append]
  have u : y.1.t.toNat ≤ (brAt b l ex t).tmax := Table.no_strand  h (e' ▸ (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (rows_tab o).2).1).2) (brAt b l ex t).row (by rw [e']; exact mem_map_of_mem (brAt_mem t))
  obtain ⟨-, -, k, a, -⟩ := rows_at o t
  simp only [Branch.ok, a, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at k
  exact ⟨u, u.trans k.1.1.1.2, fun z => u.trans (by obtain (q | q) | q := k.1.1.1.1.2; exact q; all_goals rcases z with rfl | rfl <;> cases q)⟩
omit o
/-- the tests that rowsOk adds to tabOk, on dials and extras (signer, tmax, cc) alone -/
def tryRows (au : Signer) (cbLn : ℕ) (v : List (String × Signer × ℕ × Bool)) : Bool := let X : PS W4 := ⟨2, 0, 8, 0, fun _ => [], fun _ => true, fun _ x => ([], x), fun x _ => x.1, fun x _ => x, fun _ => 0, fun _ _ => true⟩
  (v.mapM (m := Option) fun (s, a, t, cc) => (Cfg.read ("C=4,dQuad=13,m=8,ts=1,K=16384,d=4,sc=3,two=0,lag=511," ++ s)).map (·, (⟨a, t, cc, false, [(.inl X, true)]⟩ : Ex))).any fun r : List (Cfg × Ex) =>
    Table.ok ⟨r.map fun x => { x.1.toBranch ⟨0, 0, 0, 0⟩ x.2 with pin := .ofNat x.1.branch }, X, 8⟩ && r.all fun x => x.1.exOk au cbLn (2 ^ 21) x.2
#guard tryRows .spread 1025 [("r=2", .spread, 16, false), ("r=2,branch=2", .spread, 16, false)] && tryRows .sc 1025 [("r=2", .sc, 2, false), ("r=3,branch=2", .sc, 3, false)]
#guard [[("r=2", .spread, 16, false), ("r=2,branch=2", .spread, 15, false)], [("r=2", .spread, 16, false), ("r=2", .spread, 16, false)], [("r=2", .sc, 2, false)], [("r=2", .spread, 17, false)],
  [("r=2", .spread, 1, false)], [("r=2", .spread, 16, true)], [("r=2,maxN=20", .spread, 16, false)], [("r=2,room=1536", .spread, 16, false)]].all (!tryRows .spread 1025 ·)
#guard !tryRows .sc 1025 [("r=2", .sc, 3, false)] && !tryRows .spread 28616 [("r=2", .spread, 16, false)] && tryRows .spread 28615 [("r=2", .spread, 16, false)]
#print axioms rows_at
#print axioms rows_strand
end CompiledCircuits.Cfg

import RecursiveGate.CompiledChainTest
import LedgerRules.ChildDeadRows
import ServiceChild.BlindStatement
/-! FIRST for the two hidden children inside the gate's test (tests on the files). -/
namespace RecursiveGate
open CompiledCircuits CompiledCircuits.DerivationTables TowerField List
def cols (r : RowChecker.Row) : List ℕ := (r.c ++ r.ps.flatMap fun p => p.1 ++ p.2).map (·.1)
/-- s = the blocks of steps 0..n: each output word below step n with the chaining word that it feeds -/
def links (s : List ℕ) : List (ℕ × ℕ) := (s.zip s.tail).flatMap fun x => (range 4).map fun j => (256 * x.1 + 184 + j, 256 * x.2 + 176 + j)
/-- those, and the half shown at step 6 -/
def early (s : List ℕ) : List ℕ := range' (256 * s.getD 6 0 + 180) 4 ++ (links s).flatMap fun x => [x.1, x.2]
def link (x : ℕ × ℕ) : RowChecker.Row := toRow (eqR (vr x.1) (vr x.2))
def hostOk (b : ByteArray) (s : List ℕ) : Bool := let e := early s; let l := (links s).map link; 0 ∉ s && (tableC b).all fun r => (cols r).all (· ∉ e) || r ∈ l
/-- no row of the file but the links of the chain depends on a word that a step below n gives; no public word is one -/
def Blind (b : ByteArray) (s : List ℕ) : Prop := 0 ∉ s ∧ ∀ r ∈ tableC b, (∃ x ∈ links s, link x = r) ∨ ∀ w v : ℕ → K, (∀ c ∉ early s, w c = v c) → r.Holds w → r.Holds v
theorem lcv_cg {w v : ℕ → K} : ∀ l : Lc, (∀ e ∈ l, w e.1 = v e.1) → lcv w l = lcv v l
  | [], _ => rfl
  | e :: l, h => by rw [lcv, lcv, h e (.head _), lcv_cg l fun e m => h e (.tail _ m)]
theorem dotv_cg {w v : ℕ → K} : ∀ l : List (Lc × Lc), (∀ e ∈ l.flatMap fun p => p.1 ++ p.2, w e.1 = v e.1) → dotv w l = dotv v l
  | [], _ => rfl
  | p :: l, h => by simp only [flatMap_cons, forall_mem_append] at h; rw [dotv, dotv, lcv_cg _ h.1.1, lcv_cg _ h.1.2, dotv_cg l h.2]
attribute [local irreducible] tableC early links link in
theorem blind {b s} (h : hostOk b s = true) : Blind b s := by
  simp only [hostOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem, all_eq_true, cols, forall_mem_map, forall_mem_append] at h
  exact ⟨h.1, fun r m => (h.2 r m).symm.imp mem_map.1 fun u w v e q => by unfold RowChecker.Row.Holds at *; rwa [← dotv_cg _ fun x y => e _ (u.2 x y), ← lcv_cg _ fun x y => e _ (u.1 x y)]⟩
section
variable [S : DerivationTables.Shp] (c : CompiledCircuits.Cfg) (z : DerivationTables.Fs) (s : AdQ)
/-- the step of the first coin; the blocks up to it, as the map places them -/
def nC : ℕ := (HiddenChild.text c.child).sp.findIdx (·.cm ≠ 0)
def nS : ℕ := (ServiceTables.text c.serv).sp.findIdx (·.cm ≠ 0)
def bC (m : HiddenVerifierText.Map) : List ℕ := ((HiddenChild.text c.child).sp.take (nC c + 1)).map (m.b ·.b)
def bS (m : HiddenVerifierText.Map) : List ℕ := ((ServiceTables.text c.serv).sp.take (nS c + 1)).map (m.b ·.b)
def fstOk : Bool := (MaskedVerifierText.firstOk (HiddenChild.text c.child) (nC c) && IndexedVerifierText.firstOk (ServiceTables.text c.serv) (nS c)) && (hostOk (z.b 5) (bC c z.d.q.hm) && hostOk (z.b 1) (bC c z.e.h.hm) && hostOk (z.b 3) (bS c s.hm))
/-- the texts lie in the files of pay, hs, hv under the maps of the blind rows; firstCoins holds of both -/
def Firsts : Prop := (okQ c c.cut.R (z.b 5) z.d.j z.d.q = true ∧ okQ c (LedgerRules.ChainCircuits.CachedHistory.hR false) (z.b 1) z.e.j z.e.h = true ∧ svOk c z s = true) ∧ (Blind (z.b 5) (bC c z.d.q.hm) ∧ Blind (z.b 1) (bC c z.e.h.hm) ∧ Blind (z.b 3) (bS c s.hm)) ∧
  (∃ k o, ∀ D σ tr f (g : HiddenChild.At c.chid D σ tr f), type_of% (HiddenChild.firstCoins (n := nC c) k o g)) ∧ ∃ k o, ∀ D σ tr f (g : ServiceTables.At c.chid D σ tr f), type_of% (ServiceTables.firstCoins (n := nS c) k o g)
variable {c z s}
attribute [local irreducible] HiddenChild.text ServiceTables.text HiddenChild.checkAsk ServiceTables.checkAsk HiddenChild.okAll ServiceTables.okAll CompiledPolyTest.omOk ServicePolyTest.omOk Rel.checkCL Rel.checkX shOk txOk frOk rowsOk filOk hostOk recOk Blind in
theorem firstH {key} (o : recOk c z key = true) (u : svOk c z s = true) (t : fstOk c z s = true) : Firsts c z s := by
  simp only [fstOk, Bool.and_eq_true] at t; obtain ⟨f, ⟨x, y⟩, v⟩ := t
  have d : ∀ {a b}, (a && b) = true → a = true := fun h => (Bool.and_eq_true_iff.1 h).1
  have e : ∀ {a b}, (a && b) = true → b = true := fun h => (Bool.and_eq_true_iff.1 h).2
  have p : okQ c c.cut.R (z.b 5) z.d.j z.d.q = true := d (d (e (e ((parts o).2.2 5 (by decide)))))
  exact ⟨⟨p, e (e (e (e (e ((parts o).2.2 1 (by decide)))))), u⟩, ⟨blind x, blind y, blind v⟩, have q := e (d p); ⟨f.1, q, fun _ _ _ _ => HiddenChild.firstCoins f.1 q⟩, have q := e (d (d u)); ⟨f.2, q, fun _ _ _ _ => ServiceTables.firstCoins f.2 q⟩⟩
end
open CompiledCircuits.Cfg
attribute [-instance] shpBuilt
variable {σ τ ρ : Type} (b : Ln3 σ τ ρ) (l : List (Ln3 σ τ ρ)) (g sh ex m cap cbLn L) (S : TowerProofs.Rows.D → Shp) (z : TowerProofs.Rows.D → Fs) (ct) (sv : TowerProofs.Rows.D → AdQ) (ad)
/-- The one test with FIRST of the children -/
def mixAllFirst : Bool := mixAll b l g sh ex m cap cbLn L S z ct sv ad && (b :: l).all fun x => !isC ex x || fstOk x.2.1.c (z x.2.1.pin) (sv x.2.1.pin)
variable {b l g sh ex m cap cbLn L S z ct sv ad}
attribute [local irreducible] fstOk svOk recOk mixX Firsts in
theorem firstM (t : mixAllFirst b l g sh ex m cap cbLn L S z ct sv ad = true) : mixAll b l g sh ex m cap cbLn L S z ct sv ad = true ∧ ∀ x ∈ b :: l, isC ex x = true → Firsts (S := S x.2.1.pin) x.2.1.c (z x.2.1.pin) (sv x.2.1.pin) := by
  obtain ⟨a, t⟩ := Bool.and_eq_true_iff.1 t; refine ⟨a, fun x n i => ?_⟩; obtain ⟨k, u⟩ := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 a).1
  replace t := all_eq_true.1 t x n; replace u := all_eq_true.1 u x n; replace k := all_eq_true.1 (Bool.and_eq_true_iff.1 k).2 x n
  simp only [i, recWide, Bool.not_true, Bool.false_or, Bool.and_eq_true] at t u k; exact firstH (S := S x.2.1.pin) k.1.1 u t
#print axioms firstH
#print axioms firstM
end RecursiveGate

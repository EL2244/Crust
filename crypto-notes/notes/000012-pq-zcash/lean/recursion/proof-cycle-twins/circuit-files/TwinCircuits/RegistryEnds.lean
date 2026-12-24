import TwinCircuits.SeamMovedBlocks
import TwinCircuits.Records
import TwinCircuits.JudgeProgram
import TwinCircuits.TextStandsAlone
/-! The ends at the registry: the fixed files z.b with their key and the ledger model's test; trapdoor call, tau, keys, bands, ports, slots and relations are the ledger model's, not advice. -/
namespace RecursiveGate
open TowerProofs RecursiveVerifier RecursiveVerifier.WholeMessageStep CompiledCircuits CompiledCircuits.DerivationTables LedgerRules.BackendDecider LedgerRules.ChainCircuits Gt Finset
open ChildLayoutSteps (Cell)
variable [S : CompiledCircuits.DerivationTables.Shp] (c : CompiledCircuits.Cfg) (z : DerivationTables.Fs) (ct ct' : ℕ → CarryBlocks.Ct) (a : ℕ → NodeText.S → GenericNodeText.AdC) (key key' : W4) (y : ℕ → ByteArray) (xb : ℕ → ℕ → Bool) (ν : ℕ → ℕ → ℕ) (sv : AdQ) (x : Hx) (kg : Bool) (J : ℕ → ByteArray)
/-- the files y under the key key', the ledger model's ports moved by ν -/
def gtT : Gt := { gtH c z ct' a key' with S := reg y, xb := xb, F := fun i => (pc (z.d.f i)).map (ν i) }
/-- of x only the advice is kept -/
def hxH : Hx := { x with H := [1, 3, 5], sv := (· = 3), R := rlH c 5 3, P := z.b, j := fun i => if i = 5 then z.d.j else z.e.j, a := fun i => if i = 5 then z.d.q else if i = 1 then z.e.h else { sv with p := z.e.fi 3 } }
/-- The tests: history as code; history and service as gates -/
def testCode : Bool := let g := gtT c z ct' a key' y xb ν; (recWide c z ct key && g.alone kg) && (g.okT kg && g.twinOf kg z.b ν J)
def testGates : Bool := let g := gtT c z ct' a key' y xb x.ν; (recWide c z ct key && g.alone kg) && g.closedH kg c (hxH c z sv x)
variable {c z ct ct' a key key' y xb ν sv x kg J}
attribute [local irreducible] okT twinOf closedH keyOk oneOk blkW alone
theorem key_of {u} (t : (recWide c z ct key && u) = true) : keyOk z.k z.b key = true := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 t).1).1).1).2
theorem endCode (t : testCode c z ct ct' a key key' y xb ν kg J = true) : let g := gtT c z ct' a key' y xb ν; ∃ u : g.okT kg = true, (keyOk z.k z.b key = true ∧ g.Twin kg z.b ν) ∧ (∀ Q, type_of% (twinR u Q)) ∧ type_of% (@judge g kg u) :=
  have ⟨p, q⟩ := Bool.and_eq_true_iff.1 t; have ⟨u, v⟩ := Bool.and_eq_true_iff.1 q; ⟨u, ⟨key_of p, (twinEnd u v).1⟩, twinR u, @judge _ _ u⟩
/-- with records and 'no digest repeats' -/
theorem Gt.twinK {g : Gt} (h : c.ts = 1) (N : ∀ i, (x.R i).Natural) (t : g.closedH kg c x = true) (Q : ℕ) : let n : ℝ := #g.R.ids.toFinset
    (rf (Wi ⊕ Rows.In) Cell).Rare (fun E => ¬ ((g.EndsM kg c h x (pull .inl E) (pull .inr E) ∧ g.Bound kg (pull .inl E)) ∧ Cfg.AllK c.chid (pull .inr E) ∧ Cfg.AllSK c.chid (pull .inr E))) ∅ Q ((Q * (1 / 2 ^ 132) + 2049 * (Q + Q ^ 2 / 2) / 2 ^ 256) +
    (Q * (n * (1 / 2 ^ 184)) + (2049 + n * 66) * (Q + Q ^ 2 / 2) / 2 ^ 256) + ((2048 * Q + 2049 * (Q ^ 2 / 2)) / 2 ^ 256 + Q ^ 2 / 2 / 2 ^ 256) + (Q * (1 / 2 ^ 160) + Q ^ 2 / 2 / 2 ^ 256) + (Q * (1 / 2 ^ 140) + Q ^ 2 / 2 / 2 ^ 256)) := by
  have u := (spH t).1.1; have k := (spH t).2.1; simp only [Bool.and_eq_true, CompiledPolyTest.omOk_eq, ServicePolyTest.omOk_eq] at k
  refine CipherLift.Rare.imp (fun _ p => by_contra fun v => p ?_) (CipherLift.Rare.or (CipherLift.Rare.or (Rare.pull (ι := .inl) (twinR u Q)) (Rare.pull (ι := .inr) (HiddenChild.all_rf k.1.1 k.1.2 Q))) (Rare.pull (ι := .inr) (ServiceTables.all_rf k.2.1 k.2.2 Q)))
  simp only [not_or, not_not] at v; exact ⟨⟨endsM h N t v.1.1.1 v.1.2 v.2, v.1.1.2⟩, v.1.2, v.2⟩
theorem endGates (h : c.ts = 1) (t : testGates c z ct ct' a key key' y xb sv x kg = true) : ∃ u : (gtT c z ct' a key' y xb x.ν).closedH kg c (hxH c z sv x) = true, (keyOk z.k z.b key = true ∧ type_of% (endClosed h (rlH_nat h 5 3) u).1) ∧ ∀ Q, type_of% (twinK h (rlH_nat h 5 3) u Q) :=
  have ⟨p, u⟩ := Bool.and_eq_true_iff.1 t; ⟨u, ⟨key_of p, (endClosed h (rlH_nat h 5 3) u).1⟩, twinK h (rlH_nat h 5 3) u⟩
#print axioms endCode
#print axioms endGates
end RecursiveGate

import Refine.SeedEngineFirm.Statement.BuiltRules
/-! # The wires, rows and tallies of an honest run or audit

These claims read no code. All parties of a run follow the machine of a party, beside the coordinator, and their callers give each vector once. -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
open Builder (Aligned RowOf LateRow IsCopy)

/-- A run or an audit on keys of one set-up has come to these states. Its plan keeps the rules of RunRules. -/
structure Proceeds (aes : Cipher) (k : ℕ → keys.Keys) (T : Table) (P : Plan) (x : ℕ → Member) (D : Desk) (o : Option (ℕ → Bytes)) : Prop where
  keys : (∃ setup seed, OneSetup P.terms setup seed (preparers P) k) ∧ ∀ j ∈ members (preparers P), Either (k j)
  rules : Sited P ∧ Aligned P ∧ ∀ L ∈ P.lines.val, RowOf P L ∨ LateRow P L ∨ IsCopy P L
  together : Together aes k T P x D o
  once : ∀ j ∈ members (preparers P), Ran aes (k j) (x j)
/-- The given wires that round r may read are shared, and all such wires but blinds. -/
def GivenBefore (T : Table) (P : Plan) (r : ℕ) : Prop := ∀ w ∈ givens P, (node P w).ready.val < r → SharedIn T P (node P w).slot.val w
def WiredBefore (T : Table) (P : Plan) (r : ℕ) : Prop :=
  ∀ w < P.nodes.val.length, (node P w).ready.val < r → ¬ DrawnFrom P w .RunBlind → SharedIn T P (node P w).slot.val w
/-- **All wires that stand are shared** when round r is sent, if those of the callers are. -/
def RunWiresShared : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ P k T x D m r, Proceeds aes k T P x D (some m) →
  (∀ j ∈ members (preparers P), (x j).done + 1 = r) → Valued T P → GivenBefore T P r → WiredBefore T P r

/-- The rows of those lines of the test t that lie in S hold on the table. -/
def RowsIn (T : Table) (P : Plan) (t : Test) (S : Line → Prop) : Prop :=
  ∀ u : Test, (∀ i ∈ Slots.order u, i ∈ Slots.order t ∧ S (line P i)) → InRing P t fun C _ _ => RowsHold C P u T.mem
/-- **The rows of places and of early places hold** in each test whose weights come before round r. -/
def RunRowsHold : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ P k T x D o r, Proceeds aes k T P x D o →
  (∀ j ∈ members (preparers P), r ≤ (x j).done + 1) → WiredBefore T P r →
  ∀ c ∈ tallies P, ∀ t ∈ c.tests.val, t.weighed.val < r → RowsIn T P t fun L => RowOf P L ∨ LateRow P L

/-- **Each tally of an honest run passes.** Let all parties send the reveal of check c in round r, and let the given wires be shared. In an audit
let the copied lines hold on the given values. Then the coordinator answers with a pass. Outside an audit, which ends with its reveal, each
party reads the pass wherever take does not halt, and takes the reply unless a coin of this round is a node. -/
def RunPasses : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ P k T x D m r c (b : Bytes), let U := preparers P
  Proceeds aes k T P x D (some m) → (∀ j ∈ members U, (x j).done + 1 = r) → revealIn P r = some c → Valued T P → GivenBefore T P r →
  (∀ t ∈ (tallies P)[c]!.tests.val, RowsIn T P t (IsCopy P)) → b.length = appended P r →
  ∃ replies D', answer P D ((listed U).map m) b = (.ok replies, D') ∧ D'.passed = some true ∧ (¬ IsAudit P → ∀ j ∈ members U, ∀ a,
    (x j).take aes (k j) replies[rank (x j)]! = .ok a → a.2.passed[c]? = some true ∧ (a.1 = .ok () ∨ NodeIn P D'.g r))

end Refine.SeedEngineFirm.Honest

import TwinCircuits.RegistryOneTest
import TwinCircuits.NoLoop
/-! The main theorem in log form for the light committed twin: one random function on whole messages, every term at all Q calls. Nothing is said of BLAKE3 as the oracle. -/
open Finset Classical
set_option maxRecDepth 8000
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace RecursiveGate.Gt
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep CompiledCircuits TwinCircuits
open ChildLayoutSteps (Cell)
open RecursiveGate.RootCheck (wi)
attribute [-instance] Rows.instDecidableEqD Rows.instDecidableEqOut
variable (g : Gt) (kg : Bool) (O : Wi → Cell) (Ex : ℕ → Asg → Prop) (D : Finset (Wi × Cell)) (S : Nm → Prop)
/-- keyed pairs as points with tests -/
def pts (i : ℕ) (v : Asg) : List (Wi × (Cell → Prop)) := ((g.prs kg i (g.nar i v)).filter (!·.md)).map fun p => (wi p.a, fun c => p.u = outs c p.j p.u.length)
/-- The extractor: a function of the log -/
noncomputable def tab (n : Nm) : Asg := g.nar n.id (epsilon (g.R.Named (· ∈ D) n))
/-- S is any set of names, loops allowed: the tables of its accepted members have true, logged pairs (and Ex) and children in S -/
def Closed : Prop := ∀ n, S n → g.R.Acc (· ∈ D) n → g.Shown kg O Ex (· ∈ D) n.id (g.tab D n) ∧ ∀ y ∈ (g.rdT kg O Ex).kd n.id (g.tab D n), S y
/-- Every accepted run names one table, with rows; in a closed set it heads a finite tree of such tables -/
def Unfolds : Prop := ∀ n, g.R.Acc (· ∈ D) n → ((∃! v, g.R.Named (· ∈ D) n v) ∧ g.Rows n.id (g.tab D n) ∧ Rg.Shows n (g.tab D n)) ∧ ∀ O Ex S, g.Closed kg O Ex D S → S n → g.R.Tree (g.rdT kg O Ex) (· ∈ D) (g.tab D) n
variable {g kg D} (t : g.okT kg = true)
include t
attribute [local irreducible] twinOk LedgerRules.BackendDecider.CarryBlocks.wideOk tableC glueC LedgerRules.BackendDecider.CarryBlocks.rdW kdT GenericNodeText.hd shOf TwinCircuits.prs Rg.Named Rg.Dec
theorem edge {O Ex n v y} (l : ¬ sig.Col (· ∈ D)) (a : g.R.Acc (· ∈ D) n) (f : g.R.Named (· ∈ D) n v) (h : g.Shown kg O Ex (· ∈ D) n.id (g.nar n.id v)) (u : y ∈ (g.rdT kg O Ex).kd n.id (g.nar n.id v)) : g.R.Edge D (g.pts kg) y n := by
  refine ⟨_, f, List.forall_mem_map.2 fun p q => ?_, ?_⟩
  · have q := List.mem_filter.1 q; have e : p.md = false := by simpa using q.2
    exact ⟨_, h.1.2 _ ⟨rfl, p, q.1, e, rfl⟩, h.1.1 p q.1 e⟩
  obtain ⟨r, z⟩ := openT t a.1 f
  obtain ⟨p, q, e, j⟩ := named (Bool.and_eq_true_iff.1 ((spT t).2.2 _ a.1)).1 (okR_ok (spT t).1) real_graph r.1 r.2.1 (by have := r.2.2; split_ifs at this ⊢; exacts [this, GenericNodeText.ren_no this]) (fun p q e _ => ⟨⟨rfl, p, q, e, rfl⟩, h.1.1 p q e⟩)
    ((congrArg (w4 · 2) (a.2.2.1.uniq l ((starT (Ex := Ex) t a.1 _ ⟨r, h.1.1⟩).1.mono h.1.2) z.d.symm)).symm.trans a.2.1) y u
  exact ⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨q, by simp [e]⟩), j⟩
/-- off the three events -/
theorem unfolds (s : g.R.Step D) (l : g.R.Last (· ∈ D)) (w : ¬ g.R.Loop D (g.pts kg)) : g.Unfolds kg D := fun n a => by
  have o : g.R.Ok := okR_ok (spT t).1; obtain ⟨_, x⟩ := Rg.finds s
  have f : g.R.Finds (· ∈ D) fun n => epsilon (g.R.Named (· ∈ D) n) := fun n a => epsilon_spec ⟨_, x n a⟩
  refine ⟨⟨⟨_, f n a, fun _ u => u.one l.1 o (f n a)⟩, openT t a.1 (f n a)⟩, fun O Ex S c m => joinT t l f a ?_⟩
  induction n using (not_not.1 fun u => w (.inr u)).induction with | _ n i =>
  obtain ⟨h, k⟩ := c n m a; exact .mk h fun y u b => i y (edge t l.1 a (f n a) h u) b (k y u)
theorem dens : ∀ i ∈ g.R.ids, ∀ v, ∀ q ∈ g.pts kg i v, (#{c | q.2 c} : ℝ) ≤ 1 / 2 ^ 256 * Fintype.card Cell := fun i m v => List.forall_mem_map.2 fun p q => by
  have l := (sizes (Bool.and_eq_true_iff.1 ((spT t).2.2 i m)).1 p (List.mem_filter.1 q).1).1
  refine le_trans (Fmt.card_mono (q := fun c : Cell => (c (.ofNat _ p.j)).lo = w4 p.u 0) fun c e => ?_) (by convert cell_density (J := 257) _ (fun y : Rows.Out => y.lo = w4 p.u 0) (p := 1 / 2 ^ 256) (by simpa using BlakeCipher.low_density {w4 p.u 0}))
  rcases l with l | l <;> rw [l] at e <;> rw [e] <;> rfl
/-- The main theorem, log form. Terms: proofs; folds; order; late pairs -/
theorem twin (Q : ℕ) : let n : ℝ := #g.R.ids.toFinset; (rf Wi Cell).Rare (¬ g.Unfolds kg ·) ∅ Q ((Q * (1 / 2 ^ 132) + 2049 * (Q + Q ^ 2 / 2) / 2 ^ 256) +
    (Q * (n * (1 / 2 ^ 184)) + (2049 + n * 66) * (Q + Q ^ 2 / 2) / 2 ^ 256) + ((2048 * Q + 2049 * (Q ^ 2 / 2)) / 2 ^ 256 + Q ^ 2 / 2 / 2 ^ 256)) := have o : g.R.Ok := okR_ok (spT t).1
  CipherLift.Rare.imp (fun _ u => by_contra fun v => u (unfolds t (by_contra fun s => v (.inl (.inl s))) (by_contra fun s => v (.inl (.inr s))) fun s => v (.inr s))) (CipherLift.Rare.or (CipherLift.Rare.or (Rg.step_rare o Q) (Rg.last_rare o Q)) (Rg.loop_rare o (dens t) Q))
#print axioms unfolds
#print axioms twin
end RecursiveGate.Gt

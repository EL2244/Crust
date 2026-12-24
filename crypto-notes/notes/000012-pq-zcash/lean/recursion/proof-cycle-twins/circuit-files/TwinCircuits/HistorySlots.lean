import TwinCircuits.TwinSeam
import TwinCircuits.OneBlockGates
import TwinCircuits.PullEvent
/-! History and service slots in the one oracle: whole messages with their first 257 blocks, and the one-block calls at tagged blocks, bundled as in the ledger model. Six terms, each at all Q calls. The twin only. -/
open Finset
namespace RecursiveGate.Gt
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.ProductDecider RecursiveVerifier.WholeMessageStep CompiledCircuits TwinCircuits.FileTests LedgerRules.ChainCircuits
open ChildLayoutSteps (Cell)
/-- tagged calls ask for blocks that no message cell holds -/
theorem apart {u l} (h : CompiledCircuits.MaskedVerifierText.Slice u l) : 257 ≤ u.toNat := by have := h.2; omega
variable (g : Gt) (kg : Bool) (c : CompiledCircuits.Cfg) (h : c.ts = 1) (i : ℕ) (b : ByteArray) (μ : ℕ → ℕ) (D : Finset (Wi × Cell)) (G : Cfg.Lg)
/-- the narrow file of id i is b with the outputs of one-block calls moved by μ to extra words -/
def hisOk : Bool := let e := (spec g.S i).e; (!g.wd i && 0 < g.cap i && cOkF b (zbE e) e[0]!) && (isTwin μ b (g.R.C i) && histOk μ b (g.cap i) && auxOk μ b (g.cap i))
/-- tagged calls: the extra words are logged values; the other blocks are code -/
def ExH (w : Asg) : Prop := ∀ j < g.cap i, Leaf.Gate (CompiledCircuits.MaskedVerifierText.Hy (ChildLayoutSteps.prim (· ∈ G))) (RowChecker.blk (w ∘ μ) j)
/-- each accepted run whose table shows its tagged pairs has the child's table, decoded from the log, and the relation R over it -/
def Slots : Prop := ∀ y b μ (R : Rel LedgerRules.ChainCircuits.Ck) j p L gh m e, g.R.Acc (· ∈ D) y → g.hisOk y.id b μ = true → R.Natural → g.ExH y.id μ G (g.tab D y) → let w := g.tab D y ∘ μ
  (c.checkQ R b (g.cap y.id) j p L gh m e = true → let o := (c.instQ h c.chid QuadByteHash.p12).o; ∃ T, c.DecK G (w ∘ m.c) T ∧ (∀ z ∈ R.cks (val o) (wit L decW w), z.2.ok = true) ∧ c.cut.inn o (R.port (val o) (wit L decW w)) (c.tab QuadByteHash.p12 (fun i => ev w (gh.2.var i)) T).rows) ∧
  (c.checkSv R b (g.cap y.id) j p L gh m e = true → ∃ T, c.DecSK G (w ∘ m.c) T ∧ Cfg.Chains (Cfg.ox h) (R.port (val (Cfg.ox h)) (wit L decW w)) (c.tabSv T))
variable {g kg c i b μ D G} (t : g.okT kg = true)
include t
attribute [local irreducible] isTwin histOk auxOk cOkF shOf glueC Cfg.checkQ Cfg.checkSv Cfg.DecK Cfg.DecSK Cfg.AllK Cfg.AllSK
theorem thru {B y v} (k : g.hisOk y.id b μ = true) (x : g.R.Named B y v) (p : g.ExH y.id μ G v) : let w := v ∘ μ; w 168 = 1#64 ∧ (∀ j < g.cap y.id, Leaf.BK (CompiledCircuits.MaskedVerifierText.Hy (ChildLayoutSteps.prim (· ∈ G))) (RowChecker.blk w j)) ∧ (glueC b).Sat w := by
  have m := x.mem; obtain ⟨_, _, -, e, r, -⟩ := x; rw [e] at r; unfold ExH at p; generalize y.id = i at *
  simp only [hisOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at k; obtain ⟨⟨⟨u, l⟩, f⟩, ⟨a, d⟩, -⟩ := k
  obtain ⟨o, n, -⟩ := spT t; obtain ⟨s, q, rfl, e⟩ := rowT t m; obtain ⟨-, z, -⟩ := okB_id (okR_b o) q; obtain ⟨-, -, -, N, x, -, v, -⟩ := okR_root o q (e ▸ u)
  have k := ((okR_ok o).2.2 _ m).2.2.1; have z1 : g.cap s.id + (g.R.s s.id).zb ≤ 2 ^ (g.R.s s.id).nb := by rw [cap, e, ← z.2.2.2] at l ⊢; exact (Nat.sub_add_cancel (Nat.sub_pos_iff_lt.1 l).le).trans_le z.2.2.1
  rw [e, ← z.2.2.2, ← show (g.R.s s.id).nb = s.e[0]! by rw [Rg.s, show g.R.sh s.id = _ from x]; exact congrArg (·.nb) v] at f
  exact hist n.1 ⟨cOkF_ok f, k⟩ a d ⟨l, z1⟩ (by rw [Rg.kl, show g.R.sh s.id = _ from x] at r; exact r) p
theorem slots (s : g.Steps kg D) (a : Cfg.AllK c.chid G) (v : Cfg.AllSK c.chid G) : g.Slots c h D G := fun y b μ R j p L gh m e u k n x => by
  have z : g.tab D y = Classical.epsilon (g.R.Named (· ∈ D) y) := if_neg (by simp only [hisOk, Bool.and_eq_true, Bool.not_eq_true'] at k; simp [k.1.1.1])
  obtain ⟨r1, r2, r3⟩ := thru t k (by rw [z]; exact Classical.epsilon_spec (s.2 y u).1.1.exists) x
  exact ⟨fun q => Cfg.q_know h n q a _ r1 r2 r3, fun q => Cfg.s_know h n q v _ r1 r2 r3⟩
/-- The twin theorem with history and service. Terms: proofs; folds; order; late pairs; history; service -/
theorem twinH (k : (HiddenChild.okAll (HiddenChild.chid c.chid) && CompiledPolyTest.omOk (HiddenChild.SP c.chid) && (ServiceTables.okAll (ServiceTables.chid c.chid) && ServicePolyTest.omOk (ServiceTables.SP c.chid))) = true) (Q : ℕ) : let n : ℝ := #g.R.ids.toFinset
    (rf (Wi ⊕ Rows.In) Cell).Rare (fun E => let D := pull .inl E; let G := pull .inr E; ¬ (g.Ends kg D ∧ g.Slots c h D G ∧ Cfg.AllK c.chid G ∧ Cfg.AllSK c.chid G)) ∅ Q ((Q * (1 / 2 ^ 132) + 2049 * (Q + Q ^ 2 / 2) / 2 ^ 256) +
    (Q * (n * (1 / 2 ^ 184)) + (2049 + n * 66) * (Q + Q ^ 2 / 2) / 2 ^ 256) + ((2048 * Q + 2049 * (Q ^ 2 / 2)) / 2 ^ 256 + Q ^ 2 / 2 / 2 ^ 256) + (Q * (1 / 2 ^ 160) + Q ^ 2 / 2 / 2 ^ 256) + (Q * (1 / 2 ^ 140) + Q ^ 2 / 2 / 2 ^ 256)) := by
  simp only [Bool.and_eq_true, CompiledPolyTest.omOk_eq, ServicePolyTest.omOk_eq] at k
  refine CipherLift.Rare.imp (fun _ u => by_contra fun v => u ?_) (CipherLift.Rare.or (CipherLift.Rare.or (Rare.pull (ι := .inl) (twinB t Q)) (Rare.pull (ι := .inr) (HiddenChild.all_rf k.1.1 k.1.2 Q))) (Rare.pull (ι := .inr) (ServiceTables.all_rf k.2.1 k.2.2 Q)))
  simp only [not_or, not_not] at v; exact ⟨v.1.1, slots h t v.1.1.1.1 v.1.2 v.2, v.1.2, v.2⟩
omit t
/-- tables stay, in the same oracle -/
theorem stayH {α} (A : OP (Wi ⊕ Rows.In) _ α) {Q : ℕ} (a : ∀ ω, (A.calls ((rf _ Cell).ans ω)).length ≤ Q) : (rf _ Cell).PrC ∅ (fun ω => CipherLift.Late (rf _ Cell) (fun E e => ∃ x, Function.Embedding.inl x = e.1 ∧
    ∃ n v, g.R.Named (· ∈ pull .inl E) n v ∧ ¬ g.R.Named (fun u => u = (x, e.2) ∨ u ∈ pull .inl E) n v) ω A ∅) ≤ (2048 * Q + 2049 * (Q ^ 2 / 2)) / 2 ^ 256 :=
  pr_pull (fun η ω => ((simI_ok (R := fun _ => True) (H := fun D e => ∃ n v, g.R.Named (· ∈ D) n v ∧ ¬ g.R.Named (fun u => u = e ∨ u ∈ D) n v) η ω A).2 ∅).2) fun η => by
    simpa only [mem_insert, show pull _ ∅ = ∅ from preimage_empty] using g.R.stay (simI .inl η A) fun ω => (simI_ok (R := fun _ => True) (H := fun _ _ => True) η ω A).1.trans (a _)
#print axioms twinH
#print axioms stayH
end RecursiveGate.Gt

import RecursiveGate.FreshCipherCalls
import RecursiveGate.ClosedLift
import LedgerRules.ConfigEventAll
import ServiceChild.WitnessDecode
/-! One random function with cells of several kinds: an event on the cells of one kind keeps its bound, at all calls. The history and service steps (the ledger model's knowH, child_know) for a random function. -/
open Finset Classical
set_option maxRecDepth 8000
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs
section
variable {A C O β : Type} (ι : A ↪ C)
/-- the entries of one kind -/
noncomputable def pull (D : Finset (C × O)) : Finset (A × O) := D.preimage (fun e => (ι e.1, e.2)) fun _ _ _ _ e => Prod.ext (ι.2 (Prod.mk.inj e).1) (Prod.mk.inj e).2
theorem mem_pull {ι : A ↪ C} {D : Finset (C × O)} {x} : x ∈ pull ι D ↔ (ι x.1, x.2) ∈ D := mem_preimage
/-- calls of other kinds are answered by η -/
noncomputable def simI (η : C → O) : OP C (C × O) β → OP A (A × O) β
  | .ret b => .ret b
  | .ask q k => if h : ∃ a, ι a = q then .ask h.choose fun e => simI η (k (q, e.2)) else simI η (k (q, η q))
variable {ι} [Fintype A] [Fintype C] [Fintype O] [Nonempty O] {R : Finset (A × O) → Prop} {H : Finset (A × O) → A × O → Prop}
theorem simI_ok (η ω) (P : OP C (C × O) β) : let m := Function.extend ι ω η; ((simI ι η P).calls ((rf A O).ans ω)).length ≤ (P.calls ((rf C O).ans m)).length ∧ ∀ D, ((rf C O).Ever (fun D => R (pull ι D)) m P D → (rf A O).Ever R ω (simI ι η P) (pull ι D)) ∧
    (RecursiveGate.CipherLift.Late (rf C O) (fun D e => ∃ a, ι a = e.1 ∧ H (pull ι D) (a, e.2)) m P D → RecursiveGate.CipherLift.Late (rf A O) H ω (simI ι η P) (pull ι D)) := by
  intro m; induction P with
  | ret => exact ⟨le_rfl, fun _ => ⟨id, id⟩⟩
  | ask q k i =>
    rw [simI]; split
    · next h =>
      have e := h.choose_spec; generalize h.choose = a at e; subst e
      have v : m (ι a) = ω a := ι.2.extend_apply ..
      have p : ∀ D : Finset _, pull ι (insert (ι a, ω a) D) = insert (a, ω a) (pull ι D) := fun D => Finset.ext fun x => by simp [mem_pull, Prod.ext_iff]
      simp only [OP.calls, Ideal.Ever, RecursiveGate.CipherLift.Late, v, List.length_cons, ← p]
      exact ⟨Nat.succ_le_succ (i _).1, fun D => ⟨.imp_right ((i _).2 _).1, .imp (fun ⟨_, e, y⟩ => ι.2 e ▸ y) ((i _).2 _).2⟩⟩
    next h =>
    have v : m q = η q := Function.extend_apply' _ _ _ h
    have p : ∀ D : Finset _, pull ι (insert (q, η q) D) = pull ι D := fun D => Finset.ext fun x => by simp only [mem_pull, mem_insert, or_iff_right_iff_imp]; exact fun e => (h ⟨_, (Prod.mk.inj e).1⟩).elim
    simp only [OP.calls, Ideal.Ever, RecursiveGate.CipherLift.Late, v, List.length_cons]
    exact ⟨Nat.le_succ_of_le (i _).1, fun D => ⟨fun y => y.elim (fun r => by cases simI ι η (k (q, η q)); exacts [r, .inl r]) (p D ▸ ((i _).2 _).1), fun y => p D ▸ ((i _).2 _).2 (y.resolve_left fun ⟨a, e, _⟩ => h ⟨a, e⟩)⟩⟩
theorem pr_pull {E : (C → O) → Prop} {F : (C → O) → (A → O) → Prop} {b} (h : ∀ η ω, E (Function.extend ι ω η) → F η ω) (l : ∀ η, (rf A O).PrC ∅ (F η) ≤ b) : (rf C O).PrC ∅ E ≤ b := by
  simp only [Ideal.PrC_empty, Ideal.Pr] at l ⊢
  have a : (0 : ℝ) < Fintype.card (rf A O).Ω := Nat.cast_pos.2 Fintype.card_pos
  have c : #(({ω | E ω} : Finset (rf C O).Ω) ×ˢ (univ : Finset (rf A O).Ω)) ≤ #((univ : Finset (rf C O).Ω).sigma fun η => ({ω | F η ω} : Finset (rf A O).Ω)) := by
    have k : ∀ (ω : C → O) (α : A → O), Function.extend ι (ω ∘ ι) (Function.extend ι α ω) = ω := fun ω α => funext fun q => if u : ∃ a, ι a = q then by obtain ⟨a, rfl⟩ := u; exact ι.2.extend_apply .. else by rw [Function.extend_apply' _ _ _ u, Function.extend_apply' _ _ _ u]
    refine card_le_card_of_injOn (fun p => ⟨Function.extend ι p.2 p.1, p.1 ∘ ι⟩) (fun p m => mem_sigma.2 ⟨mem_univ _, mf.2 ⟨mem_univ _, h _ _ ((k ..).symm ▸ (mf.1 (mem_product.1 m).1).2)⟩⟩) fun p _ q _ e => ?_
    obtain ⟨x, y⟩ := Sigma.mk.inj e
    exact Prod.ext (by rw [← k p.1 p.2, x, eq_of_heq y, k]) (by rw [← Function.extend_comp ι.injective p.2 p.1, x, Function.extend_comp ι.injective])
  rw [card_product, card_sigma, card_univ] at c
  refine (div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)).2 (le_of_mul_le_mul_right (le_trans (by exact_mod_cast c) ((sum_le_card_nsmul _ _ _ fun η _ => (div_le_iff₀ a).1 (l η)).trans (le_of_eq (by rw [nsmul_eq_mul, card_univ]; ring)))) a)
theorem Rare.pull {Q b} (h : (rf A O).Rare R ∅ Q b) : (rf C O).Rare (fun D => R (pull ι D)) ∅ Q b := fun β P q =>
  pr_pull (fun η ω => ((simI_ok (H := fun _ _ => True) η ω P).2 ∅).1) fun η => by convert h β (simI ι η P) fun ω => (simI_ok (R := R) (H := fun _ _ => True) η ω P).1.trans (q _); exact preimage_empty
end
open TowerField Rows
open ChildLayoutSteps (Cell)
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
def Fn (D : Finset (In × Cell)) : Prop := ∀ z c c', (z, c) ∈ D → (z, c') ∈ D → c = c'
theorem ChildLayoutSteps.know_rf {α : Type} {N : ChildLayoutSteps.HF} {p : IOP (List K) Cell (List K) α} {Φ ε} (s : p.Safe ε Φ []) (e : 0 ≤ ε) (Q : ℕ) : (rf In Cell).Rare (fun D => ¬ (Fn D ∧ N.Know p Φ D)) ∅ Q (Q * ε + Q ^ 2 / 2 / 2 ^ 256) := Ideal.rare _ (fun _ => id) fun A a => by
  rw [Ideal.PrC_empty]
  refine (Ideal.Pr_mono _ fun ω c => by_contra fun n => c ?_).trans ((rb_bound (Bad := N.fmt.Bad ε (fun _ => ChildLayoutSteps.norm p default) fun _ => Φ) N.wt e (fun B x => N.fmt.bad_density _ _ e B x) A a).trans (le_of_eq (by push_cast; ring)))
  have g := (rf In Cell).log_gr ω A ∅ fun _ m => (notMem_empty _ m).elim; have f : Fn _ := fun _ _ _ m m' => (g _ m).symm.trans (g _ m')
  exact ⟨f, fun a t => (t.acc f [] _ rfl rfl fun _ => .start).imp fun _ k => ⟨k, N.fmt.readout (fun _ _ => id) n (ChildLayoutSteps.norm_safe _ s) k⟩⟩
theorem CellExtract.know_rf {α : Type} {N : CellExtract.HF} {p : IOP (List K) Cell (List K) α} {Φ ε} (s : p.Safe ε Φ []) (e : 0 ≤ ε) (Q : ℕ) : (rf In Cell).Rare (fun D => ¬ (Fn D ∧ N.Know p Φ D)) ∅ Q (Q * ε + Q ^ 2 / 2 / 2 ^ 256) := Ideal.rare _ (fun _ => id) fun A a => by
  rw [Ideal.PrC_empty]
  refine (Ideal.Pr_mono _ fun ω c => by_contra fun n => c ?_).trans ((rb_bound (Bad := N.fmt.Bad ε (fun _ => CellExtract.norm p default) fun _ => Φ) N.wt e (fun B x => N.fmt.bad_density _ _ e B x) A a).trans (le_of_eq (by push_cast; ring)))
  have g := (rf In Cell).log_gr ω A ∅ fun _ m => (notMem_empty _ m).elim; have f : Fn _ := fun _ _ _ m m' => (g _ m).symm.trans (g _ m')
  exact ⟨f, fun a t => (t.acc f [] _ rfl rfl fun _ => .start).imp fun _ k => ⟨k, N.fmt.readout (fun _ _ => id) n (CellExtract.norm_safe _ s) k⟩⟩
end TowerProofs
namespace CompiledCircuits.HiddenChild
open TowerProofs LedgerRules.ChainCircuits.ChildWeights
attribute [local irreducible] text zs MaskedVerifierText.go okS checkAsk MaskedVerifierText.check ChildOpening.okH OmPolyForm.omOk ChildOpening.recOf in
/-- child_know for a random function, any Q, every moment -/
theorem all_rf {pk} (k : okAll (chid pk) = true) (o : OmPolyForm.omOk (SP pk) = true) (Q : ℕ) : (rf Rows.In TowerProofs.ChildLayoutSteps.Cell).Rare (¬ Cfg.AllK pk ·) ∅ Q (Q * (1 / 2 ^ 160) + Q ^ 2 / 2 / 2 ^ 256) := by
  refine RecursiveGate.CipherLift.Rare.imp (fun D => mt fun ⟨g, d⟩ T cap find pv m p L h => ⟨fun z y y' ⟨c, a, b⟩ ⟨c', a', b'⟩ => by cases g _ _ _ a a'; exact b.symm.trans b', fun w x => ?_⟩) (TowerProofs.ChildLayoutSteps.know_rf (N := MaskedVerifierText.hf (text (SP pk))) (know_sound k o) (by positivity) Q)
  have c := checkAsk_sound h
  have e := c.2.2 w x.1 x.2.2
  obtain ⟨a, y, z⟩ := MaskedVerifierText.rows_ex (fun _ _ _ _ _ _ y z => (if_pos ⟨rfl, by omega⟩).mp y) c.1 x.1 x.2.1 x.2.2 fun _ => e.1
  obtain ⟨tr, n, r⟩ := d a z; obtain ⟨f, b, r⟩ := r _ y
  exact ⟨e.2, (fol k o e.1).1, f, ⟨tr, a, n, y.1, b⟩, fun be => holds HiddenChild.gen (fun _ _ => HiddenFolds.cd_ex.choose_spec.1 _ _) be r⟩
end CompiledCircuits.HiddenChild
namespace CompiledCircuits.ServiceTables
open TowerProofs LedgerRules.ChainCircuits.ChildRows
attribute [local irreducible] text zs IndexedVerifierText.go okS checkAsk IndexedVerifierText.check ServiceOpening.okH ServiceOmPolys.omOk ServiceOpening.recOf in
/-- child_know for a random function, any Q, every moment -/
theorem all_rf {pk} (k : okAll (chid pk) = true) (o : ServiceOmPolys.omOk (SP pk) = true) (Q : ℕ) : (rf Rows.In TowerProofs.ChildLayoutSteps.Cell).Rare (¬ Cfg.AllSK pk ·) ∅ Q (Q * (1 / 2 ^ 140) + Q ^ 2 / 2 / 2 ^ 256) := by
  refine RecursiveGate.CipherLift.Rare.imp (fun D => mt fun ⟨g, d⟩ T cap find pv m p L h => ⟨fun z y y' ⟨c, a, b⟩ ⟨c', a', b'⟩ => by cases g _ _ _ a a'; exact b.symm.trans b', fun w x => ?_⟩) (TowerProofs.CellExtract.know_rf (N := IndexedVerifierText.hf (text (SP pk))) (know_sound k o) (by positivity) Q)
  have c := checkAsk_sound h
  have e := c.2.2 w x.1 x.2.2
  obtain ⟨a, y, z⟩ := IndexedVerifierText.rows_ex (fun _ _ _ _ _ _ y z => (if_pos ⟨rfl, by omega⟩).mp y) c.1 x.1 x.2.1 x.2.2 fun _ => e.1
  obtain ⟨tr, n, r⟩ := d a z; obtain ⟨f, b, r⟩ := r _ y
  exact ⟨e.2, (fol k o e.1).1, f, ⟨tr, a, n, y.1, b⟩, fun be => holds ServiceTables.gen (fun _ _ => AgreeCount.cd_ex.choose_spec.1 _ _) be r⟩
end CompiledCircuits.ServiceTables
#print axioms TowerProofs.Rare.pull
#print axioms CompiledCircuits.HiddenChild.all_rf
#print axioms CompiledCircuits.ServiceTables.all_rf

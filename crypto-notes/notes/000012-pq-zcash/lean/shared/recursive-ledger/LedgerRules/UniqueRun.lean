import LedgerRules.ExtractorAnyRun
/-! the run on a witness's words is unique, so the decode is one per WITNESS and replay finds it. -/
open Classical
namespace CompiledCircuits.MaskedVerifierText
open TowerField TowerProofs TowerProofs.ChildLayoutSteps
open Rows (In Out)
open CompiledCircuits.HiddenVerifierText (On Bd)
theorem spl {M R O : Type} : ∀ (r r' : List R) {p p' : List (Itm M R O)} {z z' : M}, r.map .root ++ .msg z :: p = r'.map .root ++ .msg z' :: p' → r = r' ∧ z = z' ∧ p = p'
  | [], [], _, _, _, _, h => by simpa using h
  | [], _ :: _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | _ :: r, _ :: r', _, _, _, _, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq, Itm.root.injEq] at h; obtain ⟨a, b, c⟩ := spl r r' h.2; exact ⟨by rw [h.1, a], b, c⟩
theorem spl' {M R O : Type} {r r' : List R} {p p' : List (Itm M R O)} {z z' : M} (h : p ++ [.msg z] ++ r.map .root = p' ++ [.msg z'] ++ r'.map .root) : r = r' ∧ z = z' ∧ p = p' := by
  have := congrArg List.reverse h
  simp only [List.reverse_append, ← List.map_reverse, List.reverse_singleton, List.singleton_append] at this
  simpa using spl _ _ this
theorem past_inj {N : HF} : ∀ {L L'}, N.past L = N.past L' → L = L'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [HF.past] at h
  | _ :: _, [], h => by simp [HF.past] at h
  | e :: L, e' :: L', h => by
    simp only [HF.past] at h; have h := List.append_inj' h rfl; obtain ⟨-, b, c⟩ := spl' h.1
    rw [past_inj c, Prod.ext b (by simpa using h.2 : e.2 = e'.2)]
theorem tx_one {N : HF} {C L z z'} (a : N.Tx C L z) (b : N.Tx C L z') (e : w8 z = w8 z') : z = z' := by
  have c : z.cv = z'.cv := by cases a <;> cases b <;> simp [*]
  have d : z.ct = z'.ct := a.is.1.1.1.trans b.is.1.1.1.symm
  obtain ⟨_, _, ⟨⟩, ⟨⟩⟩ := z; obtain ⟨_, _, ⟨⟩, ⟨⟩⟩ := z'; simp_all [w8, Rows.D.l]
variable {N : HF} {C : Log In Cell} {t : Text} {A : (ℕ → K) → Prop}
theorem reads_acc {l d n k v pre suf o} : ∀ {q a}, N.fmt.Acc C () (TowerProofs.ChildLayoutSteps.norm (reads l d n q a k) v) pre suf o → ∃ a', a ⊆ a' ∧ N.fmt.Acc C () (TowerProofs.ChildLayoutSteps.norm (k a') v) pre suf o
  | [], a, h => ⟨a, fun _ => id, h⟩
  | _ :: _, a, h => by
    rw [reads, TowerProofs.ChildLayoutSteps.norm] at h; cases h with | read _ _ h => exact (reads_acc h).imp fun _ x => ⟨fun _ m => x.1 (by simp [m]), x.2⟩
theorem ite_acc {c : Prop} {_ : Decidable c} {p : Tree} {v pre suf o} (h : N.fmt.Acc C () (TowerProofs.ChildLayoutSteps.norm (if c then p else .rej) v) pre suf o) : N.fmt.Acc C () (TowerProofs.ChildLayoutSteps.norm p v) pre suf o := by
  split at h; exact h; cases h
theorem step_acc {s l μ a v pre suf o} (h : N.fmt.Acc C () (TowerProofs.ChildLayoutSteps.norm (go t A (s :: l) μ a) v) pre suf o) : ∃ (z : In) (r : List (List In)) (z' : In) (c : Cell), ∃ suf' μ' a' v', suf = .msg z :: (r.map .root ++ .coin c :: suf') ∧
    N.fmt.Chain C () (pre ++ [.msg z] ++ r.map .root) z' ∧ C (z', c) ∧ a ++ (List.range' (256 * s.b + 168) 8).zip (pad 8 (w8 z)) ⊆ a' ∧ N.fmt.Acc C () (TowerProofs.ChildLayoutSteps.norm (go t A l μ' a') v') (pre ++ [.msg z] ++ r.map .root ++ [.coin c]) suf' o := by
  rw [go, TowerProofs.ChildLayoutSteps.norm] at h; cases h with | @send _ _ _ z _ _ h => ?_
  dsimp only at h; split at h
  · rw [TowerProofs.ChildLayoutSteps.norm] at h; cases h with | coin x y h => ?_
    obtain ⟨a', u, h⟩ := reads_acc (ite_acc h)
    exact ⟨z, [], _, _, _, _, a', _, rfl, by simpa using x, y, fun _ m => u (List.mem_append_left _ (List.mem_append_left _ m)), by simpa using h⟩
  · rw [TowerProofs.ChildLayoutSteps.norm] at h; cases h with | @commit _ _ _ r _ _ h => ?_
    rw [TowerProofs.ChildLayoutSteps.norm] at h; cases h with | coin x y h => ?_
    obtain ⟨a', u, h⟩ := reads_acc (ite_acc h)
    exact ⟨z, [r], _, _, _, _, a', _, rfl, x, y, fun _ m => u (List.mem_append_left _ (List.mem_append_left _ m)), h⟩
theorem nil_acc {μ a v pre suf o} (h : N.fmt.Acc C () (TowerProofs.ChildLayoutSteps.norm (go t A [] μ a) v) pre suf o) : suf = [] ∧ o = a := by
  rw [go] at h; split at h <;> cases h; exact ⟨rfl, rfl⟩
theorem go_sub : ∀ {l μ a v pre suf o}, N.fmt.Acc C () (TowerProofs.ChildLayoutSteps.norm (go t A l μ a) v) pre suf o → a ⊆ o
  | [], _, _, _, _, _, _, h => (nil_acc h).2 ▸ fun _ => id
  | _ :: _, _, _, _, _, _, _, h => by obtain ⟨_, _, _, _, _, _, _, _, -, -, -, u, h⟩ := step_acc h; exact fun _ m => go_sub h (u (List.mem_append_left _ m))
theorem w8_on {σ b} {z : In} (h : ∀ e ∈ (List.range' b 8).zip (pad 8 (w8 z)), σ e.1 = e.2) : w8 z = (List.range' b 8).map σ := by
  simp [w8, Rows.D.l, pad, List.range'] at h ⊢; simp [h]
theorem go_one (fn : ∀ z c c', C (z, c) → C (z, c') → c = c') {σ} : ∀ {l μ μ' a a' v v' pre suf suf' o o'}, N.fmt.Acc C () (TowerProofs.ChildLayoutSteps.norm (go t A l μ a) v) pre suf o → N.fmt.Acc C () (TowerProofs.ChildLayoutSteps.norm (go t A l μ' a') v') pre suf' o' → On σ o → On σ o' → suf = suf'
  | [], _, _, _, _, _, _, _, _, _, _, _, h, h', _, _ => (nil_acc h).1.trans (nil_acc h').1.symm
  | _ :: _, _, _, _, _, _, _, _, _, _, _, _, h, h', p, p' => by
    obtain ⟨z, r, y, c, _, _, _, _, rfl, ⟨L, x, e⟩, m, u, h⟩ := step_acc h
    obtain ⟨z', r', y', c', _, _, _, _, rfl, ⟨L', x', e'⟩, m', u', h'⟩ := step_acc h'
    obtain ⟨rfl, rfl, f⟩ := spl' e; obtain ⟨rfl, rfl, f'⟩ := spl' e'
    cases past_inj (f.symm.trans f')
    cases tx_one x x' ((w8_on fun e n => p e (go_sub h (u (List.mem_append_right _ n)))).trans (w8_on fun e n => p' e (go_sub h' (u' (List.mem_append_right _ n)))).symm)
    cases fn _ _ _ m m'
    rw [go_one fn h h' p p']
end CompiledCircuits.MaskedVerifierText
namespace CompiledCircuits.HiddenChild
open TowerField TowerProofs
attribute [local irreducible] text MaskedVerifierText.go DecW
theorem run_one {pk σ tr tr' γ} {P : OP _ (Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ} {ω} (a : RunOn pk (TowerProofs.ChildLayoutSteps.bun.ideal.log ω P ∅) σ tr) (b : RunOn pk (TowerProofs.ChildLayoutSteps.bun.ideal.log ω P ∅) σ tr') : tr = tr' :=
  have g := TowerProofs.ChildLayoutSteps.bun.ideal.log_gr ω P ∅ fun _ m => (Finset.notMem_empty _ m).elim
  have ⟨_, a, u⟩ := a; have ⟨_, b, v⟩ := b; MaskedVerifierText.go_one (fun _ _ _ m m' => (g _ m).symm.trans (g _ m')) a b u v
/-- one decode per witness, for every cipher -/
theorem got_one {pk σ f g γ} {P : OP _ (Rows.In × TowerProofs.ChildLayoutSteps.Cell) γ} {ω} (a : Got pk (TowerProofs.ChildLayoutSteps.bun.ideal.log ω P ∅) σ f) (b : Got pk (TowerProofs.ChildLayoutSteps.bun.ideal.log ω P ∅) σ g) : f = g :=
  have ⟨_, x, a, u, d⟩ := a; have ⟨_, y, b, v, e⟩ := b; d.one (run_one ⟨y, b, v⟩ ⟨x, a, u⟩ ▸ e)
#print axioms run_one
#print axioms got_one
end CompiledCircuits.HiddenChild

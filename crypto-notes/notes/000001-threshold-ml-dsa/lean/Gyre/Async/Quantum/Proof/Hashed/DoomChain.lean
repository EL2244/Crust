import Gyre.Async.Quantum.Proof.Hashed.DoomPlan
open Common
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
noncomputable section
namespace Gyre.Async.Hashed.Doom
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Classical
variable {L : Type} [Field L] [Algebra Fq L] {D D' : Db L} {x₀ x₀' x : In (V L)} {ws ws' : List (List (V L))}
  {es es' : List (In (V L) × Ans L)}

theorem Apart.mono (h : Apart D) (hs : D' ⊆ D) : Apart D' :=
  ⟨fun a ha b hb => h.fn a (hs ha) b (hs hb), fun ⟨a, ha, b, hb, e⟩ => h.heads ⟨a, hs ha, b, hs hb, e⟩⟩
theorem Apart.eq (h : Apart D) {a b} (ha : a ∈ D) (hb : b ∈ D) (e : (a.2.1 : ℕ) = b.2.1) : a = b :=
  h.fn a ha b hb (not_not.1 fun n => h.heads ⟨a, ha, b, hb, n, e⟩)
theorem Chain.sub (h : Chain D x₀ ws es x) (hs : ∀ e ∈ es, e ∈ D') : Chain D' x₀ ws es x := by
  induction h with
  | zero => exact .zero
  | tot ro _ => exact .tot ro (hs _ (by simp))
  | step w _ _ ih => exact .step w (ih fun e he => hs e (List.mem_append_left _ he)) (hs _ (by simp))
theorem Chain.mem (h : Chain D x₀ ws es x) : ∀ e ∈ es, e ∈ D := by
  induction h with
  | zero => simp
  | tot _ hy => simpa using hy
  | step w _ hy ih => exact fun e he => (List.mem_append.1 he).elim (ih e) fun k => List.mem_singleton.1 k ▸ hy
theorem Chain.mono (h : Chain D x₀ ws es x) (hs : D ⊆ D') : Chain D' x₀ ws es x := h.sub fun e he => hs (h.mem e he)
theorem Chain.len (h : Chain D x₀ ws es x) : es.length = ws.length := by
  induction h with
  | zero => rfl
  | tot => rfl
  | step w _ _ ih => simp [ih]
theorem Chain.inv (h : Chain D x₀ ws es x) : (ws = [] ∧ es = [] ∧ x = x₀) ∨
    (∃ y ro, (x₀, y) ∈ D ∧ ws = [[]] ∧ es = [(x₀, y)] ∧ x = .totals y.1 ro) ∨ ∃ ws' es' x' y w, Chain D x₀ ws' es' x' ∧
    (x', y) ∈ D ∧ ws = ws' ++ [w] ∧ es = es' ++ [(x', y)] ∧ x = .next y.1 (ws'.length + 1) w := by
  cases h with
  | zero => exact .inl ⟨rfl, rfl, rfl⟩
  | tot ro hy => exact .inr (.inl ⟨_, ro, hy, rfl, rfl, rfl⟩)
  | step w h hy => exact .inr (.inr ⟨_, _, _, _, w, h, hy, rfl, rfl, rfl⟩)
def Root : In (V L) → Prop | .next .. | .totals .. => False | _ => True
theorem Chain.unique (hD : Apart D) (r : Root x₀) (r' : Root x₀') (h : Chain D x₀ ws es x) (h' : Chain D x₀' ws' es' x) :
    x₀ = x₀' ∧ ws = ws' ∧ es = es' := by
  induction h generalizing ws' es' with
  | zero =>
    rcases h'.inv with ⟨rfl, rfl, e⟩ | ⟨_, _, -, -, -, e⟩ | ⟨_, _, _, _, _, -, -, -, -, e⟩
    · exact ⟨e, rfl, rfl⟩
    · exact (e ▸ r : Root (In.totals _ _)).elim
    · exact (e ▸ r : Root (In.next _ _ _)).elim
  | tot ro hy =>
    rcases h'.inv with ⟨-, -, e⟩ | ⟨_, _, hy', rfl, rfl, e⟩ | ⟨_, _, _, _, _, -, -, -, -, e⟩
    · exact (e ▸ r' : Root (In.totals _ _)).elim
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hD.eq hy hy' (In.totals.inj e).1)
      exact ⟨rfl, rfl, rfl⟩
    · cases e
  | step w _ hy ih =>
    rcases h'.inv with ⟨-, -, e⟩ | ⟨_, _, -, -, -, e⟩ | ⟨_, _, _, _, _, k, hy', rfl, rfl, e⟩
    · exact (e ▸ r' : Root (In.next _ _ _)).elim
    · cases e
    · obtain ⟨e1, -, rfl⟩ := In.next.inj e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hD.eq hy hy' e1)
      obtain ⟨a, rfl, rfl⟩ := ih k
      exact ⟨a, rfl, rfl⟩
theorem Chain.parts (h : Chain D x₀ ws es x) (h0 : part x₀ = some 0) (hl : ws.length ≤ 30) :
    part x = some ws.length ∧ ∀ n e, es[n]? = some e → part e.1 = some n := by
  induction h with
  | zero => exact ⟨h0, by simp⟩
  | tot => exact ⟨rfl, fun n e he => by
      rcases n with _ | n <;> simp at he
      exact he ▸ h0⟩
  | @step ws es x y w k _ ih =>
    rw [List.length_append, List.length_singleton] at hl ⊢
    obtain ⟨h1, h2⟩ := ih (by omega)
    refine ⟨if_pos ⟨by omega, hl⟩, fun n e he => ?_⟩
    by_cases hn : n < es.length
    · exact h2 n e ((List.getElem?_append_left hn).symm.trans he)
    · rw [List.getElem?_append_right (not_lt.1 hn)] at he
      obtain ⟨h3, rfl⟩ : n - es.length = 0 ∧ (x, y) = e := by
        rcases hk : n - es.length with _ | j <;> simp_all
      rw [h1, ← k.len]
      exact congrArg some (by omega)
theorem Chain.linked (h : Chain D x₀ ws es x) : ∀ n e, es[n]? = some e →
    ∃ b, (es.map (·.1) ++ [x])[n + 1]? = some b ∧ (e.2.1 : ℕ) ∈ names b := by
  induction h with
  | zero => simp
  | tot ro =>
    intro n e he
    rcases n with _ | n <;> simp at he
    exact ⟨_, rfl, he ▸ List.mem_toFinset.2 List.mem_cons_self⟩
  | @step ws es x y w k _ ih =>
    intro n e he
    by_cases hn : n < es.length
    · obtain ⟨b, h1, h2⟩ := ih n e ((List.getElem?_append_left hn).symm.trans he)
      refine ⟨b, ?_, h2⟩
      rw [List.map_append, List.getElem?_append_left (by simp; omega)]
      exact h1
    · rw [List.getElem?_append_right (not_lt.1 hn)] at he
      obtain ⟨h3, rfl⟩ : n - es.length = 0 ∧ (x, y) = e := by
        rcases hk : n - es.length with _ | j <;> simp_all
      refine ⟨.next y.1 (ws.length + 1) w, ?_, Finset.mem_singleton_self _⟩
      rw [List.getElem?_append_right (by simp; omega), show n + 1 - _ = 0 by simp; omega]
      rfl
theorem Chain.first (h : Chain D x₀ ws es x) : x₀ ∈ es.map (·.1) ++ [x] := by
  induction h with
  | zero => simp
  | tot => simp
  | step w _ _ ih => exact List.mem_append_left _ (by rwa [List.map_append])
theorem Chain.link {h : In (V L) → Ans L} : ∀ (j : ℕ) {ws es x} (v : List (V L)), Chain D x₀ ws es x → (x, h x) ∈ D →
    (∀ y ∈ linkPts h (h x) (ws.length + 1) v, (y, h y) ∈ D) → 2 * j ≤ v.length →
    ∃ ws' es' x', Chain D x₀ (ws ++ ws') (es ++ es') x' ∧ (x', h x') ∈ D ∧ ws'.length = j ∧ (∀ w ∈ ws', w.length = 2) ∧
      ws'.flatten = v.take (2 * j) ∧ h x' = Hashed.link h (h x) (ws.length + 1) (v.take (2 * j)) ∧
      (∀ i < j, es'[i]?.map (·.2) = some (Hashed.link h (h x) (ws.length + 1) (v.take (2 * i)))) ∧
      (es'.map (·.1) ++ [x'])[0]? = some x
  | 0, ws, es, x, v, k, hx, _, _ => ⟨[], [], x, by simpa using k, hx, rfl, by simp, rfl, rfl, by simp, rfl⟩
  | j + 1, ws, es, x, a :: b :: v, k, hx, hv, hl => by
    have k' := k.step [a, b] hx
    have e : (ws ++ [[a, b]]).length = ws.length + 1 := by simp
    obtain ⟨ws', es', x', h1, h2, h3, h4, h5, h6, h7, -⟩ := Chain.link j v k' (hv _ List.mem_cons_self)
      (fun y hy => hv y (List.mem_cons_of_mem _ (e ▸ hy))) (by simp at hl; omega)
    rw [e] at h6 h7
    refine ⟨[a, b] :: ws', (x, h x) :: es', x', by simpa using h1, h2, by simp [h3], by simpa using h4, ?_, h6, fun i hi => ?_, rfl⟩
    · rw [List.flatten_cons, h5]
      rfl
    · rcases i with _ | i
      · rfl
      · exact h7 i (by omega)
  | _ + 1, _, _, _, [], _, _, _, hl => by simp at hl
  | _ + 1, _, _, _, [_], _, _, _, hl => by simp at hl; omega
end Gyre.Async.Hashed.Doom

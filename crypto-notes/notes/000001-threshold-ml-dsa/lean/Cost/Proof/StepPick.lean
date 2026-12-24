import Cost.Proof.Step
import Cost.Proof.Switch
import Cost.Proof.Wire
/-! # A match on a tag, for programs, steps and counts of calls -/
noncomputable section
namespace Cost
open Classical Common Val
open scoped ENNReal
variable {Q α ε σ : Type} {R : Q → Type} {E : Library} {δ : ℝ≥0∞} {J : Port Q R} {v : Val} {tag c : Code} {k m n : ℕ} {r : Rep α}
  {cs : List Code} {k₀ : Val → Bool}

/-- The rule for any statement that allows more steps. -/
theorem Sim.picked {p : Prog Q R α} {P P' : α → Val × ℕ → ℕ → Prop} (h : run E tag v = pure (num k, m)) (hc : cs[k]? = some c)
    (H : Sim δ J P p (run E c v))
    (more : ∀ a y g d, d ≤ (k + 1) * (m + 3 * k.size + 6) → P a y g → P' a (y.1, y.2 + d) g) :
    Sim δ J P' p (run E (Cost.pick tag cs 0) v) := Sim.pick h hc (fun f hf => H.right f hf) more
theorem Ex.pick {p : Prog Q R α} (h : run E tag v = Pure.pure (num k, m)) (hc : cs[k]? = some c) (H : Ex E δ J v p r c n) :
    Ex E δ J v p r (pick tag cs 0) (n + (k + 1) * (m + 3 * k.size + 6)) :=
  ⟨H.out.picked h hc fun _ _ _ _ hd ⟨h1, h2⟩ => ⟨h1, by simp only; omega⟩⟩
/-- tag reads the input, and not the state. -/
theorem St.pick {Φ : σ → ℕ} {re : Rep ε} {S S' : Rep σ} {p : Steps ε σ R α} (h : run E tag v = Pure.pure (num k, m))
    (hc : cs[k]? = some c) (H : St E δ J Φ re v S p r S' c n) :
    St E δ J Φ re v S p r S' (pick (.comp tag .fst) cs 0) (n + (k + 1) * (m + 3 * k.size + 8)) := ⟨fun s t hS =>
  (H.out s t hS).picked (m := m + 2) (by
    rw [run]; change Prog.bind (run E tag v) _ = _; rw [h]; exact congrArg (fun j => Prog.ret (num k, j)) (by omega)) hc
    fun _ _ _ _ hd ⟨h1, h2, h3⟩ => ⟨h1, h2, by rw [show m + 2 + 3 * k.size + 6 = m + 3 * k.size + 8 by omega] at hd; simp only; omega⟩⟩
instance : Plain k₀ (pick tag [] k) 0 := ⟨fun _ _ => trivial⟩
instance {a b : ℕ} [h : Plain k₀ tag 0] [h' : Plain k₀ c a] [h'' : Plain k₀ (pick tag cs (k + 1)) b] :
    Plain k₀ (pick tag (c :: cs) k) (max a b) :=
  (inferInstance : Plain k₀ (.ite (.comp (.op .eq) (.pair tag (.num k))) c (pick tag cs (k + 1))) _).mono (by omega)
/-- A family of plain codes. -/
theorem plain_pick {a : ℕ} (h : Plain k₀ tag 0) : ∀ (cs : List Code) (i : ℕ), (∀ c ∈ cs, Plain k₀ c a) → Plain k₀ (pick tag cs i) a
  | [], _, _ => ⟨fun _ _ => trivial⟩
  | c :: cs, i, H => by
    have := H c List.mem_cons_self; have := plain_pick h cs (i + 1) fun c hc => H c (List.mem_cons_of_mem _ hc)
    exact (inferInstance : Plain k₀ (pick tag (c :: cs) i) _).mono (by omega)
end Cost

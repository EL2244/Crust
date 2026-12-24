import LargeTables.Proof.Join.Blank.Take

/-! # Turns that send or take a list -/
noncomputable section
namespace LargeTables.Run.Blank.Case
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
variable (c : Case)

theorem holds_nil {s : c.St} {j n} (no : ∀ k, s.1.stage j ≠ .stored k) : holds s j n = [] := by
  unfold holds; split
  · exact absurd ‹_› (no _)
  · rfl
/-- A result of key generation is collected. -/
theorem plain_collect {j n μ b u v} (h : c.Pair' μ b u v) (no : ∀ k, u.1.1.stage j ≠ .stored k) (t : c.Opens (.collect j n) u → Tied c.key.2 c.W μ b u.1.2) :
    c.Plain (.collect j n) μ b u v := by
  have no' (k) (e : v.1.1.stage j = .stored k) : False := by
    have := h.alike.homes.stage j
    rw [e] at this
    cases hu : u.1.1.stage j <;> simp only [hu, bare, reduceCtorEq] at this
    exact no _ hu
  obtain ⟨a, s, i, e⟩ := h.gathered no t
  refine ⟨_, _, ?_, ?_, h.ends a s h.stock i, e⟩
  · rw [turn_collect, c.holds_nil no, wired_nil, PMF.pure_map]
  · rw [turn_collect, c.holds_nil no', wired_nil, PMF.pure_map]
/-- The share at a store reads equal points on both sides. -/
theorem wired_shares {f f' : c.F.setting.Func} (e : Funcs c.C' f f') {x x' y y' : c.F.Stage} (hx : bare x = bare x') (hy : bare y = bare y') (w) :
    ∃ w', c.wired (c.shares f x y) w = .pure w' ∧ c.wired (c.shares f' x' y') w = .pure w' := by
  cases x <;> cases x' <;> simp only [bare, reduceCtorEq, Stage.listed.injEq] at hx <;> try exact ⟨w, rfl, rfl⟩
  cases y <;> cases y' <;> simp only [bare, reduceCtorEq] at hy <;> try exact ⟨w, rfl, rfl⟩
  obtain ⟨rfl, -⟩ := hx
  simp only [shares, wired_cons, wiredOne_share, PMF.pure_bind, wired_nil]
  refine ⟨_, rfl, ?_⟩
  rw [keyPoints_congr (C' := c.C') c.key.2 fun l hl => by rw [← e.known l hl, ← e.known l hl]]
theorem plain_take {j a y μ b u v} (h : c.Pair' μ b u v) : c.Plain (.take j a y) μ b u v := by
  obtain ⟨ea, s, i, e⟩ := h.taken j a y
  obtain ⟨w, e₁, e₂⟩ := c.wired_shares h.alike.funcs (h.alike.homes.stage j) (s.stage j) u.2
  refine ⟨_, _, ?_, ?_, h.ends (w := w) ea s rfl i, fun _ => e⟩
  · rw [turn_take, e₁, PMF.pure_map]
  · rw [turn_take, ← h.stock, e₂, PMF.pure_map]

end LargeTables.Run.Blank.Case

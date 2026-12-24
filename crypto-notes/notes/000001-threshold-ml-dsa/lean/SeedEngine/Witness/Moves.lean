import SeedEngine.Statement.Real
/-! # The honest parties read, take and show what the real world says

The controls of this folder play one batch on streams that are mostly zero. A bound survives each change that hides from the environment a
stream of a corrupt party, refuses a second run or keeps back a reply. These claims hold on each state. -/
noncomputable section
namespace SeedEngine.Witness.Moves
open Classical Common Setting

/-- Each stream with a corrupt end or holder is the one that the environment names, but for the streams of `C⁺`. -/
def Names : Prop := ∀ (G : Setting) [G.Chosen] (hid known : G.Table) n, let t := hid.mix known
  (∀ U ≠ G.plus, t.src n U = known.src n U ∧ t.side n U = known.side n U ∧ t.blind n U = known.blind n U) ∧ ∀ j ∈ G.corrupt, ∀ v,
    t.join n j v = known.join n j v ∧ t.join n v j = known.join n v j ∧ (∀ r, t.pad r n s(j, v) = known.pad r n s(j, v)) ∧
    (∀ w, t.verdict n w s(j, v) = known.verdict n w s(j, v)) ∧ ∀ r B, j ∈ B → t.cover r n B = known.cover r n B
/-- An honest party draws a salt whenever asked, whatever runs it has. A request passes its tests with corrupt targets too, and a start shows the
MAC for each other target. -/
def Starts : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (s : G.Real) i,
  (i ∉ G.corrupt → s.known.isSome → Common.Leaves (·.1.isSome) (engine X (.draw i) s)) ∧ ∀ x priv, ∀ y ∈ X.parse x,
    i ∈ y.prog.targets → s.salt i = some (y.salt i) → y.prog.allowed i priv → (∀ k l, ¬ y.prog.needs k l) → (∀ k c, y.prog.reads k c = none) →
    Common.Leaves (fun r => ∃ m ∈ r.1, ∀ v ∈ y.prog.targets, v ≠ i → m.2 v = (s.table y.prog).join m.1 i v) (engine X (.start i x priv) s)
/-- After the last round a preparer sends Verdict to each other target. A private reply is kept as given. A pass shows its result, and after a
first pass on the name the late values show. -/
def Shows : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (s : G.Real) i n,
  (∀ (L : G.Live) t y, L.req.prog.last ≤ L.view.len → i ∈ L.req.prog.preparers →
    Common.Leaves (fun r => ∃ m, r.1 = .verdict m ∧ ∀ w ∈ L.req.prog.targets, w ≠ i → m w = L.toward X t w i) (L.send X t i y)) ∧
  (∀ L p y, s.runs i n = .live L → L.req.prog.target p = some i → L.got p = none →
    Common.Leaves (fun r => ∃ L', r.2.runs i n = .live L' ∧ L'.got p = some y) (engine X (.aside i n p y) s)) ∧
  (∀ rid out, s.runs i n = .passed rid out → Common.Leaves (·.1 = some out) (engine X (.result i n) s)) ∧
  ∀ y ∈ s.joined i n, Passed s.runs y.2 → Common.Leaves (·.1.isSome) (engine X (.peek i n true) s)

theorem names : Names := fun G _ hid known n => by
  refine ⟨fun U h => by simp [Table.mix, pick, h], fun j h v => ?_⟩
  have a : ¬ Quiet s(j, v) := fun q => q j (by simp) h
  have b : ¬ Quiet s(v, j) := fun q => q j (by simp) h
  simp only [Table.mix, a, b, if_false, implies_true, true_and]
  exact fun r B m => if_neg fun d => Finset.disjoint_left.1 d m h
theorem starts : Starts := fun G _ X s i => by
  refine ⟨fun a b => ?_, fun x priv y hy a b c d e => ?_⟩
  · simp only [engine]
    rw [if_pos ⟨a, b⟩]
    exact fun _ => rfl
  · have fits : y.Fits i (s.salt i) priv (fun g k o => (s.memory i g k o).bind (·.address)) (s.stood i) := by simp [Request.Fits, a, b, c, d, e]
    simp only [engine, Option.mem_def.1 hy, if_pos fits]
    exact fun rid => ⟨_, rfl, fun v hv n => by dsimp only; rw [if_pos ⟨hv, n⟩]⟩
theorem shows : Shows := fun G _ X s i n => by
  refine ⟨fun L t y l p => ?_, fun L p y e a b => ?_, fun rid out e => ?_, fun y e p => ?_⟩
  · simp only [Live.send, if_neg (not_lt.2 l)]
    exact ⟨_, rfl, fun w a b => by simp [p, a, b]⟩
  · simp only [engine, e, a, b]
    exact ⟨_, by simp [put]; rfl, by simp⟩
  · simp only [engine, e]
    exact show _ = _ by simp [Run.result]
  · simp only [engine, Option.mem_def.1 e]
    exact show _ = _ by simp [p]
end SeedEngine.Witness.Moves

import LargeTables.Proof.Join.Blank.Plan

/-! # Families over the hidden masks, and what carries from one member to another -/
noncomputable section
namespace LargeTables.Run.Blank
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open scoped ENNReal

section Bare
variable {p : Profile} {F : Frame p} {x y : F.Stage}
theorem bare_idle (e : bare x = bare y) (h : x = .idle) : y = .idle := by subst h; cases y <;> simp_all [bare]
theorem bare_stored (e : bare x = bare y) {k} (h : x = .stored k) : y = .stored k := by subst h; cases y <;> simp_all [bare]
theorem bare_second (e : bare x = bare y) {l o} (h : x = .second l o) : ∃ o', y = .second l o' := by subst h; cases y <;> simp_all [bare]
theorem bare_listed (e : bare x = bare y) {l a b z} (h : x = .listed l a b z) : ∃ a' b', y = .listed l a' b' z := by subst h; cases y <;> simp_all [bare]
theorem Homes.early {h h' : F.Home} (a : Homes h h') : Early h ↔ Early h' := by
  have one {h h' : F.Home} (s : h.seeded = h'.seeded) (st : ∀ j, bare (h'.stage j) = bare (h.stage j)) (e : Early h) : Early h' :=
    ⟨s ▸ e.1, fun j => ⟨fun l a b z hl => let ⟨a', b', w⟩ := bare_listed (st j) hl; (e.2 j).1 l a' b' z w, fun k hk => (e.2 j).2 k (bare_stored (st j) hk)⟩⟩
  exact ⟨one a.seeded fun j => (a.stage j).symm, one a.seeded.symm a.stage⟩
theorem Funcs.record {C' : Finset p.Party} {f f' : F.setting.Func} (a : Funcs C' f f') {rid B} (h : f.records rid = some B) :
    ∃ B', f'.records rid = some B' ∧ B'.x = B.x ∧ B'.prog = B.prog ∧ B'.first = B.first := by
  have := a.records rid
  rw [h] at this
  obtain ⟨B', e, v⟩ := Option.map_eq_some_iff.1 this.symm
  exact ⟨B', e, congrArg (·.x) v, congrArg (·.prog) v, congrArg (·.first) v⟩
theorem Funcs.record' {C' : Finset p.Party} {f f' : F.setting.Func} (a : Funcs C' f f') {rid B} (h : f'.records rid = some B) :
    ∃ B', f.records rid = some B' ∧ B'.x = B.x ∧ B'.prog = B.prog ∧ B'.first = B.first := by
  have := a.records rid
  rw [h] at this
  obtain ⟨B', e, v⟩ := Option.map_eq_some_iff.1 this
  exact ⟨B', e, congrArg (·.x) v, congrArg (·.prog) v, congrArg (·.first) v⟩
end Bare

namespace Case
variable (c : Case)
theorem dealtS : c.S.dealt.isSome = c.dealer := by cases h : c.dealer <;> simp [Over.star, h]
theorem dealtB : c.B.dealt.isSome = c.dealer := by cases h : c.dealer <;> simp [blank, h]
theorem lands {α : Type} {P : α → Prop} {x : O c.F α} (h : Lands P x) : ∀ r ∈ (fixed c.g x).support, P r := fun r hr => by
  rw [fixed_eq_lawWith, PMF.mem_support_map_iff] at hr
  obtain ⟨a, ha, rfl⟩ := hr; exact h.mem _ _ a ha
theorem movesS {x u} (h : c.Reached c.S u) : ∀ r ∈ (c.turn c.S x u).support, Moves c.C c.C' c.N c.X c.S (shownKey c.key) u.1 r.2.1 :=
  c.lands (right_moves (rewrites_setKey c.key) c.key c.dealtS x u h)
theorem movesB {x u} (h : c.Reached c.B u) : ∀ r ∈ (c.turn c.B x u).support, Moves c.C c.C' c.N c.X c.B (shownKey c.key) u.1 r.2.1 :=
  c.lands (right_moves (rewrites_blank _ _) c.key c.dealtB x u h)
theorem keepsS {x u} (h : c.Reached c.S u) {r} (hr : r ∈ (c.turn c.S x u).support) : c.Reached c.S r.2 ∧ (¬ c.Live u → ¬ c.Live r.2) :=
  ⟨Reach.step c.ok (rewrites_setKey c.key) h (c.movesS h r hr), fun n l => n (Reach.sound_of c.ok (rewrites_setKey c.key) c.dealtS h (c.movesS h r hr) l)⟩
/-- The invariant of the right side. -/
def Held (u : Right c.F) : Prop := c.Reached c.B u ∧ Keyed c.B (shownKey c.key) u.1.1
theorem keepsB {x u} (h : c.Held u) {r} (hr : r ∈ (c.turn c.B x u).support) : c.Held r.2 :=
  ⟨Reach.step c.ok (rewrites_blank _ _) h.1 (c.movesB h.1 r hr), Reach.keyed_step h.1 h.2 (c.movesB h.1 r hr)⟩

def val {n : ℕ} (μ : Fin 12 → Fin n) : Sums := fun k => (μ k).val
def Idle (s : Narrow → Right c.F) (j : c.p.Party) : Prop := ∀ μ, (s μ).1.1.stage j = .idle
/-- The family does not read the masks of rows that j leads. -/
def Free {n : ℕ} (s : (Fin 12 → Fin n) → Right c.F) (j : c.p.Party) : Prop := ∀ μ μ', (∀ k, ¬ Leads c.F c.C' (.inr k) j → μ k = μ' k) → s μ = s μ'
def Before (s : Narrow → Right c.F) (t : Wide → Right c.F) (k : ℝ≥0∞) : Prop := c.dealer = false ∧
  (∀ μ b, Alike c.C' c.key.2 (val μ) (val b) (s μ).1 (t b).1 ∧ (s μ).2 = (t b).2) ∧ (∀ μ, Early (s μ).1.1) ∧
  (∀ j, c.Idle s j → c.Free s j ∧ c.Free t j) ∧ rateSums * ∏ j with c.Idle s j, rate c.F c.C' j ≤ k
def After (s : Narrow → Right c.F) (t : Wide → Right c.F) (k : ℝ≥0∞) : Prop := ∃ μ b u v, s = (fun _ => u) ∧ t = (fun _ => v) ∧
  Alike c.C' c.key.2 μ b u.1 v.1 ∧ u.2 = v.2 ∧ Tied c.key.2 c.W μ b u.1.2 ∧ (c.dealer ∨ ∃ g o g₂, Passed u.1.2 (.second g o) g₂) ∧ 1 ≤ k
def Fam (s : Narrow → Right c.F) (t : Wide → Right c.F) (k : ℝ≥0∞) : Prop := c.Before s t k ∨ c.After s t k

/-- What the other files show. -/
structure Facts : Prop where
  rate : ∀ j, 1 ≤ rate c.F c.C' j
  sums : 1 ≤ rateSums
  masks_split : ∀ j, (masks : PMF c.F.setting.Priv) = (unif Narrow).bind fun μ => masks.map (setSums c.C' j fun k => (μ k).val)
  widened_split : ∀ j, widened c.C' j = (unif Wide).bind fun b => (c.wideR j).map (setSums c.C' j fun k => (b k).val)
  masks_coupled : ∀ j, Coupled (fun x y => ∀ μ b, Masked c.C' c.key.2 j μ b (setSums c.C' j μ x) (setSums c.C' j b y)) (Blank.rate c.F c.C' j) 0 masks (c.wideR j)
  sums_coupled : ∀ w : Frame.Weights,
    Coupled (fun (μ : Narrow) (b : Wide) => ∀ k, ((b k).val : ℤ) = (μ k).val + tie c.key.2 w k) rateSums 0 (unif Narrow) (unif Wide)
  redraw : ∀ {β : Type} [Fintype β] [Nonempty β] (J : Fin 12 → Prop) (ψ : (Fin 12 → β) → (Fin 12 → β) → ℝ≥0∞),
    (∀ m m' n n', (∀ i, ¬ J i → m i = m' i) → (∀ i, J i → n i = n' i) → ψ m n = ψ m' n') →
    mean (unif (Fin 12 → β)) (fun m => mean (unif (Fin 12 → β)) (ψ m)) = mean (unif (Fin 12 → β)) fun m => ψ m m
  simple : ∀ {x : Move' c.F}, (match x with | .start .. | .collect .. | .take .. | .engine (.pass ..) => False | _ => True) →
    ∀ {μ b u v}, c.Pair' μ b u v → c.Sourced x u v
  start : ∀ {j y μ b u v}, c.Pair' μ b u v → ¬ c.Joins (.start j y) u → c.Sourced (.start j y) u v
  joins : ∀ {j y μ₀ b₀ u₀ v₀}, c.Pair' μ₀ b₀ u₀ v₀ → c.Joins (.start j (.first, y)) u₀ →
    ∃ φ φ' : c.F.setting.Priv → Right c.F → Option (c.F.Dg × ℕ) × Right c.F, ∀ μ b u v μ₁ b₁ μ₂ b₂, c.Pair' μ b u v → c.Pair' μ₁ b₁ u v₀ → c.Pair' μ₂ b₂ u₀ v →
      c.turn c.S (.start j (.first, y)) u = masks.map (φ · u) ∧ c.turn c.B (.start j (.first, y)) v = (widened c.C' j).map (φ' · v) ∧
      ∀ x x', Masked c.C' c.key.2 j μ b x x' → c.Ends μ b u (φ x u) (φ' x' v) ∧ (φ x u).2.1.1.stage j ≠ .idle ∧ (Early u.1.1 → Early (φ x u).2.1.1)
  collect : ∀ {j n μ b u v}, c.Pair' μ b u v → (∀ k, u.1.1.stage j ≠ .stored k) → (c.Opens (.collect j n) u → Tied c.key.2 c.W μ b u.1.2) →
    c.Plain (.collect j n) μ b u v
  take : ∀ {j a y μ b u v}, c.Pair' μ b u v → c.Plain (.take j a y) μ b u v
  pass : ∀ {i n e a y μ b u v}, c.Pair' μ b u v → c.Sourced (.engine (.pass i n e a y)) u v
  items : ∀ {j n k μ b u v}, c.Pair' μ b u v → u.1.1.stage j = .stored k → c.Sourced (.collect j n) u v

variable {c}
/-- Before list 2, members of a family are sound together. -/
theorem live_of {μ μ' b b' : Sums} {u u' v : Right c.F} (a : Alike c.C' c.key.2 μ b u.1 v.1) (a' : Alike c.C' c.key.2 μ' b' u'.1 v.1) (r : c.Reached c.S u)
    (r' : c.Reached c.S u') (hd : c.dealer = false) (e' : Early u'.1.1) (l : c.Live u) : c.Live u' := by
  rcases l with l | l
  · exact .inl l
  refine .inr ⟨fun rid B g o x hB ex => ?_, fun s => (e'.1 s).elim, fun k hk => ?_⟩
  · obtain ⟨B₁, h₁, x₁, -⟩ := a'.funcs.record hB
    obtain ⟨B₂, h₂, x₂, -⟩ := a.funcs.record' h₁
    have p₂ := r.second_first h₂ (x₂.trans (x₁.trans ex))
    have p' := r'.second_first hB ex
    rw [l.1 rid B₂ g o x h₂ (x₂.trans (x₁.trans ex)), trueOpened, trueOpened, funext (a.firsts g p₂).1.first, funext (a'.firsts g p').1.first]
  · have : c.S.dealt = none := by simp [Over.star, hd]
    obtain ⟨j, g, hj⟩ := (r'.2.made this).2.1 (.inl (by rw [hk]; simp))
    exact ((e'.2 j).2 g hj).elim
theorem opens_of {μ μ' b b' : Sums} {u u' v : Right c.F} (a : Alike c.C' c.key.2 μ b u.1 v.1) (a' : Alike c.C' c.key.2 μ' b' u'.1 v.1) {x} (o : c.Opens x u) :
    c.Opens x u' := by
  obtain ⟨j, n, g, o, l, o₁, g₂, rfl, h₁, h₂, h₃⟩ := o
  obtain ⟨o', h⟩ := bare_second ((a.homes.stage j).trans (a'.homes.stage j).symm) h₂
  exact ⟨j, n, g, o, l, o', g₂, rfl, by rw [a'.homes.runs, ← a.homes.runs, h₁], h, by rw [a'.funcs.passed, ← a.funcs.passed, h₃]⟩
/-- With a dealer no second batch passes. -/
theorem no_second {u : Right c.F} (r : c.Reached c.S u) (hd : c.dealer = true) {g o g₂} : ¬ Passed u.1.2 (.second g o) g₂ := by
  rintro ⟨rid, B, x, hB, ex, -⟩
  obtain ⟨-, ⟨i, hi⟩, all⟩ := r.1.record rid B hB
  obtain ⟨⟨n, hn⟩, -⟩ := all i hi
  have := (r.2.dealt c.key (by simp [Over.star, hd])).2.2.2.1 i n (.second g o) (by unfold Over.orderOf; rw [hn, Option.bind_some, hB, Option.bind_some, ex]; rfl)
  simp [size?] at this
theorem passed_grows {M : Mode c.F} {u u' : c.F.Home × c.F.setting.Func} (g : Grows M u u') {o d} (h : Passed u.2 o d) : Passed u'.2 o d := by
  obtain ⟨rid, B, x, hB, ex, hf⟩ := h
  obtain ⟨B', hB', -, -, -, e⟩ := g.records rid B hB
  exact ⟨rid, B, x, e d hf ▸ hB', ex, hf⟩
/-- After list 2 nobody joins a first batch. -/
theorem not_joins {u : Right c.F} (r : c.Reached c.S u) (h : c.dealer ∨ ∃ g o g₂, Passed u.1.2 (.second g o) g₂) {x} : ¬ c.Joins x u := by
  rintro ⟨j, y, rfl, hd, hj, idle, -⟩
  rcases h with h | ⟨g, o, g₂, rid, B, x, hB, ex, hf⟩
  · simp [hd] at h
  obtain ⟨⟨n, hn⟩, -⟩ := (r.1.record rid B hB).2.2 j ((r.1.first rid B g₂ hB hf).1 j hj)
  have := r.2.stage j
  rw [idle] at this
  simp [this n] at hn
end Case

end LargeTables.Run.Blank

import Refine.Nunatak.Proof.Keygen.HonestAlgebra
/-! # An honest proof on fixed answers -/
noncomputable section
namespace Refine.Nunatak.Keygen.Honest
open Classical Common _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open _root_.Nunatak.Engine

variable (H : Hashes)
/-- The weights and points of six digests. -/
def coinsAt (s : Str64) (g : Fin 6 → Str64) : (ℕ → field.E) × (Fin 5 → field.E) :=
  let c (h : List (ChainItem field)) := oracle H (.chain s h)
  let h₁ : List (ChainItem field) := [.dg (g 0), .pre (c [.dg (g 0)]).2.1, .dg (g 1)]
  let h₂ := h₁ ++ [.pt (c h₁).2.2, .dg (g 2)]
  let h₃ := h₂ ++ [.pt (c h₂).2.2, .dg (g 3)]
  let h₄ := h₃ ++ [.pt (c h₃).2.2, .dg (g 4)]
  let h₅ := h₄ ++ [.pt (c h₄).2.2, .dg (g 5)]
  (weightSeq (c [.dg (g 0)]).1, ![(c h₁).2.2, (c h₂).2.2, (c h₃).2.2, (c h₄).2.2, (c h₅).2.2])
/-- The six digests of a statement and levels. -/
def digestsAt (salt : Str32) (s : Str64) (p : Fin 3) (x : Dealt ⊕ ModPair) (lv : Levels field) : Fin 6 → Str64 :=
  let d (y : HashIn field) : Str64 := oracle H (.digest salt y)
  ![d (.statement s p x), d (.level s p 1 (lv 0)), d (.level s p 2 (lv 1)), d (.level s p 3 (lv 2)), d (.level s p 4 (lv 3)),
    d (.level s p 5 (lv 4))]
def saltAt (k : Str32) (p : Fin 3) (δ : Str64) : Str32 := if p = 0 then k else oracle H (.salt k δ)
variable {H} {own : Bytes} {st : State H}
theorem run_coinsOf (g) : run H own (st.coinsOf g) = some (coinsAt H st.sid g) := rfl
theorem run_saltOf (p δ) : run H own (st.saltOf p δ) =
    some (saltAt H ((record H (st.keys (st.lacker (PState.secondPair p))) st.sid).salt p) p δ) := by
  unfold PState.saltOf saltAt
  rw [run_bind, run_values, Option.bind_some]
  dsimp only
  split <;> rfl
theorem run_streamOf (p) : run H own (st.streamOf p) =
    some ((record H (st.keys (st.lacker (PState.firstPair p))) st.sid).proof p) := rfl
theorem run_pvOf (p) : run H own (st.pvOf p) =
    some ((record H (st.keys (st.lacker (PState.secondPair p))) st.sid).proof p 0) := rfl
theorem run_digestsOf {p δ salt} (e : run H own (st.saltOf p δ) = some salt) (x lv) :
    run H own (PState.digestsOf st p δ x lv) = some (digestsAt H salt st.sid p x lv) := by
  unfold PState.digestsOf
  rw [run_bind, e]; rfl
theorem run_final₁ {p tape} (e : run H own (st.streamOf p) = some tape) (u l g) : run H own (st.final₁ p u l g) =
    some (Check.pair₁ field.φ field.nodes (shape p) u l (coinsAt H st.sid g).1 (seq tape) (coinsAt H st.sid g).2,
      (coinsAt H st.sid g).2 4) := by
  unfold PState.final₁
  rw [run_bind, run_coinsOf, Option.bind_some]
  dsimp only
  rw [run_bind, e]; rfl
theorem run_final₂ {p δ salt pv} (e : run H own (st.saltOf p δ) = some salt) (e' : run H own (st.pvOf p) = some pv)
    (v l x lv) : run H own (st.final₂ p v l δ x lv) = let c := coinsAt H st.sid (digestsAt H salt st.sid p x lv)
      some (Check.pair₂ field.φ field.nodes (shape p) v l c.1 (fun i => seq (lv i)) pv c.2, c.2 4) := by
  unfold PState.final₂
  rw [run_bind, run_digestsOf e, Option.bind_some, run_bind, run_coinsOf, Option.bind_some]
  dsimp only
  rw [run_bind, e']; rfl

variable (H) (salt : Str32) (tape : Tape field) (pv : field.E) (s : Str64) (p : Fin 3) (u l₁ v l₂ : ℕ → Fq) (x : Dealt ⊕ ModPair)
theorem exists_proved : ∃ lv : Levels field, (let c := coinsAt H s (digestsAt H salt s p x lv)
      lv = levelsAt p u v l₁ l₂ c.1 (seq tape) pv c.2) ∧ ∀ own (st : State H) δ, st.sid = s → run H own (st.saltOf p δ) = some salt →
    run H own (st.streamOf p) = some tape → run H own (st.pvOf p) = some pv →
    run H own (st.prove p u l₁ v l₂ δ x) = some (lv, digestsAt H salt s p x lv) := by
  let d (y : HashIn field) : Str64 := oracle H (.digest salt y)
  let c (h : List (ChainItem field)) := oracle H (.chain s h)
  let g₀ := d (.statement s p x)
  let lv (pts : Fin 5 → field.E) := levelsAt p u v l₁ l₂ (weightSeq (c [.dg g₀]).1) (seq tape) pv pts
  let m₁ := lv 0 0
  let h₁ : List (ChainItem field) := [.dg g₀, .pre (c [.dg g₀]).2.1, .dg (d (.level s p 1 m₁))]
  let m₂ := lv ![(c h₁).2.2, 0, 0, 0, 0] 1
  let h₂ := h₁ ++ [.pt (c h₁).2.2, .dg (d (.level s p 2 m₂))]
  let m₃ := lv ![(c h₁).2.2, (c h₂).2.2, 0, 0, 0] 2
  let h₃ := h₂ ++ [.pt (c h₂).2.2, .dg (d (.level s p 3 m₃))]
  let m₄ := lv ![(c h₁).2.2, (c h₂).2.2, (c h₃).2.2, 0, 0] 3
  let h₄ := h₃ ++ [.pt (c h₃).2.2, .dg (d (.level s p 4 m₄))]
  let m₅ := lv ![(c h₁).2.2, (c h₂).2.2, (c h₃).2.2, (c h₄).2.2, 0] 4
  refine ⟨![m₁, m₂, m₃, m₄, m₅], funext fun i => ?_, fun own st δ e₀ e₁ e₂ e₃ => ?_⟩
  · fin_cases i <;> refine levelsAt_reads _ _ _ _ _ _ _ _ _ fun k hk => ?_ <;> fin_cases k <;>
      first | rfl | exact absurd hk (by decide)
  · subst e₀
    unfold PState.prove
    rw [run_bind, e₁, Option.bind_some, run_bind, e₂, Option.bind_some, run_bind, e₃, Option.bind_some]
    rfl
/-- The levels of an honest prover. -/
def proved : Levels field := (exists_proved H salt tape pv s p u l₁ v l₂ x).choose
theorem run_prove {own} {st : State H} {δ} (e₀ : st.sid = s) (e₁ : run H own (st.saltOf p δ) = some salt)
    (e₂ : run H own (st.streamOf p) = some tape) (e₃ : run H own (st.pvOf p) = some pv) :
    run H own (st.prove p u l₁ v l₂ δ x) = some (proved H salt tape pv s p u l₁ v l₂ x,
      digestsAt H salt s p x (proved H salt tape pv s p u l₁ v l₂ x)) :=
  (exists_proved H salt tape pv s p u l₁ v l₂ x).choose_spec.2 own st δ e₀ e₁ e₂ e₃
theorem proved_fit : LevelsFit p (proved H salt tape pv s p u l₁ v l₂ x) := fun i k h => by
  rw [proved, (exists_proved H salt tape pv s p u l₁ v l₂ x).choose_spec.1]; exact levelsAt_fit _ _ _ _ _ _ _ _ _ i k h
theorem proved_pass (h : Check.Holds (shape p) u v l₁ l₂) : let lv := proved H salt tape pv s p u l₁ v l₂ x
    let c := coinsAt H s (digestsAt H salt s p x lv)
    Passes (G := field) (Check.pair₁ field.φ field.nodes (shape p) u l₁ c.1 (seq tape) c.2, c.2 4)
      (Check.pair₂ field.φ field.nodes (shape p) v l₂ c.1 (fun i => seq (lv i)) pv c.2, c.2 4) := by
  intro lv c
  have e : lv = levelsAt p u v l₁ l₂ c.1 (seq tape) pv c.2 := (exists_proved H salt tape pv s p u l₁ v l₂ x).choose_spec.1
  refine ⟨rfl, ?_⟩
  have := levelsAt_pass h c.1 (seq tape) pv c.2
  rwa [← e] at this

end Refine.Nunatak.Keygen.Honest

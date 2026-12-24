import LargeTables.Proof.Engine.Swap.Law
import LargeTables.Proof.Engine.Peeks.Tools

/-! The world of the simulator's values, with the hidden values of the functionality drawn first. -/
noncomputable section
namespace LargeTables.Engine.Swap
open Finset Function Classical Common LargeTables.Setting
open scoped ENNReal
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {z : Pub G} {τ : Log G}

/-- The name of a first pass. -/
def key : Peek G → Option G.Dg | .first _ S _ => if h : ∃ p, ∃ j, S.runs j = some p then some h.choose.L.rid else none | _ => none
variable (C C') in
def ansAt (v : G.Vals) (ω : Omega G) : (q : Peek G) → PMF q.Ans
  | .first Pr S y => pure (if Pr.Within (S.shift C C' ω.1 Pr) then
      some (Pr.outs C' (Pr.run (Pr.start C' y S.priv (pick Pr v) (S.shift C C' ω.1 Pr)) Pr.depth) (S.vectors C C' true ω.1)) else none)
  | q => wideAnswer C C' true ω q
variable (C C') in
def fixed (r : G.Dg → G.Vals) : Peeks.World (Peek.Ans (G := G)) (Omega G) :=
  ⟨unif _, fun ω q => ansAt C C' ((key q).elim (Classical.arbitrary _) r) ω q⟩
theorem key_first (F : Facts C X z τ) {Pr S y m} (h : ⟨.first Pr S y, m⟩ ∈ τ) {j p} (hp : S.runs j = some p) : key (.first Pr S y) = some p.L.rid := by
  obtain ⟨_, p₀, -, -, -, B, -⟩ := F.firsts Pr S y m h
  have rid {l q} (hq : S.runs l = some q) : q.L.rid = p₀.L.rid := by
    obtain ⟨q', a, -, e, -⟩ := B l q hq
    simp only [Option.mem_def, Pub.past, Option.map_eq_some_iff, Option.bind_eq_some_iff] at a
    obtain ⟨⟨q'', st⟩, ⟨n, h1, h2⟩, rfl⟩ := a
    obtain ⟨p', a', h3, h4⟩ := F.run _ l n h1
    cases h2.symm.trans h3
    rw [e]; exact h4
  have ex : ∃ p, ∃ j, S.runs j = some p := ⟨p, j, hp⟩
  obtain ⟨l, hl⟩ := ex.choose_spec
  rw [key, dif_pos ex, rid hl, rid hp]
theorem mean_fixed (F : Facts C X z τ) (ω : Omega G) :
    mean (unif (G.Dg → G.Vals)) (fun r => (fixed C C' r).weight ω τ) = (wide C C' true).weight ω τ := by
  have := mean_prod (τ.map fun e : (q : Peek G) × q.Ans => (key e.1, fun v => (ansAt C C' v ω e.1).1 e.2)) ?_ ?_
  · simp only [List.map_map, Function.comp_def] at this
    refine this.trans (congrArg List.prod (List.map_congr_left fun e _ => ?_))
    obtain ⟨q, a⟩ := e
    cases q with
    | first Pr S y =>
      simp only [ansAt, wide, wideAnswer, answer, if_true]
      split_ifs
      · exact mean_pick Pr (fun v => (pure (some (Pr.outs C' (Pr.run (Pr.start C' y S.priv v (S.shift C C' ω.1 Pr)) Pr.depth)
          (S.vectors C C' true ω.1))) : PMF _) a)
      · exact mean_const ..
    | _ => exact mean_const ..
  · rw [List.filterMap_map, List.Nodup, List.pairwise_filterMap, List.pairwise_iff_getElem]
    intro i i' hi hi' lt b hb b' hb' e
    subst e
    have first {n} (hn : n < τ.length) (h : b ∈ key τ[n].1) : ∃ Pr S y j p, τ[n].1 = .first Pr S y ∧ S.runs j = some p ∧ p.L.rid = b := by
      have mem := List.getElem_mem hn
      generalize τ[n] = e at h mem
      obtain ⟨q, a⟩ := e
      cases q with
      | first Pr S y =>
        obtain ⟨j, p, hp, -⟩ := F.firsts Pr S y a mem
        exact ⟨Pr, S, y, j, p, rfl, hp, Option.some.inj ((key_first F mem hp).symm.trans h)⟩
      | _ => cases h
    obtain ⟨Pr, S, y, j, p, a, c, d⟩ := first hi hb
    obtain ⟨Pr', S', y', j', p', a', c', d'⟩ := first hi' hb'
    exact lt.ne (congrArg Fin.val (F.onceFirst ⟨i, hi⟩ ⟨i', hi'⟩ _ _ _ _ _ _ _ _ _ _ a a' c c' (d.trans d'.symm)))
  · intro x hx none v v'
    obtain ⟨⟨q, a⟩, he, rfl⟩ := List.mem_map.1 hx
    cases q with
    | first Pr S y =>
      obtain ⟨j, p, hp, -⟩ := F.firsts Pr S y a he
      cases (key_first F he hp).symm.trans none
    | _ => rfl
end LargeTables.Engine.Swap

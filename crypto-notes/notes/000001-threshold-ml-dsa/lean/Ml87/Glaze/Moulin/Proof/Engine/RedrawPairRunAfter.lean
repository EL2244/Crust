import Ml87.Glaze.Moulin.Proof.Engine.RedrawMate
import Ml87.Glaze.Moulin.Proof.Engine.RedrawPairBase
-- A copy of `Moulin.Proof.Engine.RedrawPairRunAfter`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {i : ℕ} {u u' : Secrets}

variable {w w' : World G} {c : ℕ} {a a' : Run G} {μ μ' : Mode F} {y y' : Halt G (Option (Kept G))}
theorem given_early (h : a.dg.2.length ≤ 1) (δ : Dealt) :
    a.given = a.given + if 2 ≤ a.dg.2.length then δ else 0 := by rw [if_neg (by omega), add_zero]
theorem after_same (hA : Almost ρ i u u' c w w') (hm : ¬ Moved i c a) (hU : a.Leads → ¬ Under i a.dg) (hk : a.kept = none)
    (hμ : μ'.stops = μ.stops) (early : ¬ a.Leads → a.dg.2.length ≤ 1 → y = .inl none ∨ ∃ m k, y = .inr (m, k) ∧
      ∀ r r', Akin (shift ρ u u' a.dg.1 (some a.party)) m.echo r r' → Mates ρ u u' a.dg.1 a.party (k r) (k r')) :
    (w.after μ c a y).1 = (w'.after μ' c a y).1 ∧ Linked ρ i u u' (w.after μ c a y).2 (w'.after μ' c a y).2 := by
  have tag (e : Echo) (z k) : retag ρ i u u' ⟨a.party, e, a.dg, z, k⟩ = ⟨a.party, e, a.dg, z, k⟩ :=
    if_neg fun t => hU t.1 t.2.2
  have idle : Rel ρ i u u' c { a with wait := none } { a with wait := none } := ⟨fun _ => rfl, fun t =>
    let t := t.resolve_left hm
    ⟨rfl, given_early (a := a) t.2 _, .none, by simp [hk], fun l => absurd l t.1⟩⟩
  rcases y with (_ | κ) | ⟨m, k⟩
  · exact ⟨rfl, hA.put idle (τ := []) rfl⟩
  · simp only [World.after, hμ]
    split
    · exact ⟨rfl, hA.put idle (τ := []) rfl⟩
    · refine ⟨rfl, hA.put ⟨fun _ => rfl, fun t => ?_⟩ (by simp only [List.map_cons, List.map_nil, tag])⟩
      have t := t.resolve_left hm
      rcases early t.1 t.2 with e | ⟨_, _, e, _⟩ <;> cases e
  · simp only [World.after]
    refine ⟨trivial, hA.put ?_ (by simp only [List.map_map, Function.comp_def, tag])⟩
    refine ⟨fun _ => rfl, fun t => ?_⟩
    have t := t.resolve_left hm
    obtain e | ⟨_, _, e, h⟩ := early t.1 t.2 <;> cases e
    exact ⟨rfl, given_early (a := a) t.2 _, .some ⟨rfl, h⟩, by simp [hk], fun l => absurd l t.1⟩
theorem after_meets (hA : Almost ρ i u u' c w w') (hm : Moved i c a) {g : Dealt} {k₀}
    (hg : g = a.given + if 2 ≤ a.dg.2.length then shift ρ u u' a.dg.1 (some a.party) else 0) (hk : a.kept = none)
    (hs : a.Leads → Static ρ u u' a.dg.1) (hU : ∀ m k, y = .inr (m, k) → m.echo = some .one → a.Leads → Under i a.dg)
    (hμ : ∀ κ, y = .inl (some κ) → y' = .inl (some (move ρ u u' a.dg.1 a.party κ)) → Agrees ρ u u' a.dg.1 a.party κ →
      (μ'.stops { a with given := g, wait := k₀ } (move ρ u u' a.dg.1 a.party κ) ↔ μ.stops a κ))
    (h : Meets (if (honest a.dg.1.old).head? = some a.party then shift ρ u u' a.dg.1 else 0) (shift ρ u u' a.dg.1 (some a.party))
      (Fails ρ u u' a.dg.1 a.party) (Fails ρ u u' a.dg.1 a.party) (fun o o' => o' = o.map (move ρ u u' a.dg.1 a.party) ∧
        ∀ κ ∈ o, Agrees ρ u u' a.dg.1 a.party κ) y y') :
    (w.after μ c a y).1 = (w'.after μ' c { a with given := g, wait := k₀ } y').1 ∧
      Linked ρ i u u' (w.after μ c a y).2 (w'.after μ' c { a with given := g, wait := k₀ } y').2 := by
  have idle : Rel ρ i u u' c { a with wait := none } { a with given := g, wait := none } :=
    ⟨fun t => absurd hm t, fun _ => ⟨rfl, hg, .none, by simp [hk], hs⟩⟩
  rcases y with o | ⟨m, k⟩ <;> rcases y' with o' | ⟨m', k'⟩
  · obtain ⟨rfl, ha⟩ := h
    rcases o with _ | κ
    · exact ⟨rfl, hA.put idle (τ := []) rfl⟩
    · simp only [World.after, Option.map_some, hμ κ rfl rfl (ha κ rfl)]
      split
      · exact ⟨rfl, hA.put idle (τ := []) rfl⟩
      · refine ⟨rfl, hA.put ?_ (by simp [retag])⟩
        exact ⟨fun t => absurd hm t, fun _ => ⟨rfl, hg, .none, ⟨rfl, ha⟩, hs⟩⟩
  · exact h.elim
  · exact h.elim
  · obtain ⟨e, h⟩ := h
    simp only [Alike] at e; subst e
    simp only [World.after]
    refine ⟨?_, hA.put ?_ ?_⟩
    rotate_left
    · exact ⟨fun t => absurd hm t, fun _ => ⟨rfl, hg, .some ⟨rfl, h⟩, by simp [hk], hs⟩⟩
    rotate_left
    · congr 2; funext j
      split
      · rename_i hj
        rw [Pi.add_apply]
        split
        · split
          · rename_i l; rw [(hs l).2 j hj, add_zero]
          · exact (add_zero _).symm
        · exact (add_zero _).symm
      · rfl
    · simp only [List.map_map]
      refine List.map_congr_left fun e he => ?_
      have he : m.echo = some e := (Option.mem_filter_iff.1 (Option.mem_toList.1 he)).1
      simp only [Function.comp, retag]
      by_cases e1 : e = .one
      · subst e1
        by_cases l : (honest a.dg.1.old).head? = some a.party
        · rw [if_pos he, if_pos l, if_pos ⟨l, rfl, hU m k rfl he l⟩]
        · rw [if_pos he, if_neg l, if_neg fun t => l t.1, add_zero]
      · rw [if_neg (by rw [he]; simpa using e1), if_neg fun t => e1 t.2.1, add_zero]
theorem after_lost (hc : c < w.runs.length) (hm : Moved i c a) (hk : a.kept = none)
    (h : Marked (Fails ρ u u' a.dg.1 a.party) y) : Lost ρ i u u' (w.after μ c a y).2 := by
  have idle : Lost ρ i u u' { w with runs := w.runs.set c { a with wait := none }, tags := [] ++ w.tags } :=
    ⟨c, _, List.getElem?_set_self hc, hm, by simp [Fails, hk], fun _ t => nomatch t⟩
  rcases y with (_ | κ) | ⟨m, k⟩
  · exact idle
  · simp only [World.after]
    split
    · exact idle
    · exact ⟨c, _, List.getElem?_set_self hc, hm, h, fun _ t => nomatch t⟩
  · exact ⟨c, _, List.getElem?_set_self hc, hm, by simp [Fails, hk], fun _ t => by cases t; exact h⟩
theorem Marked.symm {t : Task G} {j : Party G} (h : Marked (Fails ρ u u' t j) y) : Marked (Fails ρ u' u t j) y := by
  rcases y with o | z
  · exact fun κ hκ t => h κ hκ t.symm
  · exact fun r o l κ hκ t => h r o l κ hκ t.symm
theorem sound_move {κ : Kept G} (hl : a.Leads) (hκ : Agrees ρ u u' a.dg.1 a.party κ)
    (hσ : ∀ v, κ.σ (.inl v) = u.1 v - cell (a.parts ρ s (.ph v.1)) v.2) :
    (scene ρ s a.dg.1).Sound a.sums a.first a.rest (move ρ u u' a.dg.1 a.party κ) ↔
      (scene ρ s a.dg.1).Sound a.sums a.first a.rest κ := by
  obtain ⟨st, ag⟩ := hκ.2 hl
  refine exists_congr fun k => and_congr_right fun hk => ?_
  have hp : (scene ρ s a.dg.1).rest a.sums a.first k = a.parts ρ s := by rw [Run.parts, Option.mem_def.1 hk]; rfl
  have val (z : Spot → Fq) (σ : Var → Fq) (h : ∀ v, σ (.inl v) = z v - cell (a.parts ρ s (.ph v.1)) v.2) :
      (scene ρ s a.dg.1).values σ (a.parts ρ s) = (ρ.lay a.dg.1).exact z := by
    have : (fun x : Spot => σ (.inl x) + cell (a.parts ρ s (.ph x.1)) x.2) = z := funext fun x => by rw [h, sub_add_cancel]
    rw [← this]; rfl
  have e' := val u'.1 (move ρ u u' a.dg.1 a.party κ).σ fun v => by
    have hl : (honest a.dg.1.old).head? = some a.party := hl
    simp only [move, if_pos hl, Pi.add_apply, Pi.sub_apply, hσ, Layout.exact, Sum.elim_inl]; ring
  simp only [hp, e', val u.1 κ.σ hσ]
  exact and_congr_right fun _ => and_congr (forall₃_congr fun p c h => by rw [st.1 p c h]; rfl)
    (forall₂_congr fun y hy => by rw [ag y hy])
end Moulin.Engine.Redraw

import Ml87.Glaze.SmallPool.Proof.Session.Below
import Ml87.Glaze.SmallPool.Proof.Fits
-- At the constants of ML-DSA-87.
/-! # What ties the desk, the runs and the late session

The steps of the same file of the joined form that read the layout, for both families. -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Common hiding Vec
open Function Classical
open Finset hiding image
open Moulin.Engine (Mode World Crs Moves honest)
variable [Cap]
variable {Γ : Setting} {C : Finset (Party Γ.ρ)}

variable {p p' : Late Γ} {id : Sid} {i : Party Γ.ρ}
/-! ## Seats -/
variable (r : ℕ) (s : Crs (setup Γ C))
/-- The run `a` has the seat `y`, and took `n.1` calls of its member. -/
structure Sat (p : Late Γ) (y : Sid × Party Γ.ρ) (a : Lane (setup Γ C)) (n : ℕ × Option (List Four)) (u : (ℕ → Quartet) × (ℕ → Quartet)) : Prop where
  (party : a.party = y.2) (shares : ∃ σ, Stands (rules r) s σ a ∧ u.1 = holding σ a) (truth : u.2 = truth r s a) (listed : 0 ≤ past a.dg)
  (count : n.1 ≤ (spoken p y.1 y.2).length) (waits : n.1 < 3 → past a.dg = n.1 ∧ a.wait ≠ none) (heard : ((spoken p y.1 y.2).take n.1).map said <+: later a.dg)
  links : n.2 = if 2 ≤ n.1 then linksOf p y.2 u.1 else none
structure Seated (z : Desk Γ C) (fed : Feeds Γ) (w : World (setup Γ C)) (l : Pools Γ) (tab : Table Γ) : Prop where
  world : Orderly (rules r) s w
  ready : ∀ c ∈ z.ready, (∃ a, w.runs[c]? = some a ∧ past a.dg = 0 ∧ a.wait ≠ none) ∧ ∀ y, z.seat y ≠ some c
  seat : ∀ y c, z.seat y = some c → ∃ p a, l y.1 = some p ∧ w.runs[c]? = some a ∧ z.task y.1 = some a.dg.1 ∧ Sat r s p y a (fed y) (tab y)
  once : ∀ y y' c, z.seat y = some c → z.seat y' = some c → y = y'
  free : ∀ y, z.seat y = none → fed y = (0, none)
  held : ∀ (c : ℕ) a, w.runs[c]? = some a → 1 ≤ past a.dg → ∃ y, z.seat y = some c
  idle : ∀ id, z.task id = none → l id = none
  pools : ∀ id, ∀ t ∈ z.task id, ∃ p ∈ l id, p.set = t.old ∧ p.order = order t ∧ (honest t.old).head? = some p.last ∧ Served t ∧ Tidy p ∧ ∀ i, i ∈ p.admitted ↔ z.seat (id, i) ≠ none
variable {r s} {z : Desk Γ C} {fed : Feeds Γ} {w w' : World (setup Γ C)} {l l' : Pools Γ} {tab : Table Γ} {μ : Mode (bare (setup Γ C))}
theorem seated_start : Seated r s {} (fun _ => (0, none)) ⟨[], [], [], []⟩ (fun _ => none) tab :=
  ⟨orderly_empty, nofun, nofun, nofun, fun _ _ => rfl, nofun, fun _ _ => rfl, nofun⟩
theorem Seated.tidy (h : Seated r s z fed w l tab) (q : l id = some p) : Tidy p := by
  rcases e : z.task id with _ | t
  · rw [h.idle id e] at q; cases q
  · obtain ⟨p', q', u⟩ := h.pools id t e; cases q.symm.trans q'; exact u.2.2.2.2.1
theorem Sat.grows {y a n u} (h : Sat r s p y a n u) (g : Grows p p') (t : Tidy p) (t' : Tidy p') : Sat r s p' y a n u := by
  obtain ⟨rest, e⟩ := g.spoken t t' y.1 y.2
  refine ⟨h.party, h.shares, h.truth, h.listed, h.count.trans (by rw [← e]; simp), h.waits, by rw [← e, List.take_append_of_le_length h.count]; exact h.heard, ?_⟩
  rw [h.links]; split
  · next q =>
    have := q.trans h.count
    rcases t.spoken y.1 y.2 with ⟨e, -⟩ | ⟨x, -, ⟨e, -⟩ | ⟨v, o, -⟩⟩
    · rw [e] at this; cases this
    · rw [e] at this; simp at this
    · rw [linksOf, linksOf, g.opened _ v o, o, g.order]
  · rfl
theorem Seated.follows (h : Seated r s z fed w l tab) (f : Follows l l') : Seated r s z fed w l' tab := by
  refine ⟨h.world, h.ready, fun y c q => ?_, h.once, h.free, h.held, fun id q => (f id).1 (h.idle id q), fun id t q => ?_⟩
  · obtain ⟨p, a, e, ha, ht, u⟩ := h.seat y c q
    obtain ⟨p', e', t', g, -⟩ := (f y.1).2 p e (h.tidy e)
    exact ⟨p', a, e', ha, ht, u.grows g (h.tidy e) t'⟩
  · obtain ⟨p, e, u₁, u₂, u₃, u₄, u₅, u₆⟩ := h.pools id t q
    obtain ⟨p', e', t', g, ad⟩ := (f id).2 p e u₅
    exact ⟨p', e', g.set.trans u₁, g.order.trans u₂, g.last ▸ u₃, u₄, t', ad ▸ u₆⟩
/-! ## Moves of the engine -/
theorem truth_eq (a : Lane (setup Γ C)) : truth r s a = quartetAt ((outputs a.dg).map
    (ev ((Moulin.Engine.scene (rules r) s a.dg.1).values (Sum.elim (freshOf (rules r) s a) 0) (a.parts (rules r) s)))) := rfl
theorem kept_later {a b : Lane (setup Γ C)} (h : a.Later b) (h0 : 0 ≤ past a.dg) (σ) : holding σ b = holding σ a ∧ truth r s b = truth r s a ∧ past a.dg ≤ past b.dg ∧ later a.dg <+: later b.dg := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := grown h0 h.task h.dg
  have o : outputs b.dg = outputs a.dg := by unfold outputs wanted; rw [e₂, e₃, h.task]
  have ne : a.dg.2 ≠ [] := fun q => by have := (long_of_past h0).1; rw [q] at this; cases this
  refine ⟨by rw [holding, holding, o, h.task, h.seat], ?_, e₁, e₄⟩
  rw [truth_eq, truth_eq, o, Moulin.Engine.Redraw.Run.Later.parts h ne, show freshOf (rules r) s b = freshOf (rules r) s a by unfold freshOf; rw [h.task, h.x], h.task]
theorem moves_back {x} (hm : Moves (rules r) s μ x w w') {c : ℕ} {b} (hb : w'.runs[c]? = some b) :
    (∃ a, w.runs[c]? = some a ∧ past b.dg ≤ past a.dg + 1 ∧ (¬ x.Touches c → b = a)) ∨ past b.dg < 0 := by
  rcases e : w.runs[c]? with _ | a
  · refine .inr ?_
    obtain ⟨rfl, rfl, -⟩ := hm.new (List.getElem?_eq_none_iff.1 e) hb
    generalize b.party = j at hm; generalize b.dg.1 = t at hm
    cases hm with
    | stay => rw [e] at hb; cases hb
    | start =>
      rw [Moulin.Engine.Redraw.after_eq, List.getElem?_set_self (by simp [World.push])] at hb
      rw [← Option.some.inj hb, (Moulin.Engine.Redraw.runAfter_same ..).2.1]
      simp only [past, Moulin.Engine.Run.fresh, List.length_nil]; omega
  refine .inl ⟨a, rfl, ?_, fun t => Option.some.inj (hb.symm.trans (hm.other t e))⟩
  by_cases t : x.Touches c
  swap; · rw [Option.some.inj (hb.symm.trans (hm.other t e))]; omega
  have lt := (List.getElem?_eq_some_iff.1 e).1
  cases hm with
  | stay => rw [Option.some.inj (hb.symm.trans e)]; omega
  | start | four | pass => exact t.elim
  | reply h1 _ _ h4 =>
    obtain rfl := t; obtain rfl := Option.some.inj (e.symm.trans h1)
    rw [Moulin.Engine.Redraw.after_eq, List.getElem?_set_self ((Moulin.Engine.fourth_if h4).1 ▸ lt)] at hb
    rw [← Option.some.inj hb, (Moulin.Engine.Redraw.runAfter_same ..).2.1]
    exact past_cons.le
  | refuse h1 | audit h1 =>
    obtain rfl := t; obtain rfl := Option.some.inj (e.symm.trans h1)
    rw [World.drop, List.getElem?_set_self lt] at hb
    rw [← Option.some.inj hb]; exact (lt_add_one _).le
theorem Sat.moves {x y a b n u} {c : ℕ} (o : Orderly (rules r) s w) (hm : Moves (rules r) s μ x w w') (ha : w.runs[c]? = some a) (hb : w'.runs[c]? = some b)
    (h : Sat r s p y a n u) (hw : n.1 < 3 → b = a) : Sat r s p y b n u ∧ b.dg.1 = a.dg.1 := by
  obtain ⟨_, hb', la⟩ := hm.grows.runs c a ha
  cases hb.symm.trans hb'
  obtain ⟨σ, st, e⟩ := h.shares
  obtain ⟨e₁, e₂, e₃, e₄⟩ := kept_later (r := r) (s := s) la h.listed σ
  exact ⟨⟨la.seat.trans h.party, ⟨σ, st.moves o.sane hm ha hb, e.trans e₁.symm⟩, h.truth.trans e₂.symm, h.listed.trans e₃, h.count, fun q => hw q ▸ h.waits q, h.heard.trans e₄, h.links⟩, la.task⟩
theorem Seated.moves {x} (hμ : Plain μ) (h : Seated r s z fed w l tab) (hm : Moves (rules r) s μ x w w') (hx : ∀ j t, x = .start j t → t.to = none)
    (ht : ∀ c a, x.Touches c → w.runs[c]? = some a → past a.dg ∉ Set.Icc 0 2) : Seated r s z fed w' l tab := by
  refine ⟨h.world.moves (fits Γ C) hμ hm hx, fun c q => ⟨?_, (h.ready c q).2⟩, fun y c q => ?_, h.once, h.free, fun c b hb q => ?_, h.idle, h.pools⟩
  · obtain ⟨a, ha, u⟩ := (h.ready c q).1
    exact ⟨a, hm.other (fun t => ht c a t ha (by rw [u.1]; simp)) ha, u⟩
  · obtain ⟨p, a, e, ha, tk, u⟩ := h.seat y c q
    obtain ⟨b, hb, -⟩ := hm.grows.runs c a ha
    have := u.moves h.world hm ha hb fun n => Option.some.inj (hb.symm.trans (hm.other (fun t => ht c a t ha (by rw [(u.waits n).1]; exact ⟨by omega, by omega⟩)) ha))
    exact ⟨p, b, e, hb, this.2 ▸ tk, this.1⟩
  · rcases moves_back hm hb with ⟨a, ha, le, same⟩ | n
    · by_cases t : x.Touches c
      · exact h.held c a ha (by have := ht c a t ha; simp only [Set.mem_Icc] at this; omega)
      · exact h.held c a ha (same t ▸ q)
    · omega
theorem Seated.note (h : Seated r s z fed w l tab) {c : ℕ} {P : Prop} (hP : P → ∃ b, w.runs[c]? = some b ∧ past b.dg = 0 ∧ (b.wait ≠ none ∨ b.kept ≠ none) ∧ ∀ y, z.seat y ≠ some c) :
    Seated r s (z.note c P) fed w l tab := by
  unfold Desk.note; split
  swap; · exact h
  next q =>
  obtain ⟨b, hb, p0, alive, un⟩ := hP q
  refine ⟨h.world, fun c' q' => ?_, h.seat, h.once, h.free, h.held, h.idle, h.pools⟩
  obtain rfl | q' := mem_insert.1 q'
  swap; · exact h.ready c' q'
  refine ⟨⟨b, hb, p0, alive.resolve_right fun k => ?_⟩, un⟩
  obtain ⟨κ, hκ⟩ := Option.ne_none_iff_exists'.1 k
  rcases h.world.stage b (List.mem_of_getElem? hb) with y | ⟨σ, y⟩
  · exact k y.kept
  · have := y.past_of_kept' hκ; omega

end Glaze.Game.Joined.OnEngine.Squares

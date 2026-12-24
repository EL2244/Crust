import Ml87.Glaze.Groups.Proof.Engine.Below
import Ml87.Glaze.Groups.Proof.Engine.Room
-- A copy of `Ml87.Glaze.Joined.Proof.Engine.Seated` for keys on small groups.
/-! # What ties the desk, the runs and the late session -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Function Classical
open Finset hiding image
open Moulin.Engine (Mode World Crs Moves honest)
variable [Cap]
variable {Γ : Setting} {C : Finset (Party Γ.ρ)}

/-! ## The late session -/
structure Tidy (p : Late Γ) : Prop where
  (taken : p.taken ⊆ p.admitted) (sealed : p.sealed ⊆ p.taken) (lines : ∀ i, p.lines i ≠ none ↔ i ∈ p.sealed) (opened : ∀ i, p.opened i ≠ none → i ∈ p.sealed)
  vouched : ∀ i, ∀ v ∈ p.vouched i, (p.opened i).map (·.2) = some v.lam ∧ v.links.length = p.order.quartets
/-- What members said stays. -/
structure Grows (p p' : Late Γ) : Prop where
  (set : p'.set = p.set) (order : p'.order = p.order) (last : p'.last = p.last) (lines : ∀ i, ∀ x ∈ p.lines i, p'.lines i = some x)
  (opened : ∀ i, ∀ x ∈ p.opened i, p'.opened i = some x) (vouched : ∀ i, ∀ x ∈ p.vouched i, p'.vouched i = some x)
theorem Grows.refl (p : Late Γ) : Grows p p := ⟨rfl, rfl, rfl, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
variable {p p' : Late Γ} {id : Sid} {i : Party Γ.ρ}
theorem Tidy.spoken (h : Tidy p) (id i) : spoken p id i = [] ∧ p.lines i = none ∧ p.opened i = none ∧ p.vouched i = none ∨ ∃ x, p.lines i = some x ∧
    (spoken p id i = [.seal id x] ∧ p.opened i = none ∧ p.vouched i = none ∨ ∃ y, p.opened i = some y ∧
      (spoken p id i = [.seal id x, .open id y.1 y.2] ∧ p.vouched i = none ∨ ∃ v, p.vouched i = some v ∧ spoken p id i = [.seal id x, .open id y.1 y.2, .vouch id v])) := by
  have a := h.lines i; have b := h.opened i; have c := h.vouched i
  unfold OnEngine.spoken
  rcases e₁ : p.lines i with _ | x <;> rcases e₂ : p.opened i with _ | y <;> rcases e₃ : p.vouched i with _ | v <;> simp_all
theorem Grows.spoken (g : Grows p p') (h : Tidy p) (h' : Tidy p') (id i) : spoken p id i <+: spoken p' id i := by
  have a := g.lines i; have b := g.opened i; have c := g.vouched i
  rcases h.spoken id i with ⟨e, -⟩ | ⟨x, e₁, ⟨e, -⟩ | ⟨y, e₂, ⟨e, -⟩ | ⟨v, e₃, e⟩⟩⟩ <;> rw [e]
  · exact List.nil_prefix
  all_goals simp only [OnEngine.spoken, a x e₁]
  · exact ⟨_, by rw [List.append_assoc]; rfl⟩
  · rw [b y e₂]; exact List.prefix_append ..
  · rw [b y e₂, c v e₃]; rfl
theorem or_keeps {α β : Type} [DecidableEq α] {f : α → Option β} {i j : α} {v x} (h : x ∈ f j) : update f i ((f i).or v) j = some x := by
  by_cases e : j = i
  · subst e; rw [update_self, show f j = some x from h]; rfl
  · rw [update_of_ne e]; exact h
/-- The states of the late session after a change that keeps what was said. -/
def Follows (l l' : Pools Γ) : Prop := ∀ id, (l id = none → l' id = none) ∧ ∀ p ∈ l id, Tidy p → ∃ p' ∈ l' id, Tidy p' ∧ Grows p p' ∧ p'.admitted = p.admitted
theorem Follows.update {l : Pools Γ} {f : Late Γ → Late Γ} (h : ∀ p, Tidy p → Tidy (f p) ∧ Grows p (f p) ∧ (f p).admitted = p.admitted) : Follows l (update l id ((l id).map f)) := fun id' => by
  by_cases e : id' = id
  · subst e; rw [update_self]; exact ⟨fun q => by rw [q]; rfl, fun p q t => ⟨_, by rw [q]; rfl, h p t⟩⟩
  · rw [update_of_ne e]; exact ⟨fun q => q, fun p q t => ⟨p, q, t, .refl _, rfl⟩⟩
theorem Follows.refl (l : Pools Γ) : Follows l l := fun _ => ⟨fun q => q, fun p q t => ⟨p, q, t, .refl _, rfl⟩⟩
/-- A member's call, as a map on the record of its session. -/
def Late.hear (i : Party Γ.ρ) : Run Γ → Late Γ → Late Γ
  | .take _ S B, p => if p.set = S ∧ p.order = B ∧ i ∈ S ∧ i ∈ p.admitted ∧ i ∉ p.taken then { p with taken := insert i p.taken } else p
  | .seal _ lines, p => if i ∈ p.taken then { p with sealed := insert i p.sealed, lines := update p.lines i ((p.lines i).or (some lines)) } else p
  | .open _ secrets lam, p => if i ∈ p.sealed then { p with opened := update p.opened i ((p.opened i).or (some (secrets, lam))) } else p
  | .vouch _ v, p => if (p.opened i).map (·.2) = some v.lam ∧ v.links.length = p.order.quartets then { p with vouched := update p.vouched i ((p.vouched i).or (some v)) } else p
  | .passed _, p => p
def Run.sid : Run Γ → Sid | .take id .. | .seal id _ | .open id .. | .vouch id _ | .passed id => id
def Late.say (i : Party Γ.ρ) : (x : Run Γ) → Option (Late Γ) → x.Ans
  | .take _ S B, p => p.bind fun p => if p.set = S ∧ p.order = B ∧ i ∈ S ∧ i ∈ p.admitted ∧ i ∉ p.taken then some 0 else none
  | .passed _, p => p.bind fun p => (p.vouched i).bind fun _ => p.shares.map (· i)
  | .seal .., _ | .open .., _ | .vouch .., _ => ()
theorem late_own (bad i) (x : Run Γ) (l : Pools Γ) : (late Γ).own bad i x l = .pure (Late.say i x (l (Run.sid x)), update l (Run.sid x) ((l (Run.sid x)).map (Late.hear i x))) := by
  cases x with
  | take id S B =>
    refine congrArg PMF.pure ?_
    simp only [Late.say, Run.sid, Late.hear]
    rcases e : l id with _ | p
    · simp only [Option.elim_none, Option.bind_none, Option.map_none]; rw [← e, update_eq_self]
    · simp only [Option.elim_some, Option.bind_some, Option.map_some, Late.hear]; split
      · rfl
      · rw [← e, update_eq_self]
  | passed id => rw [show Late.hear i (.passed id) = _root_.id from rfl, Option.map_id, _root_.id, update_eq_self]; rfl
  | _ => rfl
theorem hear_keeps (x : Run Γ) (h : Tidy p) : Tidy (Late.hear i x p) ∧ Grows p (Late.hear i x p) ∧ (Late.hear i x p).admitted = p.admitted := by
  cases x <;> dsimp only [Late.hear] <;> (try split) <;> first | exact ⟨h, .refl _, rfl⟩ | skip
  · next q => exact ⟨⟨insert_subset q.2.2.2.1 h.taken, h.sealed.trans (subset_insert ..), h.lines, h.opened, h.vouched⟩, ⟨rfl, rfl, rfl, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩, rfl⟩
  · next q =>
    refine ⟨⟨h.taken, insert_subset q h.sealed, fun j => ?_, fun j u => mem_insert_of_mem (h.opened j u), h.vouched⟩, ⟨rfl, rfl, rfl, fun _ _ => or_keeps, fun _ _ h => h, fun _ _ h => h⟩, rfl⟩
    by_cases e : j = i
    · subst e; simp
    · simp only [update_of_ne e, mem_insert, e, false_or]; exact h.lines j
  · next q =>
    refine ⟨⟨h.taken, h.sealed, h.lines, fun j u => ?_, fun j v u => ?_⟩, ⟨rfl, rfl, rfl, fun _ _ h => h, fun _ _ => or_keeps, fun _ _ h => h⟩, rfl⟩
    · by_cases e : j = i
      · exact e ▸ q
      · exact h.opened j (by simpa only [update_of_ne e] using u)
    · obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 (h.vouched j v u).1
      exact ⟨by dsimp only; rw [or_keeps hy, ← e]; rfl, (h.vouched j v u).2⟩
  · next q =>
    refine ⟨⟨h.taken, h.sealed, h.lines, h.opened, fun j v u => ?_⟩, ⟨rfl, rfl, rfl, fun _ _ h => h, fun _ _ h => h, fun _ _ => or_keeps⟩, rfl⟩
    by_cases e : j = i
    · subst e
      simp only [update_self] at u
      rcases c : p.vouched j with _ | v' <;> rw [c] at u <;> cases u
      exacts [q, h.vouched j _ c]
    · exact h.vouched j v (by simpa only [update_of_ne e] using u)

/-! ## Seats -/
abbrev Feeds (Γ : Setting) := Sid × Party Γ.ρ → ℕ × Option (List Four)
def linksOf (p : Late Γ) (i : Party Γ.ρ) (u : ℕ → Quartet) : Option (List Four) := (p.opened i).map fun x => (List.range p.order.quartets).map fun g => linkOf x.2 (u g).1 (u g).2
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
/-- The code of honest parties. -/
def Plain (μ : Mode (bare (setup Γ C))) : Prop := ∀ c, μ.code c = fun D => D.party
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
  · have := y.past_of_kept hκ; omega

end Glaze.Game.Joined.OnEngine

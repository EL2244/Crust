import Ml87.Glaze.SmallPool.Proof.Session.Seated
import Ml87.Glaze.SmallPool.Proof.Room
-- At the constants of ML-DSA-87.
/-! # A new seat, a member's answer to its run, and the pass

The steps of the same file of the joined form that read the layout, for both families. -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Common hiding Vec
open Function Classical
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (Mode World Crs Moves honest)
variable [Cap]
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {r : ℕ} {s : Crs (setup Γ C)} {z : Desk Γ C} {fed : Feeds Γ} {w : World (setup Γ C)} {l : Pools Γ} {tab : Table Γ}
  {μ : Mode (bare (setup Γ C))} {id : Sid} {c : ℕ} {a : Lane (setup Γ C)} {p : Late Γ}

theorem _root_.Glaze.Game.Joined.OnEngine.Orderly.member' (h : Orderly (rules r) s w) (ha : a ∈ w.runs) : a.party ∈ a.dg.1.old \ C := by
  simpa only [Moulin.Engine.Task.new, h.batch a ha, Option.elim_none, union_empty] using (h.sane.seat a ha).2
theorem makes (ok : Γ.OnLines) {t : Moulin.Engine.Task (setup Γ C)} (sv : Served t) {i₀} (h : (honest t.old).head? = some i₀) : Makes (· ∈ C) t.old (order t) i₀ := by
  have m := mem_sdiff.1 (Moulin.Engine.Redraw.mem_of_head h)
  have := sv.small ok
  exact ⟨sv.1, by unfold Order.quartets at this; omega, m.1, m.2⟩
/-- The record of a session after a seat. -/
theorem Seated.enrol (ok : Γ.OnLines) (h : Seated r s z fed w l tab) (ha : w.runs[c]? = some a) (st : Seats z id c a) : ∃ p p', enrol (id, a.party, c, a.dg.1) l = update l id (some p') ∧
    p' = { p with admitted := p.admitted ∪ {a.party} } ∧ (l id = some p ∨ l id = none ∧ p = { set := a.dg.1.old, order := order a.dg.1, last := p.last }) ∧
    p.set = a.dg.1.old ∧ p.order = order a.dg.1 ∧ (honest a.dg.1.old).head? = some p.last ∧ Tidy p ∧ ∀ i, i ∈ p.admitted ↔ z.seat (id, i) ≠ none := by
  obtain ⟨i₀, h₀⟩ := exists_head (h.world.member' (List.mem_of_getElem? ha))
  rcases e : z.task id with _ | t
  · have n := h.idle id e
    refine ⟨{ set := a.dg.1.old, order := order a.dg.1, last := i₀ }, _, ?_, rfl, .inr ⟨n, rfl⟩, rfl, rfl, h₀, ⟨Subset.rfl, Subset.rfl, by simp, by simp, nofun⟩, fun i => ?_⟩
    · simp only [OnEngine.enrol, h₀, Option.elim_some, if_pos (And.intro n (makes ok st.2.2.2 h₀)), update_self, update_idem, Option.map_some]
    · refine iff_of_false (notMem_empty _) fun q => ?_
      obtain ⟨c', q⟩ := Option.ne_none_iff_exists'.1 q
      obtain ⟨_, _, -, -, u, -⟩ := h.seat _ c' q
      rw [e] at u; cases u
  · obtain rfl := st.2.2.1 t e
    obtain ⟨p, q, u₁, u₂, u₃, -, u₅, u₆⟩ := h.pools id _ e
    refine ⟨p, _, ?_, rfl, .inl q, u₁, u₂, u₃, u₅, u₆⟩
    simp only [OnEngine.enrol, h₀, Option.elim_some, show l id = some p from q, reduceCtorEq, false_and, if_false, Option.map_some]
theorem Seated.sit (ok : Γ.OnLines) (h : Seated r s z fed w l tab) (ha : w.runs[c]? = some a) (st : Seats z id c a) :
    Seated r s (z.sit id c a) fed w (OnEngine.enrol (id, a.party, c, a.dg.1) l) (update tab (id, a.party) (shares a, truth r s a)) := by
  obtain ⟨p, p', e, rfl, old, u₁, u₂, u₃, u₅, u₆⟩ := h.enrol ok ha st
  rw [e]
  obtain ⟨⟨_, ha', p0, hw⟩, un⟩ := h.ready c st.1
  cases ha.symm.trans ha'
  have tidy : Tidy { p with admitted := p.admitted ∪ {a.party} } := ⟨u₅.taken.trans subset_union_left, u₅.sealed, u₅.lines, u₅.opened, u₅.vouched⟩
  have task {id' t} (q : z.task id' = some t) : update z.task id (some a.dg.1) id' = some t := by
    by_cases n : id' = id
    · subst n; rw [update_self, st.2.2.1 t q]
    · rw [update_of_ne n, q]
  have seat {y c'} (q : update z.seat (id, a.party) (some c) y = some c') : y = (id, a.party) ∧ c' = c ∨ y ≠ (id, a.party) ∧ z.seat y = some c' := by
    by_cases n : y = (id, a.party)
    · subst n; rw [update_self] at q; exact .inl ⟨rfl, (Option.some.inj q).symm⟩
    · rw [update_of_ne n] at q; exact .inr ⟨n, q⟩
  refine ⟨h.world, fun c' q => ⟨(h.ready c' (mem_of_mem_erase q)).1, fun y u => ?_⟩, fun y c' q => ?_, fun y y' c' q q' => ?_, fun y q => h.free y ?_, fun c' b hb q => ?_,
    fun id' q => ?_, fun id' t q => ?_⟩
  · obtain ⟨-, rfl⟩ | ⟨-, u⟩ := seat u
    exacts [ne_of_mem_erase q rfl, (h.ready c' (mem_of_mem_erase q)).2 y u]
  · obtain ⟨rfl, rfl⟩ | ⟨n, q⟩ := seat q
    · obtain y | ⟨σ, y⟩ := h.world.stage a (List.mem_of_getElem? ha)
      · have := (long_of_past p0.ge).1; have := y.short; omega
      refine ⟨_, a, update_self .., ha, update_self .., ?_⟩
      rw [update_self, h.free _ st.2.1]
      exact ⟨rfl, ⟨σ, y, y.shares' hw p0⟩, rfl, p0.ge, Nat.zero_le _, fun _ => ⟨p0, hw⟩, List.nil_prefix, rfl⟩
    · obtain ⟨p₁, b, e₁, hb, tk, u⟩ := h.seat y c' q
      rw [update_of_ne n]
      by_cases m : y.1 = id
      · obtain ⟨_, i⟩ := y; obtain rfl : _ = id := m
        obtain rfl : p = p₁ := by rcases old with o | ⟨o, -⟩ <;> rw [o] at e₁ <;> cases e₁; rfl
        exact ⟨_, b, update_self .., hb, task tk, u.grows ⟨rfl, rfl, rfl, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩ u₅ tidy⟩
      · exact ⟨p₁, b, (update_of_ne m ..).trans e₁, hb, task tk, u⟩
  · obtain ⟨rfl, rfl⟩ | ⟨-, q⟩ := seat q <;> obtain ⟨rfl, e'⟩ | ⟨-, q'⟩ := seat q'
    exacts [rfl, (un _ q').elim, (un _ (e' ▸ q)).elim, h.once _ _ _ q q']
  · by_cases n : y = (id, a.party)
    · exact n ▸ st.2.1
    · exact (update_of_ne n ..).symm.trans q
  · obtain ⟨y, u⟩ := h.held c' b hb q
    exact ⟨y, (update_of_ne (by rintro rfl; rw [st.2.1] at u; cases u) ..).trans u⟩
  · have n : id' ≠ id := by rintro rfl; simp [Desk.sit] at q
    exact (update_of_ne n ..).trans (h.idle id' ((update_of_ne n ..).symm.trans q))
  · by_cases n : id' = id
    · subst n
      obtain rfl : a.dg.1 = t := by simpa [Desk.sit] using q
      refine ⟨_, update_self .., u₁, u₂, u₃, st.2.2.2, tidy, fun i => ?_⟩
      by_cases m : i = a.party
      · subst m; simp [Desk.sit]
      · simp only [Desk.sit, mem_union, mem_singleton, m, or_false, update_of_ne (show (id', i) ≠ (id', a.party) by simpa using m), u₆]
    · obtain ⟨p₁, e₁, v⟩ := h.pools id' t ((update_of_ne n ..).symm.trans q)
      refine ⟨p₁, (update_of_ne n ..).trans e₁, v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, fun i => ?_⟩
      rw [v.2.2.2.2.2, Desk.sit]; dsimp only; rw [update_of_ne (by simp [n])]
theorem Seated.feed (hμ : Plain μ) (h : Seated r s z fed w l tab) {y x u} (q : z.seat y = some c) (e : l y.1 = some p) (hx : (spoken p y.1 y.2)[(fed y).1]? = some x)
    (hu : u ∈ (replied μ c ⟨{ vals := said x }, fun _ => .inr 0, fun _ => [], 0⟩ 0 w).support) :
    Seated r s z (update fed y ((fed y).1 + 1, keeping x u.1 p.order.quartets (fed y).2)) u.2 l tab := by
  have hm : Moves (rules r) s μ _ w u.2 := (moves_replied hu).1
  obtain ⟨_, a, e', ha, tk, sat⟩ := h.seat y c q
  cases e.symm.trans e'
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  have shape := (h.tidy e).spoken y.1 y.2
  have n3 : (fed y).1 < 3 := by rcases shape with ⟨e, -⟩ | ⟨_, -, ⟨e, -⟩ | ⟨_, -, ⟨e, -⟩ | ⟨_, -, e⟩⟩⟩ <;> rw [e] at lt <;> simp at lt <;> omega
  obtain ⟨pa, hw⟩ := sat.waits n3
  obtain ⟨σ, st, eσ⟩ := sat.shares
  obtain ⟨b, hb, dg, alive, msg⟩ := st.fed' ha hw sat.listed (by omega) hu
  have other {c' a'} (n : c' ≠ c) (ha' : w.runs[c']? = some a') : u.2.runs[c']? = some a' := hm.other n.symm ha'
  refine ⟨h.world.moves (fits Γ C) hμ hm nofun, fun c' q' => ⟨?_, (h.ready c' q').2⟩, fun y' c' q' => ?_, h.once, fun y' q' => ?_, fun c' b' hb' q' => ?_, h.idle, h.pools⟩
  · obtain ⟨⟨a', ha', v⟩, un⟩ := h.ready c' q'
    exact ⟨a', other (fun n => un y (n ▸ q)) ha', v⟩
  · by_cases n : y' = y
    swap
    · obtain ⟨p', a', e', ha', v⟩ := h.seat y' c' q'
      exact ⟨p', a', e', other (fun m => n (h.once _ _ _ (m ▸ q') q)) ha', by rwa [update_of_ne n]⟩
    subst n; cases q.symm.trans q'
    obtain ⟨_, hb', la⟩ := hm.grows.runs c a ha
    cases hb.symm.trans hb'
    obtain ⟨e₁, e₂, e₃, -⟩ := kept_later (r := r) (s := s) la sat.listed σ
    have len : ((spoken p y'.1 y'.2).take (fed y').1).length = (later a.dg).length := by
      have := length_later sat.listed; rw [List.length_take, min_eq_left sat.count]; omega
    refine ⟨p, b, e, hb, la.task ▸ tk, ?_⟩
    rw [update_self]
    refine ⟨la.seat.trans sat.party, ⟨σ, st.moves h.world.sane hm ha hb, eσ.trans e₁.symm⟩, sat.truth.trans e₂.symm, sat.listed.trans e₃, lt, fun m => ⟨?_, alive ?_⟩, ?_, ?_⟩
    · rw [dg, past_cons, pa]; rfl
    · dsimp only at m; omega
    · rw [dg, later_cons sat.listed, List.take_add_one, hx, List.map_append, sat.heard.eq_of_length (by rw [List.length_map, len])]; rfl
    · have ord : p.order = order a.dg.1 := by obtain ⟨_, q₁, -, q₂, -⟩ := h.pools _ _ tk; cases e.symm.trans q₁; exact q₂
      have lk := sat.links
      rcases shape with ⟨e, -⟩ | ⟨_, -, ⟨e, -⟩ | ⟨v, o, ⟨e, -⟩ | ⟨_, -, e⟩⟩⟩ <;> rw [e] at hx <;> rcases n : (fed y').1 with _ | _ | _ | _ <;> rw [n] at hx lk pa <;> cases hx <;>
        first
        | exact lk
        | (obtain ⟨m, e₁, e₂⟩ := msg pa
           simp only [keeping, e₁, Option.map_some, e₂, linksOf, o, eσ, holding, portion_eq, ord, le_refl, if_true]
           exact congrArg some (Pool.links_in (wanted a.dg) ..))
  · have n : y' ≠ y := by rintro rfl; rw [q] at q'; cases q'
    rw [update_of_ne n]; exact h.free y' q'
  · by_cases n : c' = c
    · exact ⟨y, n ▸ q⟩
    rcases moves_back hm hb' with ⟨a', ha', -, same⟩ | m
    · exact h.held c' a' ha' (same (Ne.symm n) ▸ q')
    · omega
theorem Seated.feeding (hμ : Plain μ) {y} (q : z.seat y = some c) (e : l y.1 = some p) : ∀ (k : ℕ) {fed w}, Seated r s z fed w l tab → (fed y).1 + k = (spoken p y.1 y.2).length →
    ∀ u ∈ (feeding μ c p.order.quartets ((spoken p y.1 y.2).drop (fed y).1) (fed y).2 w).support, Seated r s z (update fed y ((spoken p y.1 y.2).length, u.1)) u.2 l tab
  | 0, fed, w, h, n, u, hu => by
    rw [List.drop_eq_nil_of_le (by omega)] at hu
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hu
    rw [← n]; exact (update_eq_self y fed).symm ▸ h
  | k + 1, fed, w, h, n, u, hu => by
    have lt : (fed y).1 < (spoken p y.1 y.2).length := by omega
    rw [List.drop_eq_getElem_cons lt] at hu
    obtain ⟨v, hv, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
    have := Seated.feeding hμ q e k (h.feed hμ q e (List.getElem?_eq_getElem lt) hv) (by rw [update_self]; dsimp only; omega) u (by rw [update_self]; exact hu)
    rwa [update_idem] at this
/-- A run that has ended took all three calls of its member. -/
theorem Seated.ended (h : Seated r s z fed w l tab) (ha : w.runs[c]? = some a) {κ} (hk : κ ∈ a.kept) : ∃ id p v x, z.seat (id, a.party) = some c ∧ z.task id = some a.dg.1 ∧ l id = some p ∧
    p.vouched a.party = some v ∧ (fed (id, a.party)).1 = 3 ∧ (tab (id, a.party)).1 = holding κ.σ a ∧ (tab (id, a.party)).2 = truth r s a ∧ (∀ u, κ.σ (.inl u) = freshOf (rules r) s a u) ∧
    κ.out = some ⟨code (id, v), outputs a.dg⟩ ∧ v.links.length = (order a.dg.1).quartets ∧ (later a.dg)[2]? = some (said (.vouch id v)) ∧
    ∃ seen, κ.seen = seen ++ (linking a.dg (columns v.lam ++ x)).zip (said (.vouch id v)) := by
  obtain y | ⟨σ, y⟩ := h.world.stage a (List.mem_of_getElem? ha)
  · rw [y.kept] at hk; cases hk
  obtain ⟨⟨id, i⟩, q⟩ := h.held c a ha (by have := y.past_of_kept' hk; omega)
  obtain ⟨p, _, e, ha', tk, sat⟩ := h.seat _ c q
  cases ha.symm.trans ha'
  obtain rfl : a.party = i := sat.party
  obtain ⟨σ, st, eσ⟩ := sat.shares
  obtain ⟨rfl, v₀, v₁, v₂, rest, seen, lt, out, sn⟩ := st.ended' hk sat.listed
  have n : 3 ≤ (fed (id, a.party)).1 := by_contra fun n => (sat.waits (not_le.1 n)).2 (h.world.sane.kept a (List.mem_of_getElem? ha) (by rw [hk]; rfl))
  have ct := n.trans sat.count
  have ord : p.order = order a.dg.1 := by obtain ⟨_, q₁, -, q₂, -⟩ := h.pools _ _ tk; cases e.symm.trans q₁; exact q₂
  rcases (h.tidy e).spoken id a.party with ⟨sp, -⟩ | ⟨_, -, ⟨sp, -⟩ | ⟨o, ho, ⟨sp, -⟩ | ⟨v, hv, sp⟩⟩⟩ <;> rw [sp] at ct <;> try (simp at ct; done)
  have hd := sat.heard
  obtain ⟨lam, len⟩ := (h.tidy e).vouched _ v hv
  rw [ho] at lam
  rw [sp, List.take_of_length_le n, lt] at hd
  simp only [List.map_cons, List.cons_prefix_cons] at hd
  obtain ⟨-, rfl, rfl, -⟩ := hd
  refine ⟨id, p, v, code o.1, q, tk, e, hv, le_antisymm (sat.count.trans (by rw [sp]; rfl)) n, eσ, sat.truth, st.fresh, ?_, ord ▸ len, by rw [lt]; rfl, seen, ?_⟩
  · rw [out, said, List.drop_left' ((flat_links _).1.trans (by rw [len, ord]))]
  · rw [sn, ← Option.some.inj lam]; rfl
attribute [local irreducible] code outputs later in
/-- At the gate all honest members hold one view under one name. -/
theorem Seated.gate (h : Seated r s z fed w l tab) (g : OnEngine.Gate w c a) {κ id v} (hk : κ ∈ a.kept) (out : κ.out = some ⟨code (α := Sid × Transcript Γ) (id, v), outputs a.dg⟩) (e : l id = some p)
    {j} (hj : j ∈ a.dg.1.old \ C) : z.seat (id, j) ≠ none ∧ p.vouched j = some v ∧ (fed (id, j)).1 = 3 ∧
      (tab (id, j)).1 = quartetAt ((outputs a.dg).map (portion a.dg.1 j (((w.run a.dg j).bind (·.kept)).elim 0 (·.σ)))) := by
  obtain ⟨b, hb, rfl, dg, kb, run⟩ := h.world.gate g hj
  obtain ⟨κ', kb⟩ := Option.isSome_iff_exists.1 kb
  obtain ⟨c', hb⟩ := List.mem_iff_getElem?.1 hb
  obtain ⟨id₁, p₁, v₁, -, q₁, -, e₁, u₁, f₁, t₁, -, -, -, n₁, l₁, -⟩ := h.ended hb kb
  obtain ⟨id₂, p₂, v₂, -, -, -, -, -, -, -, -, -, o₂, n₂, l₂, -⟩ := h.ended g.1 hk
  have c₂ : code (id, v) = code (id₂, v₂) := congrArg Moulin.Engine.Results.told (Option.some.inj (out.symm.trans o₂))
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (code_inj c₂)
  rw [dg] at l₁ n₁
  have c₁ : code (id₁, v₁) = code (id, v) := List.append_inj_right (Option.some.inj (l₁.symm.trans l₂)) (by rw [(flat_links _).1, (flat_links _).1, n₁, n₂])
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (code_inj c₁)
  cases e.symm.trans e₁
  exact ⟨by rw [q₁]; nofun, u₁, f₁, by rw [t₁, holding, dg, run, Option.bind_some, kb]; rfl⟩

end Glaze.Game.Joined.OnEngine.Squares

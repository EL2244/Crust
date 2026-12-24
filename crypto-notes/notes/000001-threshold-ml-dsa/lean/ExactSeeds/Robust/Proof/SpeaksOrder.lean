import ExactSeeds.Robust.Proof.SpeaksDefs
/-! The order after the act of sending. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup
open Classical Finset Function Common Engine Relation
open Shares (Rg Seat Place Product Wire)
variable {X : Setup} {μ : X.G.Streams} {p : X.Pub} {pend : X.Pend} {st : X.St} {y : X.Party} {L : X.BoxLog} {x : X.G.Log} {W : VaultLog X.G}
  {i j : X.G.H} {n a a' : ℕ} {u u' u₀ v : X.G.Sight} {z : X.G.Spot} {k : Check} {c : Rg} {q : X.G.Test} {r : Request X.Γ}
  {tr : X.G.H → List X.G.Said} {s : X.G.tallies.State} {τ : X.G.Msg} {d : X.G.Packet}

/-- A party has one run for a request. -/
theorem act_run_unique (h : Reach X.C X.cap (hintOf X.H X.pk) X.topOf st) {n' : ℕ} {w w'} (hz : (st.party j).runs[n]? = some w)
    (hz' : (st.party j).runs[n']? = some w') (e : w.req = w'.req) : n = n' :=
  let ⟨_, hb⟩ := List.exists_mem_of_ne_nil _ ((h.runs j).static hz).ne
  (h.runs j).once hz hz' hb (e ▸ hb)
/-- An entry of the public memory after a change of one entry. -/
theorem act_put_cases {m : X.Mem} {au au' : Bool} {w w'} {n' : ℕ} (h : ((m.put au i n w).tasks au' j)[n']? = some w') :
    (au' = au ∧ j = i ∧ n' = n ∧ w' = w) ∨ (¬ (au' = au ∧ j = i ∧ n' = n) ∧ (m.tasks au' j)[n']? = some w') := by
  simp only [Mem.put] at h
  by_cases e₀ : au' = au
  swap
  · rw [update_of_ne e₀] at h
    exact .inr ⟨fun k => e₀ k.1, h⟩
  subst e₀
  rw [update_self] at h
  by_cases e : j = i
  · subst e
    rw [update_self] at h
    by_cases e' : n = n'
    · subst e'
      rw [List.getElem?_set_self'] at h
      cases k : (m.tasks au' j)[n]? with
      | none => simp [k] at h
      | some w => exact .inl ⟨rfl, rfl, rfl, by simpa [k, eq_comm] using h⟩
    · rw [List.getElem?_set_ne e'] at h
      exact .inr ⟨fun k => e' k.2.2.symm, h⟩
  · rw [update_of_ne e] at h
    exact .inr ⟨fun k => e k.2.1, h⟩
theorem act_put_length {m : X.Mem} {au au' : Bool} {w} : ((m.put au i n w).tasks au' j).length = (m.tasks au' j).length := by
  simp only [Mem.put]
  by_cases e₀ : au' = au
  · subst e₀
    by_cases e : j = i
    · subst e; simp
    · simp [update_of_ne e]
  · rw [update_of_ne e₀]
/-- A seat after a change of one seat. -/
theorem act_seat_put {g g' : X.G.Dg} {w} : (s.put g i w).seat g' j = if g' = g ∧ j = i then some w else s.seat g' j := by
  by_cases e : g' = g
  · subst e
    by_cases e' : j = i
    · subst e'; simp [RobustTools.Committing.State.put]
    · simp [RobustTools.Committing.State.put, e']
  · simp [RobustTools.Committing.State.put, e]
theorem Seats.came (S : Seats p i v s) (h : p.Came j u) : (p.after i n v tr st s).Came j u :=
  fun w l b => ⟨.inl (h w l b).1, fun k => ⟨((h w l b).2 k).1.after, S.tight _ ((h w l b).2 k).2⟩⟩

section Pending
variable (o : Order p (some (i, n, v)))
include o
/-- A reveal follows the view of its commit. -/
theorem Order.parent (h : v.Reveals X.t) : ∃ u, p.Leads u ∧ X.Steps p.T u v ∧ u.g = v.prev ∧ u.check X.t ≠ none ∧ p.said u.g i := by
  rcases Leads.back o.leads with r | ⟨u, l, b⟩
  · exact ((o.grown.first r).not_reveals h).elim
  obtain ⟨k, a, g, e⟩ := h
  refine ⟨u, l, b, ?_, by rw [before_reveal (Leads.grown l) (act_follows b) e]; simp, (o.came u l (.inl b)).1⟩
  obtain ⟨_, _, -, -, rfl⟩ := b
  exact next_g.2.symm
theorem Order.after (e : st = { p.st with errors := st.errors, seen := st.seen }) (h : Reach X.C X.cap (hintOf X.H X.pk) X.topOf st)
    (S : Seats p i v s) : Order (p.after i n v tr st s) none := by
  obtain ⟨E, Z, rfl⟩ : ∃ E Z, st = { p.st with errors := E, seen := Z } := ⟨_, _, e⟩
  obtain ⟨hi, ft, lt, lv, ns, silent, came, newest, ent, run⟩ := o.pend i n v rfl
  have other {au j n'} (k : ¬ (au = v.au ∧ j = i ∧ n' = n)) (w) (q : some (i, n, v) = some (j, n', w)) : w.au ≠ au := fun e => by
    cases q; exact k ⟨e.symm, rfl, rfl⟩
  have fresh {au n' u} (k : ¬ (au = v.au ∧ i = i ∧ n' = n)) (hu : (p.m.tasks au i)[n']? = some (some u)) (q : v.key = u.key) : False := by
    obtain ⟨-, a, -, -, -, -, b⟩ := o.tasks au i n' u hu (other k)
    have same : v.au = u.au := Bool.eq_iff_iff.2 (by rw [au_iff, au_iff, q])
    cases au
    · obtain ⟨r, hr⟩ := act_key a
      obtain ⟨_, c, -⟩ := run r (q.trans hr)
      exact k ⟨(same.trans a).symm, rfl, act_run_unique o.reach (b r hr) c rfl⟩
    · exact k ⟨(same.trans a).symm, rfl, (o.apart i n n' u v hu (.inr rfl) q).symm⟩
  have mine {u} (k : (if v.Goes X.t then some v else none) = some u) : u = v ∧ v.Goes X.t := by
    by_cases g : v.Goes X.t
    · exact ⟨by simpa [g, eq_comm] using k, g⟩
    · simp [g] at k
  exact {
    reach := h
    reqs := o.reqs
    going := o.going
    passed := o.passed
    known := o.known
    shown := o.shown
    tidy := ⟨o.tidy.calls, o.tidy.batches, o.tidy.offers⟩
    length := fun j => act_put_length.trans (o.length j)
    named := o.named
    shut := fun j n' h _ => by
      rcases act_put_cases h with ⟨a, rfl, rfl, k⟩ | ⟨k, h⟩
      · obtain ⟨r, hr⟩ := act_key a.symm
        obtain ⟨live, c, goes⟩ := run r hr
        refine ⟨_, c, ?_⟩
        by_cases g : v.Goes X.t
        · simp [g] at k
        · simpa using fun q => g (goes.1 q)
      · refine o.shut j n' h fun w => ?_
        by_cases q : some (i, n, v) = some (j, n', w)
        · exact .inr (by simpa using other k w q)
        · exact .inl q
    tasks := fun au j n' u h _ => by
      rcases act_put_cases h with ⟨rfl, rfl, rfl, k⟩ | ⟨k, h₀⟩
      · obtain ⟨rfl, g⟩ := mine k.symm
        refine ⟨(mem_sdiff.1 hi).2, rfl, lv, g, .inr ⟨rfl, rfl⟩, fun w l sw q => sw.elim (newest w l · q) fun s₁ => ?_, fun r hr => ?_⟩
        · rw [Leads.unique o.tidy l lv s₁.1]
        · obtain ⟨live, c, goes⟩ := run r hr
          obtain rfl : live = true := goes.2 g
          exact c
      · obtain ⟨a, b, c, d, f, g, t⟩ := o.tasks au j n' u h₀ (other k)
        refine ⟨a, b, c, d, .inl f, fun w l sw q => sw.elim (g w l · q) fun s₁ => ?_, t⟩
        obtain ⟨s₂, rfl⟩ := s₁
        obtain rfl := Leads.unique o.tidy l lv s₂
        exact (fresh k h₀ q).elim
    pend := fun _ _ _ h => nomatch h
    said := fun g j h => by
      rcases h with h | ⟨rfl, rfl⟩
      · obtain ⟨u, a, b, c, d, f, g, t⟩ := o.said g j h
        exact ⟨u, a, b, c, d, f, g, S.came t⟩
      · exact ⟨v, lv, rfl, hi, ft, ent, ns, S.came came⟩
    line := fun j u u' l l' s s' q => by
      rcases s with s | ⟨s, rfl⟩ <;> rcases s' with s' | ⟨s', e'⟩
      · exact o.line j u u' l l' s s' q
      · obtain rfl := Leads.unique o.tidy l' lv s'
        exact .inl (newest u l (e' ▸ s) q)
      · obtain rfl := Leads.unique o.tidy l lv s
        exact .inr (newest u' l' s' q.symm)
      · rw [Leads.unique o.tidy l lv s, Leads.unique o.tidy l' lv s']
        exact .inl .refl
    ended := fun j w h => let ⟨u, a, b, c⟩ := o.ended j w h; ⟨u, a, b, .inl c⟩
    freed := fun b h => o.freed b (S.freed ▸ h)
    seats := fun g j w h => by
      rcases (S.new g j w h).2 with ⟨w₀, a, b, c⟩ | ⟨rfl, rfl, b, q, c, d⟩
      · obtain ⟨u, q, l, e, ck, f, sj, t⟩ := o.seats g j w₀ a
        refine ⟨u, q, l, e, ck, b.trans f, .inl sj, fun k => ?_⟩
        rcases c k with c₁ | ⟨c₁, rfl, rfl⟩
        · exact let ⟨v', a, b, c⟩ := t c₁; ⟨v', a, b, .inl c⟩
        · obtain ⟨u', l', b', e', -⟩ := o.parent c₁
          obtain rfl := Leads.unique o.tidy l l' (e.trans e'.symm)
          exact ⟨v, b', c₁, .inr ⟨rfl, rfl⟩⟩
      · exact ⟨v, q, lv, rfl, c, d, .inr ⟨rfl, rfl⟩, fun k => (k b).elim⟩
    seated := fun u j l k h => by
      rcases h with h | ⟨h, rfl⟩
      · exact S.old _ _ (o.seated u j l k h)
      · obtain rfl := Leads.unique o.tidy l lv h
        exact S.mine k
    tight := fun g h => by
      rcases S.fixed g h with h | ⟨rfl, k, all⟩
      · exact let ⟨u, a, b⟩ := o.tight g h; ⟨u, a.after, b⟩
      · refine ⟨v, ⟨lv, ft, fun l m => ?_⟩, rfl, k⟩
        by_cases e : l = i
        exacts [.inr ⟨rfl, e⟩, .inl (all l (mem_erase.2 ⟨e, m⟩))]
    apart := fun j a b u w hu hw q => by
      have hw₁ := hw.resolve_right fun k => nomatch k
      rcases act_put_cases hu with ⟨-, e₁, e₂, k⟩ | ⟨k, hu₀⟩ <;> rcases act_put_cases hw₁ with ⟨-, e₃, e₄, k'⟩ | ⟨k', hw₀⟩
      · exact e₄.trans e₂.symm
      · subst e₁
        exact (fresh k' hw₀ ((mine k.symm).1 ▸ q.symm)).elim
      · subst e₃
        exact (fresh k hu₀ ((mine k'.symm).1 ▸ q)).elim
      · exact o.apart j a b u w hu₀ (.inl hw₀) q
    here := fun g j w h => (S.new g j w h).1 }
theorem Order.seats_still (h : v.check X.t = none) : Seats p i v p.tally :=
  ⟨rfl, fun _ _ => id, fun g j w k => ⟨o.here g j w k, .inl ⟨w, k, rfl, .inl⟩⟩, fun k => (k h).elim, fun _ => id, fun _ => .inl⟩
theorem Order.seats_commit (h : v.check X.t = some q) (m salt) {t : Prop} (ht : t → ∀ l ∈ (v.O \ X.C).erase i, p.said v.g l) :
    Seats p i v (commitAt p.tally v i q m salt t) := by
  have loose : ¬ p.tally.tight v.g := fun k => by
    obtain ⟨u, w, e, -⟩ := o.tight _ k
    exact o.not_whole (Leads.unique o.tidy w.1 o.leads e ▸ w)
  refine ⟨rfl, fun g j k => ?_, fun g j w k => ?_, fun _ => ?_, fun g k => ?_, fun g k => ?_⟩
  · rw [commitAt, act_seat_put]
    split_ifs
    exacts [by simp, k]
  · rw [commitAt, act_seat_put] at k
    split_ifs at k with e
    · cases k
      exact ⟨id, .inr ⟨e.1, e.2, rfl, q, h, rfl⟩⟩
    · exact ⟨o.here g j w k, .inl ⟨w, k, rfl, .inl⟩⟩
  · rw [commitAt, act_seat_put, if_pos ⟨rfl, rfl⟩]
    simp
  · show update p.tally.tight v.g t g
    rwa [update_of_ne fun e : g = v.g => loose (e ▸ k)]
  · change update p.tally.tight v.g t g at k
    by_cases e : g = v.g
    · subst e
      rw [update_self] at k
      exact .inr ⟨rfl, by simp [h], ht k⟩
    · rw [update_of_ne e] at k
      exact .inl k
/-- At a reveal the party has a seat with no root. -/
theorem Order.seat_prev (h : v.Reveals X.t) : ∃ w, p.tally.seat v.prev i = some w ∧ w.root = none ∧ ¬ w.gone := by
  obtain ⟨u, l, b, e, k, si⟩ := o.parent h
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (o.seated u i l k si)
  refine ⟨w, e ▸ hw, by_contra fun r => ?_, o.here _ _ w hw⟩
  obtain ⟨u', _, l', e', -, -, -, t⟩ := o.seats _ _ w hw
  obtain rfl := Leads.unique o.tidy l' l e'
  obtain ⟨v', b', ⟨_, _, _, rv⟩, sv⟩ := t r
  have := Steps.forced (Leads.grown l) (.inl k) b b' (o.pend i n v rfl).2.2.2.2.1 (by simp [rv])
  exact o.silent (this ▸ sv)
theorem Order.reveal_eq (h : v.Reveals X.t) (root) : ∃ w, p.tally.seat v.prev i = some w ∧ ¬ w.gone ∧ p.tally.reveal v.prev i root =
    (some (w.m, w.salt), p.tally.put v.prev i { w with root := some root, full := p.tally.Others v.prev w.frame.P i }) := by
  obtain ⟨w, a, b, c⟩ := o.seat_prev h
  refine ⟨w, a, c, ?_⟩
  simp only [RobustTools.Committing.State.reveal, a]
  rw [if_pos ⟨b, c⟩]
theorem Order.seats_reveal (h : v.Reveals X.t) (root) : Seats p i v (p.tally.reveal v.prev i root).2 := by
  obtain ⟨w₀, a, c, e⟩ := o.reveal_eq h root
  rw [e]
  refine ⟨rfl, fun g j k => ?_, fun g j w k => ?_, fun k => (k (reveals_silent h).1).elim, fun _ => id, fun _ => .inl⟩
  · rw [act_seat_put]
    split_ifs
    exacts [by simp, k]
  · rw [act_seat_put] at k
    split_ifs at k with e
    · cases k
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨c, .inl ⟨w₀, a, rfl, fun _ => .inr ⟨h, rfl, rfl⟩⟩⟩
    · exact ⟨o.here g j w k, .inl ⟨w, k, rfl, .inl⟩⟩
/-- The reveal is never refused. -/
theorem Order.reveals (h : v.Reveals X.t) (root) : (p.tally.reveal v.prev i root).1 ≠ none := by
  obtain ⟨w, -, -, e⟩ := o.reveal_eq h root
  simp [e]
/-- The order after the message, before the ideal engine is asked. -/
theorem Order.after' : Order (p.sent i n v) none := by
  refine o.after rfl o.reach ?_
  cases h : v.check X.t with
  | none => exact o.seats_still h
  | some q => exact o.seats_commit h _ _ False.elim
end Pending
/-- A reveal keeps frames, entries and the fixed sums. -/
theorem Entries.reveal {E} (h : Entries μ p E s) (g j root) : Entries μ p E (s.reveal g j root).2 := by
  unfold RobustTools.Committing.State.reveal
  split
  · rename_i w e
    split_ifs
    · refine ⟨h.fair, fun g' l => ?_, h.data, h.closed, h.sound⟩
      rw [h.made, act_seat_put]
      split_ifs with k
      · rw [k.1, k.2, e]; rfl
      · rfl
    · exact h
  · exact h
end ExactSeeds.Robust.Proof.Setup

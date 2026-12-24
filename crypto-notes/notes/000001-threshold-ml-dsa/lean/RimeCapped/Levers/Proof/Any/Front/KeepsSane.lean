import RimeCapped.Levers.Proof.Any.Front.KeepsStay
/-! # Any T of N: each move of the middle game keeps the facts on its state -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
variable {G : Sharing} {m : Move G} {t t' : St G} {u u' v : Rec G} {h : ℕ}

/-- Slots are numbered upwards, and a slot that has closed stays closed. -/
def Shelved (t t' : St G) : Prop :=
  ∀ l, (t.books l).next ≤ (t'.books l).next ∧ ∀ ℓ < (t.books l).next, ℓ ∈ (t'.books l).slots → ℓ ∈ (t.books l).slots
theorem Shelved.refl (e : t'.books = t.books) : Shelved t t' := fun _ => e ▸ ⟨le_rfl, fun _ _ c => c⟩
theorem Shelved.update {i : Party G} {x : Books G.ρ} (e : t'.books = update t.books i x) (h1 : (t.books i).next ≤ x.next)
    (h2 : ∀ ℓ < (t.books i).next, ℓ ∈ x.slots → ℓ ∈ (t.books i).slots) : Shelved t t' := fun l => by
  rw [e]
  by_cases c : l = i
  · subst c; rw [update_self]; exact ⟨h1, h2⟩
  · rw [update_of_ne c]; exact ⟨le_rfl, fun _ _ c => c⟩
theorem Later.two (L : Later t t') {l : Party G} {vw : Dig} (c : ∃ v ∈ t.sessions, v.i = l ∧ 2 ≤ v.passed ∧ v.vw = vw) :
    ∃ v ∈ t'.sessions, v.i = l ∧ 2 ≤ v.passed ∧ v.vw = vw :=
  let ⟨v, hv, c1, c2, c3⟩ := c; let ⟨v', hv', s⟩ := L v hv; ⟨v', hv', s.i.trans c1, c2.trans s.le, (s.two c2).1.trans c3⟩
theorem Later.four (L : Later t t') {l : Party G} {vw : Dig} (c : ∃ v ∈ t.sessions, v.i = l ∧ 4 ≤ v.passed ∧ v.last = vw) :
    ∃ v ∈ t'.sessions, v.i = l ∧ 4 ≤ v.passed ∧ v.last = vw :=
  let ⟨v, hv, c1, c2, c3⟩ := c; let ⟨v', hv', s⟩ := L v hv; ⟨v', hv', s.i.trans c1, c2.trans s.le, (s.last c2).1.trans c3⟩

/-- The general rule: each fact is old, or is shown for the new state. -/
theorem St.Sane.step (hn : 1 ≤ G.ρ.ns) (s : t.Sane) (L : Later t t') (B : Shelved t t') (shape : t'.Shape) (keyed : t'.gid.isSome → t'.key.isSome)
    (new : ∀ v ∈ t'.sessions, v ∈ t.sessions ∧ (v.passed = 5 → t'.aims v.last = t.aims v.last) ∨ v.Well ∧
      (2 ≤ v.passed → v.first + G.ρ.ns ≤ (t'.books v.i).next) ∧ (v.passed = 5 → ∃ X ∈ t'.aims v.last, ∀ j, ∀ r ∈ v.ready j, v.target X j = some r))
    (mono : ∀ vw, (t.joined vw).isSome → (t'.joined vw).isSome)
    (joined : ∀ vw, ∀ J ∈ t'.joined vw, J ∈ t.joined vw ∨
      (∃ u ∈ t'.sessions, 2 ≤ u.passed ∧ u.vw = vw ∧ u.S = some J.S ∧ u.list = J.list ∧ u.sums = J.sums ∧ u.pk = J.pk ∧ u.file = J.file) ∧
        ∀ l ∈ J.S.honest, ∃ v ∈ t'.sessions, v.i = l ∧ 2 ≤ v.passed ∧ v.vw = vw)
    (aims : ∀ vw, ∀ X ∈ t'.aims vw, X ∈ t.aims vw ∨ (∃ u ∈ t'.sessions, 4 ≤ u.passed ∧ u.last = vw ∧ u.S = some X.S ∧ (t'.joined u.vw).isSome ∧
      X.lead = { u with stage := 4, passed := 4, ready := X.lead.ready }) ∧ ∀ l ∈ X.S.honest, ∃ v ∈ t'.sessions, v.i = l ∧ 4 ≤ v.passed ∧ v.last = vw)
    (tags : ∀ vw i l, t'.tags (vw, i, l) ≠ none → t.tags (vw, i, l) ≠ none ∨ ∃ v ∈ t'.sessions, v.i = i ∧ 4 ≤ v.passed ∧ v.last = vw)
    (done : ∀ vw j, ∀ l ∈ t'.done (vw, j), l ∈ t.done (vw, j) ∨ ∃ v ∈ t'.sessions, v.i = l ∧ v.passed = 5 ∧ v.last = vw ∧ (v.ready j).isSome ∧
      v.first + j % G.ρ.ns ∉ (t'.books l).slots)
    (zero : ∀ z, t'.done z = ∅ → t'.given z = 0 ∧ t'.owed z = 0) (dead : t'.dead = t.dead := by rfl) :
    t'.Sane where
  shape := shape
  well v hv := (new v hv).elim (fun c => s.well v c.1) And.left
  keyed := keyed
  room v hv := (new v hv).elim (fun c h2 => (s.room v c.1 h2).trans (B _).1) fun c => c.2.1
  joined vw J hJ := (joined vw J hJ).elim (fun c => by
    obtain ⟨⟨u, hu, c1, c2, c3, c4, c5, c6, c7⟩, d⟩ := s.joined vw J c
    obtain ⟨u', hu', q⟩ := L u hu
    obtain ⟨q1, q2, q3, q4, q5, -⟩ := q.two c1
    exact ⟨⟨u', hu', c1.trans q.le, q1.trans c2, q2.trans c3, q3.trans c4, q4.trans c5, q5.1.trans c6, q5.2.trans c7⟩, fun l hl => L.two (d l hl)⟩) id
  aims vw X hX := (aims vw X hX).elim (fun c => by
    obtain ⟨⟨u, hu, c1, c2, c3, c4, c5⟩, d⟩ := s.aims vw X c
    obtain ⟨u', hu', q⟩ := L u hu
    obtain ⟨q1, q2, -⟩ := q.two (by omega)
    refine ⟨⟨u', hu', c1.trans q.le, (q.last c1).1.trans c2, q2.trans c3, q1 ▸ mono _ c4, c5.trans ?_⟩, fun l hl => L.four (d l hl)⟩
    rw [q.four c1]) id
  ready v hv h5 := (new v hv).elim (fun c => c.2 h5 ▸ s.ready v c.1 h5) fun c => c.2.2 h5
  tags vw i l c := (tags vw i l c).elim (fun c => L.four (s.tags vw i l c)) id
  done vw j l hl := (done vw j l hl).elim (fun c => by
    obtain ⟨v, hv, rfl, c2, c3, c4, c5⟩ := s.done vw j l c
    obtain ⟨v', hv', q⟩ := L v hv
    have := s.room v hv (by omega)
    have := Nat.mod_lt j.val hn
    refine ⟨v', hv', q.i, (q.five c2).1, (q.last (by omega)).1.trans c3, (q.five c2).2 ▸ c4, fun e => c5 ((B _).2 _ (by omega) ?_)⟩
    rwa [(q.two (by omega)).2.2.2.2.2] at e) id
  zero := zero
  buried := dead ▸ s.buried
theorem St.Sane.steady (s : t.Sane) : t.Steady := fun u hu => (s.well u hu).stage
theorem St.Shape.entered (hs : t.Shape) (hg : t.gid.isSome) (i : Party G) (r) : (entered t i r).Shape := by
  have key (x : Rec G) (e : x.run = t.count) : ((t.sessions ++ x :: t.dead).map (·.run)).Nodup ∧
      (∀ u ∈ t.sessions ++ x :: t.dead, u.run < t.count + 1) ∧ (t.sessions ++ x :: t.dead).length ≤ t.count + 1 := by
    have p : (t.sessions ++ x :: t.dead).Perm (x :: t.all) := List.perm_middle
    refine ⟨(p.map _).nodup_iff.2 (List.nodup_cons.2 ⟨fun c => ?_, hs.nodup⟩), fun u hu => ?_, p.length_eq.trans_le (Nat.succ_le_succ hs.length)⟩
    · obtain ⟨u, hu, c⟩ := List.mem_map.1 c
      exact (hs.lt u hu).ne (c.trans e)
    · exact (List.mem_cons.1 (p.subset hu)).elim (fun c => c ▸ e ▸ Nat.lt_succ_self _) fun c => (hs.lt u c).trans (Nat.lt_succ_self _)
  rcases r with _ | r
  · obtain ⟨k1, k2, k3⟩ := key (.new t.count i 0 0) rfl
    exact ⟨k1, k2, k3, fun _ => hg, fun u hu => (List.mem_cons.1 hu).elim (· ▸ ⟨rfl, rfl⟩) (hs.dead u)⟩
  · have k := key (.new t.count i 1 r) rfl
    rw [← List.singleton_append, ← List.append_assoc] at k
    exact ⟨k.1, k.2.1, k.2.2, fun _ => hg, hs.dead⟩
/-- A view on which a holder has not yet revealed is that of no session that has signed. -/
theorem St.Sane.not_signed (s : t.Sane) (o : t.Sound) (hu : u ∈ t.sessions) (h3 : u.passed = 3) (hv : v ∈ t.sessions) (h5 : v.passed = 5) :
    v.vw ≠ u.vw := fun e => by
  obtain ⟨X, hX, -⟩ := s.ready v hv h5
  obtain ⟨⟨w, hw, c1, c2, c3, -⟩, d⟩ := s.aims _ X hX
  have e1 := (o.last w hw v hv c1 (by omega) c2).1.trans e
  have e2 := (o.view w hw u hu (by omega) (by omega) e1).1
  obtain ⟨w', hw', d1, d2, d3⟩ := d u.i ((s.well u hu).mem (by omega) (e2.symm.trans c3))
  cases s.one_view o hw' hu (by omega) (by omega) ((o.last w' hw' v hv d2 (by omega) d3).1.trans e) d1
  omega

theorem Next.sane (hn : 1 ≤ G.ρ.ns) (n : Next m t t') (s : t.Sane) (o : t'.Sound) : t'.Sane := by
  have L := n.later s.steady
  have hs := s.shape
  have mem {h u u'} (hu : t.sessions[h]? = some u) : u' ∈ t.sessions.set h u' := List.mem_set (List.getElem?_eq_some_iff.1 hu).1 _
  cases n with
  | same => exact s
  | deal v => exact { s with shape := ⟨hs.nodup, hs.lt, hs.length, hs.gid, hs.dead⟩, keyed := fun _ => rfl }
  | name g _ c => exact { s with shape := ⟨hs.nodup, hs.lt, hs.length, fun _ => rfl, hs.dead⟩, keyed := fun _ => c }
  | commit i r _ hg hi =>
    have x := hs.entered hg i r
    rcases r with _ | r
    · exact { s with shape := x, buried := fun u hu => (List.mem_cons.1 hu).elim (· ▸ hi) (s.buried u) }
    refine s.step hn L (.refl rfl) x s.keyed (fun v hv => (List.mem_append.1 hv).imp (⟨·, fun _ => rfl⟩) fun c => ?_) (fun _ c => c)
      (fun _ _ => .inl) (fun _ _ => .inl) (fun _ _ _ => .inl) (fun _ _ _ => .inl) s.zero
    rw [List.mem_singleton.1 c]
    exact ⟨⟨.inr rfl, ⟨le_rfl, by simp [Rec.new]⟩, hi, nofun, nofun, nofun, by simp [Rec.new], by simp [Rec.new]⟩, nofun, nofun⟩
  | lose h u hu =>
    have x := hs.put (u' := { u with stage := 0 }) hu rfl
    have hm := List.mem_of_getElem? hu
    have B : Shelved t (t.lose h u) := .update rfl le_rfl fun _ _ c => (mem_sdiff.1 c).1
    refine s.step hn L B ⟨x.nodup, x.lt, x.length, x.gid, x.dead⟩ s.keyed
      (fun v hv => (List.mem_or_eq_of_mem_set hv).imp (⟨·, fun _ => rfl⟩) fun c => ?_) (fun _ c => c)
      (fun _ _ => .inl) (fun _ _ => .inl) (fun _ _ _ => .inl) (fun _ _ _ => .inl) s.zero
    subst c
    have w := s.well u hm
    exact ⟨⟨.inl rfl, w.passed, w.honest, w.listed, w.two, w.three, w.kept, w.live⟩, fun c => (s.room u hm c).trans (B _).1, s.ready u hm⟩
  | opened h u pk F S n list sums vw sd y J _ hu hst e1 e2 _ hJ =>
    have x := hs.put (u' := u.opened pk F S list sums vw sd y (t.books u.i).next) hu rfl
    have w := s.well u (List.mem_of_getElem? hu)
    refine s.step hn L (.update rfl le_self_add fun ℓ l c => (mem_union.1 c).resolve_right fun z => (mem_Ico.1 z).1.not_gt l)
      ⟨x.nodup, x.lt, x.length, x.gid, x.dead⟩ s.keyed (fun v hv => (List.mem_or_eq_of_mem_set hv).imp (⟨·, fun _ => rfl⟩) fun c => ?_)
      (fun vw' c => ?_) (fun vw' J' c => ?_) (fun _ _ => .inl) (fun _ _ _ => .inl) (fun _ _ _ => .inl) s.zero
    · subst c
      refine ⟨⟨.inr rfl, by simp [Rec.opened], w.honest, fun _ => ⟨S, n, rfl, e1, e2⟩, fun _ => rfl, nofun, by simp [Rec.opened],
        by simp [Rec.opened]⟩, fun _ => ?_, nofun⟩
      show _ ≤ (update t.books u.i _ u.i).next
      rw [update_self]; exact le_rfl
    · rcases hJ with rfl | ⟨-, seeds, x, keys, rfl⟩
      · exact c
      · show (update t.joined vw _ vw').isSome
        by_cases q : vw' = vw
        · subst q; rw [update_self]; rfl
        · rwa [update_of_ne q]
    · rcases hJ with rfl | ⟨mates, seeds, x, keys, rfl⟩
      · exact .inl c
      change update t.joined vw _ vw' = some J' at c
      by_cases q : vw' = vw
      swap; · rw [update_of_ne q] at c; exact .inl c
      subst q
      rw [update_self] at c
      cases c
      refine .inr ⟨⟨_, mem hu, le_rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun l hl => ?_⟩
      by_cases e : l = u.i
      · exact ⟨_, mem hu, e.symm, le_rfl, rfl⟩
      · obtain ⟨v, hv, c1, c2, c3⟩ := mates l (mem_erase.2 ⟨e, hl⟩)
        exact L.two ⟨v, hv, c1, by have := (s.well v hv).stage; omega, c3⟩
  | refined h u sds es lows r v vw _ hu hst e =>
    have hm := List.mem_of_getElem? hu
    have w := s.well u hm
    have p := s.steady.passed hu hst
    refine s.step hn L (.refl rfl) (hs.put hu rfl) s.keyed (fun v hv => (List.mem_or_eq_of_mem_set hv).imp (⟨·, fun _ => rfl⟩) fun c => ?_)
      (fun _ c => c) (fun _ _ => .inl) (fun _ _ => .inl) (fun _ _ _ => .inl) (fun _ _ _ => .inl) s.zero
    subst c
    refine ⟨⟨.inr rfl, by simp [Rec.refined], w.honest, fun _ => w.listed p.ge, nofun, fun _ => rfl, fun _ j k hk => ?_, by simp [Rec.refined]⟩,
      fun _ => s.room u hm p.ge, nofun⟩
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hk
    exact ⟨e j x hx, rfl⟩
  | revealed h u S msg mu live vw sd spare X τ _ hu hst hS hmu hl hX =>
    have x := hs.put (u' := u.revealed mu live vw sd spare) hu rfl
    have hm := List.mem_of_getElem? hu
    have w := s.well u hm
    have p := s.steady.passed hu hst
    refine s.step hn L (.refl rfl) ⟨x.nodup, x.lt, x.length, x.gid, x.dead⟩ s.keyed
      (fun v hv => (List.mem_or_eq_of_mem_set hv).imp (⟨·, fun h5 => ?_⟩) fun c => ?_) (fun _ c => c) (fun _ _ => .inl) (fun vw' X' c => ?_)
      (fun vw' i l c => ?_) (fun _ _ _ => .inl) s.zero
    · rename_i old
      rcases hX with rfl | ⟨-, seeds, hit, rfl⟩
      · rfl
      exact update_of_ne (fun q => s.not_signed (L.sound o) hm p old h5 (o.last v hv _ (mem hu) (by omega) le_rfl q).1) _ _
    · subst c
      exact ⟨⟨.inr rfl, by simp [Rec.revealed], w.honest, fun _ => w.listed (by omega), nofun, nofun, fun _ => w.kept p.ge, fun _ => ⟨hmu, hl⟩⟩,
        fun _ => s.room u hm (by omega), nofun⟩
    · rcases hX with rfl | ⟨⟨hj, mates⟩, seeds, hit, rfl⟩
      · exact .inl c
      change update t.aims vw _ vw' = some X' at c
      by_cases q : vw' = vw
      swap; · rw [update_of_ne q] at c; exact .inl c
      subst q
      rw [update_self] at c
      cases c
      refine .inr ⟨⟨_, mem hu, le_rfl, rfl, hS, hj, rfl⟩, fun l hl => ?_⟩
      by_cases e : l = u.i
      · exact ⟨_, mem hu, e.symm, le_rfl, rfl⟩
      · exact L.four (mates l (mem_erase.2 ⟨e, hl⟩))
    · by_cases q : vw' = vw ∧ i = u.i
      · exact .inr ⟨_, mem hu, q.2.symm, le_rfl, q.1.symm⟩
      · exact .inl fun e => c ((if_neg q).trans e)
  | flagged h u S X r _ hu hst hX e =>
    have x := hs.put (u' := { u with stage := 5, passed := 5, ready := r }) hu rfl
    have hm := List.mem_of_getElem? hu
    have w := s.well u hm
    have p := s.steady.passed hu hst
    refine s.step hn L (.refl rfl) ⟨x.nodup, x.lt, x.length, x.gid, x.dead⟩ s.keyed
      (fun v hv => (List.mem_or_eq_of_mem_set hv).imp (⟨·, fun _ => rfl⟩) fun c => ?_) (fun _ c => c)
      (fun _ _ => .inl) (fun _ _ => .inl) (fun _ _ _ => .inl) (fun _ _ _ => .inl) s.zero
    subst c
    exact ⟨⟨.inr rfl, by simp, w.honest, fun _ => w.listed (by omega), nofun, nofun, fun _ => w.kept (by omega), fun _ => w.live p.ge⟩,
      fun _ => s.room u hm (by omega), fun _ => ⟨X, hX, e⟩⟩
  | answered u j r z out _ hu hst hr =>
    refine s.step hn L (.update rfl le_rfl fun _ _ => mem_of_mem_erase) ⟨hs.nodup, hs.lt, hs.length, hs.gid, hs.dead⟩ s.keyed
      (fun v hv => .inl ⟨hv, fun _ => rfl⟩) (fun _ c => c) (fun _ _ => .inl) (fun _ _ => .inl) (fun _ _ _ => .inl) (fun vw j' l c => ?_) fun κ c => ?_
    · change l ∈ update t.done (u.last, j) _ (vw, j') at c
      by_cases q : (vw, j') = (u.last, j)
      swap; · rw [update_of_ne q] at c; exact .inl c
      cases q
      rw [update_self] at c
      refine (mem_insert.1 c).symm.imp_right fun e => ⟨u, hu, e.symm, by have := (s.well u hu).stage; omega, rfl, by simp [hr], ?_⟩
      subst e
      show _ ∉ (update t.books u.i _ u.i).slots
      rw [update_self]; exact notMem_erase _ _
    · change update t.done (u.last, j) _ κ = ∅ at c
      by_cases q : κ = (u.last, j)
      · subst q; rw [update_self] at c; exact absurd c (insert_ne_empty _ _)
      · rw [update_of_ne q] at c
        exact ⟨(update_of_ne q _ _).trans (s.zero κ c).1, (update_of_ne q _ _).trans (s.zero κ c).2⟩

theorem keeps : Keeps := fun _ hn hK _ _ _ m _ _ r hr =>
  have n := next_answer m r hr
  ⟨fun s => ⟨n.steady s, (n.later s).sound⟩, n.sane hn, n.left (hn.trans hK), n.count⟩
end RimeCapped.Levers.Any.Middle

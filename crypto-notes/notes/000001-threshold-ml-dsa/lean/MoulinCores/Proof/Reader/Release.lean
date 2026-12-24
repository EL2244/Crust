import MoulinCores.Proof.Reader.Open

/-! # Release and the verdict -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset Function Classical Reader
variable {p : Profile} {C : Finset p.Party} {B : Book p} {s : Seen p} {N : Counts}
variable {j : p.Party} {a : Name} {r : Request p} {v : View}

theorem Inv.recorded (h : Inv C B s) (ha : B.Tries a r) (ht : B.Told j a (p.last + 1) v) (hf : B.Final j (.nonce (r.nonce a.2)))
    (hp : B.phase j a = none) (hn : B.releases a j = none)
    (hu : ∀ a' r', B.releases a' j ≠ none → B.At a'.1 r' → r'.nonce a'.2 ≠ r.nonce a.2) :
    Inv C { B with releases := update B.releases a (update (B.releases a) j (some v)) } s := by
  set B' : Book p := { B with releases := update B.releases a (update (B.releases a) j (some v)) }
  have rl (a' l) : B'.releases a' l = if a' = a ∧ l = j then some v else B.releases a' l := by
    by_cases x : a' = a <;> simp [B', x, update_apply]
  obtain ⟨hs, hl, hm⟩ := h
  refine ⟨{ hs with
    phase := fun l a' ph w e => ?_, releases := fun a' l w e => ?_, once := fun a₁ a₂ l r₁ r₂ x y z w e => ?_
    agreed := fun a' w e => ?_ }, { hl with }, { hm with }⟩
  · obtain ⟨b, c, d, f⟩ := hs.phase l a' ph w e
    refine ⟨b, c, ?_, f⟩
    rw [rl, if_neg, d]
    rintro ⟨rfl, rfl⟩
    rw [show B.phase l a' = _ from e] at hp; cases hp
  · rw [rl] at e; split_ifs at e with x
    · obtain ⟨rfl, rfl⟩ := x
      obtain rfl := Option.some.inj e
      exact ⟨ht, r, ha, hf⟩
    · exact hs.releases a' l w e
  · rw [rl] at x y
    by_cases u : a₁ = a ∧ l = j <;> by_cases u' : a₂ = a ∧ l = j
    · rw [u.1, u'.1]
    · obtain ⟨rfl, rfl⟩ := u
      obtain rfl := ha.1.unique z
      exact (hu a₂ r₂ (by rwa [if_neg u'] at y) w e.symm).elim
    · obtain ⟨rfl, rfl⟩ := u'
      obtain rfl := ha.1.unique w
      exact (hu a₁ r₁ (by rwa [if_neg u] at x) z e).elim
    · exact hs.once a₁ a₂ l r₁ r₂ (by rwa [if_neg u] at x) (by rwa [if_neg u'] at y) z w e
  · obtain ⟨r', x, y⟩ := hs.agreed a' w e
    exact ⟨r', x, fun l e => by have := y l e; rw [rl]; grind⟩

theorem Inv.released (h : Inv C B s) (hr : B.At a.1 r) (hp : B.phase j a = some (.releasing, v))
    (hb : B.held j (.nonce (r.nonce a.2)) = some (.bound a)) :
    Inv C { (B.mark j (· = .nonce (r.nonce a.2)) .spent).close j a with
      releases := update B.releases a (update (B.releases a) j (some v)) } s := by
  obtain ⟨pa, ⟨r', tr⟩, re, told⟩ := h.sound.phase j a _ _ hp
  obtain rfl := hr.unique tr.1
  have h' := (h.mark (j := j) (P := (· = .nonce (r.nonce a.2))) (t := .spent) fun _ e => by subst e; simp [Fades, hb]).close j a
  refine h'.recorded (r := r) tr told ⟨(h.sound.held j _ (by simp [hb])).1, ?_⟩ (by simp [Book.close_phase]) re fun a' r' x y e => ?_
  · simp [Book.close_held]
  · obtain ⟨w, x⟩ := Option.ne_none_iff_exists'.1 x
    obtain ⟨-, r'', z, f⟩ := h.sound.releases a' j w x
    obtain rfl : r'' = r' := z.1.unique y
    have := f.2
    simp [e, hb] at this

theorem Inv.truth (ok : p.Ok) (hC : #C ≤ p.f) (h : Inv C B s) (hr : B.At a.1 r) (hv : ∀ l ∈ r.honest C, B.releases a l = some v) :
    s.Allows N (.truth a v) ∧ ∀ t : Prop, Inv C (if t then { B with agreed := update B.agreed a (some v) } else B) (s.note (.truth a v) t) := by
  obtain ⟨hs, hl, hm⟩ := h
  obtain ⟨l, o⟩ := exists_honest ok hC r
  obtain ⟨told, r', tr, -⟩ := hs.releases a l v (hv l o)
  obtain rfl := hr.unique tr.1
  have all (l) (e : l ∈ r.honest C) : B.tops a l = some v.msg ∧ ∀ t ≤ p.last, B.opens a t l = some (v.cut p t) :=
    let x := (hs.releases a l v (hv l e)).1; ⟨x.1, fun t e => x.2.2.1 t (by omega)⟩
  refine ⟨⟨readAll ok hC hs hl tr told.2.1 all, ?_⟩, fun t => ?_⟩
  · simpa only [View.cut_kit, View.cut_chal] using hm.complete a r _ hr fun l e => (all l e).2 _ le_rfl
  · by_cases ht : t
    · simp only [Seen.note, if_pos ht]
      refine ⟨{ hs with agreed := fun a' w e => ?_ }, { hl with agreed := by simp [hl.agreed], tested := fun m e => ?_ }, { hm with }⟩
      · by_cases x : a' = a
        · subst x
          obtain rfl : v = w := by simpa using e
          exact ⟨r, hr, hv⟩
        · exact hs.agreed a' w (by simpa [x] using e)
      · obtain ⟨a', r', x, y, z, w⟩ := hl.tested m e
        exact ⟨a', r', x, y, z, by by_cases x : a' = a <;> simp [x, w]⟩
    · simp only [Seen.note, if_neg ht]
      exact ⟨hs, hl, hm⟩

theorem Inv.ask (ok : p.Ok) (hC : #C ≤ p.f) (h : Inv C B s) (hv : B.agreed a = some v) (hn : a ∉ B.asked) (ht : B.tests < N.tests) :
    s.Allows N (.verdict a v) ∧
    ∀ e, Inv C { B with asked := insert a B.asked, tests := B.tests + 1 } (s.note (.verdict a v) e) := by
  obtain ⟨hs, hl, hm⟩ := h
  obtain ⟨r, hr, all⟩ := hs.agreed a v hv
  obtain ⟨l, o⟩ := exists_honest ok hC r
  obtain ⟨told, r', tr, -⟩ := hs.releases a l v (all l o)
  obtain rfl := hr.unique tr.1
  have pa := hs.releases_passed (a := a) (j := l) (by simp [all l o])
  obtain ⟨r', x, -, pn, -⟩ := hl.plan a (ready_of_passed hs hl pa tr).2
  obtain rfl := hr.unique x.1
  refine ⟨⟨hl.agreed ▸ hv, told.2.1, fun i => told.2.2.2 i (Nat.lt_succ_of_le (ok.stages _)), fun e => ?_, hl.tests ▸ ht⟩,
    fun _ => ⟨{ hs with }, { hl with tests := congrArg (· + 1) hl.tests, tested := fun m e => ?_ }, { hm with }⟩⟩
  · obtain ⟨a', r', x, y, z, w⟩ := hl.tested _ e
    obtain ⟨w, w'⟩ := Option.ne_none_iff_exists'.1 w
    obtain ⟨r'', y', all'⟩ := hs.agreed a' w w'
    obtain rfl := y.unique y'
    obtain ⟨l', o'⟩ := exists_honest ok hC r'
    obtain ⟨-, r'', tr', -⟩ := hs.releases a' l' w (all' l' o')
    obtain rfl := y.unique tr'.1
    have c₁ := (hs.carried hr (l := l) (by simp [pa]) (Request.carries_nonce tr.2.1 tr.2.2)).2.2
    have c₂ := (hs.carried y (l := l') (by simp [hs.releases_passed (a := a') (j := l') (by simp [all' l' o'])])
      (Request.carries_nonce tr'.2.1 tr'.2.2)).2.2
    rw [z, pn] at c₂
    have : l ∈ r'.honest C := by 
      obtain ⟨r₁, a₁, b₁, -⟩ := c₁; obtain ⟨r₂, a₂, b₂, -⟩ := c₂; obtain rfl := a₁.unique a₂
      unfold Request.honest; rw [← b₂, b₁]; exact o
    exact hn (hs.once a' a l r' r (by simp [all' l this]) (by simp [all l o]) y hr (z.trans pn) ▸ x)
  · rcases e with rfl | e
    · exact ⟨a, r, .inl rfl, hr, pn.symm, by simp [hv]⟩
    · obtain ⟨a', r', x, y⟩ := hl.tested m e
      exact ⟨a', r', .inr x, y⟩

end MoulinCores

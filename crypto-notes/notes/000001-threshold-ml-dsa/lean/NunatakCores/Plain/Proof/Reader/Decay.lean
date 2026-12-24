import NunatakCores.Plain.Proof.Reader.Invariant
/-! # Acts that end states, and acts that only add to the book -/
noncomputable section
namespace NunatakCores.Plain
open Classical Finset Function Common Common.KeyOnly
variable {p : Profile} {ω : Widths} {Γ : Parties} {Q : ℕ} {g : Bytes → Out} {key : Key} {B : Book p Γ} {s : Seen p} {V : Vault p}

/-- Batches fail, items are dropped or freed, and attempts close. -/
theorem Inv.decay (i : Inv ω Q g key B s V) {st k ph}
    (hs : ∀ l n, st l n = B.status l n ∨ B.status l n = .joined ∧ st l n = .failed)
    (hk : ∀ l y, k l y = B.kept l y ∨ k l y = none ∨ (B.kept l y ≠ none ∧ k l y = some .dropped) ∨
      ∃ a, B.kept l y = some (.bound a) ∧ k l y = some .free)
    (hl : ∀ l y n, k l y = some (.locked n) → st l n = .joined)
    (hp : ∀ l a x, ph l a = some x → B.phase l a = some x ∧ ∀ y, B.kept l y = some (.bound a) → k l y = some (.bound a)) :
    Inv ω Q g key { B with status := st, kept := k, phase := ph } s V := by
  have idle {l n} : st l n ≠ .idle ↔ B.status l n ≠ .idle := by rcases hs l n with e | ⟨e, e'⟩ <;> simp [*]
  have pass {l n} : st l n = .passed ↔ B.status l n = .passed := by rcases hs l n with e | ⟨e, e'⟩ <;> simp [*]
  have pend {l n} : st l n = .joined ∨ st l n = .failed ↔ B.Pending l n := by
    unfold Book.Pending; rcases hs l n with e | ⟨e, e'⟩ <;> simp [*]
  have onn {n r} (h : B.On n r) : ∀ j ∈ Γ.honest r.crew, st j n ≠ .idle := fun j hj => idle.2 (h j hj)
  have h := i.sound; have t := i.linked
  refine ⟨i.wf, i.pub, ⟨fun l n e => ?_, fun l n r e => h.passed l n r (pass.1 e), h.rounds, fun a e => ?_, fun n e => ?_, h.shown,
    fun y e => ?_, fun l y e => pass.2 ?_, hl, fun l n r y a b c => ?_, fun l n n' r r' y a a' b b' => h.apart l n n' r r' y a a'
    (pend.1 b) (pend.1 b'), fun j a x v e => ?_, fun a j e => pass.2 (h.tops a j e), fun a s j v e => ?_,
    fun l y n r e => ?_⟩,
    ⟨t.made, t.number, t.own, t.plan, t.count, t.signed, fun l y e => ?_, fun l y a e => ?_,
      fun l n r y a b => t.waiting l n r y a (pend.1 b), t.settled, t.settles, t.complete⟩, ⟨i.exact.1, i.exact.2, i.exact.3, i.exact.4⟩⟩
  · obtain ⟨r, a, b, c, d⟩ := h.joined l n (idle.1 e)
    exact ⟨r, a, b, c, fun y hy => ⟨pass.2 (d y hy).1, (d y hy).2⟩⟩
  · obtain ⟨r, a, b, c, d⟩ := h.entered a e; exact ⟨r, a, b, onn c, d⟩
  · obtain ⟨r, a, b, c⟩ := h.spoiled n e; exact ⟨r, a, onn b, fun l e => c l (pass.1 e)⟩
  · obtain ⟨r, a, b⟩ := h.made y e; exact ⟨r, a, onn b⟩
  · rcases hk l y with e' | e' | ⟨e', -⟩ | ⟨a, e', -⟩
    exacts [h.kept l y (e' ▸ e), absurd e' e, h.kept l y e', h.kept l y (by simp [e'])]
  · obtain ⟨x, z⟩ := h.pending l n r y a (pend.1 b) c
    refine ⟨?_, z⟩
    show k l y = _ ∨ k l y = _ ∨ k l y = _
    rcases hk l y with e' | e' | ⟨-, e'⟩ | ⟨a, e', -⟩
    exacts [e' ▸ x, .inr (.inr e'), .inr (.inl e'), by simp [e'] at x]
  · obtain ⟨e1, e2⟩ := hp j a _ e
    obtain ⟨b, r, c, d, f⟩ := h.phase j a x v e1
    refine ⟨pass.2 b, r, c, d, ?_⟩
    cases x with
    | ready => exact ⟨f.1, f.2.1, fun y hy => e2 y (f.2.2 y hy)⟩
    | _ => exact f
  · obtain ⟨b, r, c, d, f, f'⟩ := h.opens a s j v e
    refine ⟨b, r, c, d, pass.2 f, ?_⟩
    show k j _ = _ ∨ k j _ = _ ∨ k j _ = _
    rcases hk j ((r.plan a.1 a.2).at s) with e' | e' | ⟨-, e'⟩ | ⟨a, e', -⟩
    exacts [e' ▸ f', .inl e', .inr (.inr e'), by simp [e'] at f']
  · have e : k l y = _ := e
    rcases hk l y with e' | e' | ⟨-, e'⟩ | ⟨a, -, e'⟩
    exacts [h.locks l y n r (e' ▸ e), by simp [e'] at e, by simp [e'] at e, by simp [e'] at e]
  · have e : k l y = _ := e
    rcases hk l y with e' | e' | ⟨-, e'⟩ | ⟨a, e', -⟩
    exacts [t.free l y (e' ▸ e), by simp [e'] at e, by simp [e'] at e, .inr ⟨a, (t.bound l y a e').1⟩]
  · have e : k l y = _ := e
    rcases hk l y with e' | e' | ⟨-, e'⟩ | ⟨a, -, e'⟩
    exacts [t.bound l y a (e' ▸ e), by simp [e'] at e, by simp [e'] at e, by simp [e'] at e]

theorem Inv.close (i : Inv ω Q g key B s V) (j : Γ.Party) (a : Name) : Inv ω Q g key (B.close j a) s V := by
  have kept (l y) : (B.close j a).kept l y = if l = j ∧ B.kept j y = some (.bound a) then some .free else B.kept l y := by
    show (B.mark j (B.kept j · = some (.bound a)) .free).kept l y = _
    rw [Book.mark_kept]; congr
  refine i.decay (st := B.status) (k := (B.close j a).kept) (ph := (B.close j a).phase) (fun _ _ => .inl rfl) (fun l y => ?_)
    (fun l y n => ?_) fun l a' x e => ?_
  · rw [kept]; split_ifs with e
    exacts [.inr (.inr (.inr ⟨a, e.1 ▸ e.2, rfl⟩)), .inl rfl]
  · rw [kept]; split_ifs
    exacts [nofun, i.sound.locked l y n]
  · rw [Book.close, Book.setPhase_phase] at e
    split_ifs at e with e'
    refine ⟨e, fun y hy => ?_⟩
    rw [kept, if_neg, hy]
    rintro ⟨rfl, e''⟩
    exact e' ⟨rfl, by simpa [hy] using e''⟩
/-- A drop of an item that is held and not bound. -/
theorem Inv.drop (i : Inv ω Q g key B s V) (j : Γ.Party) (y : Item p) (h : B.kept j y ≠ none) (h' : ∀ a, B.kept j y ≠ some (.bound a)) :
    Inv ω Q g key (B.mark j (· = y) .dropped) s V := by
  refine i.decay (st := B.status) (k := (B.mark j (· = y) .dropped).kept) (ph := B.phase) (fun _ _ => .inl rfl) (fun l z => ?_)
    (fun l z n => ?_) fun l a x e => ⟨e, fun z hz => ?_⟩ <;> rw [Book.mark_kept]
  · split_ifs with e
    exacts [.inr (.inr (.inl ⟨e.1 ▸ e.2 ▸ h, rfl⟩)), .inl rfl]
  · split_ifs
    exacts [nofun, i.sound.locked l z n]
  · rw [if_neg, hz]
    rintro ⟨rfl, rfl⟩; exact h' a hz
theorem Inv.fail (i : Inv ω Q g key B s V) {j : Γ.Party} {n : ℕ} (h : B.status j n = .joined) :
    Inv ω Q g key ((B.mark j (B.kept j · = some (.locked n)) .dropped).setStatus j n .failed) s V := by
  have status (l m) := (B.mark j (B.kept j · = some (.locked n)) .dropped).setStatus_status j n .failed l m
  refine i.decay (st := ((B.mark j (B.kept j · = some (.locked n)) .dropped).setStatus j n .failed).status)
    (k := (B.mark j (B.kept j · = some (.locked n)) .dropped).kept) (ph := B.phase) (fun l m => ?_) (fun l z => ?_)
    (fun l z m => ?_) fun l a x e => ⟨e, fun z hz => ?_⟩
  · rw [status]; split_ifs with e
    exacts [.inr ⟨e.1 ▸ e.2 ▸ h, rfl⟩, .inl rfl]
  · rw [Book.mark_kept]; split_ifs with e
    exacts [.inr (.inr (.inl ⟨by simp [e.1, e.2], rfl⟩)), .inl rfl]
  · rw [Book.mark_kept, status]
    split_ifs with e e' e'
    exacts [nofun, nofun, fun e'' => absurd ⟨e'.1, e'.1 ▸ e'.2 ▸ e''⟩ e, i.sound.locked l z m]
  · rw [Book.mark_kept, if_neg, hz]
    rintro ⟨rfl, e⟩; simp [hz] at e
theorem Inv.restart (i : Inv ω Q g key B s V) (j : Γ.Party) : Inv ω Q g key { B with
    kept := update B.kept j fun _ => none, phase := update B.phase j fun _ => none
    status := update B.status j fun n => if B.status j n = .joined then .failed else B.status j n } s V := by
  refine i.decay (fun l n => ?_) (fun l y => ?_) (fun l y n => ?_) fun l a x => ?_ <;> by_cases e : l = j
  · subst e; rw [update_self]; split_ifs with h
    exacts [.inr ⟨h, rfl⟩, .inl rfl]
  · rw [update_of_ne e]; exact .inl rfl
  · subst e; rw [update_self]; exact .inr (.inl rfl)
  · rw [update_of_ne e]; exact .inl rfl
  · subst e; rw [update_self]; nofun
  · rw [update_of_ne e, update_of_ne e]; exact i.sound.locked l y n
  · subst e; rw [update_self]; nofun
  · rw [update_of_ne e, update_of_ne e]; exact fun h => ⟨h, fun _ h => h⟩

theorem Inv.propose (ok : Γ.Ok) (i : Inv ω Q g key B s V) (r₀ : Request p Γ) :
    Inv ω Q g key { B with requests := B.requests ++ [r₀] } s V := by
  let B' : Book p Γ := { B with requests := B.requests ++ [r₀] }
  have h := i.sound; have t := i.linked
  have up {n r} (e : B.At n r) : B'.At n r :=
    (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e
  have under {n c} (e : B.Under n c) : B'.Under n c := by
    obtain ⟨r, e', rfl⟩ := Option.map_eq_some_iff.1 e
    exact (up e').under
  have old {l n r} (e : B'.At n r) (e' : B.status l n ≠ .idle) : B.At n r := by
    obtain ⟨r', a, -⟩ := h.joined l n e'
    rwa [e.unique (up a)]
  have passed {l n r} (e : B'.At n r) (e' : B.status l n = .passed) : B.At n r := old e (l := l) (by simp [e'])
  refine ⟨i.wf, i.pub, ⟨fun l n e => ?_, fun l n r e a => h.passed l n r e (passed a e), h.rounds, fun a e => ?_, fun n e => ?_,
    fun y e => ?_, fun y e => ?_, h.kept, h.locked, fun l n r y a b c => ?_,
    fun l n n' r r' y a a' b b' => h.apart l n n' r r' y (old a b.ne_idle) (old a' b'.ne_idle) b b',
    fun j a x v e => ?_, h.tops, fun a s j v e => ?_,
    fun l y n r e a => h.locks l y n r e (old a (l := l) (by simp [h.locked l y n e]))⟩,
    ⟨t.made, t.number, t.own, fun a r e b => ?_, t.count, t.signed, t.free, t.bound,
      fun l n r y a b => t.waiting l n r y (old a b.ne_idle) b, fun a c e => ?_, fun a r m e b => ?_, fun a r st w e b => ?_⟩,
    ⟨i.exact.1, i.exact.2, i.exact.3, i.exact.4⟩⟩
  · obtain ⟨r, a, b, c, d⟩ := h.joined l n e
    exact ⟨r, up a, b, c, fun y hy => ⟨(d y hy).1, under (d y hy).2⟩⟩
  · obtain ⟨r, a, b⟩ := h.entered a e; exact ⟨r, up a, b⟩
  · obtain ⟨r, a, b⟩ := h.spoiled n e; exact ⟨r, up a, b⟩
  · obtain ⟨n, r, a, b, c⟩ := h.shown y e; exact ⟨n, r, a, up b, c⟩
  · obtain ⟨r, a, b⟩ := h.made y e; exact ⟨r, up a, b⟩
  · obtain ⟨x, z⟩ := h.pending l n r y (old a b.ne_idle) b c
    exact ⟨x, fun a' r' s' e e' => by_contra fun o => o (z a' r' s' (passed e (h.opens_passed o)) e')⟩
  · obtain ⟨b, r, c, d⟩ := h.phase j a x v e; exact ⟨b, r, up c, by cases x <;> exact d⟩
  · obtain ⟨b, r, c, d⟩ := h.opens a s j v e; exact ⟨b, r, up c, d⟩
  · obtain ⟨r', c, -⟩ := h.entered a e
    exact t.plan a r e (b.unique (up c) ▸ c)
  · obtain ⟨r, m, b, d⟩ := t.settled a c e; exact ⟨r, m, up b, d⟩
  · exact t.settles a r m (passed e (h.tops a _ (by rw [show B.tops a _ = _ from b _ (ok.hidden _)]; simp))) b
  · exact t.complete a r st w (passed e (h.opens_passed (by rw [show B.opens a st _ = _ from b _ (ok.hidden _)]; simp))) b

theorem Inv.round (i : Inv ω Q g key B s V) {a : Name} {r own arc ν} (hr : B.At a.1 r) (h0 : B.rounds a = none) (h1 : ν.Valid ω)
    (h2 : B.entered a = some own) (h3 : B.arcs (r.plan a.1 a.2).nonce = some arc) (ok : Γ.Ok) :
    Inv ω Q g key { B with rounds := update B.rounds a (some ⟨default, arc, default, ν, own + shift ω key.1.2 arc ν⟩) } s V := by
  have h := i.sound; have t := i.linked
  have en : B.entered a ≠ none := by simp [h2]
  refine ⟨i.wf, ⟨i.pub.arcs, fun a' κ => ?_, i.pub.top⟩, { h with
      passed := fun l n r e b => ⟨fun j hj => ?_, (h.passed l n r e b).2⟩
      rounds := fun a' => ?_
      phase := fun j a x v e => by obtain ⟨b, r, c, d⟩ := h.phase j a x v e; exact ⟨b, r, c, by cases x <;> exact d⟩ },
    { t with }, ⟨i.exact.1, i.exact.2, i.exact.3, i.exact.4⟩⟩ <;> simp only [update_apply] <;> split_ifs with e
  · rintro ⟨⟩; subst e
    refine ⟨h1, fun z => en ((t.number _).1 z), by rw [t.plan _ r en hr, ← i.pub.arcs, h3], by rw [t.own _ _ h2], fun z => ?_⟩
    obtain ⟨c, z⟩ := Option.ne_none_iff_exists'.1 z
    obtain ⟨r', m, x1, x2, -⟩ := t.settled _ c z
    obtain ⟨r'', x3, x4, -⟩ := h.entered _ en
    exact absurd h0 ((h.passed _ _ _ (h.tops _ _ (by rw [x2 _ (ok.hidden _)]; nofun)) x3).1 _ x4)
  exacts [i.pub.rounds a' κ, nofun, (h.passed l n r ‹_› b).1 j hj, fun _ => e ▸ en, h.rounds a']
theorem Inv.spoil (i : Inv ω Q g key B s V) {n r} (hr : B.At n r) (h1 : B.On n r) (h2 : ∀ j, B.status j n ≠ .passed) :
    Inv ω Q g key { B with spoiled := insert n B.spoiled } s V := by
  have h := i.sound; have t := i.linked
  refine ⟨i.wf, i.pub, { h with
      spoiled := ?_
      shown := fun y e => ?_
      phase := fun j a x v e => by obtain ⟨b, r, c, d⟩ := h.phase j a x v e; exact ⟨b, r, c, by cases x <;> exact d⟩ },
    { t with }, ⟨i.exact.1, i.exact.2, i.exact.3, i.exact.4⟩⟩
  · rintro m (rfl | e)
    exacts [⟨r, hr, h1, h2⟩, h.spoiled m e]
  · obtain ⟨m, r, a, b⟩ := h.shown y e; exact ⟨m, r, .inr a, b⟩
theorem Inv.sent (i : Inv ω Q g key B s V) (f) : Inv ω Q g key { B with sent := f } s V :=
  ⟨i.wf, i.pub, { i.sound with
      phase := fun j a x v e => by obtain ⟨b, r, c, d⟩ := i.sound.phase j a x v e; exact ⟨b, r, c, by cases x <;> exact d⟩ },
    { i.linked with }, ⟨i.exact.1, i.exact.2, i.exact.3, i.exact.4⟩⟩
end NunatakCores.Plain

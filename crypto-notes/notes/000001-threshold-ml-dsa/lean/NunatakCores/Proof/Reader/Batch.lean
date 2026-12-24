import NunatakCores.Proof.Reader.Decay
/-! # A signer joins a batch, and passes it -/
noncomputable section
namespace NunatakCores
open Classical Finset Function Common Common.KeyOnly
variable {p : Profile} {Γ : Parties} {Q : ℕ} {g : Bytes → Out} {key : Key} {B : Book p Γ} {s : Seen p} {V : Vault p}

theorem Inv.join (i : Inv Q g key B s V) {n r₀ j} (hr : B.At n r₀) (h1 : j ∈ Γ.honest r₀.crew) (h2 : B.status j n = .idle)
    (h3 : ∀ i i' y, r₀.Names n i y → r₀.Names n i' y → i = i') (h4 : ∀ y, r₀.Carries y → B.Free j r₀.crew y) :
    Inv Q g key ((B.mark j r₀.Carries (.locked n)).setStatus j n .joined) s V := by
  let B' := (B.mark j r₀.Carries (.locked n)).setStatus j n .joined
  have h := i.sound; have t := i.linked
  have st (l m) : B'.status l m = if l = j ∧ m = n then .joined else B.status l m := Book.setStatus_status ..
  have kept (l y) : B'.kept l y = if l = j ∧ r₀.Carries y then some (.locked n) else B.kept l y := B.mark_kept ..
  have idle {l m} (e : B.status l m ≠ .idle) : B'.status l m ≠ .idle := by rw [st]; split_ifs <;> simp [e]
  have pass {l m} : B'.status l m = .passed ↔ B.status l m = .passed := by
    rw [st]; split_ifs with e
    · simp [e.1, e.2, h2]
    · rfl
  have pend {l m} (e : B'.Pending l m) : B.Pending l m ∨ l = j ∧ m = n := by
    simp only [Book.Pending, st] at e; split_ifs at e with e'
    exacts [.inr e', .inl e]
  have same {l y} (e : B.kept l y ≠ some .free) : B'.kept l y = B.kept l y := by
    rw [kept, if_neg]; rintro ⟨rfl, c⟩; exact e (h4 y c).1
  have new {y} (e : r₀.New n y) : B.status j y.batch ≠ .passed := by rw [e.batch, h2]; nofun
  have notOn : ¬ B.On n r₀ := fun o => o j h1 h2
  have cross {m r y} (a : B.At m r) (b : B.Pending j m) (c : r.Has m y) (d : r₀.Has n y) : m = n := by
    rcases d with d | d
    · rcases c with c | c
      exacts [c.batch.symm.trans d.batch, absurd (h.carried a b.ne_idle c).1 (new d)]
    · have := (h.pending j m r y a b c).1; simp [(h4 y d).1] at this
  refine ⟨i.wf, i.pub, ⟨fun l m e => ?_, fun l m r e => h.passed l m r (pass.1 e), h.rounds, fun a e => ?_, fun m e => ?_, h.shown,
    fun y e => ?_, fun l y e => pass.2 ?_, fun l y m e => ?_, fun l m r y a b c => ?_, fun l m m' r r' y a a' b b' c c' => ?_,
    fun l a x v e => ?_, fun a l e => pass.2 (h.tops a l e), fun a s l v e => ?_, fun l y m r e a => ?_⟩,
    ⟨t.made, t.number, t.own, t.plan, t.count, t.signed, fun l y e => ?_, fun l y a e => ?_,
      fun l m r y a b c d e => ?_, t.settled, t.settles, t.complete⟩, ⟨i.exact.1, i.exact.2, i.exact.3, i.exact.4⟩⟩
  · by_cases e' : l = j ∧ m = n
    · obtain ⟨rfl, rfl⟩ := e'
      exact ⟨r₀, hr, h1, h3, fun y c => ⟨pass.2 (h.kept _ y (by simp [(h4 y c).1])), (h4 y c).2⟩⟩
    · obtain ⟨r, a, b, c, d⟩ := h.joined l m (by rwa [st, if_neg e'] at e)
      exact ⟨r, a, b, c, fun y hy => ⟨pass.2 (d y hy).1, (d y hy).2⟩⟩
  · obtain ⟨r, a, b, c, d⟩ := h.entered a e; exact ⟨r, a, b, fun l hl => idle (c l hl), d⟩
  · obtain ⟨r, a, b, c⟩ := h.spoiled m e; exact ⟨r, a, fun l hl => idle (b l hl), fun l e => c l (pass.1 e)⟩
  · obtain ⟨r, a, b⟩ := h.made y e; exact ⟨r, a, fun l hl => idle (b l hl)⟩
  · rw [kept] at e; split_ifs at e with e'
    exacts [h.kept l y (by simp [e'.1, (h4 y e'.2).1]), h.kept l y e]
  · rw [kept] at e; rw [st]
    by_cases e'' : l = j ∧ m = n
    · exact if_pos e''
    · rw [if_neg e'']; split_ifs at e with e'
      exacts [absurd ⟨e'.1, by simpa using e.symm⟩ e'', h.locked l y m e]
  · rcases pend b with b | ⟨rfl, rfl⟩
    · obtain ⟨x, z⟩ := h.pending l m r y a b c
      exact ⟨by rw [same (by rcases x with x | x | x <;> simp [x])]; exact x, z⟩
    · cases hr.unique a
      refine ⟨?_, fun a' r' s' e e' => by_contra fun o => ?_⟩
      · rw [kept]; split_ifs with e
        · exact .inl rfl
        · exact .inr (.inr (by_contra fun o => new (c.resolve_right fun c => e ⟨rfl, c⟩) (h.kept _ y o)))
      · obtain ⟨v, o⟩ := Option.ne_none_iff_exists'.1 o
        obtain ⟨-, r'', x, -, z⟩ := h.opens a' s' l v o
        cases (show B.At a'.1 r' from e).unique x
        rw [e'] at z
        rcases c with c | c
        · exact new c z.1
        · have := z.2; simp [(h4 y c).1] at this
  · rcases pend b with b₁ | ⟨rfl, rfl⟩ <;> rcases pend b' with b' | ⟨e, rfl⟩
    · exact h.apart l m m' r r' y a a' b₁ b' c c'
    · cases hr.unique a'; exact cross a (e ▸ b₁) c c'
    · cases hr.unique a; exact (cross a' b' c' c).symm
    · rfl
  · obtain ⟨b, r, c, d, f⟩ := h.phase l a x v e
    refine ⟨pass.2 b, r, c, d, ?_⟩
    cases x with
    | ready => exact ⟨f.1, f.2.1, fun y hy => (same (by simp [f.2.2 y hy])).trans (f.2.2 y hy)⟩
    | _ => exact f
  · obtain ⟨b, r, c, d, f, f'⟩ := h.opens a s l v e
    exact ⟨b, r, c, d, pass.2 f, by rw [same (by rcases f' with x | x | x <;> simp [x])]; exact f'⟩
  · rw [kept] at e; split_ifs at e with e'
    · obtain rfl : n = m := by simpa using e
      cases hr.unique a; exact .inr e'.2
    · exact h.locks l y m r e a
  · rw [kept] at e; split_ifs at e
    exacts [by simp at e, t.free l y e]
  · rw [kept] at e; split_ifs at e
    exacts [by simp at e, t.bound l y a e]
  · rcases pend b with b | ⟨rfl, rfl⟩
    · exact t.waiting l m r y a b c d e
    · cases hr.unique a
      refine ⟨fun i _ en => ?_, fun _ => ?_⟩
      · obtain ⟨r, x, -, z, -⟩ := h.entered _ en
        cases hr.unique x; exact absurd z notOn
      · rcases c with c | c
        · obtain ⟨r, x, z⟩ := h.made y d
          rw [c.batch] at x z; cases hr.unique x; exact absurd z notOn
        · exact t.free _ y (h4 y c).1

theorem Inv.pass (ok : Γ.Ok) (i : Inv Q g key B s V) {n r₀ j} (hr : B.At n r₀) (h1 : B.status j n = .joined) (h2 : n ∉ B.spoiled)
    (h3 : ∀ y, r₀.New n y → y ∈ B.made) (h4 : ∀ i < r₀.size, B.rounds (n, i) ≠ none) : Inv Q g key (B.pass n r₀ j) s V := by
  let B' := B.pass n r₀ j
  have h := i.sound; have t := i.linked
  let Void (i : ℕ) := (B.rounds (n, i)).map (·.2) = some true
  let Held (y : Item p) := r₀.New n y ∨ B.kept j y = some (.locked n)
  let Whole (i : ℕ) := i < r₀.size ∧ ¬ Void i ∧ ∀ y, r₀.Names n i y → Held y
  have pj : B.Pending j n := .inl h1
  have st (l m) : B'.status l m = if l = j ∧ m = n then .passed else B.status l m := Book.setStatus_status ..
  have idle {l m} : B'.status l m ≠ .idle ↔ B.status l m ≠ .idle := by
    rw [st]; split_ifs with e
    · simp [e.1, e.2, h1]
    · rfl
  have pass {l m} (e : B.status l m = .passed) : B'.status l m = .passed := by rw [st]; split_ifs <;> simp [e]
  have pend {l m} (e : B'.Pending l m) : B.Pending l m ∧ ¬ (l = j ∧ m = n) := by
    simp only [Book.Pending, st] at e; split_ifs at e with e'
    exacts [by simp at e, ⟨e, e'⟩]
  have has {y} (e : Held y) : r₀.Has n y := e.elim .inl fun e => h.locks j y n r₀ e hr
  -- What the pass does to an item.
  have kept (l y) : (B'.kept l y = B.kept l y ∧ (l = j → ¬ Held y)) ∨ l = j ∧ r₀.Has n y ∧
      ((∃ i, Whole i ∧ r₀.Names n i y ∧ B'.kept l y = some (.bound (n, i))) ∨ (¬ ∃ i, Whole i ∧ r₀.Names n i y) ∧
        (B'.kept l y = some .dropped ∨ (¬ ∃ i b, Void i ∧ r₀.Names n i y ∧ y = .block b) ∧ B'.kept l y = some .free)) := by
    by_cases e : l = j
    · subst e
      have : B'.kept l y = if h : ∃ i, Whole i ∧ r₀.Names n i y then some (.bound (n, h.choose))
          else if ∃ i b, Void i ∧ r₀.Names n i y ∧ y = .block b then some .dropped else if Held y then some .free else B.kept l y := by
        simp only [B', Book.pass, update_self]; congr
      split_ifs at this with a b c
      · exact .inr ⟨rfl, a.choose_spec.2.has, .inl ⟨_, a.choose_spec.1, a.choose_spec.2, this⟩⟩
      · obtain ⟨_, _, -, b', -⟩ := b; exact .inr ⟨rfl, b'.has, .inr ⟨a, .inl this⟩⟩
      · exact .inr ⟨rfl, has c, .inr ⟨a, .inr ⟨b, this⟩⟩⟩
      · exact .inl ⟨this, fun _ => c⟩
    · exact .inl ⟨congrFun (update_of_ne e ..) y, fun e' => absurd e' e⟩
  have entered {i} (hi : i < r₀.size) : B.entered (n, i) = some false ∨ Void i ∧ B.entered (n, i) ≠ none := by
    obtain ⟨⟨ρ, v⟩, e⟩ := Option.ne_none_iff_exists'.1 (h4 i hi)
    rcases (h.rounds _ ρ v e).2 with e' | e'
    · exact .inl e'
    · cases v
      exacts [.inl e', .inr ⟨by simp [Void, e], by simp [e']⟩]
  have en {i} (hi : i < r₀.size) : B.entered (n, i) ≠ none := (entered hi).elim (fun e => by simp [e]) (·.2)
  have wait {y} (c : r₀.Has n y) := t.waiting j n r₀ y hr pj c (c.elim (h3 y) fun c => by
    obtain ⟨i, c⟩ := c.names n
    obtain ⟨r, x, -, -, z⟩ := h.entered _ (en c.1)
    cases hr.unique x; exact z y c) (h.unshown ok hr pj h2 c)
  refine ⟨i.wf, i.pub, ⟨fun l m e => ?_, fun l m r e a => ?_, h.rounds, fun a e => ?_, fun m e => ?_, h.shown,
    fun y e => ?_, fun l y e => ?_, fun l y m e => ?_, fun l m r y a b c => ?_,
    fun l m m' r r' y a a' b b' => h.apart l m m' r r' y a a' (pend b).1 (pend b').1,
    fun l a x v e => ?_, fun a l e => pass (h.tops a l e), fun a s l v e => ?_, fun l y m r e a => ?_⟩,
    ⟨t.made, t.number, t.own, t.plan, t.count, t.signed, fun l y e => ?_, fun l y a e => ?_,
      fun l m r y a b => t.waiting l m r y a (pend b).1, t.settled, t.settles, t.complete⟩, ⟨i.exact.1, i.exact.2, i.exact.3, i.exact.4⟩⟩
  · obtain ⟨r, a, b, c, d⟩ := h.joined l m (idle.1 e)
    exact ⟨r, a, b, c, fun y hy => ⟨pass (d y hy).1, (d y hy).2⟩⟩
  · rw [st] at e; split_ifs at e with e'
    · obtain ⟨rfl, rfl⟩ := e'; cases hr.unique a; exact ⟨h4, h3⟩
    · exact h.passed l m r e a
  · obtain ⟨r, a, b, c, d⟩ := h.entered a e; exact ⟨r, a, b, fun l hl => idle.2 (c l hl), d⟩
  · obtain ⟨r, a, b, c⟩ := h.spoiled m e
    exact ⟨r, a, fun l hl => idle.2 (b l hl), fun l => by rw [st, if_neg (by rintro ⟨-, rfl⟩; exact h2 e)]; exact c l⟩
  · obtain ⟨r, a, b⟩ := h.made y e; exact ⟨r, a, fun l hl => idle.2 (b l hl)⟩
  · rcases kept l y with ⟨x, -⟩ | ⟨rfl, c | c, -⟩
    exacts [pass (h.kept l y (x ▸ e)), by rw [st, c.batch, if_pos ⟨rfl, rfl⟩], pass (h.carried hr pj.ne_idle c).1]
  · rcases kept l y with ⟨x, z⟩ | ⟨rfl, -, ⟨_, -, -, x⟩ | ⟨-, x | ⟨-, x⟩⟩⟩
    · rw [st, if_neg (by rintro ⟨rfl, rfl⟩; exact z rfl (.inr (x ▸ e)))]; exact h.locked l y m (x ▸ e)
    all_goals simp [show B'.kept _ y = _ from e] at x
  · rcases kept l y with ⟨x, -⟩ | ⟨rfl, z, -⟩
    · obtain ⟨u, w⟩ := h.pending l m r y a (pend b).1 c
      exact ⟨by rw [x]; exact u, w⟩
    · exact absurd ⟨rfl, h.apart l m n r r₀ y a hr (pend b).1 pj c z⟩ (pend b).2
  · have old (e : B.phase l a = some (x, v)) : B'.status l a.1 = .passed ∧ ∃ r, B'.At a.1 r ∧ a.2 < r.size ∧ B'.Stands g key.pub.pk l a r v x := by
      obtain ⟨b, r, c, d, f⟩ := h.phase l a x v e
      refine ⟨pass b, r, c, d, ?_⟩
      cases x with
      | ready =>
        refine ⟨f.1, f.2.1, fun y hy => ?_⟩
        rcases kept l y with ⟨x, -⟩ | ⟨rfl, z, -⟩
        · exact x.trans (f.2.2 y hy)
        · have := (h.pending l n r₀ y hr pj z).1; simp [f.2.2 y hy] at this
      | _ => exact f
    by_cases e' : l = j
    · subst e'
      have : B'.phase l a = if a.1 = n ∧ Whole a.2 then some (.ready, { msg := [] }) else B.phase l a := by
        simp only [B', Book.pass, update_self]; congr
      rw [show B'.phase l a = _ from e] at this
      split_ifs at this with u
      · obtain ⟨a₁, a₂⟩ := a
        obtain ⟨rfl, u⟩ : a₁ = n ∧ Whole a₂ := u
        cases this
        refine ⟨by rw [st, if_pos ⟨rfl, rfl⟩], r₀, hr, u.1, by_contra fun o => pj.ne_passed (h.tops _ _ o),
          fun s => by_contra fun o => pj.ne_passed (h.opens_passed o), fun y hy => ?_⟩
        rcases kept l y with ⟨-, z⟩ | ⟨-, -, ⟨i, -, z, x⟩ | ⟨z, -⟩⟩
        exacts [absurd (u.2.2 y hy) (z rfl), by rw [x, ← show a₂ = i from h.once hr pj.ne_idle hy z], absurd ⟨_, u, hy⟩ z]
      · exact old this.symm
    · exact old ((congrFun (update_of_ne e' ..) a).symm.trans e)
  · obtain ⟨b, r, c, d, f, f'⟩ := h.opens a s l v e
    refine ⟨b, r, c, d, pass f, ?_⟩
    rcases kept l ((r.plan a.1 a.2).at s) with ⟨x, -⟩ | ⟨rfl, z, -⟩
    · rw [x]; exact f'
    · have := (h.pending l n r₀ _ hr pj z).2 a r s c rfl; simp [show B.opens a s l = _ from e] at this
  · rcases kept l y with ⟨x, z⟩ | ⟨rfl, -, ⟨_, -, -, x⟩ | ⟨-, x | ⟨-, x⟩⟩⟩
    · exact h.locks l y m r (x ▸ e) a
    all_goals simp [show B'.kept _ y = _ from e] at x
  · rcases kept l y with ⟨x, z⟩ | ⟨rfl, c, ⟨_, -, -, x⟩ | ⟨-, x | ⟨z, x⟩⟩⟩
    · exact t.free l y (x ▸ e)
    · simp [show B'.kept _ y = _ from e] at x
    · simp [show B'.kept _ y = _ from e] at x
    · by_cases u : ∃ i, r₀.Names n i y
      · obtain ⟨i, u⟩ := u
        refine .inr ⟨_, (wait c).1 i u (en u.1), (entered u.1).imp (t.own _) fun w => ?_⟩
        cases y with
        | nonce m => exact ⟨m, rfl⟩
        | block b => exact absurd ⟨i, b, w.1, u, rfl⟩ z
      · exact (wait c).2 fun i hi => absurd ⟨i, hi⟩ u
  · rcases kept l y with ⟨x, z⟩ | ⟨rfl, c, ⟨i, u, w, x⟩ | ⟨-, x | ⟨z, x⟩⟩⟩
    · exact t.bound l y a (x ▸ e)
    · obtain rfl : a = (n, i) := by simpa [show B'.kept _ y = _ from e] using x
      exact ⟨(wait c).1 i w (en w.1), t.own _ ((entered w.1).resolve_right fun o => u.2.1 o.1)⟩
    all_goals simp [show B'.kept _ y = _ from e] at x
end NunatakCores

import NunatakCores.Proof.Reader.Batch
/-! # New items, entries and spoils -/
noncomputable section
namespace NunatakCores
open Classical Finset Function Common Common.KeyOnly
variable {p : Profile} {Γ : Parties} {Q : ℕ} {g : Bytes → Out} {key : Key} {B : Book p Γ} {s : Seen p} {V : Vault p}

theorem Seen.Wf.numbered (w : s.Wf Q) {a} (h : (s.tries a).chal ≠ none) : (s.tries a).number ≠ none :=
  fun e => h (by rw [w.blank a e])
/-- A call that reads no item and settles no attempt keeps the true values. -/
theorem Book.True.keeps {B' : Book p Γ} (w : s.Wf Q) (t : B.True key s V) {x : Ask p} (h : s.Allows Q x) {r}
    (hr : r ∈ (truly g key x s V).support) (e : B'.truth = B.truth)
    (h1 : ∀ y a c, (s.note x r.1).hold y = .read a c → s.hold y = .read a c)
    (h2 : ∀ y a, ((s.note x r.1).tries a).chal ≠ none → (s.note x r.1).hold y = .held a → s.hold y = .held a ∧ (s.tries a).chal ≠ none)
    (h3 : ∀ a, (s.tries a).chal ≠ none → (s.note x r.1).tries a = s.tries a) : B'.True key (s.note x r.1) r.2 := by
  obtain ⟨c, d⟩ := draw_stays w h hr
  refine ⟨fun a => c ▸ t.copies a, fun a i u v => ?_, fun a i c u => ?_, fun a c u => ?_⟩
  · obtain ⟨x, z⟩ := h2 _ a u v
    rw [h3 a z] at x; rw [e]; exact t.unread a i z x
  · have x := h1 _ a c u; have z := (w.read _ a c x).1
    rw [h3 a z] at x ⊢; rw [e, d a (w.numbered z)]; exact t.low a i c x
  · have x := h1 _ a c u; have z := (w.read _ a c x).1
    rw [h3 a z] at x; rw [e, d a (w.numbered z)]; exact t.resp a c x
theorem Book.Sound.restate {B' : Book p Γ} {pk} (h : B.Sound g pk) (e1 : B'.phase = B.phase := by rfl) (e2 : B'.status = B.status := by rfl)
    (e3 : B'.requests = B.requests := by rfl) (e4 : B'.tops = B.tops := by rfl) (e5 : B'.opens = B.opens := by rfl)
    (e6 : B'.kept = B.kept := by rfl) : ∀ j a ph v, B'.phase j a = some (ph, v) → B'.status j a.1 = .passed ∧
      ∃ r, B'.At a.1 r ∧ a.2 < r.size ∧ B'.Stands g pk j a r v ph := fun j a x v e => by
  obtain ⟨b, r, c, d⟩ := h.phase j a x v (e1 ▸ e)
  refine ⟨e2 ▸ b, r, by rwa [Book.At, e3], d.1, ?_⟩
  cases x <;> simpa only [Book.Stands, Book.Heard, e4, e5, e6] using d.2

/-- A new item. -/
theorem Inv.birth (i : Inv Q g key B s V) {n r₀ y₀} (hr : B.At n r₀) (h1 : B.On n r₀) (h2 : r₀.New n y₀) (h3 : y₀ ∉ B.made)
    {x : Ask p} (h : s.Allows Q x) {r} (hx : r ∈ (truly g key x s V).support)
    (e1 : ∀ y, (s.note x r.1).hold y = if y = y₀ then .free else s.hold y) (e2 : (s.note x r.1).tries = s.tries)
    (e3 : (s.note x r.1).count = s.count ∧ (s.note x r.1).signed = s.signed) :
    Inv Q g key { B with made := insert y₀ B.made } (s.note x r.1) r.2 := by
  have hs := i.sound; have t := i.linked
  have unborn : s.hold y₀ = .unborn := by_contra fun e => h3 ((t.made _).2 e)
  have same {y} (e : s.hold y ≠ .unborn) : (s.note x r.1).hold y = s.hold y := by rw [e1, if_neg (by rintro rfl; exact e unborn)]
  have takes {y} (e : s.Takes y) : (s.note x r.1).Takes y := by
    rw [Seen.Takes, same (by rcases e.cases with e | ⟨_, e⟩ <;> simp [e]), e2]; exact e
  refine ⟨i.wf.note h _, i.pub, { hs with
      passed := fun l m r e a => ⟨(hs.passed l m r e a).1, fun y c => .inr ((hs.passed l m r e a).2 y c)⟩
      entered := fun a e => by obtain ⟨r, a, b, c, d⟩ := hs.entered a e; exact ⟨r, a, b, c, fun y hy => .inr (d y hy)⟩
      made := ?_
      phase := hs.restate },
    ⟨fun y => ?_, e2 ▸ t.number, e2 ▸ t.own, e2 ▸ t.plan, e3.1 ▸ t.count, e3.2 ▸ t.signed, fun l y e => takes (t.free l y e),
      fun l y a e => ?_, fun l m r y a b c d e => ?_, e2 ▸ t.settled, e2 ▸ t.settles,
      fun a r st w b c => s.read_stays h _ (t.complete a r st w b c)⟩,
    i.exact.keeps i.wf h hx rfl (fun y a c => ?_) (fun y a => ?_) fun a _ => congrFun e2 a⟩
  · rintro y (rfl | e)
    exacts [⟨r₀, h2.batch ▸ hr, h2.batch ▸ h1⟩, hs.made y e]
  · rw [e1]; split_ifs with e
    exacts [by simp [e], by simp [e, t.made]]
  · obtain ⟨u, v⟩ := t.bound l y a e
    exact ⟨(same (by simp [u])).trans u, e2 ▸ v⟩
  · by_cases z : y ∈ B.made
    · obtain ⟨u, v⟩ := t.waiting l m r y a b c z e
      exact ⟨fun i x o => (same ((t.made y).1 z)).trans (u i x o), fun o => takes (v o)⟩
    · obtain rfl : y = y₀ := d.resolve_right z
      refine ⟨fun i x o => ?_, fun _ => .inl (by rw [e1, if_pos rfl])⟩
      obtain ⟨r', a', -, -, u⟩ := hs.entered _ o
      cases (show B.At m r from a).unique a'; exact absurd (u y x) z
  · rw [e1]; split_ifs
    exacts [nofun, id]
  · rw [e1, e2]; split_ifs
    exacts [nofun, fun u v => ⟨v, u⟩]

/-- While no honest signer has passed a batch that goes on, nobody holds its items as free or bound. -/
theorem Book.Sound.unheld {pk} (h : B.Sound g pk) (ok : Γ.Ok) {n r y} (hr : B.At n r) (h1 : B.On n r) (h2 : ∀ l, B.status l n ≠ .passed)
    (hy : r.Has n y) (l) : B.kept l y ≠ some .free ∧ ∀ a, B.kept l y ≠ some (.bound a) := by
  by_cases e : B.kept l y = none
  · simp [e]
  · have := (h.pending l n r y hr (B.pending_of (h1 l (h.holder hr (h1 _ (ok.hidden _)) hy (h.kept l y e))) (h2 l)) hy).1
    rcases this with x | x | x <;> simp [x]

/-- A spoil shows the items that meet `P`. -/
theorem Inv.shows (ok : Γ.Ok) (i : Inv Q g key B s V) {n r₀} (hr : B.At n r₀) (h1 : n ∈ B.spoiled) {P : Item p → Prop} {k : Hold}
    (h2 : ∀ y, P y → r₀.Has n y ∧ y ∈ B.made) (hk : k ≠ .unborn ∧ (∀ a, k ≠ .held a) ∧ ∀ a c, k ≠ .read a c)
    {x : Ask p} (h : s.Allows Q x) {r} (hx : r ∈ (truly g key x s V).support) (e : s.note x r.1 = s.mark P k)
    {S : Set (Item p)} (hS : ∀ y, y ∈ S ↔ y ∈ B.shown ∨ P y) : Inv Q g key { B with shown := S } (s.note x r.1) r.2 := by
  have hs := i.sound; have t := i.linked
  obtain ⟨r', a', on', np⟩ := hs.spoiled n h1
  cases hr.unique a'
  have same {y} (z : ¬ P y) : (s.mark P k).hold y = s.hold y := if_neg z
  have takes {y} (z : ¬ P y) (u : s.Takes y) : (s.mark P k).Takes y := by rw [Seen.Takes, same z]; exact u
  have tr := i.exact.keeps (B' := { B with shown := S }) i.wf h hx rfl
  refine ⟨i.wf.note h _, i.pub, { hs with
      shown := fun y z => ((hS y).1 z).elim (hs.shown y) fun z => ⟨n, r₀, h1, hr, (h2 y z).1⟩
      phase := hs.restate }, ?_, tr (fun y a c => ?_) (fun y a => ?_) fun a _ => by rw [e]; rfl⟩
  · have stays := fun a r' st w b c => s.read_stays h r.1 (t.complete a r' st w b c)
    rw [e] at stays ⊢
    refine ⟨fun y => ?_, t.number, t.own, t.plan, t.count, t.signed,
      fun l y u => takes (fun z => (hs.unheld ok hr on' np (h2 y z).1 l).1 u) (t.free l y u), fun l y a u => ?_,
      fun l m r y a b c d u => ?_, t.settled, t.settles, stays⟩
    · by_cases z : P y
      · simp [Seen.mark, z, hk.1, (h2 y z).2]
      · rw [same z]; exact t.made y
    · rw [same fun z => (hs.unheld ok hr on' np (h2 y z).1 l).2 a u]; exact t.bound l y a u
    · have z : ¬ P y := fun z => u ((hS y).2 (.inr z))
      obtain ⟨v, w⟩ := t.waiting l m r y a b c d fun z => u ((hS y).2 (.inl z))
      exact ⟨fun i x o => (same z).trans (v i x o), fun o => takes z (w o)⟩
  · rw [e, Seen.mark]; dsimp only; split_ifs
    exacts [fun u => absurd u (hk.2.2 a c), id]
  · rw [e, Seen.mark]; dsimp only; split_ifs
    exacts [fun _ u => absurd u (hk.2.1 a), fun u v => ⟨v, u⟩]

/-- The entry of the hidden signer is allowed. -/
theorem Inv.enters (ok : Γ.Ok) (i : Inv Q g key B s V) {n r₀ j} (hr : B.At n r₀) (h1 : B.On n r₀) (h2 : n ∉ B.spoiled) (h3 : j < r₀.size)
    (h4 : B.entered (n, j) = none) (h5 : B.tries < Q) (h6 : ∀ y, r₀.Names n j y → y ∈ B.made) (R) :
    s.Allows Q (.enter (n, j) (r₀.plan n j) R) ∧ ∀ r ∈ (truly g key (.enter (n, j) (r₀.plan n j) R) s V).support,
      Inv Q g key { B with entered := update B.entered (n, j) (some r.1.isNone), tries := B.tries + 1 }
        (s.note (.enter (n, j) (r₀.plan n j) R) r.1) r.2 := by
  have hs := i.sound; have t := i.linked
  have np (l) : B.status l n ≠ .passed := fun e => hs.entered_of_passed hr e h3 h4
  have ph := B.pending_of (h1 _ (ok.hidden _)) (np _)
  have new := (t.number _).2 h4
  have h : s.Allows Q (.enter (n, j) (r₀.plan n j) R) := ⟨new, t.count ▸ h5, fun y hy =>
    (t.waiting _ n r₀ y hr ph (Request.Names.has ⟨h3, hy⟩) (h6 y ⟨h3, hy⟩) (hs.unshown ok hr ph h2 (Request.Names.has ⟨h3, hy⟩))).2
      fun i hi => hs.once hr ph.ne_idle hi ⟨h3, hy⟩ ▸ h4⟩
  refine ⟨h, fun r hx => ?_⟩
  let s' := s.note (.enter (n, j) (r₀.plan n j) R) r.1
  have hold (y) : s'.hold y = if (r₀.plan n j).Names y then .held (n, j) else s.hold y := rfl
  have other {a} (e : a ≠ (n, j)) : s'.tries a = s.tries a := update_of_ne e ..
  have same : s'.tries (n, j) = { number := s.count, plan := r₀.plan n j, setting := s.setting (r₀.plan n j) R, own := r.1 } :=
    update_self ..
  have old {a} (e : (s.tries a).number ≠ none) : a ≠ (n, j) := by rintro rfl; exact e new
  have takes {y} (z : ¬ (r₀.plan n j).Names y) (u : s.Takes y) : s'.Takes y := by
    rw [Seen.Takes, hold, if_neg z]
    exact u.imp_right fun ⟨a, u, v⟩ => ⟨a, u, by rwa [other (old (i.wf.held y a u).1)]⟩
  have unheld {y} (z : (r₀.plan n j).Names y) := hs.unheld ok hr h1 np (Request.Names.has ⟨h3, z⟩)
  refine ⟨i.wf.note h _, i.pub, { hs with
      rounds := fun a ρ v e => ?_
      entered := fun a e => ?_
      phase := hs.restate },
    ⟨fun y => ?_, fun a => ?_, fun a => ?_, fun a r' => ?_, congrArg (· + 1) t.count, t.signed,
      fun l y e => takes (fun z => (unheld z l).1 e) (t.free l y e), fun l y a e => ?_, fun l m r' y a b c d e => ?_,
      fun a c => ?_, fun a r' m b c => ?_, fun a r st w b c => s.read_stays h _ (t.complete a r st w b c)⟩,
    i.exact.keeps i.wf h hx rfl (fun y a c => ?_) (fun y a => ?_) fun a e => other (old (i.wf.numbered e))⟩
  · obtain ⟨u, v⟩ := hs.rounds a ρ v e
    exact ⟨u, by dsimp only; rwa [update_of_ne (by rintro rfl; simp [h4] at v)]⟩
  · by_cases z : a = (n, j)
    · subst z; exact ⟨r₀, hr, h3, h1, h6⟩
    · exact hs.entered a (by simpa only [update_of_ne z] using e)
  · rw [hold]; split_ifs with z
    exacts [by simp [h6 y ⟨h3, z⟩], t.made y]
  · by_cases z : a = (n, j)
    · rw [z, same]; simp
    · rw [other z]; simp only [update_of_ne z]; exact t.number a
  · by_cases z : a = (n, j)
    · rw [z, same]; simp [Option.ne_none_iff_isSome]
    · rw [other z]; simp only [update_of_ne z]; exact t.own a
  · by_cases z : a = (n, j)
    · subst z; rw [same]; exact fun _ b => by cases hr.unique b; rfl
    · rw [other z]; simp only [update_of_ne z]; exact t.plan a r'
  · obtain ⟨u, v⟩ := t.bound l y a e
    exact ⟨by rw [hold, if_neg fun z => (unheld z l).2 a e, u], by rwa [other (old (i.wf.held y a u).1)]⟩
  · by_cases z : (r₀.plan n j).Names y
    · have has := Request.Names.has (r := r₀) ⟨h3, z⟩
      have hl : l ∈ Γ.honest r₀.crew := hs.crew a b.ne_idle c hr ph.ne_idle has ▸ hs.honest a b.ne_idle
      obtain rfl : m = n := hs.apart l m n r' r₀ y a hr b (B.pending_of (h1 l hl) (np l)) c has
      cases hr.unique a
      exact ⟨fun i x _ => by rw [hold, if_pos z, hs.once hr ph.ne_idle x ⟨h3, z⟩], fun o => by simpa using o j ⟨h3, z⟩⟩
    · obtain ⟨u, v⟩ := t.waiting l m r' y a b c d e
      have ne {i} (x : r'.Names m i y) : (m, i) ≠ (n, j) := by rintro ⟨⟩; cases hr.unique a; exact z x.2
      exact ⟨fun i x o => by rw [hold, if_neg z]; exact u i x (by simpa only [update_of_ne (ne x)] using o),
        fun o => takes z (v fun i x => by simpa only [update_of_ne (ne x)] using o i x)⟩
  · by_cases z : a = (n, j)
    · rw [z, same]; nofun
    · rw [other z]; exact t.settled a c
  · have := t.settles a r' m b c
    rwa [other (old (i.wf.numbered this))]
  · rw [hold]; split_ifs
    exacts [nofun, id]
  · rw [hold]
    by_cases z : a = (n, j)
    · rw [z, same]; exact fun u => absurd rfl u
    · rw [other z]; split_ifs
      exacts [fun _ u => absurd (Hold.held.inj u).symm z, fun u v => ⟨v, u⟩]
end NunatakCores

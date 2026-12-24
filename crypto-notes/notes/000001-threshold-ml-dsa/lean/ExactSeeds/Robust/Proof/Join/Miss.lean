import ExactSeeds.Robust.Proof.Join.MissFront
/-! # With no clash and no guess, each party becomes ready under the digest under which its batch went on -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Classical Finset Function Common Setup
open RobustTools (Extra)
open LowerBounds.Exact (law)

namespace Miss
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound} {l₀ l : Low J h} {s : J.E.Sim} {want : Option J.E.Dg}

/-- After a call of the batches. -/
def Post (l₀ : Low J h) (s s' : J.E.Sim) (l' : Low J h) : J.extra.Call → Prop
  | .inr (.reply i n _) => Replied l₀ s s' l' i n
  | _ => Sound l₀ s s' l'

theorem calls (N : AllNice J) (lo : LowOk l₀) (m : J.extra.Mem) {x : J.extra.Sim} (ok : TopOk x.base l₀) (c : J.extra.Call) :
    Tri (outer l₀ (wanted x c)) l₀ (order c (m, x)) l₀ fun o l' => Post l₀ x.base o.2.2.base l' c := by
  have f := Fine.refl lo
  have z : Unset l₀ x.base := fun rid T a e => let ⟨_, _, _, _, _, _, k, _⟩ := ok.track rid T e; k a
  have same : Sound l₀ x.base x.base l₀ := .same ok z rfl
  have run {want} {o : Option (Extra.Course J.E)} {k : Extra.Course J.E → Prog _ (Upper J) (J.extra.Answer × J.extra.Mem × J.extra.Sim)}
      {post : J.extra.Answer × J.extra.Mem × J.extra.Sim → Low J h → Prop} (no : post (.refused, m, x) l₀)
      (hk : ∀ u, Tri (outer l₀ want) l₀ (k u) l₀ post) : Tri (outer l₀ want) l₀ (o.elim (pure (.refused, m, x)) k) l₀ post := by
    cases o
    exacts [.pure f no, hk _]
  rcases c with (y | y) | c
  · exact .map ((soft_hash f y).mono fun _ _ f' s => s.sound f ok z f' rfl)
  · exact .map ((soft_down f y).mono fun _ _ f' s => s.sound f ok z f' rfl)
  cases c with
  | fix k k' => exact .map (.map (Tri.acts (.map ((below.calls (.fix _) trivial (by simp) f).mono fun _ _ f' s =>
      .same ((ok.soft lo f'.ok s z).fewer rfl rfl rfl (fun _ _ _ => id) fun _ _ L a => ⟨L, a, rfl, rfl⟩) z rfl))))
  | draw i => exact .map (.map ((soft_user f (.draw i) (by simp)).mono fun _ _ f' s => s.sound f ok z f' rfl))
  | result i n => exact .map ((soft_user f (.result i n) (by simp)).mono fun _ _ f' s => s.sound f ok z f' rfl)
  | start i y p =>
    refine (core_start N lo ok z i y p).bind lasts fun o l₁ f₁ k => ?_
    rcases o with ⟨_ | ⟨n, q, rid⟩, x'⟩
    · exact .pure f₁ k
    · exact .map ((soft_commits f₁ _ _ _ _ _ _).mono fun _ _ f₂ s => s.2 ▸ Sound.soft k f₁.ok f₂.ok s.1)
  | root i n ρ => exact run same fun u => by split; exacts [.pure f same, .pure f same]
  | pads i n r => exact run same fun u => by split; exacts [.pure f same, .pure f same]
  | entry i n => exact run same fun u => by split; exacts [.pure f same, .pure f same]
  | list i n l =>
    refine run same fun u => ?_
    split
    swap
    · exact .pure f same
    refine Tri.then (soft_via f (fun _ _ f => soft_down f _) _) fun r l₁ f₁ s₁ => ?_
    have k := s₁.sound f ok z f₁ rfl
    dsimp only
    split
    · exact .pure f₁ k
    split
    · exact .pure f₁ k
    split
    · exact .map ((soft_latches f₁ _ _).mono fun _ _ f₂ s₂ => k.soft f₁.ok f₂.ok s₂)
    · exact Tri.then (soft_latches f₁ _ _) fun _ l₂ f₂ s₂ =>
        (core_go f₂ N (k.soft f₁.ok f₂.ok s₂).1 z i n).bind lasts fun _ _ f₃ y => .pure f₃ y
  | reply i n e =>
    refine run (same.replied i n) fun u => ?_
    split
    swap
    · exact .pure f (same.replied i n)
    dsimp only
    generalize (if u.view.len = 0 then J.extra.notes e else u.notes) = notes
    split
    · exact .pure f (same.replied i n)
    refine (core_reply f N ok z i n e fun L a => (ok.live i n L a).1).bind lasts fun o l₁ f₁ k => ?_
    rcases o with ⟨_ | ⟨v, _ | y⟩, x'⟩
    · exact .pure f₁ k
    · exact .map ((soft_commits f₁ _ _ _ _ _ _).mono fun _ _ f₂ s => s.2 ▸ Replied.soft k f₁.ok f₂.ok s.1)
    · exact .pure f₁ k
  | ready i n pre =>
    refine run same fun u => ?_
    split
    swap
    · exact .pure f same
    refine Tri.then (soft_latches f _ _) fun r l₁ f₁ s₁ => ?_
    have k := s₁.sound f ok z f₁ rfl
    split
    · exact .map (core_finish f₁ N k.1 z i n pre)
    · exact .pure f₁ k
  | «open» i n =>
    refine run same fun u => ?_
    split
    · exact .map ((core_shows f _ _ _ _ _).mono fun _ _ f' s => s.1.sound f ok z f' s.2)
    · exact .pure f same

/-- A value has clashed, a coin was guessed, or the invariants hold. -/
def Good (w : J.Inner' h × Flags J) : Prop :=
  w.2.clash ∨ w.2.guessed ∨ (LowOk (lowOf w) ∧ TopOk w.1.sim.2.base (lowOf w) ∧ Tested w.1.sim.2.base (lowOf w))

theorem LowOk.flags (ok : LowOk l) {φ : Flags J} (e : φ.missed = l.φ.missed) : LowOk ⟨l.pages, l.desk, φ⟩ :=
  ⟨ok.inj, ok.named, ok.salt, ok.going, ok.first, ok.page, ok.went, ok.gone, e ▸ ok.hit⟩
theorem TopOk.flags (ok : TopOk s l) (φ : Flags J) : TopOk s ⟨l.pages, l.desk, φ⟩ :=
  ⟨ok.run, ok.joining, ok.once, ok.live, ok.tracked, fun rid T e => let ⟨B, a, b, c, d, e, f, g⟩ := ok.track rid T e
    ⟨B, a, b, c, d, e, f, fun nd => ⟨(g nd).stage, (g nd).named, (g nd).coin, (g nd).dead⟩⟩, ok.sent, ok.told⟩
theorem coin_some {rid} (a : coinAt s rid ≠ none) : ∃ T, s.tracks rid = some T ∧ T.record (.coin false) ≠ none := by
  cases e : s.tracks rid with
  | none => simp [coinAt, e] at a
  | some T => exact ⟨T, rfl, by simpa [coinAt, e] using a⟩
theorem Tested.next {s' : J.E.Sim} (t : Tested s l₀) (g : Grows l₀ l) (k : Kept s s') : Tested s' l := fun x hx => by
  obtain ⟨rid, B, ms, T, k1, k2, k3, k4⟩ := t x (g.tested ▸ hx)
  obtain ⟨B', m1, m2, -⟩ := g.records _ B k1
  obtain ⟨T', e, c⟩ := coin_some (k rid (by simpa [coinAt, k3] using k4))
  exact ⟨rid, B', ms, T', m1, m2 ▸ leads_mono g.table k2, e, c⟩
theorem top_marks (φ : Flags J) (c) (w w' : J.Inner' h) : (φ.top c w w').clash = φ.clash ∧ (φ.top c w w').missed = φ.missed ∧
    (φ.guessed → (φ.top c w w').guessed) := by
  unfold Flags.top
  split
  · split
    · dsimp only; split_ifs
      exacts [⟨rfl, rfl, .inl⟩, ⟨rfl, rfl, id⟩]
    · exact ⟨rfl, rfl, id⟩
  · exact ⟨rfl, rfl, id⟩

theorem Good.step (N : AllNice J) (c : J.extra.Call) (w : J.Inner' h × Flags J) (g : Good w) :
    ∀ r ∈ (law (watch c w)).support, Good r.2 := by
  rintro ⟨a, w', φ'⟩ hr
  obtain ⟨⟨⟨a', m', x'⟩, l'⟩, hx, tape, e1, e2⟩ := unfolds c w _ hr
  dsimp only at e1 e2
  subst e1 e2
  have tm := top_marks l'.φ c w.1 ⟨(m', x'), l'.pages, l'.desk, tape⟩
  rcases g with g | g | ⟨lo, ok, t⟩
  · exact .inl (tm.1 ▸ lawWith_inv (Inv := fun l => l.φ.clash) lasts _ g _ hx)
  · exact .inr (.inl (tm.2.2 (lawWith_inv (Inv := fun l => l.φ.guessed)
      (fun c l a r hr => (outer_stays c l r hr).2 ▸ a) _ g _ hx)))
  rcases calls N lo w.1.sim.1 ok c _ hx with k | ⟨f, p⟩
  · exact .inl (tm.1 ▸ k)
  by_cases hc : ∃ i n e, c = .inr (.reply i n e)
  swap
  · have k : Sound (lowOf w) w.1.sim.2.base x'.base l' ∧ l'.φ.top c w.1 ⟨(m', x'), l'.pages, l'.desk, tape⟩ = l'.φ := by
      rcases c with c | c
      · exact ⟨p, rfl⟩
      · cases c with
        | reply i n e => exact absurd ⟨i, n, e, rfl⟩ hc
        | _ => exact ⟨p, rfl⟩
    rw [k.2]; exact .inr (.inr ⟨f.ok, k.1.1, t.next f.grows k.1.2.1⟩)
  obtain ⟨i, n, e, rfl⟩ := hc
  obtain ⟨p1, p2, p3, -⟩ := p
  by_cases gs : (l'.φ.top (.inr (.reply i n e)) w.1 ⟨(m', x'), l'.pages, l'.desk, tape⟩).guessed
  · exact .inr (.inl gs)
  have t' := t.next f.grows p1
  have new : ∀ L, x'.base.runs i n = .live L → coinAt w.1.sim.2.base L.view.rid = none →
      (L.req.prog.tied + 1, L.view.now) ∉ l'.φ.tested := fun L a c0 m => by
    obtain ⟨rid, B, ms, T, k1, k2, k3, k4⟩ := t _ (f.grows.tested ▸ m)
    obtain ⟨B', m1, m2, -⟩ := f.grows.records _ B k1
    obtain ⟨B₁, ms₁, q1, q2⟩ := p2 L a
    obtain ⟨rfl, -⟩ := oneWalk l' f.ok _ _ _ _ _ _ _ m1 q1 (m2 ▸ leads_mono f.grows.table k2) q2
    exact k4 (by simpa [coinAt, k3] using c0)
  have ok' : TopOk x'.base l' := p3 fun L a len c0 e' v m t1 t2 c1 => gs (by
    dsimp only at a c1
    simp only [Flags.top, a]
    rw [if_pos ⟨len, c0, fun x => Option.some_ne_none _ (c1.symm.trans x), new L a c0⟩]
    exact .inr ⟨e', v, m, t1, t2, c1⟩)
  refine .inr (.inr ⟨f.ok.flags tm.2.1, ok'.flags _, fun x hx => ?_⟩)
  simp only [lowOf, Flags.top] at hx
  split at hx
  · rename_i L a
    split_ifs at hx with c
    · rcases mem_insert.1 hx with rfl | hx
      · obtain ⟨B₁, ms₁, q1, q2⟩ := p2 L a
        obtain ⟨T, e, k⟩ := coin_some (s := x'.base) c.2.2.1
        exact ⟨_, B₁, ms₁, T, q1, q2, e, k⟩
      · exact t' x hx
    · exact t' x hx
  · exact t' x hx

theorem Good.first : Good (first J h) :=
  .inr (.inr ⟨⟨fun _ _ _ _ _ e => (by cases e), fun _ _ e => (by cases e), fun _ e => (e rfl).elim, fun _ _ _ _ e => (by cases e),
    fun _ _ e => (by cases e), fun _ _ e => (by cases e), fun _ _ => rfl, fun _ e => (e rfl).elim, id⟩,
    ⟨fun _ _ _ a => (by rcases a with a | a <;> cases a), fun _ _ _ a => (by cases a),
      fun _ _ _ _ _ a => (by rcases a with a | a <;> cases a), fun _ _ _ a => (by cases a), fun _ e => (e rfl).elim,
      fun _ _ e => (by cases e), fun _ _ _ e => (by cases e), fun _ _ e => (by cases e)⟩, fun _ e => (by cases e)⟩)

theorem allNice {A} (F : J.Fits A) : AllNice J := fun x z hz => by
  obtain ⟨-, -, sh, -, li, -, all, -⟩ := F.programs x z hz
  obtain ⟨l1, l2, -⟩ := sh.link li
  refine ⟨⟨l1, by unfold SeedEngine.Setting.Program.span; omega, le_max_right _ _⟩, if_pos li, all, ⟨sh.narrow.1, ?_⟩,
    fun p => ⟨(sh.places p).2, ?_⟩⟩
  · have h1 : #J.E.corrupt ≤ J.E.f := (card_le_card F.design.setting.within).trans J.E.plus.2.le
    have h3 : J.E.f + 1 ≤ #z.prog.narrow := sh.narrow.2
    refine sdiff_nonempty.2 fun x => ?_
    exact Nat.not_succ_le_self _ (h3.trans ((card_le_card x).trans h1))
  · have := (sh.places p).1
    unfold SeedEngine.Setting.Program.Fitted at this
    rw [SeedEngine.Setting.Program.when]
    split
    · rename_i e; rw [e] at this; exact .inr ⟨rfl, this⟩
    · exact .inl rfl
end Miss

theorem noMiss : NoMiss := fun _ _ J h _ F _ _ E r hr m => by
  rcases lawWith_inv (Inv := Miss.Good) (Miss.Good.step (Miss.allNice F)) E Miss.Good.first r hr with g | g | g
  exacts [.inl g, .inr g, (g.1.hit m).elim]
end ExactSeeds.Robust.Join.Proof

import ExactSeeds.SlotBatch.Proof.Joined.MissCalls
import ExactSeeds.SlotBatch.Proof.Joined.MissHashStart
import ExactSeeds.SlotBatch.Proof.Joined.MissPrep
/-! # With no clash and no guess, each pass takes the digest under which its batch went on -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SeedEngine.Setting (put simulator front acts Call)
open LowerBounds.Exact (law)

namespace Miss
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound} {l₀ l : Low J h} {s : J.E.Sim} {want : Option J.E.Dg}

theorem below : Below J h := ⟨stays, hashStep, lightStep, nameStep, passStep, userStep, startStep⟩
theorem keeps (c) (l : Low J h) (a : l.φ.clash) : ∀ r ∈ (mid l₀ want c l).support, r.2.φ.clash :=
  fun r hr => (stays l₀ want c l r hr).1 a
theorem Tri.acts {α : Type} {p : J.E.Acts α} {post : α → Low J h → Prop} (t : Tri (adv l₀ want) l₀ p l post) :
    Tri (mid l₀ want) l₀ (acts p) l post := fun r hr => by
  rw [SeedEngine.Setting.acts, lawWith_via] at hr
  exact t r (by
    rwa [show adv l₀ want = fun x t => lawWith (mid l₀ want) (Common.call (Sum.inr x)) t from
      funext fun _ => funext fun _ => (PMF.bind_pure _).symm])

/-- After a call of the engine. -/
def Post (s s' : J.E.Sim) (l' : Low J h) : J.E.Call → Prop
  | .reply i n .. => Replied s s' l' i n
  | _ => TopOk s' l' ∧ Kept s s'

theorem calls (N : AllNice J) (lo : LowOk l₀) (ok : TopOk s l₀) (c : J.E.Call) :
    Tri (mid l₀ (wanted s c)) l₀ (SeedEngine.Setting.frontBy J.X J.matching J.sampled c s) l₀ fun o l' => Post s o.2 l' c := by
  have f := Fine.refl lo
  have z : Unset l₀ s := fun rid T a e => let ⟨_, _, _, _, _, _, k, _⟩ := ok.track rid T e; k a
  have user : ∀ want u, (∀ i x p, u ≠ .start i x p) → Tri (mid l₀ want) l₀ (call (Sum.inl u)) l₀ fun _ l' => TopOk s l' :=
    fun want u k => .call fun r hr => (userStep l₀ want u l₀ k f r hr).imp_right fun x => ⟨x.1, ok.soft lo x.1.ok x.2 z⟩
  cases c with
  | hash y => exact .map (.call fun r hr => (hashStep l₀ _ y l₀ f r hr).imp_right fun x =>
      ⟨x.1, ok.soft lo x.1.ok x.2.1 z, .same rfl⟩)
  | fix k => exact Tri.acts (.map ((below.calls (.fix _) trivial (by simp) f).mono fun _ _ f' x =>
      ⟨(ok.soft lo f'.ok x z).fewer rfl rfl rfl (fun _ _ _ => id) fun _ _ L a => ⟨L, a, rfl, rfl⟩, .same rfl⟩))
  | store k w v y => exact .map ((user _ (.store k w v y) (by simp)).mono fun _ _ _ x => ⟨x, .same rfl⟩)
  | draw i => exact .map ((user _ (.draw i) (by simp)).mono fun _ _ _ x => ⟨x, .same rfl⟩)
  | result i n => exact .map ((user _ (.result i n) (by simp)).mono fun _ _ _ x => ⟨x, .same rfl⟩)
  | peek i n b => exact .map ((user _ (.peek i n b) (by simp)).mono fun _ _ _ x => ⟨x, .same rfl⟩)
  | join i n y e => exact (user _ (.give i n e) (by simp)).bind keeps fun _ _ f₁ ok₁ => (below.join N f₁ ok₁ z i n y).acts
  | reply i n e y =>
    exact (user _ (.give i n fun _ => y) (by simp)).bind keeps fun _ _ f₁ ok₁ => (below.reply N f₁ ok₁ z i n e).acts
  | aside i n p y => exact (below.aside f ok z i n p y).acts
  | verdict i n y => exact (below.verdict N f ok z i n y).acts
  | start i x p =>
    refine Tri.asks keeps (startStep l₀ _ i x p l₀ f) fun ⟨a, l₁⟩ f₁ k => ?_
    match a, k with
    | none, k => exact .pure f₁ ⟨ok.soft lo f₁.ok k z, .same rfl⟩
    | some (rid, n), ⟨k1, k2, k3, k4, k5, k6, k7, k8, B, b1, b2, b3, b4⟩ =>
      refine .map (Tri.acts ?_)
      rw [simulator]
      simp only [b2]
      refine below.draws f₁ fun u => .pure f₁ ⟨ok.start (T₀ := (s.tracks rid).getD _) lo f₁.ok k1 k2 k3 k4 k5 k6 k7 k8 b1 b3 b4 rfl rfl rfl rfl rfl rfl
        ⟨rfl, rfl, rfl, rfl, fun j a => ?_⟩ ?_ (N _ _ b2), fun r a => ?_⟩
      · by_cases e : j = i
        exacts [.inl e, .inr (by dsimp only at a; rwa [update_of_ne e] at a)]
      · cases s.tracks rid
        exacts [.inr ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩, .inl rfl]
      · by_cases e : r = rid
        · subst e
          cases e : s.tracks r with
          | none => simp [coinAt, e] at a
          | some T => simpa [coinAt, e, SeedEngine.Setting.Sim.note] using a
        · simpa [coinAt, SeedEngine.Setting.Sim.note, update_of_ne e] using a

/-- The state below the simulator in a state of the watched world. -/
def lowOf (w : J.Inner h × Flags J) : Low J h := ⟨w.1.pages, w.1.desk, w.2⟩
/-- A value has clashed, a coin was guessed, or the invariants hold. -/
def Good (w : J.Inner h × Flags J) : Prop :=
  w.2.clash ∨ w.2.guessed ∨ (LowOk (lowOf w) ∧ TopOk w.1.sim (lowOf w) ∧ Tested w.1.sim (lowOf w))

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
theorem top_marks (φ : Flags J) (c) (w w' : J.Inner h) : (φ.top c w w').clash = φ.clash ∧ (φ.top c w w').missed = φ.missed ∧
    (φ.guessed → (φ.top c w w').guessed) := by
  unfold Flags.top
  split
  · split
    · dsimp only; split_ifs
      exacts [⟨rfl, rfl, .inl⟩, ⟨rfl, rfl, id⟩]
    · exact ⟨rfl, rfl, id⟩
  · exact ⟨rfl, rfl, id⟩

theorem Good.step (N : AllNice J) (c : J.E.Call) (w : J.Inner h × Flags J) (g : Good w) :
    ∀ r ∈ (law (watch c w)).support, Good r.2 := by
  rintro ⟨a, w', φ'⟩ hr
  obtain ⟨⟨⟨a', s'⟩, l'⟩, hx, e1, e2⟩ := unfolds c w _ hr
  dsimp only at e1 e2
  subst e1 e2
  have tm := top_marks l'.φ c w.1 ⟨s', l'.pages, l'.desk⟩
  rcases g with g | g | ⟨lo, ok, t⟩
  · exact .inl (tm.1 ▸ lawWith_inv (Inv := fun l => l.φ.clash) keeps _ g _ hx)
  · exact .inr (.inl (tm.2.2 (lawWith_inv (Inv := fun l => l.φ.guessed)
      (fun c l a r hr => (stays _ _ c l r hr).2 ▸ a) _ g _ hx)))
  rcases calls N lo ok c _ hx with k | ⟨f, p⟩
  · exact .inl (tm.1 ▸ k)
  have plain : TopOk s' l' ∧ Kept w.1.sim s' → l'.φ.top c w.1 ⟨s', l'.pages, l'.desk⟩ = l'.φ →
      Good (⟨s', l'.pages, l'.desk⟩, l'.φ.top c w.1 ⟨s', l'.pages, l'.desk⟩) := fun p e => by
    rw [e]; exact .inr (.inr ⟨f.ok, p.1, t.next f.grows p.2⟩)
  cases c with
  | reply i n e y =>
    obtain ⟨p1, p2, p3⟩ := p
    by_cases gs : (l'.φ.top (.reply i n e y) w.1 ⟨s', l'.pages, l'.desk⟩).guessed
    · exact .inr (.inl gs)
    have t' := t.next f.grows p1
    have new : ∀ L, s'.runs i n = .live L → coinAt w.1.sim L.view.rid = none →
        (L.req.prog.tied + 1, L.view.now) ∉ l'.φ.tested := fun L a c0 m => by
      obtain ⟨rid, B, ms, T, k1, k2, k3, k4⟩ := t _ (f.grows.tested ▸ m)
      obtain ⟨B', m1, m2, -⟩ := f.grows.records _ B k1
      obtain ⟨B₁, ms₁, q1, q2⟩ := p2 L a
      obtain ⟨rfl, -⟩ := oneWalk l' f.ok _ _ _ _ _ _ _ m1 q1 (m2 ▸ leads_mono f.grows.table k2) q2
      exact k4 (by simpa [coinAt, k3] using c0)
    have ok' : TopOk s' l' := p3 fun L a len c0 e' v m t1 t2 c1 => gs (by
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
          obtain ⟨T, e, k⟩ := coin_some (s := s') c.2.2.1
          exact ⟨_, B₁, ms₁, T, q1, q2, e, k⟩
        · exact t' x hx
      · exact t' x hx
    · exact t' x hx
  | _ => exact plain p rfl

theorem Good.first : Good (first J h) :=
  .inr (.inr ⟨⟨fun _ _ _ _ _ e => (by cases e), fun _ _ e => (by cases e), fun _ e => (e rfl).elim, fun _ _ _ _ e => (by cases e),
    fun _ _ e => (by cases e), fun _ _ e => (by cases e), fun _ _ => rfl, fun _ e => (e rfl).elim, id⟩,
    ⟨fun _ _ _ a => (by rcases a with a | a <;> cases a), fun _ _ _ a => (by cases a),
      fun _ _ _ _ _ a => (by rcases a with a | a <;> cases a), fun _ _ _ a => (by cases a), fun _ e => (e rfl).elim,
      fun _ _ e => (by cases e), fun _ _ _ e => (by cases e), fun _ _ e => (by cases e)⟩, fun _ e => (by cases e)⟩)

theorem allNice {A C k} (F : J.Fits A C k) : AllNice J := fun x z hz => by
  obtain ⟨-, -, sh, -, li, all⟩ := F.programs x z hz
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

theorem noMiss : NoMiss := fun _ _ J h _ _ _ F _ _ E r hr m => by
  rcases lawWith_inv (Inv := Miss.Good) (Miss.Good.step (Miss.allNice F)) E Miss.Good.first r hr with g | g | g
  exacts [.inl g, .inr g, (g.1.hit m).elim]
end ExactSeeds.SlotBatch.Joined.Proof

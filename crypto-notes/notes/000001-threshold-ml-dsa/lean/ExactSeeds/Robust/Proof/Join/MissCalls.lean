import ExactSeeds.Robust.Proof.Join.MissStart
/-! # The invariant at each call of the simulator -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Miss
open Classical Finset Function Common Setup
open RobustTools (Extra)
open SeedEngine.Setting (put simulator sends fails)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound} {l₀ l l' : Low J h} {s s' : J.E.Sim} {want : Option J.E.Dg}

/-- The first coin under a name. -/
def coinAt (s : J.E.Sim) (rid : J.E.Dg) : Option J.E.K.Λ := (s.tracks rid).bind (·.record (.coin false))
/-- Coins that are drawn stay drawn. -/
def Kept (s s' : J.E.Sim) : Prop := ∀ rid, coinAt s rid ≠ none → coinAt s' rid ≠ none
/-- If the run `n` of `i` has just drawn the coin, no call in the table holds it. -/
def Clean (s s' : J.E.Sim) (l' : Low J h) (i : J.E.H) (n : ℕ) : Prop := ∀ L, s'.runs i n = .live L →
  L.view.len = L.req.prog.tied → coinAt s L.view.rid = none → ∀ e y m, l'.T (.chain (L.req.prog.tied + 1) L.view.now e) = some y →
    J.X.read L.req.prog (L.req.prog.tied + 1) e = some m → coinAt s' L.view.rid ≠ some (m (.coin false))
/-- After a call other than a reply. -/
def Sound (l₀ : Low J h) (s s' : J.E.Sim) (l' : Low J h) : Prop := TopOk s' l' ∧ Kept s s' ∧ Unset l₀ s'
/-- After a reply. -/
def Replied (l₀ : Low J h) (s s' : J.E.Sim) (l' : Low J h) (i : J.E.H) (n : ℕ) : Prop :=
  Kept s s' ∧ (∀ L, s'.runs i n = .live L → ∃ B ms, l'.s.records L.view.rid = some B ∧ J.Leads l'.T B.req.prog L.view.rid ms L.view.now) ∧
    (Clean s s' l' i n → TopOk s' l') ∧ Unset l₀ s'

theorem Kept.same (e : s'.tracks = s.tracks) : Kept s s' := fun rid a => by rwa [coinAt, e]
theorem Unset.same (z : Unset l₀ s) (e : s'.tracks = s.tracks) : Unset l₀ s' := fun rid T a b => z rid T a (e ▸ b)
theorem Sound.same (ok : TopOk s' l') (z : Unset l₀ s) (e : s'.tracks = s.tracks) : Sound l₀ s s' l' := ⟨ok, .same e, z.same e⟩
theorem Sound.soft {l'' : Low J h} (x : Sound l₀ s s' l') (lo : LowOk l') (lo' : LowOk l'') (sf : Soft l₀ l' l'') : Sound l₀ s s' l'' :=
  ⟨x.1.soft lo lo' sf x.2.2, x.2⟩
theorem Sound.replied (x : Sound l₀ s s' l') (i n) : Replied l₀ s s' l' i n :=
  ⟨x.2.1, fun L a => by
    obtain ⟨-, ⟨B, b1, b2, -⟩, -⟩ := x.1.run i n L (.inr a)
    exact ⟨B, _, b1, b2 ▸ (x.1.live i n L a).2.1.leads⟩, fun _ => x.1, x.2.2⟩
theorem Replied.soft {l'' : Low J h} {i n} (x : Replied l₀ s s' l' i n) (lo : LowOk l') (lo' : LowOk l'') (sf : Soft l₀ l' l'') :
    Replied l₀ s s' l'' i n :=
  ⟨x.1, fun L a => by
    obtain ⟨B, ms, b, w⟩ := x.2.1 L a
    obtain ⟨B', b', q, -⟩ := sf.records _ B b
    exact ⟨B', ms, b', q ▸ leads_mono sf.table w⟩,
  fun c => (x.2.2.1 fun L a len c0 e y m t => c L a len c0 e y m (sf.table _ _ t)).soft lo lo' sf x.2.2.2, x.2.2.2⟩
theorem TopOk.nice (ok : TopOk s l) (lo : LowOk l) (N : AllNice J) {i n L} (a : Holds s i n L) : Nice L.req.prog := by
  obtain ⟨-, ⟨B, b1, b2, -⟩, -⟩ := ok.run i n L a
  exact b2 ▸ N _ _ (lo.named _ B b1).2.1
theorem Sends.kept {j n L T T₀ T'} (sd : Sends s s' l' j n L T T') (e : s.tracks L.view.rid = some T₀)
    (c : T.record (.coin false) = T₀.record (.coin false)) : Kept s s' := fun rid a => by
  by_cases k : rid = L.view.rid
  · subst k
    simp only [coinAt, e, sd.track, Option.bind_some] at a ⊢
    have := sd.coin
    split_ifs at this
    exacts [this, by rwa [this, c]]
  · rwa [coinAt, sd.tracks _ k]
theorem Sends.unset {j n L T T'} (sd : Sends s s' l' j n L T T') (z : Unset l₀ s)
    (c : l₀.pages L.view.rid = none → T'.record (.coin false) = none) : Unset l₀ s' := fun rid U a e => by
  by_cases k : rid = L.view.rid
  · subst k; rw [sd.track] at e; cases e; exact c a
  · exact z rid U a (sd.tracks _ k ▸ e)
theorem Sends.base {s₁ : J.E.Sim} {j n L T T'} (sd : Sends s s' l' j n L T T') (r : ∀ i m, (i, m) ≠ (j, n) → s₁.runs i m = s.runs i m)
    (t : ∀ rid ≠ L.view.rid, s₁.tracks rid = s.tracks rid) (e : s₁.sent = s.sent) (e' : s₁.told = s.told) :
    Sends s₁ s' l' j n L T T' :=
  ⟨sd.own, fun i m a => (sd.runs i m a).trans (r i m a).symm, sd.track, fun rid a => (sd.tracks rid a).trans (t rid a).symm,
    sd.alike, sd.page, e ▸ sd.sent, e' ▸ sd.told, by have := sd.coin; unfold Completes at this ⊢; rwa [e]⟩

variable (B : Below J h) (f : Fine l₀ l)
include B f
/-- A spoil of the simulator of batches leaves the simulator of the engine as it is. -/
theorem Below.redraw (y rid T) (x : J.extra.Sim) : Tri (adv l₀ want) l₀ (Extra.redraws J.X J.matching y rid T x) l fun x' l' =>
    Soft l₀ l l' ∧ x'.base = x.base := by
  unfold Extra.redraws
  split
  · exact .pure f ⟨.refl .., rfl⟩
  · refine (B.spoil _ _ _ _ _ f).bind B.keeps fun T' l₁ f₁ ⟨s₁, _⟩ => ?_
    split
    · exact .pure f₁ ⟨s₁, rfl⟩
    · exact B.draws f₁ fun u => .pure f₁ ⟨s₁, rfl⟩
theorem Below.close (i u) (x : J.extra.Sim) : Tri (adv l₀ want) l₀ (Extra.closes J.X J.matching i u x) l fun o l' =>
    Soft l₀ l l' ∧ o.2.base = x.base := by
  unfold Extra.closes
  dsimp only
  split
  · exact .pure f ⟨.refl .., rfl⟩
  · cases x.track u.req.prog u.view.rid with
    | none => exact .pure f ⟨.refl .., rfl⟩
    | some T =>
      dsimp only [Option.elim]
      split
      · exact .pure f ⟨.refl .., rfl⟩
      · exact .map ((B.redraw f _ _ _ _).mono fun _ _ _ y => y)
theorem Below.relay (i n) (x : J.extra.Sim) (o) : Tri (adv l₀ want) l₀ (Extra.relays i n x o) l fun r l' =>
    Soft l₀ l l' ∧ r.2.base = o.2 := by
  unfold Extra.relays
  split
  · dsimp only
    split
    · exact B.then (.map (B.grows _ _ _ (fun _ _ _ f => .pure f (.refl ..)) f _)) fun _ _ f₁ s₁ => .pure f₁ ⟨s₁, rfl⟩
    · exact .pure f ⟨.refl .., rfl⟩
  · exact .pure f ⟨.refl .., rfl⟩
  · exact .pure f ⟨.refl .., rfl⟩

variable (N : AllNice J) (ok : TopOk s l) (z : Unset l₀ s)
include ok z
theorem Below.ends {α : Type} (a : α) (i n) : Tri (adv l₀ want) l₀ ((a, ·) <$> fails s i n) l fun o l' => Sound l₀ s o.2 l' :=
  .map ((B.fail s i n f).mono fun _ _ f' ⟨sf, e⟩ => e ▸ .same ((ok.soft f.ok f'.ok sf z).stop rfl rfl rfl rfl) z rfl)

include N
theorem Below.join (i n y) : Tri (adv l₀ want) l₀ (simulator J.X J.matching (.join i n y) s) l fun o l' => Sound l₀ s o.2 l' := by
  rw [simulator]
  split
  · rename_i L a
    split
    · rename_i T eT
      split_ifs with c
      · have nice := ok.nice f.ok N (.inl a)
        refine B.then (B.calls (.go i n) trivial (by simp) f) fun _ l₁ f₁ s₁ => ?_
        have ok₁ := ok.soft f.ok f₁.ok s₁ z
        have p := ok₁.join f₁.ok a eT c.1 nice
        obtain ⟨R, r1, -, -, r4⟩ := p.record
        have len : L.view.len = 0 := by simp [SeedEngine.Setting.View.len, ok.joining i n L a]
        have ti := nice.tied
        refine (B.send _ s i n L T f₁ r1 r4 (nice.all ▸ p.target)).mono fun o l₂ f₂ ⟨s₂, T', sd⟩ =>
          ⟨?_, sd.kept eT rfl, sd.unset z fun e => ?_⟩
        · have ok₂ : TopOk (ended s i n) l₂ := (ok₁.soft f₁.ok f₂.ok s₂ z).stop rfl rfl rfl rfl
          exact ok₂.send (p.soft (ok₁.walk i) f₂.ok s₂.toMoves) f₂.ok nice
            (sd.base (fun _ _ e => put_ne _ _ e) (fun _ _ => rfl) rfl rfl) fun _ e => by omega
        · have := sd.coin
          rw [if_neg fun x => by have := x.2.1; rw [nice.coin] at this; omega] at this
          exact this.trans (z _ T e eT)
      · exact B.ends f ok z _ i n
    · exact .pure f (.same ok z rfl)
  · exact .pure f (.same ok z rfl)

theorem Below.take {i n L} (a : s.runs i n = .live L) (pg : l₀.pages L.view.rid ≠ none) (e) :
    Tri (adv l₀ want) l₀ (Extra.takes J.X J.matching s i n L e) l fun o l' => Replied l₀ s o.2 l' i n := by
  unfold Extra.takes
  dsimp only
  split
  swap
  · exact .pure f ((Sound.same ok z rfl).replied i n)
  rename_i T eT
  have nice := ok.nice f.ok N (.inr a)
  obtain ⟨-, -, tg, -⟩ := ok.run i n L (.inr a)
  have pr : i ∈ L.req.prog.preparers := nice.all ▸ tg
  by_cases c : L.view.len < L.req.prog.last
  swap
  · rw [if_neg c]; exact .pure f ((Sound.same ok z rfl).replied i n)
  rw [if_pos c]
  refine (B.advances _ i _ _ e f (ok.live i n L a).2.1).bind B.keeps fun o l₁ f₁ ⟨s₁, ho⟩ => ?_
  have ok₁ := ok.soft f.ok f₁.ok s₁ z
  cases o with
  | none => exact .pure f₁ ((Sound.same ok₁ z rfl).replied i n)
  | some v =>
    obtain ⟨⟨x, rfl⟩, pv⟩ := ho v rfl
    dsimp only
    rw [if_pos pr]
    obtain ⟨-, ⟨R, r1, r2, -⟩, -⟩ := ok₁.run i n L (.inr a)
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (ok₁.live i n L a).1
    obtain ⟨R', d1, d2, -⟩ := f₁.ok.page _ y hy
    obtain rfl : R = R' := Option.some.inj (r1.symm.trans d1)
    obtain ⟨R', t1, -, -, -, t5, -⟩ := ok₁.track _ T eT
    have fo := B.follow (want := want) (snoc L.view x) T f₁ r1 d2 t5
    rw [r2] at fo
    refine Tri.bind B.keeps (fo.bind B.keeps fun T₁ l₂ f₂ fl => (B.spoil _ _ _ _ T₁ f₂).mono
      (post' := fun T₂ l₃ => Followed l₀ l₁ l₃ L.req.prog (snoc L.view x) T T₂) fun _ _ _ y => fl.then y.1 y.2.1 y.2.2)
      fun T₂ l₃ f₃ fl => ?_
    obtain ⟨ok₃, z₃, p⟩ := ok₁.follow f₁.ok f₃.ok z a eT nice pv fl
    obtain ⟨R₃, q1, q2, -, q4⟩ := p.record
    refine (B.send _ s i n _ T₂ f₃ q1 q4 pr).mono fun o l₄ f₄ ⟨s₄, T', sd⟩ => ?_
    have p₄ := p.soft (ok₃.walk i) f₄.ok s₄.toMoves
    obtain ⟨L', o1, o2, o3⟩ := sd.own
    refine ⟨sd.kept eT fl.coin, fun M e => ?_, fun cl => (ok₃.soft f₃.ok f₄.ok s₄ z₃).send p₄ f₄.ok nice
      (sd.base (fun _ _ e => put_ne _ _ e) (fun _ e => track_ne _ _ e) rfl rfl) fun hT len e y m t1 t2 => ?_,
      sd.unset z fun e => (pg e).elim⟩
    · rw [o1] at e; cases e
      obtain ⟨R₄, u1, u2, -⟩ := p₄.record
      rw [o3]; exact ⟨R₄, _, u1, u2 ▸ p₄.path.leads⟩
    · have := cl L' o1 (by rw [o2, o3]; exact len) (by
        rw [o3]; exact (congrArg (·.bind fun U : J.E.Track => U.record (.coin false)) eT).trans (fl.coin.symm.trans hT)) e y m
        (by rw [o2, o3]; exact t1) (by rw [o2]; exact t2)
      rwa [o3, coinAt, sd.track] at this

theorem Below.verdict {i n L} (a : s.runs i n = .live L) (y) :
    Tri (adv l₀ (some L.view.now)) l₀ (simulator J.X J.matching (.verdict i n y) s) l fun o l' => Sound l₀ s o.2 l' := by
  rw [simulator]
  simp only [a]
  split
  swap
  · exact .pure f (.same ok z rfl)
  rename_i T eT
  have nice := ok.nice f.ok N (.inr a)
  refine B.then (B.calls .points trivial (by simp) f) fun _ l₁ f₁ s₁ => ?_
  have ok₁ := ok.soft f.ok f₁.ok s₁ z
  split_ifs with c
  · obtain ⟨c1, -, c3, c4, -⟩ := c
    refine Tri.asks B.keeps (B.pass l₀ _ i n _ _ _ l₁ (ok₁.ready f₁.ok a eT nice c1 c3 c4.1 (c4.2.1 _ ?_ ?_)) f₁)
      fun r f₂ s₂ => .pure f₂ (.same ((ok₁.soft f₁.ok f₂.ok s₂ z).stop rfl rfl rfl rfl) z rfl)
    · exact ⟨by rw [nice.coin]; omega, fun ⟨_, _, _, _, _, _, e, _⟩ => (by cases e), fun ⟨_, e, _⟩ => (by cases e),
        fun _ e => (by cases e), fun ⟨_, e⟩ => (by cases e)⟩
    · exact fun ⟨_, e, _⟩ => by cases e
  · exact B.ends f₁ ok₁ z _ i n
end ExactSeeds.Robust.Join.Proof.Miss

import ExactSeeds.SlotBatch.Proof.Joined.MissHashLaw
/-! # A new entry in the table of the oracle -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Miss
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SeedEngine.Setting (Call User Adv Both Hash known user)
open LowerBounds.Exact (law)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}

theorem known_streams {s : J.E.Func} {k : J.E.Program → J.E.Dg → J.E.Sets → J.E.Stream} (e : s.known = some k) (rid : J.E.Dg)
    {P : J.E.Program} : known (s.streams P rid) = known (k P rid) := by
  funext U
  simp only [known, SeedEngine.Setting.Func.streams, SeedEngine.Setting.pick, e, Option.getD_some]
  split <;> simp [*]
theorem offerOf_congr {s s' : J.E.Func} {k : J.E.Program → J.E.Dg → J.E.Sets → J.E.Stream} (e : s.known = some k)
    (e' : s'.known = some k) (rid : J.E.Dg) {y y' : Prep.Page (J.link h)} (o : y'.o = y.o) (ε : y'.ε = y.ε) (r : y'.R.req = y.R.req)
    (x : J.E.Replies) (n : ℕ) : offerOf s' rid y' x n = offerOf s rid y x n := by
  simp only [offerOf, known_streams e, known_streams e', o, ε, r]
theorem LowOk.known_of_page {l : Low J h} (ok : LowOk l) {rid : J.E.Dg} {y : Prep.Page (J.link h)} (e : l.pages rid = some y) :
    ∃ k, l.s.known = some k := by
  obtain ⟨B, hB, -⟩ := ok.page rid y e
  exact Option.ne_none_iff_exists'.1 (ok.named rid B hB).2.2.2.2

/-- A walk in the larger table is an old walk, or it ends with the new entry. -/
theorem leads_update {T : J.Table} {z : J.E.Hash} {a : Hash.Ans J.E z}
    (new : ∀ g, outOf z a = some g → fieldOf z ≠ some g ∧ ∀ z' v, T z' = some v → fieldOf z' ≠ some g)
    {P : J.E.Program} {rid : J.E.Dg} {ms : List J.E.Msg} {g : J.E.Dg} (w : J.Leads (update T z (some a)) P rid ms g) :
    J.Leads T P rid ms g ∨ ∃ ms₀ g₀ e m, z = .chain (ms₀.length + 1) g₀ e ∧ J.Leads T P rid ms₀ g₀ ∧
      J.X.read P (ms₀.length + 1) e = some m ∧ ms = ms₀ ++ [P.keep (ms₀.length + 1) m] ∧ outOf z a = some g := by
  induction w with
  | name => exact .inl .name
  | @step ms g₀ e m y _ r t ih =>
    by_cases k : Hash.chain (ms.length + 1) g₀ e = z
    · subst k
      rw [update_self] at t; cases t
      rcases ih with ih | ⟨_, _, _, _, -, -, -, -, o⟩
      · exact .inr ⟨ms, g₀, e, m, rfl, ih, r, rfl, rfl⟩
      · exact absurd rfl (new _ o).1
    · rw [update_of_ne k] at t
      rcases ih with ih | ⟨_, _, _, _, -, -, -, -, o⟩
      · exact .inl (.step ih r t)
      · exact absurd rfl ((new _ o).2 _ _ t)

/-- A call that ends a view, read on the present state. -/
theorem ends_iff {s : J.E.Func} {pages : J.Pages h} {T : J.Table} {r : ℕ} {g : J.E.Dg} {e : J.E.Str} {y : J.Offer h} :
    Ends s pages T r g e y ↔ ∃ page ms m, pages y.rid = some page ∧ J.Leads T page.R.req.prog y.rid ms g ∧ r = ms.length + 1 ∧
      r = page.R.req.prog.last ∧ J.X.read page.R.req.prog r e = some m ∧
      y = offerOf s y.rid page (repliesOf page.R.req.prog (ms ++ [page.R.req.prog.keep r m])) page.R.req.prog.span := by
  obtain ⟨rid, z, named⟩ := y
  constructor
  · rintro ⟨page, hp, ms, m, w, h1, h2, h3, h4, h5⟩
    exact ⟨page, ms, m, hp, w, h1, h2, h3, by dsimp only at h4 h5; subst h4 h5; rfl⟩
  · rintro ⟨page, ms, m, hp, w, h1, h2, h3, h4⟩
    exact ⟨page, hp, ms, m, w, h1, h2, h3, congrArg Offer.z h4, congrArg Offer.named h4⟩

theorem tableStep {l₀ l l' : Low J h} (F : Fine l₀ l) {z : J.E.Hash} {a : Hash.Ans J.E z} (hp : l'.pages = l.pages)
    (hs : l'.desk.state = l.desk.state) (hw : l'.desk.went = l.desk.went)
    (ha : Answered (Ends l₀.s l₀.pages) z l.T l.desk.offers a l'.T l'.desk.offers)
    (new : l.T z = none → ∀ g, outOf z a = some g → ¬ (Used l.desk g ∨ fieldOf z = some g))
    (hg : l'.φ.guessed = l.φ.guessed) (ht : l'.φ.tested = l.φ.tested) (hm : ¬ l'.φ.missed) :
    Fine l₀ l' ∧ Soft l₀ l l' ∧ l'.T z = some a := by
  have hs₁ : l'.s = l.s := congrArg Prod.fst hs
  have sub : ∀ z' v, l.T z' = some v → l'.T z' = some v := fun z' v e => by
    rcases ha with ⟨-, e', -⟩ | ⟨e₀, e', -⟩
    · rwa [e']
    · rw [e', update_of_ne]
      · exact e
      · rintro rfl; rw [e₀] at e; cases e
  have last : l'.T z = some a := by
    rcases ha with ⟨e, e', -⟩ | ⟨-, e', -⟩
    exacts [sub _ _ e, by rw [e', update_self]]
  have inj : ∀ z₁ z₂ a₁ a₂ g, l'.T z₁ = some a₁ → l'.T z₂ = some a₂ → outOf z₁ a₁ = some g → outOf z₂ a₂ = some g → z₁ = z₂ := by
    rcases ha with ⟨-, e', -⟩ | ⟨e₀, e', -⟩
    · rw [e']; exact F.ok.inj
    · intro z₁ z₂ a₁ a₂ g e₁ e₂ o₁ o₂
      rw [e'] at e₁ e₂
      by_cases k₁ : z₁ = z <;> by_cases k₂ : z₂ = z
      · rw [k₁, k₂]
      · subst k₁; rw [update_self] at e₁; cases e₁; rw [update_of_ne k₂] at e₂
        exact absurd (.inl (.inl ⟨_, _, e₂, .inl o₂⟩)) (new e₀ g o₁)
      · subst k₂; rw [update_self] at e₂; cases e₂; rw [update_of_ne k₁] at e₁
        exact absurd (.inl (.inl ⟨_, _, e₁, .inl o₁⟩)) (new e₀ g o₂)
      · rw [update_of_ne k₁] at e₁; rw [update_of_ne k₂] at e₂
        exact F.ok.inj _ _ _ _ g e₁ e₂ o₁ o₂
  have grows : Grows l l' := ⟨sub, fun _ B e => ⟨B, hs₁ ▸ e, rfl, fun _ x => x⟩, fun _ e => hs₁ ▸ e,
    fun _ y e => ⟨y, hp ▸ e, rfl, rfl, rfl⟩, hg, ht⟩
  have ok : LowOk l' := ⟨inj, fun rid B e => by
      have := F.ok.named rid B (hs₁ ▸ e); exact ⟨sub _ _ this.1, this.2.1, this.2.2.1, this.2.2.2.1, hs₁ ▸ this.2.2.2.2⟩,
    hs₁ ▸ F.ok.salt, hs₁ ▸ F.ok.going, by rw [hs₁, hs]; exact F.ok.first, by rw [hs₁, hp]; exact F.ok.page,
    by rw [hs, hw]; exact F.ok.went, by rw [hs₁, hs, hp, hw]; exact F.ok.gone, hm⟩
  refine ⟨F.next ok grows, ⟨⟨grows, fun _ e => hs₁ ▸ e, fun _ B B' e e' _ x => ?_, fun _ _ _ e => hs₁ ▸ e,
    fun _ _ _ r e => .inr ⟨r, hs₁ ▸ e⟩, fun rid ms g u => ?_⟩, fun _ => by simp only [Low.seen, hp]⟩, last⟩
  · rw [hs₁, e] at e'; cases e'; exact x
  obtain ⟨y, hy, w, len, ne⟩ := u
  rw [hp] at hy; rw [hs₁] at ne
  rcases ha with ⟨-, e', o'⟩ | ⟨e₀, e', off, made⟩
  · exact .inl ⟨y, hy, e' ▸ w, len, o' ▸ ne⟩
  obtain ⟨B, hB, -, hq, -⟩ := F.ok.page rid y hy
  rw [e'] at w
  rcases leads_update (fun g o => ⟨fun k => new e₀ g o (.inr k), fun z' v t k =>
    new e₀ g o (.inl (.inl ⟨z', v, t, .inr k⟩))⟩) w with w | ⟨ms₀, g₀, e, m, rfl, w₀, rd, rfl, out⟩
  · refine .inl ⟨y, hy, w, len, ?_⟩
    obtain ⟨z', v, t, o⟩ := leads_out F.ok hB w
    rwa [off g fun k => new e₀ g k (.inl (.inl ⟨z', v, t, .inl o⟩))] at ne
  refine .inr (by_contra fun k => ne ?_)
  obtain ⟨y₀, hy₀⟩ := Option.ne_none_iff_exists'.1 k
  obtain ⟨kn, hk⟩ := F.start.known_of_page hy₀
  have page {rid' page'} (e : l₀.pages rid' = some page') : ∃ y' B', l.pages rid' = some y' ∧ l.s.records rid' = some B' ∧
      page'.R.req = B'.req ∧ y'.o = page'.o ∧ y'.ε = page'.ε ∧ y'.R.req = page'.R.req := by
    obtain ⟨y', e', o, ε, r⟩ := F.grows.pages _ _ e
    obtain ⟨B', hB', -, hq', -⟩ := F.ok.page _ _ e'
    exact ⟨y', B', e', hB', r.symm.trans hq', o, ε, r⟩
  obtain ⟨y₁, -, e₁, -, -, o₁, ε₁, r₁⟩ := page hy₀
  rw [hy] at e₁; cases e₁
  rw [List.length_append, List.length_singleton] at len
  obtain ⟨x, g', hx, out', put⟩ := made _ g₀ e rfl ⟨offerOf l₀.s rid y₀ _ _, ends_iff.2
    ⟨y₀, ms₀, m, hy₀, r₁ ▸ w₀, rfl, r₁ ▸ len, r₁ ▸ rd, rfl⟩⟩
  rw [out] at out'; cases out'
  obtain ⟨page', ms', m', hp', w', len', -, rd', hx⟩ := ends_iff.1 hx
  obtain ⟨y', B', e', hB', hq', -⟩ := page hp'
  obtain ⟨hr, rfl⟩ := oneWalk l F.ok rid x.rid B B' ms₀ ms' g₀ hB hB' (hq ▸ w₀) (hq' ▸ w')
  rw [← hr, hy₀] at hp'; cases hp'
  rw [← r₁, rd] at rd'; cases rd'
  rw [put, hx, ← hr, offerOf_congr hk (F.grows.known _ hk) rid o₁ ε₁ r₁, r₁]

/-- A step that changes salts, entries or stored wires only. -/
theorem stateStep {l₀ l l' : Low J h} (F : Fine l₀ l) (hp : l'.pages = l.pages) (hT : l'.T = l.T)
    (ho : l'.desk.offers = l.desk.offers) (hw : l'.desk.went = l.desk.went) (hv : l'.desk.state.2 = l.desk.state.2)
    (hr : l'.s.records = l.s.records) (hk : l'.s.known = l.s.known) (hs : l'.s.stand = l.s.stand)
    (salt : ∀ i, l'.s.salt i ≠ none → l.s.known ≠ none ∧ i ∉ J.E.corrupt)
    (hg : l'.φ.guessed = l.φ.guessed) (ht : l'.φ.tested = l.φ.tested) (hm : ¬ l'.φ.missed) : Fine l₀ l' ∧ Soft l₀ l l' := by
  have grows : Grows l l' := ⟨fun _ _ e => hT ▸ e, fun _ B e => ⟨B, hr ▸ e, rfl, fun _ x => x⟩, fun _ e => hk ▸ e,
    fun _ y e => ⟨y, hp ▸ e, rfl, rfl, rfl⟩, hg, ht⟩
  have ok : LowOk l' := ⟨hT ▸ F.ok.inj, by rw [hr, hT, hk]; exact F.ok.named, by rw [hk]; exact salt,
    by rw [hr, hs]; exact F.ok.going, by rw [hr, hv]; exact F.ok.first, by rw [hr, hp]; exact F.ok.page,
    by rw [hv, hw]; exact F.ok.went, by rw [hr, hv, hp, hw]; exact F.ok.gone, hm⟩
  refine ⟨F.next ok grows, ⟨grows, fun _ e => hr ▸ e, fun _ B B' e e' _ x => ?_, fun _ _ _ e => hs ▸ e,
    fun _ _ _ r e => .inr ⟨r, hs ▸ e⟩, fun rid ms g ⟨y, hy, w, len, ne⟩ => ?_⟩, fun _ => by simp only [Low.seen, hp]⟩
  · rw [hr, e] at e'; cases e'; exact x
  · rw [hp] at hy
    obtain ⟨k, e⟩ := F.ok.known_of_page hy
    exact .inl ⟨y, hy, hT ▸ w, len, by rwa [ho, offerOf_congr e (hk.trans e) rid rfl rfl rfl] at ne⟩
end ExactSeeds.SlotBatch.Joined.Proof.Miss

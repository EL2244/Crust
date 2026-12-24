import HelpersCores.Wire.Proof.Walks
import HelpersCores.Proof.Values
/-! # The book and the desk -/
noncomputable section
namespace HelpersCores.Wire
open Classical Finset Function Common Common.KeyOnly
open NunatakCores (Profile Parties Item Plan Vault Name Request View Chal)
open NunatakCores.Plain (Widths Ask Seen Safe Scene)
variable {p : Profile} {Γ : Parties} {L : Locks} {C : Cast p Γ L} {ω : Widths} {Q : ℕ} {g : Bytes → Out} {key : Key}
  {B B' : Book p Γ} {D D' : Desk C} {u u' : Below p Γ L} {α : Name}

variable (ω Q g key B D u) in
/-- The facts on sums that have shown hold for all attempts outside `ex`. -/
structure Fine (ex : Name → Prop) : Prop where
  whole : Whole ω Q g key B u.1 u.2.1 u.2.2
  closed : ∀ a j, B.answers a j ≠ none → B.phase j a = none
  new : ∀ y ∈ B.made, ∃ r, B.At y.batch r ∧ r.New y.batch y
  handed : ∀ n a, (n, a) ∈ D.handed → n ∈ B.passed ∧ D.batch n ≠ none ∧ D.key ≠ none
  taken : ∀ l n, B.status l n = .passed → ∀ a ∉ C.bad, (n, a) ∈ D.handed
  vals : ∀ α v, D.vals α = some v → ∃ κ, B.rounds α = some κ ∧ v = stored κ key.1.2 (u.2.1.draw u.2.2 α).items
  bared : ∀ α ∈ B.bared, D.vals α ≠ none
  split : ∀ α r, ¬ ex α → B.At α.1 r → (∀ l ∈ Γ.honest r.crew, l ∈ B.third α) → (¬ ∃ v, ∀ l ∈ Γ.honest r.crew, B.replies α l = some v) → D.vals α ≠ none
  opened : ∀ α r y v, ¬ ex α → B.At α.1 r → r.Names α.1 α.2 y → (∀ l ∈ Γ.honest r.crew, B.replies α l = some v ∧ y ∈ B.spentFor α l) → y ∈ B.opened α
variable (ω key) in
structure Later (B : Book p Γ) (D : Desk C) (u : Below p Γ L) (B' : Book p Γ) (D' : Desk C) (u' : Below p Γ L) : Prop where
  grows : Grows B B' (fun _ _ => True) (fun _ => True) fun _ => True
  stable : Stable ω key u.2.1 u.2.2 u'.2.1 u'.2.2
  key : D.key ≠ none → D'.key = D.key := by exact fun _ => rfl
  batch : ∀ n, D.batch n ≠ none → D'.batch n = D.batch n := by exact fun _ _ => rfl
theorem Later.trans {B'' D'' u''} (h : Later ω key B D u B' D' u') (h' : Later ω key B' D' u' B'' D'' u'') : Later ω key B D u B'' D'' u'' :=
  ⟨h.grows.trans h'.grows, h.stable.trans h'.stable, fun e => (h'.key (h.key e ▸ e)).trans (h.key e), fun n e => (h'.batch n (h.batch n e ▸ e)).trans (h.batch n e)⟩
variable (B D) in
/-- All that the rows and messages of the attempt read is fixed. -/
def Fixed (α : Name) : Prop := α.1 ∈ B.passed ∧ D.batch α.1 ≠ none ∧ D.key ≠ none ∧ ∃ r, B.At α.1 r ∧ α.2 < r.size
theorem Fixed.later (h : Fixed B D α) (l : Later ω key B D u B' D' u') : Fixed B' D' α :=
  let ⟨a, b, c, r, d, e⟩ := h; ⟨l.grows.passed _ a, l.batch _ b ▸ b, l.key c ▸ c, r, l.grows.at _ r d, e⟩
variable (B D u α) in
structure Facts (X : Front C) (r : Request p Γ) : Prop where
  (front : front B D α = some X) («at» : B.At α.1 r) (size : α.2 < r.size) (crew : X.crew = r.crew) (plan : X.plan = r.plan α.1 α.2)
  (round : B.rounds α = some X.κ) (R : X.R = helpers C B X.plan.nonce) (panel : X.panel = C.panel r) (xi : X.xi = (D.points X.plan.nonce.1).xi X.plan.nonce.2)
  nonce : ∃ r', B.At X.plan.nonce.1 r' ∧ r'.crew = r.crew ∧ X.plan.nonce.2 < r'.size ∧ r'.nonce X.plan.nonce.2 = none
  (made : .nonce X.plan.nonce ∈ B.made) (named : ∀ y, X.plan.Names y → D.batch y.batch ≠ none)
  (entered : (u.2.1.tries α).number ≠ none) (linked : (u.2.1.tries α).plan = X.plan) (arc : (u.2.1.births X.plan.nonce).arc = some X.κ.arc)
  secret : (u.2.2.nonces X.plan.nonce).xi = (u.2.1.draw u.2.2 α).items.1.xi
theorem helpers_at {m : Name} {r} (h : B.At m.1 r) : helpers C B m = C.R r m.2 := by rw [helpers, show B.requests[m.1]? = some r from h]; rfl
theorem Facts.card (ok : C.Ok) {X r} (f : Facts B D u α X r) : #X.R = C.h + 1 := by obtain ⟨r', h, -⟩ := f.nonce; rw [f.R, helpers_at h, ok.helpers.2.2.1]
theorem exists_honest (ok : C.Ok) (r : Request p Γ) : ∃ a, a ∉ C.bad := by
  by_contra! h
  have := card_le_card (show C.R r 0 ⊆ C.plus from fun a _ => ok.helpers.1 (h a))
  rw [ok.helpers.2.1, ok.helpers.2.2.1] at this; omega
theorem Fine.facts {ex} (ok : C.Ok) (okΓ : Γ.Ok) (i : Fine ω Q g key B D u ex) (h : Fixed B D α) : ∃ X r, Facts B D u α X r := by
  obtain ⟨a, b, -, r, hr, hi⟩ := h
  obtain ⟨r', x, hon, -, -, rd⟩ := i.whole.extra.passed _ a
  cases hr.unique x
  obtain ⟨κ, e⟩ := Option.ne_none_iff_exists'.1 (rd _ hi)
  have sound := i.whole.base.sound
  have ent := sound.rounds α (by simp [show B.rounds α = _ from e])
  obtain ⟨r', x, -, -, made⟩ := sound.entered α ent
  cases hr.unique x
  have idle := hon _ (okΓ.hidden _)
  have link := i.whole.base.linked.plan α r ent hr
  obtain ⟨-, num, arc, -⟩ := i.whole.base.pub.rounds α κ e
  have mem := made _ ⟨hi, .inl rfl⟩
  refine ⟨_, r, by rw [front, show B.requests[α.1]? = some r from hr, show B.rounds α = _ from e]; rfl, hr, hi, rfl, rfl, e, rfl, rfl, rfl, ?_, mem,
    fun y hy => ?_, num, link, link ▸ arc, by simp only [Seen.draw, i.whole.base.exact.copies, Option.getD_none, link, Vault.items]⟩
  · obtain ⟨r', x, k, ⟨y1, y2, y3⟩ | ⟨_, -, y3⟩⟩ := i.new _ mem
    · have : (r.plan α.1 α.2).nonce.2 = k := congrArg Prod.snd (Item.nonce.inj y3)
      exact ⟨r', x, x.under.unique (sound.under hr idle (Request.Names.has ⟨hi, .inl rfl⟩)), this ▸ y1, this ▸ y2⟩
    · cases y3
  · rcases Request.Names.has (⟨hi, hy⟩ : r.Names α.1 α.2 y) with z | z
    · rwa [z.batch]
    · obtain ⟨a, ha⟩ := exists_honest ok r
      exact (i.handed _ a (i.taken _ _ (sound.carried hr idle z).1 a ha)).2.1
theorem Facts.unique {X X' r} (f : Facts B D u α X r) (e : Wire.front B D α = some X') : X' = X := Option.some.inj (e.symm.trans f.front)
theorem points_later (l : Later ω key B D u B' D' u') {n} (e : D.batch n ≠ none) : D'.points n = D.points n := by rw [Desk.points, l.batch n e]; rfl
theorem Facts.later {X r} (f : Facts B D u α X r) (h : Fixed B D α) (l : Later ω key B D u B' D' u') :
    Wire.front B' D' α = some X ∧ u'.2.1.draw u'.2.2 α = u.2.1.draw u.2.2 α ∧ ∀ ν, u'.2.1.scene ω key.1.2 α ν = u.2.1.scene ω key.1.2 α ν := by
  refine ⟨?_, (l.stable.tried α f.entered).2.2, (l.stable.scene α f.entered (by rw [f.linked, f.arc]; nofun)).2⟩
  obtain ⟨r', x, -⟩ := f.nonce
  have named := f.named
  rw [f.plan] at x named
  rw [← f.front, Wire.front, Wire.front, show B.requests[α.1]? = some r from f.at, show B'.requests[α.1]? = some r from l.grows.at _ _ f.at, f.round,
    l.grows.rounds _ _ f.round]
  simp only [Option.bind_eq_bind, Option.bind_some, helpers_at x, helpers_at (l.grows.at _ _ x), l.key h.2.2.1, points_later l h.2.1,
    points_later l (n := (r.plan α.1 α.2).nonce.1) (named _ (.inl rfl)),
    fun b => points_later l (n := ((r.plan α.1 α.2).block b).1.1) (named (.block ((r.plan α.1 α.2).block b)) (.inr ⟨b, rfl⟩))]

/-- The true `(w₁, ψ', ψ)` under the challenge `c`. -/
def view (z : Secrets p) (α : Name) (κ : Scene p) (c : Chal) : View :=
  (z.top α κ.known, (z.draw α).xi' + 16 • κ.D - 16 • scale c (modq z.s.2), (z.draw α).items.1.xi + 8 • scale c (modq z.s.1))
theorem Fine.settled {ex} (i : Fine ω Q g key B D u ex) {X r m} (f : Facts B D u α X r) (all : ∀ l ∈ Γ.honest r.crew, B.tops α l = some m) :
    (B.truth α).1 = (secrets ω key u).top α X.κ.known ∧ (u.2.1.scene ω key.1.2 α (u.2.1.tries α).known).D = X.κ.D := by
  have set := i.whole.base.linked.settles α r m f.at all
  obtain ⟨-, -, a3, a4, a5⟩ := i.whole.base.pub.rounds α X.κ f.round
  exact ⟨by rw [i.whole.base.pub.top α set, a5 set]; rfl, by simp only [Seen.scene, a3, a4, a5 set, Option.getD_some]⟩
theorem Fine.truth {ex} (okΓ : Γ.Ok) (i : Fine ω Q g key B D u ex) {X r v} (f : Facts B D u α X r) (all : ∀ l ∈ Γ.honest r.crew, B.replies α l = some v) :
    let t := view (secrets ω key u) α X.κ v.chal
    (B.truth α).1 = t.1 ∧ (∀ n, .block (X.plan.block (p.slot n)) ∈ B.opened α → (B.truth α).2.1 n = t.2.1 n) ∧
      (.nonce X.plan.nonce ∈ B.opened α → (B.truth α).2.2 = t.2.2) := by
  obtain ⟨a, d⟩ := i.settled f fun l hl => (i.whole.extra.replies α l v (all l hl)).1
  have read {y} (hy : y ∈ B.opened α) : u.2.1.hold y = .read α v.chal := by
    obtain ⟨r', v', x, z, e⟩ := i.whole.extra.opened α y hy
    cases f.at.unique x; cases (z _ (okΓ.hidden _)).symm.trans (all _ (okΓ.hidden _)); exact e
  refine ⟨a, fun n h => ?_, fun h => ?_⟩
  · rw [i.whole.base.exact.low α n _ (f.linked ▸ read h), Scene.low, d]; simp only [view, secrets, ofNat_smul_eq_nsmul]
  · rw [i.whole.base.exact.resp α _ (f.linked ▸ read h), NunatakCores.Draw.resp]; simp only [view, secrets, ofNat_smul_eq_nsmul]
theorem Fine.truth_all {ex} (okΓ : Γ.Ok) (i : Fine ω Q g key B D u ex) {X r v} (f : Facts B D u α X r) (all : ∀ l ∈ Γ.honest r.crew, B.replies α l = some v)
    (h : ∀ y, r.Names α.1 α.2 y → y ∈ B.opened α) : B.truth α = view (secrets ω key u) α X.κ v.chal :=
  let ⟨a, b, c⟩ := i.truth okΓ f all
  Prod.ext a (Prod.ext (funext fun n => b n (h _ ⟨f.size, f.plan ▸ .inr ⟨_, rfl⟩⟩)) (c (h _ ⟨f.size, f.plan ▸ .inl rfl⟩)))
theorem Fine.spent {ex} (i : Fine ω Q g key B D u ex) {r j y} (hr : B.At α.1 r) (h : j ∈ B.third α) (hy : r.Names α.1 α.2 y) : y ∈ B.spentFor α j := by
  obtain ⟨r', x, -, z⟩ := i.whole.extra.third α j h
  cases hr.unique x; exact z y hy

/-- A step of the book keeps the facts, but for the attempts on which it marks items and the `V` that it shows. -/
theorem Fine.step {ex ex' T T' T''} (okΓ : Γ.Ok) (i : Fine ω Q g key B D u ex) (w : Whole ω Q g key B' u'.1 u'.2.1 u'.2.2) (gr : Grows B B' T T' T'')
    (st : Stable ω key u.2.1 u.2.2 u'.2.1 u'.2.2) (hT : ∀ l n, T l n → ∀ a ∉ C.bad, (n, a) ∈ D.handed) (hT' : ∀ a, ex a ∨ T' a → ex' a) {vals}
    (hv : ∀ a, vals a = D.vals a ∨ ∃ κ, B.rounds a = some κ ∧ vals a = some (stored κ key.1.2 (u.2.1.draw u.2.2 a).items)) (hT'' : ∀ a, T'' a → vals a ≠ none) :
    Fine ω Q g key B' { D with vals } u' ex' ∧ Later ω key B D u B' { D with vals } u' := by
  have keep {a} (e : D.vals a ≠ none) : vals a ≠ none := (hv a).elim (·.trans_ne e) fun ⟨_, _, z⟩ => z.trans_ne nofun
  have old {a r'} (e : B'.At a.1 r') {l} (x : B.replies a l ≠ none) : B.At a.1 r' := by
    obtain ⟨r, z, -⟩ := i.whole.base.sound.joined l a.1 (by rw [i.whole.replied x]; nofun)
    exact e.unique (gr.at _ _ z) ▸ z
  have same {a l v} (x : B.replies a l ≠ none) (e : B'.replies a l = some v) : B.replies a l = some v := by
    obtain ⟨v', x⟩ := Option.ne_none_iff_exists'.1 x; rw [x, ← e, gr.replies _ _ _ x]
  refine ⟨⟨w, gr.closed, fun y hy => (gr.made y hy).elim (fun e => (i.new y e).imp fun r z => ⟨gr.at _ _ z.1, z.2⟩) id,
    fun n a e => ⟨gr.passed _ (i.handed n a e).1, (i.handed n a e).2⟩, fun l n e => (gr.taken l n e).elim (i.taken l n) (hT l n), fun a v e => ?_,
    fun a e => (gr.bared a e).elim (fun z => keep (i.bared a z)) (hT'' a), fun a r x hr all split => keep ?_, fun a r y v x hr hy all => ?_⟩,
    ⟨gr.mono (fun _ _ _ => trivial) (fun _ _ => trivial) fun _ _ => trivial, st, fun _ => rfl, fun _ _ => rfl⟩⟩
  · obtain ⟨κ, x, z⟩ : ∃ κ, B.rounds a = some κ ∧ v = stored κ key.1.2 (u.2.1.draw u.2.2 a).items :=
      (hv a).elim (fun z => i.vals a v (z.symm.trans e)) fun ⟨κ, x, z⟩ => ⟨κ, x, Option.some.inj (e.symm.trans z)⟩
    exact ⟨κ, gr.rounds _ _ x, by rw [z, (st.tried a (i.whole.base.pub.rounds a κ x).2.1).2.2]⟩
  · have th (l) (hl : l ∈ Γ.honest r.crew) : l ∈ B.third a := (gr.newThird a l (all l hl)).resolve_right fun z => x (hT' a (.inr z))
    have rep (l) (hl : l ∈ Γ.honest r.crew) : B.replies a l ≠ none := by
      obtain ⟨r', z, d, e⟩ := i.whole.extra.third a l (th l hl)
      exact (i.whole.extra.spent a l _ (e _ ⟨d, .inl rfl⟩)).1
    exact i.split a r (fun z => x (hT' a (.inl z))) (old hr (rep _ (okΓ.hidden _))) th fun ⟨v, z⟩ => split ⟨v, fun l hl => gr.replies _ _ _ (z l hl)⟩
  · have sp (l) (hl : l ∈ Γ.honest r.crew) : y ∈ B.spentFor a l := (gr.newSpent a l y (all l hl).2).resolve_right fun z => x (hT' a (.inr z))
    have rep (l hl) := (i.whole.extra.spent a l y (sp l hl)).1
    exact gr.opened _ _ (i.opened a r y v (fun z => x (hT' a (.inl z))) (old hr (rep _ (okΓ.hidden _))) hy fun l hl => ⟨same (rep l hl) (all l hl).1, sp l hl⟩)
end HelpersCores.Wire

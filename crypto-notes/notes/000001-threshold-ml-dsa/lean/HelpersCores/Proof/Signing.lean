import HelpersCores.Proof.Batch
/-! # Steps 2 to 4, the sums, the locks and the release -/
noncomputable section
namespace HelpersCores
open Classical Function Common Common.KeyOnly
open NunatakCores (Profile Parties Item Plan Vault Block Name Hold View Request Told Chal)
open NunatakCores.Plain (Widths Ask Seen Safe Inv truly chalOf Scene)
variable {p : Profile} {Γ : Parties} {L : Locks} {ω : Widths} {Q : ℕ} {g : Bytes → Out} {key : Key} {B : Book p Γ} {c : Cells Γ L} {s : Seen p} {V : Vault p}

theorem update₂ {α β γ : Type} [DecidableEq α] [DecidableEq β] (f : α → β → γ) (a b v a' b') : update f a (update (f a) b v) a' b' = if a' = a ∧ b' = b then v else f a' b' := by
  by_cases e : a' = a <;> simp [e, update_apply]
theorem mem_grow {α β : Type} [DecidableEq α] {f : α → Set β} {a b a' b'} : b' ∈ update f a (insert b (f a)) a' ↔ a' = a ∧ b' = b ∨ b' ∈ f a' := by
  by_cases e : a' = a <;> simp [e]

theorem Whole.reply (i : Whole ω Q g key B c s V) {j a v} (old : B.phase j a = some (.topped, v)) (w : High) {v' : Told}
    (hv : v' = { v with top := w, chal := chalOf g key.pub.pk v.msg w }) :
    Whole ω Q g key { B.base (·.setPhase j a (some (.before 0, v'))) with replies := update B.replies a (update (B.replies a) j (some v')) } c s V := by
  have e := i.extra
  have fresh : B.replies a j = none := by
    by_contra z
    obtain ⟨u, z⟩ := Option.ne_none_iff_exists'.1 z
    cases (e.replies a j u z).2.2 _ _ old
  have up {a' l u} (h : B.replies a' l = some u) : update B.replies a (update (B.replies a) j (some v')) a' l = some u :=
    (update₂ ..).trans ((if_neg (c := a' = a ∧ l = j) (by rintro ⟨rfl, rfl⟩; simp [fresh] at h)).trans h)
  have ne {a' l} (h : B.replies a' l ≠ none) : update B.replies a (update (B.replies a) j (some v')) a' l = B.replies a' l :=
    (update₂ ..).trans (if_neg (by rintro ⟨rfl, rfl⟩; exact h fresh))
  have ph (l a') := B.toBook.setPhase_phase j a (some (.before 0, v')) l a'
  refine ⟨hv ▸ i.base.hear old w rfl, { e with
    replies := fun a' l u h => ?_, before := fun l a' st u h => ?_
    spent := fun a' l y h => ⟨by have := (e.spent a' l y h).1; exact (ne this).trans_ne this, (e.spent a' l y h).2⟩
    opened := fun a' y h => by obtain ⟨r, u, x, z, t⟩ := e.opened a' y h; exact ⟨r, u, x, fun l hl => up (z l hl), t⟩
    bared := fun a' h => ?_
    answers := fun a' l u h => by obtain ⟨t, κ, x, z⟩ := e.answers a' l u h; exact ⟨t, κ, up x, z⟩ }, i.ripe.later fun _ => id⟩
  · replace h := (update₂ ..).symm.trans h
    split_ifs at h with z
    · obtain ⟨rfl, rfl⟩ := z; cases h
      obtain ⟨-, r, -, -, f⟩ := i.base.sound.phase _ _ _ _ old
      exact ⟨hv ▸ f.1, by rw [hv], fun x u t => by cases ((ph ..).trans (if_pos ⟨rfl, rfl⟩)).symm.trans t; rfl⟩
    · obtain ⟨x1, x2, x3⟩ := e.replies a' l u h
      exact ⟨x1, x2, fun x t w => x3 x t (((ph ..).trans (if_neg fun y => z y.symm)).symm.trans w)⟩
  · replace h := (ph ..).symm.trans h
    split_ifs at h with z
    · obtain ⟨rfl, rfl⟩ := z; cases h; exact (update₂ ..).trans (if_pos ⟨rfl, rfl⟩)
    · exact up (e.before l a' st u h)
  · obtain ⟨r, x, z, t⟩ := e.bared a' h
    exact ⟨r, x, fun l hl => (ne (z l hl)).trans_ne (z l hl), fun ⟨u, y⟩ => t ⟨u, fun l hl => (ne (z l hl)).symm.trans (y l hl)⟩⟩

theorem Whole.spend (i : Whole ω Q g key B c s V) {j a st v r} (hr : B.At a.1 r) (old : B.phase j a = some (.before st, v)) {P : Item p → Prop}
    (names : ∀ y, P y → r.Names a.1 a.2 y) (use : B.Usable j a P) : Whole ω Q g key (B.spend j a P) c s V := by
  have e := i.extra
  let B' := B.spend j a P
  have mem {a' l y} : y ∈ B'.spentFor a' l ↔ y ∈ B.spentFor a' l ∨ (a' = a ∧ l = j) ∧ P y := by
    show y ∈ update B.spentFor a (update (B.spentFor a) j (B.spentFor a j ∪ {y | P y})) a' l ↔ _
    rw [update₂]; split_ifs with z
    exacts [by obtain ⟨rfl, rfl⟩ := z; simp, by simp [z]]
  have new {a' l y} (h : y ∈ B'.spentFor a' l) : y ∈ B.spentFor a' l ∨ (a' = a ∧ l = j) ∧ P y ∧ B.kept j y = some (.bound a) :=
    (mem.1 h).elim .inl fun z => (use y z.2).elim (fun u => .inr ⟨z.1, z.2, u⟩) fun u => .inl (z.1.1 ▸ z.1.2 ▸ u)
  have alive {a' y} (h : y ∈ B.spentFor a' j) (u : B.kept j y = some (.bound a)) : False := by simpa [u] using (e.spent a' j y h).2.1.2
  refine ⟨inv_spend i.base e.quiet old P, { e with
    spent := fun a' l y h => ?_, shut := fun l n r' y a' x z u h => ?_, once := fun a₁ a₂ l y h h' => ?_, held := fun a' l y h x z => ?_
    third := fun a' l h => by obtain ⟨r', x, z, u⟩ := e.third a' l h; exact ⟨r', x, z, fun y hy => mem.2 (.inl (u y hy))⟩ }, i.ripe.later fun _ => id⟩
  · rcases new h with h | ⟨⟨rfl, rfl⟩, x, u⟩
    · obtain ⟨x, d, z⟩ := e.spent a' l y h
      exact ⟨x, ⟨d.1, mark_dead B.toBook j _ _ (fun _ _ => .inr (.inl rfl)) l y d.2⟩, z⟩
    · exact ⟨by rw [show B'.replies a' l = _ from e.before _ _ _ _ old]; nofun,
        ⟨i.base.sound.kept l y (by simp [u]), .inr (.inl ((B.toBook.mark_kept ..).trans (if_pos ⟨rfl, x, u⟩)))⟩, r, hr, names y x⟩
  · rcases new h with h | ⟨⟨rfl, rfl⟩, -, h⟩
    · exact e.shut l n r' y a' x z u h
    · simpa [h] using (i.base.sound.pending l n r' y x z u).1
  · rcases new h with u | ⟨⟨x, z⟩, -, u⟩ <;> rcases new h' with u' | ⟨⟨x', z'⟩, -, u'⟩
    exacts [e.once _ _ l y u u', (alive (z' ▸ u) u').elim, (alive (z ▸ u') u).elim, x.trans x'.symm]
  · rcases new h with h | ⟨⟨rfl, rfl⟩, -, h⟩
    exacts [e.held a' l y h x z, (i.base.linked.bound l y a' h).1]
theorem Whole.third (i : Whole ω Q g key B c s V) {j a st v r} (hr : B.At a.1 r) (old : B.phase j a = some (.before st, v))
    (use : B.Usable j a (r.Names a.1 a.2)) :
    Whole ω Q g key { B.spend j a (r.Names a.1 a.2) with third := update B.third a (insert j (B.third a)) } c s V := by
  have i' := i.spend hr old (fun _ => id) use
  refine ⟨i'.base, { i'.extra with
    third := fun a' l h => ?_, answered := fun a' l h => mem_grow.2 (.inr (i'.extra.answered a' l h)) }, i'.ripe.later fun _ => id⟩
  rcases mem_grow.1 h with ⟨rfl, rfl⟩ | h
  · obtain ⟨-, r', x, d, -⟩ := i.base.sound.phase _ _ _ _ old
    cases hr.unique x
    exact ⟨r, hr, d, fun y hy => by simp [Book.spend, hy]⟩
  · exact i'.extra.third a' l h
theorem Whole.fourth (i : Whole ω Q g key B c s V) {j a st v κ u} (old : B.phase j a = some (.before st, v)) (hρ : B.rounds a = some κ)
    (third : j ∈ B.third a) (test : κ.Test ω key.pub.2 v.chal (v.top, u.2, u.1)) :
    Whole ω Q g key { B.base (·.close j a) with answers := update B.answers a (update (B.answers a) j (some u)) } c s V := by
  have i' := i.close j a
  refine ⟨i'.base, { i'.extra with answers := fun a' l u' h => ?_, answered := fun a' l h => ?_ }, i'.ripe.later fun _ => id⟩
  · by_cases z : a' = a ∧ l = j
    · obtain ⟨rfl, rfl⟩ := z; exact third
    · exact i.extra.answered a' l (((update₂ ..).trans (if_neg z)).symm.trans_ne h)
  replace h := (update₂ ..).symm.trans h
  split_ifs at h with z
  · obtain ⟨rfl, rfl⟩ := z; cases h; exact ⟨v, κ, i.extra.before _ _ _ _ old, hρ, test⟩
  · exact i'.extra.answers a' l u' h

/-- The sum on an item may show. -/
theorem Whole.ready (ok : Γ.Ok) (i : Whole ω Q g key B c s V) {a r v y} (hr : B.At a.1 r) (all : ∀ l ∈ Γ.honest r.crew, B.replies a l = some v)
    (spent : ∀ l ∈ Γ.honest r.crew, y ∈ B.spentFor a l) (new : y ∉ B.opened a) :
    (s.tries a).plan = r.plan a.1 a.2 ∧ (s.tries a).chal ≠ none ∧ s.hold y = .held a ∧ Loose B.toBook y := by
  obtain ⟨-, -, r', x, names⟩ := i.extra.spent a _ y (spent _ (ok.hidden _))
  cases hr.unique x
  obtain ⟨a1, a2, a3⟩ := i.agreed ok hr names.1 all
  exact ⟨a1, by simp [a2], i.extra.held a _ y (spent _ (ok.hidden _)) new a3, i.loose ok hr spent⟩
/-- An item that all honest signers have spent for one attempt was spent for no other. -/
theorem Whole.only (ok : Γ.Ok) (i : Whole ω Q g key B c s V) {a r y} (hr : B.At a.1 r) (spent : ∀ l ∈ Γ.honest r.crew, y ∈ B.spentFor a l)
    {a' l} (h : y ∈ B.spentFor a' l) : a' = a := by
  obtain ⟨x, -, r', z, names⟩ := i.extra.spent a _ y (spent _ (ok.hidden _))
  cases hr.unique z
  exact i.extra.once _ _ l y h (spent l (i.base.sound.holder hr (l' := Γ.hidden r.crew) (by rw [i.replied x]; nofun) names.has
    (i.extra.spent a' l y h).2.1.1))
theorem Whole.opens (ok : Γ.Ok) (i : Whole ω Q g key B c s V) {a r v y} (hr : B.At a.1 r) (all : ∀ l ∈ Γ.honest r.crew, B.replies a l = some v)
    (spent : ∀ l ∈ Γ.honest r.crew, y ∈ B.spentFor a l) (held : s.hold y = .held a) (T) :
    Extra ω g key { B with truth := T, opened := update B.opened a (insert y (B.opened a)) } (s.mark (· = y) (.read a v.chal)) := by
  refine { i.extra with held := fun a' l z h x u => ?_, opened := fun a' z h => ?_ }
  · have ne : z ≠ y := by rintro rfl; exact x (mem_grow.2 (.inl ⟨i.only ok hr spent h, rfl⟩))
    exact held_mark (i.extra.held a' l z h (fun w => x (mem_grow.2 (.inr w))) u) ne
  · rcases mem_grow.1 h with ⟨rfl, rfl⟩ | h
    · exact ⟨r, v, hr, all, if_pos rfl⟩
    · obtain ⟨r', u, x1, x2, x3⟩ := i.extra.opened a' z h
      exact ⟨r', u, x1, x2, (if_neg (by rintro rfl; simp [held] at x3)).trans x3⟩
/-- `V` may show. -/
theorem Whole.stored (ok : Γ.Ok) (i : Whole ω Q g key B c s V) {a r} (hr : B.At a.1 r) (all : ∀ l ∈ Γ.honest r.crew, l ∈ B.third a)
    (split : ¬ ∃ v, ∀ l ∈ Γ.honest r.crew, B.replies a l = some v) (new : a ∉ B.bared) :
    (∀ y, (r.plan a.1 a.2).Names y → s.Takes y) ∧ Whole ω Q g key { B with bared := insert a B.bared } c (s.mark (r.plan a.1 a.2).Names .shown) V := by
  have spent {y} (hy : (r.plan a.1 a.2).Names y) (l) (hl : l ∈ Γ.honest r.crew) : y ∈ B.spentFor a l := by
    obtain ⟨r', x, d, z⟩ := i.extra.third a l (all l hl)
    cases hr.unique x; exact z y ⟨d, hy⟩
  have takes (y) (hy : (r.plan a.1 a.2).Names y) : s.Takes y := .inr ⟨a, i.extra.held a _ y (spent hy _ (ok.hidden _)) (fun z => by
    obtain ⟨r', v, x, u, -⟩ := i.extra.opened a y z
    cases hr.unique x; exact split ⟨v, u⟩) new⟩
  refine ⟨takes, inv_shown ok i.base i.extra.quiet fun y hy => ⟨takes y hy, i.loose ok hr (spent hy)⟩,
    { i.extra with held := fun a' l y h x u => ?_, opened := fun a' y h => ?_, bared := ?_ }, i.ripe.later fun _ u => safe_mark u takes _⟩
  · exact held_mark (i.extra.held a' l y h x fun w => u (.inr w)) fun hy => u (.inl (i.only ok hr (spent hy) h))
  · obtain ⟨r', u, x1, x2, x3⟩ := i.extra.opened a' y h
    exact ⟨r', u, x1, x2, (if_neg fun hy => by rcases (takes y hy).cases with z | ⟨_, z⟩ <;> simp [z] at x3).trans x3⟩
  · rintro a' (rfl | h)
    exacts [⟨r, hr, fun l hl => (i.extra.spent _ l _ (spent (.inl rfl) l hl)).1, split⟩, i.extra.bared a' h]

theorem value_inj (κ : Scene p) (t : Vec 6 Fq) (c : Chal) : Injective (value κ t c) := fun u u' h => by
  simp only [value, Prod.mk.injEq, add_left_inj, sub_left_inj] at h
  exact Prod.ext h.2 (Prod.ext h.1.2 h.1.1)
/-- True told values on one digest make the release safe. -/
theorem Whole.true (ok : Γ.Ok) (i : Whole ω Q g key B c s V) {a r v u κ} (hr : B.At a.1 r) (all : ∀ l ∈ Γ.honest r.crew, B.replies a l = some v)
    (ans : ∀ l ∈ Γ.honest r.crew, B.answers a l = some u) (hρ : B.rounds a = some κ) (shown : ∀ y, r.Names a.1 a.2 y → y ∈ B.opened a)
    (tr : (v.top, u.2, u.1) = B.truth a) : Safe ω Q key (.release a) s V := by
  have hj := ok.hidden r.crew
  obtain ⟨v', κ', x1, x2, test⟩ := i.extra.answers a _ u (ans _ hj)
  cases (all _ hj).symm.trans x1; cases hρ.symm.trans x2
  obtain ⟨r', x, d, -⟩ := i.base.sound.entered a (i.base.sound.rounds a (by simp [hρ]))
  cases hr.unique x
  obtain ⟨a1, a2, -⟩ := i.agreed ok hr d all
  refine safe_release i.base hρ (by rw [a2, (i.extra.replies a _ v x1).2.1, ← tr]) (fun y hy => ?_) tr test
  obtain ⟨r', v', z1, z2, z3⟩ := i.extra.opened a y (shown y ⟨d, a1 ▸ hy⟩)
  cases hr.unique z1; cases (z2 _ hj).symm.trans x1; exact z3
theorem Ripe.lock (h : Ripe ω Q key B c s V) {a j} {x : Op L} (hx : ∀ y, x = .sums (some (y, y)) → Safe ω Q key (.release a) s V) {r}
    (hr : r ∈ (noKey ((a, j), x) c).support) : Ripe ω Q key B r.2 s V := by
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  refine ⟨fun a' l y γ e => ?_, h.uncovered⟩
  by_cases z : (a', l) = (a, j)
  · cases z
    simp only [update_self] at e
    cases x with
    | sums o =>
      simp only [Cell.ideal] at hu
      split_ifs at hu
      · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
        cases e; exact hx y rfl
      · rw [(PMF.mem_support_pure_iff _ _).1 hu] at e; exact h.cells _ _ y γ e
    | cover => rw [(PMF.mem_support_pure_iff _ _).1 hu] at e; exact h.cells _ _ y γ e
    | bare => rw [(PMF.mem_support_pure_iff _ _).1 hu] at e; exact h.cells _ _ y γ e
  · exact h.cells a' l y γ (by simpa only [update_apply, z, if_false] using e)
end HelpersCores

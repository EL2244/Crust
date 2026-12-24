import LargeRobust.Proof.Wire.Ends.Outer

/-! # What holds of the state of the caller -/
noncomputable section
namespace LargeRobust.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open scoped Polynomial
open MoulinCores (Chal)
open MoulinTables (Name Item)
open LargeTables (Profile Listing)
open LargeTables.Signer.Ruled (withHash)
open OutsideTables (Runs)
variable {p : Profile} {W : Wires p} {C C' : Finset p.Party} {Q : ℕ} {g : Bytes → Out} {key : Key} {B B' : Book W} {V V' : Vault W} {α : Type}

/-- Complete steps have their records, and a burnt mark has its vote. -/
structure Full (C : Finset p.Party) (B : Book W) : Prop where
  listed : ∀ j l, base W l ∈ B.called j → B.Agreed C (base W l) → ∃ r, B.records l.coin = some r ∧ r.list = l
  numbered : ∀ j, ∀ v ∈ B.called j, v.poly = none → v.chal ≠ none → B.Agreed C v → ∃ r y, B.records v.list.coin = some r ∧ r.numbered = some (v, y)
  burnt : ∀ j y v, B.mark j y = some (.burnt v) → .burn v ∈ B.votes j ∧ y ∈ all v.list
theorem agreed_back {j v u} {B₀ : Book W} (e : B₀.called = B.called) (a : B'.called = (B₀.send j v).called) (ne : u ≠ v) (h : B'.Agreed C u) : B.Agreed C u :=
  fun i m => e ▸ (send_called.1 (a ▸ h i m)).resolve_left fun z => ne z.2
theorem burnt_back (q : Next C B B') {j y v} (e : B'.mark j y = some (.burnt v)) : B.mark j y = some (.burnt v) ∨ (.burn v ∈ B'.votes j ∧ y ∈ all v.list) := by
  have set {k f} (e : (B.setMarks k f).mark j y = some (.burnt v)) (hf : f y = some (.burnt v) → B.mark k y = some (.burnt v)) : B.mark j y = some (.burnt v) := by
    rw [setMarks_mark] at e; split_ifs at e with w; exacts [w ▸ hf e, e]
  have one {k z x} (hx : x ≠ .burnt v) (w : update (B.mark k) z (some x) y = some (.burnt v)) : B.mark k y = some (.burnt v) := by
    rw [update_apply] at w; split_ifs at w; exacts [(hx (Option.some.inj w)).elim, w]
  have all' {k l x} (e : (B.markAll k l x).mark j y = some (.burnt v)) : B.mark j y = some (.burnt v) ∨ (j = k ∧ y ∈ all l ∧ x = .burnt v) := by
    rw [markAll_mark] at e; split_ifs at e with w; exacts [.inr ⟨w.1, w.2, Option.some.inj e⟩, .inl e]
  have burn {k u} (e : (B.burnt k u).mark j y = some (.burnt v)) : B.mark j y = some (.burnt v) ∨ (.burn v ∈ (B.burnt k u).votes j ∧ y ∈ all v.list) :=
    (all' e).imp_right (by rintro ⟨rfl, a, ⟨⟩⟩; exact ⟨vote_votes.2 (.inl ⟨rfl, rfl⟩), a⟩)
  cases q with
  | quiet q =>
    cases q with
    | @hold k z => exact .inl (set e (one (by cases z <;> nofun)))
    | take | spend => exact .inl (set e (one nofun))
    | list => exact .inl ((all' e).resolve_right fun z => nomatch z.2.2)
    | burn => exact burn e
    | @drop k => exact .inl (set e fun w => by rcases z : B.mark k y with _ | _ | _ | _ | _ | _ <;> simp only [z] at w <;> first | exact w | (split_ifs at w <;> first | exact w | cases w))
    | @restart k => exact .inl (set e fun w => by rcases z : B.mark k y with _ | _ <;> simp [z] at w)
    | _ => exact .inl e
  | complete => exact .inl ((all' e).resolve_right fun z => nomatch z.2.2)
  | joined => exact burn e
  | help => exact .inl (set e (one nofun))
  | _ => exact .inl e
theorem Full.next (h : Full C B) (hs : B.Sound C) (ok : Bounded W C C') (q : Next C B B') : Full C B' := by
  have l₁ {l} (a : ∃ r, B.records l.coin = some r ∧ r.list = l) : ∃ r, B'.records l.coin = some r ∧ r.list = l :=
    let ⟨_, a, b⟩ := a; let ⟨r', c, le⟩ := hs.records_up ok q a; ⟨r', c, le.list.trans b⟩
  have l₂ {v : View W} (a : ∃ r y, B.records v.list.coin = some r ∧ r.numbered = some (v, y)) : ∃ r y, B'.records v.list.coin = some r ∧ r.numbered = some (v, y) :=
    let ⟨_, y, a, b⟩ := a; let ⟨r', c, le⟩ := hs.records_up ok q a; ⟨r', y, c, le.numbered _ b⟩
  have sent {j v} {B₀ : Book W} (e : B₀.called = B.called) (a : B'.called = (B₀.send j v).called)
      (b₁ : v = base W v.list → B'.Agreed C v → ∃ r, B'.records v.list.coin = some r ∧ r.list = v.list)
      (b₂ : v.poly = none → v.chal ≠ none → B'.Agreed C v → ∃ r y, B'.records v.list.coin = some r ∧ r.numbered = some (v, y)) : Full C B' := by
    refine ⟨fun i l m z => ?_, fun i u m x y z => ?_, fun i y u m => (burnt_back q m).elim (fun w => (h.burnt i y u w).imp_left (q.grows.votes i ·)) id⟩
    · by_cases w : base W l = v
      · subst w; exact b₁ rfl z
      · exact l₁ (h.listed i l (e ▸ (send_called.1 (a ▸ m)).resolve_left fun z => w z.2) (agreed_back e a w z))
    · by_cases w : u = v
      · subst w; exact b₂ x y z
      · exact l₂ (h.numbered i u (e ▸ (send_called.1 (a ▸ m)).resolve_left fun z => w z.2) x y (agreed_back e a w z))
  have same (e : B'.called = B.called) : Full C B' :=
    ⟨fun i l m z => l₁ (h.listed i l (e ▸ m) fun k w => e ▸ z k w), fun i u m x y z => l₂ (h.numbered i u (e ▸ m) x y fun k w => e ▸ z k w),
      fun i y u m => (burnt_back q m).elim (fun w => (h.burnt i y u w).imp_left (q.grows.votes i ·)) id⟩
  cases q with
  | quiet q =>
    cases q with
    | @list j l a b => exact sent (B₀ := B.markAll j l _) rfl rfl (fun _ z => (b z).elim) fun _ z => (z rfl).elim
    | _ => exact same rfl
  | @complete j l t => exact sent (B₀ := B.markAll j l _) rfl rfl (fun _ _ => ⟨_, (note_records (B := B.listed j l)).trans (if_pos rfl), rfl⟩) fun _ z => (z rfl).elim
  | @number j n o t c a _ b =>
    refine sent rfl rfl (fun z => nomatch congrArg View.toss z) fun _ y z => ?_
    obtain ⟨x₁, x₂, -⟩ := hs.held j n o a.list
    obtain ⟨r, w, -⟩ := h.listed j o.list (hs.views j o x₂).2.1 fun i m => (send_called.1 (z i m)).elim (fun e => e.1 ▸ (hs.views j o x₂).2.1) fun e => (hs.views i _ e).2.1
    exact (b.elim (fun e => by rw [← x₁, w] at e; cases e) fun e => e.elim y (· z)).elim
  | @numbered j n o t c r y a _ b d =>
    exact sent rfl rfl (fun z => nomatch congrArg View.toss z) fun _ _ _ => ⟨_, y, (note_records (B := B.send j _)).trans (if_pos (by rw [(hs.aligned ok a b d).1]; rfl)), rfl⟩
  | release => exact sent rfl rfl (fun z => nomatch congrArg View.poly z) fun z => nomatch z
  | _ => exact same rfl

/-- The vault keeps what was made. -/
structure Kept (S : Set Item) (V V' : Vault W) : Prop where
  (attempt : ∀ a, .attempt a ∈ S → V'.base.nonces a = V.base.nonces a ∧ V'.base.masks a = V.base.masks a)
  (kit : ∀ κ, .kit κ ∈ S → V'.base.kits κ = V.base.kits κ ∧ V'.fill κ = V.fill κ) (coin : ∀ n, .coin n ∈ S → V'.base.coins n = V.base.coins n)
theorem Kept.refl {S} : Kept S V V := ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
theorem kept_step {u : Used W} {x : Ask W} (al : u.Allows Q g key.pub x) : ∀ r ∈ (Vault.answer key x V).support, Kept u.made V r.2 := by
  intro r hr
  cases x <;> simp only [Vault.answer, Vault.below, LargeTables.Vault.answer, bind, pure, PMF.monad_map_eq_map, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    PMF.mem_support_pure_iff] at hr
  case nonce a =>
    obtain ⟨_, ⟨x, -, μ, -, rfl⟩, rfl⟩ := hr
    exact { Kept.refl with attempt := fun b e => have ne : b ≠ a := by rintro rfl; exact al e
      ⟨update_of_ne ne .., update_of_ne ne ..⟩ }
  case kit a =>
    obtain ⟨y, -, _, ⟨x, -, rfl⟩, rfl⟩ := hr
    exact { Kept.refl with kit := fun b e => have ne : b ≠ a := by rintro rfl; exact al e
      ⟨update_of_ne ne .., update_of_ne ne ..⟩ }
  case coin a => obtain ⟨_, ⟨x, -, rfl⟩, rfl⟩ := hr; exact { Kept.refl with coin := fun b e => update_of_ne (by rintro rfl; exact al e) .. }
  case commit | plus => obtain ⟨_, ⟨x, -, rfl⟩, rfl⟩ := hr; exact { Kept.refl with }
  case key | complete | verdict => obtain ⟨_, rfl, rfl⟩ := hr; exact .refl
  all_goals subst hr; exact .refl
theorem kept_run {Φ : α → Used W → Prop} {c : Code W α} {u} (h : Runs (ruled W Q g key.pub) Φ c u) (t : u.Tidy (H := g) (k := key.pub)) (a : Agrees g key u V) :
    ∀ r ∈ (lawWith (withHash g (Vault.answer key)) c V).support, Kept u.made V r.2 := by
  induction c generalizing u V with
  | ret x => intro r hr; rw [mem_lawWith_pure.1 hr]; exact .refl
  | draw q k ih => intro r hr; obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih y (h y) t a r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rcases x with x | x
    · cases (PMF.mem_support_pure_iff ..).1 hy; exact ih _ h t a r hr
    · obtain ⟨u', e, a'⟩ := a.step t h.1 y hy
      have k₁ := kept_step h.1 y hy; have k₂ := ih _ (h.2 _ _ e) (t.next h.1 e) a' r hr; have m := (e.le h.1).made
      exact ⟨fun b z => ⟨(k₂.attempt b (m z)).1.trans (k₁.attempt b z).1, (k₂.attempt b (m z)).2.trans (k₁.attempt b z).2⟩,
        fun b z => ⟨(k₂.kit b (m z)).1.trans (k₁.kit b z).1, (k₂.kit b (m z)).2.trans (k₁.kit b z).2⟩, fun b z => (k₂.coin b (m z)).trans (k₁.coin b z)⟩
variable (C C' g key) in
structure Core (B : Book W) (V : Vault W) : Prop where
  (sound : B.Sound C) (full : Full C B) (used : ∃ u, Tied C' g key.pub B u ∧ Agrees g key u V) (blank : B.key = none → ∀ j n, B.lists j n = none)
theorem keyed_step (x : Call W) (h : B.key = none → ∀ j n, B.lists j n = none) (q : Next C B B') (e : B.key = none → B'.lists = B.lists) :
    B'.key = none → ∀ j n, B'.lists j n = none := fun z => by
  have : B.key = none := by
    cases q with
    | quiet q => exact q.rest.2.2.2.2.2.1 ▸ z
    | key a => exact a
    | _ => exact z
  exact e this ▸ h this
theorem unkeyed (x : Call W) (e : B.key = none) : Leaves (fun r => r.2.lists = B.lists) (B.step C C' Q x) := by
  simp only [Book.step, e]; split
  · split_ifs; exacts [rfl, fun _ => rfl]
  · rfl
theorem Core.step (h : Core C C' g key B V) (ok : Bounded W C C') (x : Call W) : ∀ r ∈ (lawWith (withHash g (Vault.answer key)) (B.step C C' Q x) V).support,
    Next C B r.1.2 ∧ Core C C' g key r.1.2 r.2 ∧ Kept B.made V r.2 := fun r hr => by
  obtain ⟨u, t, a⟩ := h.used
  have q : Next C B r.1.2 := lawWith_leaves (step_next x B) _ r hr
  have run := (t.asks (Q := Q) h.sound ok).call ruled_mono (x := x)
  exact ⟨q, ⟨h.sound.next ok q, h.full.next h.sound ok q, true_run run t.tidy a r hr,
    keyed_step x h.blank q fun e => lawWith_leaves (unkeyed x e) _ r hr⟩, t.made ▸ kept_run run t.tidy a r hr⟩
theorem Core.det (h : Core C C' g key B V) (ok : Bounded W C C') {x : Call W} (hx : Det x) :
    Next C B (keyed C key (zero C' key V) V B x).2 ∧ Core C C' g key (keyed C key (zero C' key V) V B x).2 V :=
  have := h.step (Q := 0) ok x _ (by rw [law_det (tested_true g V) hx]; exact (PMF.mem_support_pure_iff ..).2 rfl); ⟨this.1, this.2.1⟩

attribute [local irreducible] LargeTables.index LargeTables.statistic MoulinTables.pickAt Vault.value
/-! ## Facts on views -/
namespace Core
variable (h : Core C C' g key B V) (ok : Bounded W C C') {v u : View W} {j : p.Party}
include h ok
/-- The view of step 2 is complete or has a quorum. -/
def Firm (C : Finset p.Party) (B : Book W) (v : View W) : Prop := v.poly = none ∧ v.toss ≠ none ∧ B.Sized v.list ∧ (B.Agreed C v ∨ B.Quorum C (.burn v))
theorem firm_one (a : Firm C B v) (b : Firm C B u) (s : Shares v.list u.list) : u = v := by
  have hs := h.sound
  have mixed {v u : View W} (a : Firm C B v) (b : Firm C B u) (x : B.Quorum C (.burn v)) (y : B.Agreed C u) (s : Shares v.list u.list) : u = v := by
    obtain ⟨i, m, z⟩ := hs.member ok x b.2.2.1.card
    exact hs.opened_numbered ok x a.1 (hs.once i _ _ (.inr ⟨v, z, rfl⟩) (hs.touched (y i m)) s).symm y b.1 b.2.1
  rcases a.2.2.2 with x | x <;> rcases b.2.2.2 with y | y
  · obtain ⟨i, m, m'⟩ := honest_common (A := v.list.signers) (G := u.list.signers) ok.few (by have := ok.ok.base.overlap; have := a.2.2.1.card; have := b.2.2.1.card; omega)
    have := hs.same_second (y i m') (x i m) (hs.once i _ _ (hs.touched (y i m')) (hs.touched (x i m)) s.symm) b.2.1 a.2.1
    rwa [View.second_eq a.1, View.second_eq b.1] at this
  · exact (mixed b a y x s.symm).symm
  · exact mixed a b x y s
  · exact hs.one_burn ok x y s
theorem firm_numbered {n r y} (a : B.records n = some r) (b : r.numbered = some (v, y)) : Firm C B v :=
  have F := h.sound.records n r a; let ⟨x₁, x₂, x₃, _, x₅⟩ := F.numbered _ b; ⟨x₃, x₅, x₁ ▸ F.sized, .inl x₂⟩
theorem firm_burn (q : B.Quorum C (.burn v)) : Firm C B v.second := by
  by_cases w : v.poly = none
  · rw [View.second_eq w]; exact ⟨w, (h.sound.quorum_sized ok q).2, (h.sound.quorum_sized ok q).1, .inr q⟩
  · obtain ⟨r, y, a, -, b, -⟩ := h.sound.live_of_quorum ok q w; exact h.firm_numbered ok a b
theorem firm_unlock (e : .unlock v ∈ B.votes j) : Firm C B v.second := let ⟨_, _, a, _, b, _⟩ := h.sound.live_of_unlock ok e; h.firm_numbered ok a b
omit ok in
theorem firm_agreed (e : v ∈ B.called j) (t : v.toss ≠ none) (a : B.Agreed C v) : Firm C B v.second :=
  ⟨rfl, t, h.sound.sized j v.list (h.sound.touched e), .inl fun i m => (h.sound.views i v (a i m)).2.2.2⟩
theorem pass_burn {R} (q : B.Quorum C (.pass v R)) : B.Quorum C (.burn v) ∧ v.poly ≠ none := let ⟨i, e⟩ := h.sound.voter ok q; h.sound.told i v (h.sound.passes i v R e).1
/-- A view of step 3 that is complete or has a quorum. -/
def Third (C : Finset p.Party) (B : Book W) (v : View W) : Prop := v.poly ≠ none ∧ ((∃ j, v ∈ B.called j) ∧ B.Agreed C v ∨ B.Quorum C (.burn v))
theorem third_open (a : Third C B v) : ¬ B.Quorum C (.burn v.second) := fun q => a.2.elim (fun z => h.sound.no_release ok q rfl (u := v) rfl a.1 z.2)
  fun z => a.1 (congrArg View.poly (h.sound.one_burn ok z q (.refl _))).symm
/-- Such a view is true. -/
theorem third_true (a : Third C B v) : ∃ r y c P, B.records v.list.coin = some r ∧ r.list = v.list ∧ r.numbered = some (v.second, y) ∧ r.live ∧
    v.toss = some (V.base.coins v.list.coin) ∧ v.chal = some c ∧ v.poly = some P ∧ V.value key v.attempt v.kit c = y ∧ v.number = W.tr y ∧ P.natDegree ≤ p.f ∧
    ∀ j, P.eval (W.pts.x j) = W.pts.fill W.slot C' y 0 j := by
  obtain ⟨w, t, ag⟩ := h.used; have hs := h.sound
  obtain ⟨r, y, x₁, x₂, x₃, x₄, x₅⟩ : ∃ r y, B.records v.list.coin = some r ∧ r.list = v.list ∧ r.numbered = some (v.second, y) ∧ r.live ∧ v.toss = some r.toss :=
    a.2.elim (fun ⟨⟨i, e⟩, _⟩ => hs.live_of ok e a.1 fun z => h.third_open ok a (hs.opened _ z).1) (hs.live_of_quorum ok · a.1)
  obtain ⟨c, d, y₁, y₂, -⟩ := (t.records _ r x₁).numbered _ x₃
  replace y₂ : w.values v.kit = some (v.attempt, c, y, d) := y₂
  have val : V.value key v.attempt v.kit c = y := ag.values _ _ y₂
  obtain ⟨P, hP⟩ := Option.ne_none_iff_exists'.1 a.1
  obtain ⟨G, big, pt⟩ : ∃ G : Finset p.Party, p.f < #G ∧ ∀ i ∈ G, Pointed C' w i v := by
    have := ok.few; have := ok.ok.quorum
    rcases a.2 with ⟨-, z⟩ | ⟨G, z, z'⟩
    · exact ⟨v.list.signers \ C, by have := le_card_sdiff C v.list.signers; have := (x₂ ▸ (hs.records _ r x₁).sized).card; omega, fun i m => (t.called i v (z i m)).2⟩
    · exact ⟨G \ C, by have := le_card_sdiff C G; omega, fun i m => t.votes i _ (z' i m)⟩
  obtain ⟨i, m⟩ := card_pos.1 (Nat.zero_lt_of_lt big)
  have := true_of_points W.pts ok.ok.slot.1 ok.card big (pt i m P hP).1 (v := y) fun j m => by obtain ⟨-, z, e₁, e₂⟩ := pt j m P hP; cases y₂.symm.trans e₁; exact e₂
  exact ⟨r, y, c, P, x₁, x₂, x₃, x₄, x₅.trans (congrArg some (ag.coins _ _ (t.records _ r x₁).coin).symm), y₁, hP, val,
    by rw [View.number, hP, Option.getD_some, this.1], (pt i m P hP).1, this.2⟩
theorem third_one (a : Third C B v) (b : Third C B u) (e : u.list = v.list) : u = v := by
  obtain ⟨r, y, c, P, x₁, -, x₃, -, -, -, x₇, -, -, x₉, x⟩ := h.third_true ok a
  obtain ⟨r', y', c', P', z₁, -, z₃, -, -, -, z₇, -, -, z₉, z⟩ := h.third_true ok b
  rw [e, x₁] at z₁; cases z₁
  obtain ⟨s, rfl⟩ := Prod.mk.inj (Option.some.inj (x₃.symm.trans z₃))
  obtain rfl : P = P' := eq_of_points W.pts univ x₉ z₉ (by have := ok.ok.quorum; simp only [card_univ, Fintype.card_fin]; omega) fun j _ => (x j).trans (z j).symm
  cases v; cases u; cases x₇; cases z₇; cases s; rfl
/-- The verdict that a record holds is the true bit. -/
theorem passed_true {n r y c b} (a : B.records n = some r) (x : r.numbered = some (v, y)) (hc : v.chal = some c) (e : r.passed = some b) :
    (b = true ↔ V.Bit v.kit (W.tr y)) := by
  obtain ⟨w, t, ag⟩ := h.used; have F := h.sound.records n r a
  obtain ⟨z, z₁, rfl⟩ := (t.records n r a).passed b e
  rw [← (F.numbered _ x).1] at z₁
  rw [ag.verdicts _ z _ _ _ z₁ (t.live h.sound ok a x (F.passed (by simp [e])) hc), Vault.Bit, passes_cell, ← judge_ne, Option.isSome_iff_ne_none]
end Core
open Core (Third Firm)

def Known (N : Names W) (v : View W) : Prop := N.later (v.attempt, v.kit, v.chal) ≠ none
def Asked (B : Book W) (l : Listing p) : Prop := ∃ r, B.records l.coin = some r ∧ r.list = l ∧ r.passed ≠ none
variable (C C' g key) in
structure Good (s : State W) : Prop extends Core C C' g key s.book s.vault where
  items : ∀ j y, s.book.mark j y ≠ none → s.names.item y ≠ none
  later : ∀ j v, v ∈ s.book.called j ∧ v.toss ≠ none ∨ .burn v ∈ s.book.votes j → Known s.names v
  told : ∀ j, ∀ v ∈ s.book.told j, Asked s.book v.list
  agreed : ∀ j, ∀ v ∈ s.book.called j, v.poly ≠ none → s.book.Agreed C v → Asked s.book v.list
  asked : ∀ n r, s.book.records n = some r → r.passed ≠ none → ∃ v, v.list = r.list ∧ Third C s.book v
theorem Good.first : Good C C' g key ({} : State W) :=
  ⟨⟨.first', by constructor <;> simp, ⟨{}, ⟨.first, nofun, rfl, rfl, rfl, fun _ => rfl, nofun, nofun, nofun, ⟨nofun, by simp [Showed]⟩, nofun, nofun, nofun⟩, .first⟩, fun _ _ _ => rfl⟩,
    by simp, by simp, by simp, by simp, by simp⟩
/-- Names only grow. -/
structure More (N N' : Names W) : Prop where (item : ∀ y x, N.item y = some x → N'.item y = some x) (later : ∀ z x, N.later z = some x → N'.later z = some x)
theorem More.refl {N : Names W} : More N N := ⟨fun _ _ => id, fun _ _ => id⟩
theorem first_counts {X Y : Type} [DecidableEq X] {f : X → Option Y} {x x' y y'} (e : f x' = some y') : update f x (some ((f x).getD y)) x' = some y' :=
  Used.keep (fun z w => by rw [show f x = some z from w]; rfl) e
theorem more_name (N : Names W) (v y) : More N (N.name v y) := ⟨fun _ _ => id, fun _ _ => first_counts⟩
theorem more_named (N : Names W) (v y) : More N (named N v y) := ⟨fun _ _ => first_counts, fun _ _ => id⟩
theorem More.of {N N' : Names W} (h : More N N') {y} (e : N.item y ≠ none) : N'.of y = N.of y := by
  obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 e; rw [Names.of, Names.of, h.item y x e, e]
theorem More.at {N N' : Names W} (h : More N N') {v} (e : Known N v) : N'.at v = N.at v := by
  obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 e; rw [Names.at, Names.at, h.later _ x e, e]
theorem More.known {N N' : Names W} (h : More N N') {v} (e : Known N v) : Known N' v := some_up h.later e
theorem known_name (N : Names W) (v y) : Known (N.name v y) v := by simp [Known, Names.name]
theorem Third.up {v} (a : Third C B v) (q : Grows B B') : Third C B' v := a.imp_right (.imp (fun z => ⟨z.1.imp fun i => (q.called i ·), z.2.up q⟩) (·.up q))
theorem Asked.up {l} (a : Asked B l) (hs : B.Sound C) (ok : Bounded W C C') (q : Next C B B') : Asked B' l :=
  let ⟨_, a, b, c⟩ := a; let ⟨r', x, le⟩ := hs.records_up ok q a; ⟨r', x, le.list.trans b, some_up (f := fun _ : Unit => _) (g := fun _ => r'.passed) (fun _ => le.passed) (x := ()) c⟩
/-- The invariant after a move, from what is new. -/
theorem Good.next {s s' : State W} (h : Good C C' g key s) (ok : Bounded W C C') (q : Next C s.book s'.book) (c : Core C C' g key s'.book s'.vault) (m : More s.names s'.names)
    (items : ∀ j y, s'.book.mark j y ≠ none → s.book.mark j y ≠ none ∨ s'.names.item y ≠ none)
    (later : ∀ j v, v ∈ s'.book.called j ∧ v.toss ≠ none ∨ .burn v ∈ s'.book.votes j → (v ∈ s.book.called j ∧ v.toss ≠ none ∨ .burn v ∈ s.book.votes j) ∨ Known s'.names v)
    (told : s'.book.told = s.book.told) (agreed : ∀ j, ∀ v ∈ s'.book.called j, v.poly ≠ none → s'.book.Agreed C v → v ∈ s.book.called j ∧ s.book.Agreed C v)
    (asked : ∀ n r, s'.book.records n = some r → r.passed ≠ none → ∃ r', s.book.records n = some r' ∧ r'.list = r.list ∧ r'.passed ≠ none) : Good C C' g key s' :=
  ⟨c, fun j y e => (items j y e).elim (fun z => some_up m.item (h.items j y z)) id, fun j v e => (later j v e).elim (fun z => m.known (h.later j v z)) id,
    fun j v e => (h.told j v (told ▸ e)).up h.sound ok q, fun j v e a b => let ⟨x, y⟩ := agreed j v e a b; (h.agreed j v x a y).up h.sound ok q,
    fun n r e a => let ⟨r', x, y, z⟩ := asked n r e a; let ⟨v, b, c⟩ := h.asked n r' x z; ⟨v, b.trans y, Third.up c q.grows⟩⟩

end LargeRobust.Wire.Ends

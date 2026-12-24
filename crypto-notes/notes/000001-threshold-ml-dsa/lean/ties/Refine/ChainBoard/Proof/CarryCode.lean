import Refine.ChainBoard.Spec.Runs

/-! # Facts on blocks that pass: what their entries leave unchanged -/

namespace Refine.ChainBoard.Proof.Code
open Finset Spec Spec.Session
open Consensus.Receipts (Stage)

variable {s t s' : Session} {h w : ℕ} {e : Entry} {l : List Entry}

theorem name_keeps {r c p} (hn : s.name r c p = some t) : t.rules = s.rules ∧ t.round = s.round := by
  unfold Session.name at hn
  split at hn
  · obtain ⟨z, -, hz⟩ := Option.bind_eq_some_iff.1 hn
    split at hz
    · cases hz
      exact ⟨rfl, rfl⟩
    · cases hz
  · split at hn
    · cases hn
      exact ⟨rfl, rfl⟩
    · cases hn

theorem admits_of_apply (ha : s.apply h e = some t) : s.Admits e ∧ s.put h e = some t := by
  unfold Session.apply at ha
  split at ha
  · exact ⟨‹_ ∧ _›.1, ha⟩
  · cases ha

/-- The parts of a session that no receipt or show changes. -/
structure Kept (a b : Session) : Prop where
  round : b.round = a.round
  stage : b.stage = a.stage
  part : b.participants = a.participants
  posts : ∀ i, (b.posts i).map (·.post) = (a.posts i).map (·.post)
  shown : a.stage = .bundles → ∀ i, (b.posts i).map (·.shown) = (a.posts i).map (·.shown)

theorem apply_step (ha : s.apply h e = some t) : t.rules = s.rules ∧
    (e.place.isSome → t.round = s.round ∧ t.stage = s.stage ∧ (s.stage ≠ .posts → Kept s t)) ∧
    (e.place = none → t.round = succ s.round ∧ t.stage = .posts) := by
  obtain ⟨hm, hp⟩ := admits_of_apply ha
  cases e with
  | post r j p sig =>
    cases hp
    have := (hm.1 _ rfl).2.1
    exact ⟨rfl, fun _ => ⟨rfl, rfl, fun x => absurd this.symm x⟩, fun x => by cases x⟩
  | heads r j H P sig =>
    cases hp
    have hs : Stage.heads = s.stage := (hm.1 _ rfl).2.1
    refine ⟨rfl, fun _ => ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl, fun i => ?_, fun x => ?_⟩⟩, fun x => by cases x⟩
    · simp only [Option.map_map]
      rfl
    · rw [x] at hs
      cases hs
  | shows r j size d sig =>
    cases hp
    have hs : Stage.shows = s.stage := (hm.1 _ rfl).2.1
    refine ⟨rfl, fun _ => ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl, fun i => ?_, fun x => ?_⟩⟩, fun x => by cases x⟩
    · by_cases hi : i = j
      · subst hi
        simp only [Function.update_self, Option.map_map]
        rfl
      · simp only [Function.update_of_ne hi]
    · rw [x] at hs
      cases hs
  | bundles r j B sig =>
    cases hp
    refine ⟨rfl, fun _ => ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl, fun i => ?_, fun _ i => ?_⟩⟩, fun x => by cases x⟩ <;>
    · simp only [Option.map_map]
      rfl
  | root r c p =>
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hp
    obtain ⟨h1, h2⟩ := name_keeps hu
    exact ⟨h1, fun x => by simp [Entry.place] at x, fun _ => ⟨by rw [← h2]; rfl, rfl⟩⟩

theorem fold_cons (hf : (e :: l).foldlM (fun s e => Session.apply s h e) s = some s') :
    ∃ t, s.apply h e = some t ∧ l.foldlM (fun s e => Session.apply s h e) t = some s' := by
  rw [List.foldlM_cons] at hf
  exact Option.bind_eq_some_iff.1 hf

theorem fold_rules (hf : l.foldlM (fun s e => Session.apply s h e) s = some s') : s'.rules = s.rules := by
  induction l generalizing s with
  | nil => cases hf; rfl
  | cons e l ih =>
    obtain ⟨t, h1, h2⟩ := fold_cons hf
    exact (ih h2).trans (apply_step h1).1

/-- Below the cap rounds rise, and a root raises them. -/
theorem fold_round (hf : l.foldlM (fun s e => Session.apply s h e) s = some s') (hc : s'.round < 65535) :
    s.round ≤ s'.round ∧ ((∃ e ∈ l, e.place = none) → s.round < s'.round) := by
  induction l generalizing s with
  | nil => cases hf; simp
  | cons e l ih =>
    obtain ⟨t, h1, h2⟩ := fold_cons hf
    have h3 := ih h2
    have h4 := (apply_step h1).2
    cases hp : e.place with
    | none =>
      have := (h4.2 hp).1
      unfold succ at this
      omega
    | some x =>
      have := (h4.1 (by simp [hp])).1
      refine ⟨by omega, fun ⟨e', he, hn⟩ => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · simp [hp] at hn
      · have := h3.2 ⟨e', he, hn⟩
        omega

/-- An entry of a block follows the last root, or its round has ended with the block. -/
theorem after_roots (hf : l.foldlM (fun s e => Session.apply s h e) s = some s') (hc : s'.round < 65535)
    (he : e ∈ l) {x : ℕ × Stage × ℕ} (hx : e.place = some x) :
    e ∈ l.rtakeWhile (·.place.isSome) ∨ x.1 < s'.round := by
  induction l generalizing s with
  | nil => cases he
  | cons a l ih =>
    obtain ⟨t, h1, h2⟩ := fold_cons hf
    by_cases hall : ∀ y ∈ a :: l, y.place.isSome
    · left
      rwa [List.rtakeWhile_eq_self_iff.2 hall]
    have hsame : (a :: l).rtakeWhile (·.place.isSome) = l.rtakeWhile (·.place.isSome) := by
      simp only [List.rtakeWhile, List.reverse_cons, List.takeWhile_append]
      split
      · rename_i hl
        have hl' : ∀ y ∈ l, y.place.isSome := by
          have := List.takeWhile_eq_self_iff.1 ((List.takeWhile_prefix _).eq_of_length hl)
          simpa using this
        have ha : ¬ a.place.isSome := fun x => hall (by simpa [x] using hl')
        have : l.reverse.takeWhile (·.place.isSome) = l.reverse := (List.takeWhile_prefix _).eq_of_length hl
        simp [this, ha]
      · rfl
    rw [hsame]
    rcases List.mem_cons.1 he with rfl | he
    · right
      have hr : x.1 = s.round := ((admits_of_apply h1).1.1 x hx).1
      have ht := ((apply_step h1).2.1 (by simp [hx])).1
      have : ∃ y ∈ l, y.place = none := by
        by_contra hn
        push Not at hn
        refine hall fun y hy => ?_
        rcases List.mem_cons.1 hy with rfl | hy
        · simp [hx]
        · exact Option.isSome_iff_ne_none.2 (hn y hy)
      have := (fold_round h2 hc).2 this
      omega
    · exact ih h2 he

theorem mem_those {p : Place → Prop} {j : ℕ} : j ∈ s.those p ↔ j ∈ Icc 1 s.rules.n ∧ ∃ a ∈ s.posts j, p a := by
  unfold those
  exact @mem_filter _ _ (_) _ _

theorem those_post (hr : t.rules = s.rules) (hp : ∀ i, (t.posts i).map (·.post) = (s.posts i).map (·.post))
    (p : Post → Prop) : t.those (fun a => p a.post) = s.those fun a => p a.post := by
  ext i
  rw [mem_those, mem_those, hr]
  have := hp i
  cases h1 : t.posts i <;> cases h2 : s.posts i <;> simp_all

theorem those_shown (hr : t.rules = s.rules) (hp : ∀ i, (t.posts i).map (·.shown) = (s.posts i).map (·.shown)) :
    t.shown = s.shown := by
  ext i
  unfold Session.shown
  rw [mem_those, mem_those, hr]
  have := hp i
  cases h1 : t.posts i <;> cases h2 : s.posts i <;> simp_all

/-- What an entry other than a post says of the session at the start of its block. -/
def Fits (s : Session) : Entry → Prop
  | .heads r j H P _ => r = s.round ∧ s.stage = .heads ∧ s.Listed j ∧ H ⊆ s.senders ∧ P ⊆ H ∩ s.bound
  | .bundles _ _ B _ => B ⊆ s.shown
  | _ => True

theorem fold_fits (hf : l.foldlM (fun s e => Session.apply s h e) t = some s') (hr : t.rules = s.rules)
    (hk : t.stage = .posts ∨ Kept s t) : ∀ e ∈ l, Fits s e := by
  induction l generalizing t with
  | nil => intro e he; cases he
  | cons a l ih =>
    obtain ⟨u, h1, h2⟩ := fold_cons hf
    have hm := (admits_of_apply h1).1
    obtain ⟨h3, h4, h5⟩ := apply_step h1
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · cases e with
      | heads r j H P sig =>
        obtain ⟨x1, x2, x3⟩ := hm.1 _ rfl
        have hs : Stage.heads = t.stage := x2
        have hk := hk.resolve_left (by rw [← hs]; decide)
        have e1 : t.senders = s.senders := those_post hr hk.posts fun _ => True
        have e2 : t.bound = s.bound := by
          unfold Session.bound
          rw [those_post hr hk.posts fun p => BoundStep p.step, hr]
        exact ⟨x1.trans hk.round, hk.stage ▸ hs.symm, ⟨x3.1, hr ▸ x3.2.1, hk.part ▸ x3.2.2⟩, e1 ▸ hm.2.2.2.1,
          e2 ▸ hm.2.2.2.2⟩
      | bundles r j B sig =>
        have hs : Stage.bundles = t.stage := (hm.1 _ rfl).2.1
        have hk := hk.resolve_left (by rw [← hs]; decide)
        show B ⊆ s.shown
        exact those_shown hr (hk.shown (hk.stage ▸ hs.symm)) ▸ hm.2.2.2
      | _ => trivial
    · refine ih h2 (h3.trans hr) ?_ e he
      cases hp : a.place with
      | none => exact .inl (h5 hp).2
      | some x =>
        obtain ⟨y1, y2, y3⟩ := h4 (by simp [hp])
        by_cases hs : t.stage = .posts
        · exact .inl (y2.trans hs)
        · have hk := hk.resolve_left hs
          have hu := y3 hs
          exact .inr ⟨hu.round.trans hk.round, hu.stage.trans hk.stage, hu.part.trans hk.part,
            fun i => (hu.posts i).trans (hk.posts i),
            fun x i => (hu.shown (hk.stage.trans x) i).trans (hk.shown x i)⟩

theorem advance_keeps (s : Session) (w h : ℕ) : (s.advance w h).rules = s.rules ∧
    ((s.advance w h).round = s.round ∨ (s.advance w h).round = succ s.round) := by
  unfold Session.advance
  (repeat' split) <;> first | exact ⟨rfl, .inl rfl⟩ | exact ⟨rfl, .inr rfl⟩

theorem block_parts (hb : s.block w h l = some t) :
    ∃ u, l.foldlM (fun s e => Session.apply s h e) { s with closed := none } = some u ∧ t = u.advance w h := by
  obtain ⟨u, h1, h2⟩ := Option.map_eq_some_iff.1 hb
  exact ⟨u, h1, h2.symm⟩

theorem block_rules (hb : s.block w h l = some t) : t.rules = s.rules := by
  obtain ⟨u, h1, rfl⟩ := block_parts hb
  exact (advance_keeps u w h).1.trans (fold_rules (s := { s with closed := none }) h1)

theorem block_fits (hb : s.block w h l = some t) : ∀ e ∈ l, Fits s e := by
  obtain ⟨u, h1, -⟩ := block_parts hb
  exact fold_fits (s := s) h1 rfl (.inr ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩)

theorem block_after (hb : s.block w h l = some t) (hc : t.round < 65535) (he : e ∈ l) {x : ℕ × Stage × ℕ}
    (hx : e.place = some x) : e ∈ l.rtakeWhile (·.place.isSome) ∨ x.1 < t.round := by
  obtain ⟨u, h1, rfl⟩ := block_parts hb
  have := (advance_keeps u w h).2
  unfold succ at this
  exact (after_roots h1 (by omega) he hx).imp_right fun _ => by omega

/-- An entry other than a post bears the round and stage at the start of its block. -/
theorem fold_start (hf : l.foldlM (fun s e => Session.apply s h e) t = some s')
    (hk : t.stage = .posts ∨ t.round = s.round ∧ t.stage = s.stage) (he : e ∈ l) {x : ℕ × Stage × ℕ}
    (hx : e.place = some x) (hs : x.2.1 ≠ .posts) : x.1 = s.round ∧ x.2.1 = s.stage := by
  induction l generalizing t with
  | nil => cases he
  | cons a l ih =>
    obtain ⟨u, h1, h2⟩ := fold_cons hf
    obtain ⟨-, h4, h5⟩ := apply_step h1
    rcases List.mem_cons.1 he with rfl | he
    · obtain ⟨x1, x2, -⟩ := (admits_of_apply h1).1.1 x hx
      have hk := hk.resolve_left (x2 ▸ hs)
      exact ⟨x1.trans hk.1, x2.trans hk.2⟩
    · refine ih h2 ?_ he
      cases hp : a.place with
      | none => exact .inl (h5 hp).2
      | some y =>
        obtain ⟨y1, y2, -⟩ := h4 (by simp [hp])
        exact hk.imp y2.trans fun z => ⟨y1.trans z.1, y2.trans z.2⟩

theorem block_start (hb : s.block w h l = some t) (he : e ∈ l) {x : ℕ × Stage × ℕ} (hx : e.place = some x)
    (hs : x.2.1 ≠ .posts) : x.1 = s.round ∧ x.2.1 = s.stage := by
  obtain ⟨u, h1, -⟩ := block_parts hb
  exact fold_start (s := s) h1 (.inr ⟨rfl, rfl⟩) he hx hs

/-- Party j has its post on the board of round r, or that round has ended. -/
def Posted (r j : ℕ) (s : Session) : Prop := r < s.round ∨ s.round = r ∧ s.stage = .posts ∧ (s.posts j).isSome

theorem fold_posted {r j : ℕ} (hf : l.foldlM (fun s e => Session.apply s h e) s = some s') (hc : s'.round < 65535)
    (hp : Posted r j s) : Posted r j s' := by
  induction l generalizing s with
  | nil => cases hf; exact hp
  | cons a l ih =>
    obtain ⟨u, h1, h2⟩ := fold_cons hf
    refine ih h2 ?_
    have h3 := (fold_round h2 hc).1
    obtain ⟨-, h4, h5⟩ := apply_step h1
    cases hx : a.place with
    | none =>
      have := (h5 hx).1
      unfold succ at this
      exact .inl (by rcases hp with hp | hp <;> omega)
    | some x =>
      obtain ⟨y1, y2, -⟩ := h4 (by simp [hx])
      refine hp.imp (y1 ▸ id) fun ⟨z1, z2, z3⟩ => ⟨y1.trans z1, y2.trans z2, ?_⟩
      obtain ⟨hm, hput⟩ := admits_of_apply h1
      have hst := ((hm.1 x hx).2.1).trans z2
      cases a <;> cases hx <;> cases hst
      cases hput
      rename_i i _ _
      by_cases hi : j = i
      · subst hi
        simp
      · simpa only [Function.update_of_ne hi] using z3

theorem block_posted {r j : ℕ} (hb : s.block w h l = some t) (hc : t.round < 65535) (he : e ∈ l)
    (hx : e.place = some (r, .posts, j)) : r < t.round ∨ t.round = r ∧ (t.posts j).isSome := by
  obtain ⟨u, h1, rfl⟩ := block_parts hb
  have hk := (advance_keeps u w h).2
  unfold succ at hk
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem he
  rw [List.foldlM_append] at h1
  obtain ⟨a, -, h2⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨b, h3, h4⟩ := fold_cons h2
  have hp : Posted r j b := by
    obtain ⟨hm, hput⟩ := admits_of_apply h3
    obtain ⟨x1, x2, -⟩ := hm.1 _ hx
    cases e <;> cases hx
    cases hput
    exact .inr ⟨x1.symm, x2.symm, by simp⟩
  rcases fold_posted h4 (by omega) hp with z | ⟨z1, z2, z3⟩
  · exact .inl (by omega)
  · right
    unfold Session.advance
    rw [z2]
    split
    · exact ⟨z1, z3⟩
    · exact ⟨z1, z3⟩

theorem run_rules {R w h₀ E es} {s : ℕ → Session} (r : Run R w h₀ E es s) : ∀ k ≤ E, (s k).rules = R := by
  intro k
  induction k with
  | zero => intro _; rw [r.opens]; rfl
  | succ k ih => intro hk; exact (block_rules (r.passes k hk)).trans (ih (by omega))

end Refine.ChainBoard.Proof.Code

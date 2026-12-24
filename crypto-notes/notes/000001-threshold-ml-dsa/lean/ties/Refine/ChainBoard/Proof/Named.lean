import Refine.ChainBoard.Proof.Carry
import Refine.ChainBoard.Proof.Sizes

/-! # The windows of the table, named roots and their signers -/

namespace Refine.ChainBoard.Proof
open Spec Finset Classical

namespace Named
variable {R : Rules} {S S' : Entry → Prop} {s s' : Session} {w h : ℕ} {e : Entry} {l : List Entry}

/-- Each named root stood among the entries S and passed its test. -/
def Why (R : Rules) (S : Entry → Prop) (x : Roots) : Prop :=
  (∀ r ∈ x.table, ∃ c p, S (.root r c p) ∧ R.TableSigned r p ∧ ∃ z ∈ R.tableSize r c, x.size = z % 2 ^ 32) ∧
    ∀ q ∈ x.keys, ∃ r ∈ x.table, ∃ p, S (.root q [] p) ∧ R.KeysSigned r q p
/-- Named roots stay. -/
def Stay (x y : Roots) : Prop := (∀ r ∈ x.table, y.table = some r) ∧ ∀ q ∈ x.keys, y.keys = some q
/-- Before the table is named, bound posts stand in round 2 alone. -/
def Early (s : Session) : Prop :=
  s.roots.table = none → ∀ j, ∀ a ∈ s.posts j, BoundStep a.post.step → s.round = 2

theorem Why.mono {x} (h : Why R S x) (k : ∀ e, S e → S' e) : Why R S' x :=
  ⟨fun r hr => let ⟨c, p, a, b⟩ := h.1 r hr; ⟨c, p, k _ a, b⟩,
    fun q hq => let ⟨r, hr, p, a, b⟩ := h.2 q hq; ⟨r, hr, p, k _ a, b⟩⟩

theorem Stay.trans {x y z} (a : Stay x y) (b : Stay y z) : Stay x z :=
  ⟨fun r h => b.1 r (a.1 r h), fun q h => b.2 q (a.2 q h)⟩

theorem apply_roots (ha : s.apply h e = some s') (hr : s.rules = R) (he : S e) (hw : Why R S s.roots) :
    Why R S s'.roots ∧ Stay s.roots s'.roots := by
  cases hp : e.place with
  | some x =>
    obtain ⟨_, _, _, rfl⟩ := apply_placed ha (by simp [hp])
    exact ⟨hw, fun _ k => k, fun _ k => k⟩
  | none =>
    obtain ⟨had, -, hput⟩ := apply_some ha
    have hk : s.roots.keys = none := by
      by_contra c
      exact had.2.1 (.inl (Option.isSome_iff_ne_none.2 c))
    cases e <;> simp only [Entry.place, reduceCtorEq] at hp
    rename_i r c p
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hput
    unfold Session.name at hu
    rw [hr] at hu
    split at hu
    · rename_i ht
      obtain ⟨z, hz, hu⟩ := Option.bind_eq_some_iff.1 hu
      split_ifs at hu with g
      cases hu
      refine ⟨⟨?_, fun q k => ?_⟩, fun _ k => ?_, fun _ k => k⟩
      · rintro _ ⟨⟩
        exact ⟨c, p, he, g, z, hz, rfl⟩
      · exact absurd (hk.symm.trans k) (by simp)
      · exact absurd (ht.symm.trans k) (by simp)
    · rename_i t ht
      split_ifs at hu with g
      cases hu
      refine ⟨⟨hw.1, ?_⟩, fun _ k => k, fun _ k => absurd (hk.symm.trans k) (by simp)⟩
      rintro _ ⟨⟩
      exact ⟨t, ht, p, g.1 ▸ he, g.2⟩

theorem applyAll_roots (ha : applyAll h s l = some s') (hr : s.rules = R) (he : ∀ e ∈ l, S e) (hw : Why R S s.roots) :
    Why R S s'.roots ∧ Stay s.roots s'.roots := by
  induction l generalizing s with
  | nil => cases ha; exact ⟨hw, fun _ k => k, fun _ k => k⟩
  | cons e l ih =>
    obtain ⟨u, hu, hl⟩ := applyAll_cons.1 ha
    obtain ⟨a, b⟩ := apply_roots hu hr (he e List.mem_cons_self) hw
    obtain ⟨c, d⟩ := ih hl ((apply_keeps hu).1.trans hr) (fun x k => he x (List.mem_cons_of_mem _ k)) a
    exact ⟨c, b.trans d⟩

theorem block_roots (hb : s.block w h l = some s') (hr : s.rules = R) (he : ∀ e ∈ l, S e) (hw : Why R S s.roots) :
    Why R S s'.roots ∧ Stay s.roots s'.roots := by
  obtain ⟨u, hu, rfl⟩ := block_some.1 hb
  rw [(advance_keeps u w h).2.1]
  exact applyAll_roots (s := { s with closed := none }) hu hr he hw

theorem early_post {r j p sig} (ht : s.roots.table = none) (ha : s.Admits (.post r j p sig)) :
    r ≤ 9 ∧ (BoundStep p.step → r = 2) := by
  have f := ha.2.2.2.1
  simp only [Session.Follows, ht, Option.isSome_none, Bool.false_eq_true, if_false] at f
  unfold BoundStep
  split_ifs at f <;> omega

theorem apply_early (ha : s.apply h e = some s') (hs : Early s) : Early s' := by
  obtain ⟨had, -, hp⟩ := apply_some ha
  cases e <;> simp only [Session.put, Option.some.injEq, Option.map_eq_some_iff] at hp
  · rename_i r j p sig
    subst hp
    intro ht i a hi b
    by_cases c : i = j
    · subst c
      simp only [Function.update_self, Option.mem_def, Option.some.injEq] at hi
      subst hi
      exact (had.1 _ rfl).1.symm.trans ((early_post (s := s) ht had).2 b)
    · simp only [Function.update_of_ne c] at hi
      exact hs ht i a hi b
  · subst hp
    intro ht i a hi b
    obtain ⟨a', k, rfl⟩ := Option.map_eq_some_iff.1 hi
    exact hs ht i a' k b
  · rename_i r j z d sig
    subst hp
    intro ht i a hi b
    by_cases c : i = j
    · subst c
      simp only [Function.update_self] at hi
      obtain ⟨a', k, rfl⟩ := Option.map_eq_some_iff.1 hi
      exact hs ht i a' k b
    · simp only [Function.update_of_ne c] at hi
      exact hs ht i a hi b
  · subst hp
    intro ht i a hi b
    obtain ⟨a', k, rfl⟩ := Option.map_eq_some_iff.1 hi
    exact hs ht i a' k b
  · obtain ⟨u, -, rfl⟩ := hp
    exact fun _ _ _ k => nomatch k

theorem advance_early (hs : Early s) : Early (s.advance w h) := by
  have st : Early s.standing := fun ht i a hi b => by
    simp only [Session.standing, among] at hi
    split at hi
    · exact hs ht i a hi b
    · cases hi
  unfold Session.advance
  split
  · split
    · exact hs
    · split
      · exact fun _ _ _ k => nomatch k
      · exact st
    · split
      · exact fun _ _ _ k => nomatch k
      · exact hs
    · exact fun _ _ _ k => nomatch k
  · exact hs

theorem block_early (hb : s.block w h l = some s') (hs : Early s) : Early s' := by
  obtain ⟨u, hu, rfl⟩ := block_some.1 hb
  refine advance_early ?_
  have h0 : Early { s with closed := none } := hs
  clear hb hs
  generalize { s with closed := none } = t at hu h0
  induction l generalizing t with
  | nil => cases hu; exact h0
  | cons e l ih =>
    obtain ⟨v, hv, hl⟩ := applyAll_cons.1 hu
    exact ih v hl (apply_early hv h0)

variable {h₀ E : ℕ} {es : ℕ → List Entry} {s : ℕ → Session}

theorem run_why (hr : Run R w h₀ E es s) {k : ℕ} (hk : k ≤ E) :
    Why R (fun e => ∃ g ∈ Icc 1 k, e ∈ es g) (s k).roots ∧ Early (s k) := by
  induction k with
  | zero => rw [hr.opens]; exact ⟨⟨nofun, nofun⟩, fun _ _ _ k => nomatch k⟩
  | succ k ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    have p := hr.passes k (by omega)
    refine ⟨(block_roots p (run_rules hr (by omega)) (fun e he => ⟨k + 1, by simp, he⟩) (a.mono ?_)).1, block_early p b⟩
    rintro e ⟨g, hg, he⟩
    exact ⟨g, Icc_subset_Icc_right (Nat.le_succ k) hg, he⟩

theorem run_stay (hr : Run R w h₀ E es s) {k m : ℕ} (hk : k ≤ m) (hm : m ≤ E) : Stay (s k).roots (s m).roots := by
  induction hk with
  | refl => exact ⟨fun _ x => x, fun _ x => x⟩
  | @step m hk ih =>
    refine (ih (by omega)).trans (block_roots (S := fun _ => True) (hr.passes m (by omega)) (run_rules hr (by omega))
      (fun _ _ => trivial) ((run_why hr (by omega)).1.mono fun _ _ => trivial)).2

end Named

theorem rooted : Rooted := by
  refine ⟨fun R w h₀ E es s hr k hk => ?_, fun b w h last opens r b' hb => ?_⟩
  · obtain ⟨⟨a, b⟩, -⟩ := Named.run_why hr hk
    obtain ⟨c, d⟩ := Named.run_stay hr hk le_rfl
    refine ⟨fun r h => ⟨c r h, ?_⟩, fun q h => ⟨d q h, ?_⟩⟩
    · obtain ⟨x, p, ⟨g, hg, he⟩, y⟩ := a r h
      exact ⟨g, hg, x, p, he, y⟩
    · obtain ⟨r, hr, p, ⟨g, hg, he⟩, y⟩ := b q h
      exact ⟨r, hr, g, hg, p, he, y⟩
  · rw [Option.mem_def, Board.step] at hb
    cases last
    · simp only [Bool.false_eq_true, if_false] at hb ⊢
      rw [if_pos (by by_contra n; rw [if_neg n] at hb; cases hb)] at hb
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hb
      rfl
    · simp only [if_true] at hb ⊢
      split_ifs at hb with g
      cases hb
      exact ⟨g.2, rfl⟩

theorem tableWindows : TableWindows := by
  refine ⟨fun s r j p sig ht ha => Named.early_post ht ha, ?_⟩
  intro R w h₀ E es s honest live m hr hw hf h1 ht hl hroot hE x hx
  have r1 : (s 0).round = 1 := by rw [hr.opens]; rfl
  have same : Ico (s 0).round ((s 0).round + m) = Icc 1 m := by rw [r1]; ext; simp; omega
  have two : (Icc 1 m).filter (BoundRound E s) ⊆ {2} := by
    intro y hy
    obtain ⟨hy, k, hk, rfl, hb⟩ := mem_filter.1 hy
    obtain ⟨⟨why, -⟩, early⟩ := Named.run_why hr hk
    have none' : (s k).roots.table = none := by
      by_contra c
      obtain ⟨r, c⟩ := Option.ne_none_iff_exists'.1 c
      obtain ⟨_, _, ⟨g, hg, he⟩, -⟩ := why r c
      obtain ⟨g1, g2⟩ := mem_Icc.1 hg
      obtain ⟨g, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
      have := hroot g (by omega) ⟨_, he, rfl⟩
      have := (run_mono hr (show g ≤ k by omega) hk).1
      have := (mem_Icc.1 hy).2
      omega
    obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.2 hb
    unfold Session.bound at hj
    split at hj
    swap
    · cases hj
    obtain ⟨-, a, ha, b⟩ := mem_filter.1 hj
    exact mem_singleton.2 (early none' j a ha b)
  have := windows R w h₀ E es s honest live 0 m 1 hr hw hf h1 ht (same ▸ hl)
    (fun k _ hk e => by have := hroot k hk e; omega) (same ▸ (card_le_card two).trans (by simp)) (by omega) x (same ▸ hx)
  simpa using this

theorem signers : Signers := by
  intro H st step root proof honest hs hr hf ⟨_, chain, signed⟩
  obtain ⟨h4, -, ef, et, -⟩ := hs
  set f : ℕ → ℕ := fun k => proof.getD (3310 * k) 0
  have rise : ((List.range st.t.val).map f).Pairwise (· < ·) := (List.isChain_iff_pairwise.1 chain).of_cons
  set T := ((List.range st.t.val).map f).toFinset
  have card : #T = st.t.val := by rw [List.toFinset_card_of_nodup (rise.imp Nat.ne_of_lt)]; simp
  have mem : ∀ j ∈ T, ∃ k < st.t.val, f k = j := fun j hj => by simpa [T] using hj
  have sub : T ⊆ Icc 1 st.n.val := fun j hj => by
    obtain ⟨k, hk, rfl⟩ := mem j hj
    have := signed k hk
    unfold Refine.Seed.Log.signedBy at this
    rw [hr] at this
    have m : f k ∈ List.range' 1 st.n.val := by
      by_contra c
      rw [List.idxOf?_eq_none_iff.2 c] at this
      cases this
    simp only [List.mem_range'_1] at m
    exact mem_Icc.2 (by omega)
  have few : #(T \ honest) ≤ st.f.val := (card_le_card (sdiff_subset_sdiff sub subset_rfl)).trans hf.2
  have split := card_sdiff_add_card_inter T honest
  refine ⟨T ∩ honest, inter_subset_right, by omega, fun j hj => ?_⟩
  obtain ⟨k, hk, rfl⟩ := mem j (mem_inter.1 hj).1
  exact ⟨_, (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix, signed k hk⟩

end Refine.ChainBoard.Proof

import Glaze.Falls.Proof.Joined

/-! # The ideal system reads no erased value -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Glaze.Falls.Joined

open Finset Polynomial Adaptive
open scoped Classical

variable {N : ℕ} {F Pair Digit Row Cover A B Γ : Type} [Field F] [AddCommGroup Γ] {s : Rows.Setting N F Pair Digit}
  [Fintype Digit] [Fintype Row] (S : A ⊕ B → Finset (Fin N))

/-- A send with no value. -/
def bare : ZeroSum.Act N (A ⊕ B) Γ → ZeroSum.Act N (A ⊕ B) Γ
  | .send i ℓ _ => .send i ℓ 0
  | a => a

/-- The same for acts on late pads. -/
def barePad : Pads.Act N A B Γ → Pads.Act N A B Γ
  | .pad a => .pad (bare a)
  | a => a

theorem fallen_bare (l : List (Pads.Act N A B Γ)) : Pads.fallen (l.map barePad) = Pads.fallen l := by
  induction l with
  | nil => rfl
  | cons a l ih => rcases a with _ | _ | _ <;> simp only [List.map_cons, barePad, bare, Pads.fallen, ih]

theorem opening_bare (l : List (Pads.Act N A B Γ)) : Pads.opening (l.map barePad) = Pads.opening l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext ℓ
    rcases a with _ | _ <;> simp only [List.map_cons, barePad, Pads.opening, ih, fallen_bare]

theorem taken_bare (l : List (Pads.Act N A B Γ)) (a : Pads.Act N A B Γ) :
    Pads.taken (l.map barePad) (barePad a) = (Pads.taken l a).map bare := by
  rcases a with _ | ⟨_, _ | ℓ, _⟩ | _
  · rfl
  · rfl
  · simp only [barePad, bare, Pads.taken, opening_bare]
    split_ifs <;> rfl
  · rfl

theorem padActs_bare (l : List (Pads.Act N A B Γ)) : Pads.padActs (l.map barePad) = (Pads.padActs l).map bare := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, Pads.padActs, Pads.padActs, taken_bare, ih, List.map_append, Option.toList_map]

theorem shown_bare (v : List (ZeroSum.Act N (A ⊕ B) Γ × Pads.Out N A B Γ)) : Pads.shown (v.map (Prod.map bare id)) = Pads.shown v := by
  induction v with
  | nil => rfl
  | cons e v ih =>
    funext j
    rcases e with ⟨_ | _, _ | _ | _⟩ <;> simp only [List.map_cons, Prod.map, bare, id, Pads.shown, ih]

theorem sent_bare (v : List (Pads.Act N A B Γ × Pads.Out N A B Γ)) : sent (v.map (Prod.map barePad id)) = sent v := by
  induction v with
  | nil => rfl
  | cons e v ih =>
    funext j ℓ
    rcases e with ⟨_ | _ | _, _ | _ | _⟩ <;> simp only [List.map_cons, Prod.map, barePad, bare, id, sent, ih]

theorem shownPads_bare (v : List (Pads.Act N A B Γ × Pads.Out N A B Γ)) :
    shownPads S (v.map (Prod.map barePad id)) = shownPads S v := by
  induction v with
  | nil => rfl
  | cons e v ih =>
    funext j
    rcases e with ⟨_ | _ | _, _ | _ | _⟩ <;> simp only [List.map_cons, Prod.map, barePad, bare, id, shownPads, ih]

theorem zero_blind (t : Pads.Tape N A B Γ) : ∀ x x' : List (ZeroSum.Act N (A ⊕ B) Γ), x.map bare = x'.map bare →
    ZeroSum.leaks S 0 x = ZeroSum.leaks S 0 x' →
    (replay (ZeroSum.ideal S 0) t x).map (Prod.map bare id) = (replay (ZeroSum.ideal S 0) t x').map (Prod.map bare id)
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | a :: x, a' :: x', h, h' => by
    obtain ⟨h1, h2⟩ := List.cons.inj h
    obtain ⟨h3, h4⟩ := List.cons.inj h'
    simp only [replay, List.map_cons, zero_blind t x x' h2 h4, Prod.map, id, h1, ZeroSum.ideal, h3, h4]

theorem pads_blind (t : Pads.Tape N A B Γ) : ∀ l l' : List (Pads.Act N A B Γ), l.map barePad = l'.map barePad →
    ZeroSum.leaks S 0 (Pads.padActs l) = ZeroSum.leaks S 0 (Pads.padActs l') →
    (replay (Pads.ideal S) t l).map (Prod.map barePad id) = (replay (Pads.ideal S) t l').map (Prod.map barePad id)
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | a :: l, a' :: l', h, h' => by
    obtain ⟨h1, h2⟩ := List.cons.inj h
    have tk : (Pads.taken l a).map bare = (Pads.taken l' a').map bare := by rw [← taken_bare, ← taken_bare, h1, h2]
    have op : Pads.opening l = Pads.opening l' := by rw [← opening_bare, h2, opening_bare]
    have pa : (Pads.padActs l).map bare = (Pads.padActs l').map bare := by rw [← padActs_bare, h2, padActs_bare]
    rcases e : Pads.taken l a with _ | z <;> rcases e' : Pads.taken l' a' with _ | z' <;> rw [e, e'] at tk
    · rw [Pads.padActs, Pads.padActs, e, e'] at h'
      simp only [replay, List.map_cons, pads_blind t l l' h2 h', Prod.map, id, h1]
      simp only [Pads.ideal, Pads.read, e, e']
    · cases tk
    · cases tk
    · rw [Pads.padActs, Pads.padActs, e, e'] at h'
      obtain ⟨h3, h4⟩ := List.cons.inj h'
      have h3 : ZeroSum.leak S 0 (Pads.padActs l) z = ZeroSum.leak S 0 (Pads.padActs l') z' := h3
      have h4 : ZeroSum.leaks S 0 (Pads.padActs l) = ZeroSum.leaks S 0 (Pads.padActs l') := h4
      have sh : Pads.shown (replay (ZeroSum.ideal S 0) t (Pads.padActs l)) =
          Pads.shown (replay (ZeroSum.ideal S 0) t (Pads.padActs l')) := by
        rw [← shown_bare, zero_blind S t _ _ pa h4, shown_bare]
      have out : ZeroSum.ideal S 0 (Pads.padActs l) z t = ZeroSum.ideal S 0 (Pads.padActs l') z' t := by
        simp only [ZeroSum.ideal, h3, h4]
      simp only [replay, List.map_cons, pads_blind t l l' h2 h4, Prod.map, id, h1]
      congr 2
      simp only [Pads.ideal, Pads.read, e, e', sh, out, op]
      generalize ZeroSum.ideal S 0 (Pads.padActs l') z' t = o
      rcases z with ⟨_, _ | _, _⟩ | _ <;> rcases z' with ⟨_, _ | _, _⟩ | _ <;> cases tk <;> cases o <;> rfl

/-- The erasure on acts of rows. -/
def blankRow (C : Finset (Fin N)) : Rows.Act s Row Cover → Rows.Act s Row Cover
  | .row p r f => .row p r (if s.prover p ∈ C then f else 0)
  | .cover p m σ => .cover p m (if s.prover p ∈ C then σ else 0)
  | .opens p m W L T => if s.prover p ∈ C then .opens p m W L T
      else .opens p m W 0 fun c => T c - s.ι (s.Δ p c) * L.1.eval (s.col c)
  | a => a

theorem toRow_blank (C : Finset (Fin N)) (π : Fin N → A ⊕ B → Γ) (a : Act s Row Cover A B Γ) :
    (a.blank C).toRow π = (a.toRow π).map (blankRow C) := by
  rcases a with (_ | _ | j) | p | ⟨p, r, g⟩ | ⟨p, m, σ⟩ | ⟨p, m, W, L, T, claim⟩ <;>
    simp only [Act.blank, Act.toRow, blankRow, Option.map_some, Option.map_none] <;> split_ifs <;> rfl

theorem toPad_blank (C : Finset (Fin N)) (a : Act s Row Cover A B Γ) : (a.blank C).toPad = a.toPad.map barePad := by
  rcases a with (_ | _ | j) | p | ⟨p, r, g⟩ | ⟨p, m, σ⟩ | ⟨p, m, W, L, T, claim⟩ <;>
    simp only [Act.blank, Act.toPad, barePad, bare, Option.map_some, Option.map_none]
  split_ifs <;> rfl

theorem claimed_blank (C : Finset (Fin N)) (v : List (Pads.Act N A B Γ × Pads.Out N A B Γ)) (a : Act s Row Cover A B Γ)
    (l : Rows.Leak s Row Cover) : claimed (v.map (Prod.map barePad id)) (a.blank C) l = claimed v a l := by
  rcases a with (_ | _ | j) | p | ⟨p, r, g⟩ | ⟨p, m, σ⟩ | ⟨p, m, W, L, T, claim⟩
  all_goals first | rfl | skip
  simp only [Act.blank]
  split_ifs <;> cases l <;> simp only [claimed, sent_bare]

/-- Two books have the same places filled, and the same entries on the pairs of provers in `C`. -/
structure Near (C : Finset (Fin N)) (b b' : Rows.Book s Row Cover) : Prop where
  fallen : b.fallen = b'.fallen
  rows : ∀ p r, b.rows p r = none ↔ b'.rows p r = none
  covers : ∀ p m, b.covers p m = none ↔ b'.covers p m = none
  opened : ∀ p m, b.opened p m = none ↔ b'.opened p m = none
  same : ∀ p, s.prover p ∈ C → b.rows p = b'.rows p ∧ b.covers p = b'.covers p ∧ b.opened p = b'.opened p

theorem Near.weights {C : Finset (Fin N)} {b b' : Rows.Book s Row Cover} (h : Near C b b') (p : Pair)
    (W : Row → degreeLT F s.k) : b.weights p W = b'.weights p W := by
  funext r
  simp only [Rows.Book.weights, h.rows]

theorem Near.takes {C : Finset (Fin N)} {b b' : Rows.Book s Row Cover} (h : Near C b b') (y : Rows.Act s Row Cover) :
    b.Takes y ↔ b'.Takes (blankRow C y) := by
  cases y <;> simp only [blankRow] <;> (try split_ifs) <;>
    simp only [Rows.Book.Takes, h.fallen, h.covers, h.opened, h.rows, ne_eq]

theorem put_none {α β γ : Type} {g g' : α → β → Option γ} (h : ∀ q x, g q x = none ↔ g' q x = none) (p : α) (r : β) (y y' : γ)
    (q : α) (x : β) : (if q = p ∧ x = r then some y else g q x) = none ↔ (if q = p ∧ x = r then some y' else g' q x) = none := by
  split_ifs
  exacts [by simp, h q x]

theorem near (C : Finset (Fin N)) (l : List (Rows.Act s Row Cover)) : Near C (Rows.book l) (Rows.book (l.map (blankRow C))) := by
  induction l with
  | nil => exact ⟨rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
  | cons y l ih =>
    obtain ⟨h, h'⟩ | ⟨h, h'⟩ := (iff_iff_and_or_not_and_not.1 (ih.takes y)).symm
    · rwa [List.map_cons, Rows.book_refused h, Rows.book_refused h']
    rw [List.map_cons]
    unfold Rows.book
    dsimp only
    rw [if_pos h, if_pos h']
    rcases y with p | ⟨p, r, f⟩ | ⟨p, m, σ⟩ | ⟨p, m, W, L, T⟩ | j
    · exact ih
    · refine ⟨ih.fallen, put_none ih.rows _ _ _ _, ih.covers, ih.opened, fun q hq => ⟨funext fun x => ?_, (ih.same q hq).2⟩⟩
      simp only [blankRow]
      split_ifs with e e'
      · rfl
      · exact absurd (e.1 ▸ hq) e'
      · rw [(ih.same q hq).1]
    · refine ⟨ih.fallen, ih.rows, put_none ih.covers _ _ _ _, ih.opened,
        fun q hq => ⟨(ih.same q hq).1, funext fun x => ?_, (ih.same q hq).2.2⟩⟩
      simp only [blankRow]
      split_ifs with e e'
      · rfl
      · exact absurd (e.1 ▸ hq) e'
      · rw [(ih.same q hq).2.1]
    · by_cases hp : s.prover p ∈ C <;> simp only [blankRow, hp, if_true, if_false] <;>
        refine ⟨ih.fallen, ih.rows, ih.covers, put_none ih.opened _ _ _ _,
          fun q hq => ⟨(ih.same q hq).1, (ih.same q hq).2.1, funext fun x => ?_⟩⟩ <;> dsimp only <;> split_ifs with e
      · rw [ih.weights]
      · rw [(ih.same q hq).2.2]
      · exact absurd (e.1 ▸ hq) hp
      · rw [(ih.same q hq).2.2]
    · exact ⟨congrArg (insert j) ih.fallen, ih.rows, ih.covers, ih.opened, ih.same⟩

theorem rows_blank (C : Finset (Fin N)) (π : Fin N → A ⊕ B → Γ) (as : List (Act s Row Cover A B Γ)) :
    (as.map (Act.blank C)).filterMap (Act.toRow π) = (as.filterMap (Act.toRow π)).map (blankRow C) := by
  rw [List.filterMap_map, List.map_filterMap]
  exact congrArg (List.filterMap · as) (funext (toRow_blank C π))

theorem pads_blank (C : Finset (Fin N)) (as : List (Act s Row Cover A B Γ)) :
    (as.map (Act.blank C)).filterMap Act.toPad = (as.filterMap Act.toPad).map barePad := by
  rw [List.filterMap_map, List.map_filterMap]
  exact congrArg (List.filterMap · as) (funext (toPad_blank C))

theorem leak_blank {C : Finset (Fin N)} (v : List (Pads.Act N A B Γ × Pads.Out N A B Γ)) (π : Fin N → A ⊕ B → Γ)
    (as : List (Act s Row Cover A B Γ)) (a : Act s Row Cover A B Γ) (h : Pads.fallen ((a :: as).filterMap Act.toPad) ⊆ C) :
    claimed v a (rowLeak π as a) = claimed v a (rowLeak π (as.map (Act.blank C)) (a.blank C)) := by
  have hn := near C (as.filterMap (Act.toRow π))
  rw [rowLeak, rowLeak, toRow_blank, rows_blank]
  have tk := hn.takes
  rcases a with (_ | _ | j) | p | ⟨p, r, g⟩ | ⟨p, m, σ⟩ | ⟨p, m, W, L, T, claim⟩
  · rfl
  · rfl
  all_goals
    simp only [Act.toRow, Option.map_some, Option.getD_some, Rows.leak]
    obtain ⟨h, h'⟩ | ⟨h, h'⟩ := (iff_iff_and_or_not_and_not.1 (tk _)).symm
    · rw [if_neg h, if_neg h']
    rw [if_pos h, if_pos h']
  · have hj : j ∈ C := by apply_assumption; exact mem_insert_self _ _
    simp only [claimed, blankRow, Rows.Book.of]
    congr 2 <;> funext p <;> split_ifs with e
    all_goals first | rfl | simp only [hn.same p (e ▸ hj)]
  · rfl
  · rfl
  · rfl
  · by_cases hp : s.prover p ∈ C <;> simp [claimed, blankRow, hp, hn.weights]

theorem fallen_tail (a : Act s Row Cover A B Γ) (as : List (Act s Row Cover A B Γ)) :
    Pads.fallen (as.filterMap Act.toPad) ⊆ Pads.fallen ((a :: as).filterMap Act.toPad) := by
  cases a
  exacts [Pads.fallen_mono _ _, Subset.refl _, Subset.refl _, Subset.refl _, Subset.refl _]

theorem blind (C : Finset (Fin N)) (t : Tape s Row Cover A B Γ) : ∀ as as' : List (Act s Row Cover A B Γ),
    Pads.fallen (as.filterMap Act.toPad) ⊆ C → as.map (Act.blank C) = as'.map (Act.blank C) →
    ZeroSum.leaks S 0 (Pads.padActs (as.filterMap Act.toPad)) = ZeroSum.leaks S 0 (Pads.padActs (as'.filterMap Act.toPad)) →
    idealLeaks S t.1 as = idealLeaks S t.1 as' ∧ (replay (ideal S) t as).map Prod.snd = (replay (ideal S) t as').map Prod.snd
  | [], [], _, _, _ => ⟨rfl, rfl⟩
  | [], _ :: _, _, h, _ => nomatch h
  | _ :: _, [], _, h, _ => nomatch h
  | a :: as, a' :: as', hC, h, h' => by
    obtain ⟨h1, h2⟩ := List.cons.inj h
    have hp : ((a :: as).filterMap Act.toPad).map barePad = ((a' :: as').filterMap Act.toPad).map barePad := by
      rw [← pads_blank C, ← pads_blank C, h]
    have hC' : Pads.fallen ((a' :: as').filterMap Act.toPad) ⊆ C := by rwa [← fallen_bare, ← hp, fallen_bare]
    have v := pads_blind S t.1 _ _ hp h'
    have lk : idealLeak S t.1 as a = idealLeak S t.1 as' a' := by
      simp only [idealLeak]
      rw [leak_blank _ _ as a hC, leak_blank _ _ as' a' hC', ← claimed_blank C, ← claimed_blank C _ a', ← shownPads_bare, v,
        shownPads_bare, h1, h2]
    have tp : a.toPad.map barePad = a'.toPad.map barePad := by rw [← toPad_blank C, h1, toPad_blank]
    have rest : ZeroSum.leaks S 0 (Pads.padActs (as.filterMap Act.toPad)) =
        ZeroSum.leaks S 0 (Pads.padActs (as'.filterMap Act.toPad)) ∧
        (a.toPad.map fun x => Pads.ideal S (as.filterMap Act.toPad) x t.1) =
          a'.toPad.map fun x => Pads.ideal S (as'.filterMap Act.toPad) x t.1 := by
      rcases e : a.toPad with _ | x <;> rcases e' : a'.toPad with _ | x' <;> rw [e, e'] at tp
      · rw [List.filterMap_cons_none e, List.filterMap_cons_none e'] at h'
        exact ⟨h', rfl⟩
      · cases tp
      · cases tp
      · rw [List.filterMap_cons_some e, List.filterMap_cons_some e'] at h' v hp
        refine ⟨?_, congrArg some (Prod.mk.inj (List.cons.inj v).1).2⟩
        have tk : (Pads.taken (as.filterMap Act.toPad) x).map bare = (Pads.taken (as'.filterMap Act.toPad) x').map bare := by
          rw [← taken_bare, ← taken_bare, (List.cons.inj hp).1, (List.cons.inj hp).2]
        rw [Pads.padActs, Pads.padActs] at h'
        rcases z : Pads.taken (as.filterMap Act.toPad) x with _ | _ <;>
          rcases z' : Pads.taken (as'.filterMap Act.toPad) x' with _ | _ <;> rw [z, z'] at tk h'
        · exact h'
        · cases tk
        · cases tk
        · exact (List.cons.inj h').2
    obtain ⟨i1, i2⟩ := blind C t as as' ((fallen_tail a as).trans hC) h2 rest.1
    refine ⟨by rw [idealLeaks, idealLeaks, lk, i1], ?_⟩
    simp only [replay, List.map_cons, i2, ideal, lk, i1, rest.2]

theorem blindClaim : BlindClaim := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ S as as' h h' t =>
  (blind S _ t as as' (Subset.refl _) h h').2

end Glaze.Falls.Joined

end

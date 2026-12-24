import Glaze.Falls.Statement.Joined
import Glaze.Falls.Proof.Pads
import Glaze.Falls.Proof.Rows

/-! # Pads and rows joined

For a fixed list of acts the edges move first, and then the leaves move by a map that may read the real edges. True claims
make the leaks of the ideal system those of the real values. -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Glaze.Falls.Joined

open Finset Polynomial Adaptive
open scoped Classical

variable {N : ℕ} {F Pair Digit Row Cover A B Γ : Type} [Field F] [AddCommGroup Γ] {s : Rows.Setting N F Pair Digit}
  [Fintype Digit] [Fintype Row] (S : A ⊕ B → Finset (Fin N))

/-- Two books differ at most in the rows of provers whose pads differ. -/
structure Like (π π' : Fin N → A ⊕ B → Γ) (b b' : Rows.Book s Row Cover) : Prop where
  fallen : b.fallen = b'.fallen
  covers : b.covers = b'.covers
  opened : b.opened = b'.opened
  unset : ∀ p r, b.rows p r = none ↔ b'.rows p r = none
  rows : ∀ p, π (s.prover p) = π' (s.prover p) → b.rows p = b'.rows p

theorem Like.weights {π π' : Fin N → A ⊕ B → Γ} {b b' : Rows.Book s Row Cover} (h : Like π π' b b') (p : Pair)
    (W : Row → degreeLT F s.k) : b.weights p W = b'.weights p W := by
  funext r
  simp only [Rows.Book.weights, h.unset]

theorem Like.takes {π π' : Fin N → A ⊕ B → Γ} {b b' : Rows.Book s Row Cover} (h : Like π π' b b') {a : Act s Row Cover A B Γ}
    {y y' : Rows.Act s Row Cover} (e : a.toRow π = some y) (e' : a.toRow π' = some y') : b.Takes y ↔ b'.Takes y' := by
  rcases a with (_ | _ | j) | p | ⟨p, r, g⟩ | ⟨p, m, σ⟩ | ⟨p, m, W, L, T, claim⟩ <;> cases e <;> cases e' <;>
    simp only [Rows.Book.Takes, h.fallen, h.covers, h.opened, h.unset]

theorem like (π π' : Fin N → A ⊕ B → Γ) (as : List (Act s Row Cover A B Γ)) :
    Like π π' (Rows.book (as.filterMap (Act.toRow π))) (Rows.book (as.filterMap (Act.toRow π'))) := by
  induction as with
  | nil => exact ⟨rfl, rfl, rfl, fun _ _ => Iff.rfl, fun _ _ => rfl⟩
  | cons a as ih =>
    have tk := @Like.takes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih a
    rcases a with (_ | _ | j) | p | ⟨p, r, g⟩ | ⟨p, m, σ⟩ | ⟨p, m, W, L, T, claim⟩
    · exact ih
    · exact ih
    all_goals
      have tk := tk rfl rfl
      simp only [List.filterMap_cons, Act.toRow, Rows.book]
      obtain ⟨h, h'⟩ | ⟨h, h'⟩ := (iff_iff_and_or_not_and_not.1 tk).symm
      · rw [if_neg h, if_neg h']; exact ih
      rw [if_pos h, if_pos h']
    · exact ⟨congrArg (insert j) ih.fallen, ih.covers, ih.opened, ih.unset, ih.rows⟩
    · exact ih
    · refine ⟨ih.fallen, ih.covers, ih.opened, fun q x => ?_, fun q hq => funext fun x => ?_⟩
      · dsimp only
        split_ifs
        · simp
        · exact ih.unset q x
      · dsimp only
        split_ifs with e
        · rw [← e.1, hq]
        · rw [ih.rows q hq]
    · exact ⟨ih.fallen, by simp only [ih.covers], ih.opened, ih.unset, ih.rows⟩
    · exact ⟨ih.fallen, ih.covers, by simp only [ih.weights, ih.opened], ih.unset, ih.rows⟩

theorem shownPads_real (t : Pads.Tape N A B Γ) (l : List (Pads.Act N A B Γ)) {j : Fin N} (h : j ∈ Pads.fallen l) :
    shownPads S (replay (Pads.real S) t l) j = fun ℓ => ZeroSum.pad S t ℓ j := by
  induction l with
  | nil => simp [Pads.fallen] at h
  | cons a l ih =>
    rcases a with _ | _ | i
    · simp only [replay, shownPads, ih h]
    · simp only [replay, shownPads, ih h]
    · simp only [Pads.fallen, mem_insert] at h
      simp only [replay, Pads.real, Pads.taken, ZeroSum.real, Pads.corrupt_eq]
      split_ifs with hi
      · simp only [shownPads]
        exact ih (h.elim (fun e => e ▸ hi) id)
      · simp only [shownPads]
        split_ifs with e
        · rw [e]; rfl
        · exact ih (h.resolve_left fun e' => e e'.symm)

theorem idealLeak_eq {t u : Pads.Tape N A B Γ} {a : Act s Row Cover A B Γ} {as : List (Act s Row Cover A B Γ)}
    (h : replay (Pads.real S) t ((a :: as).filterMap Act.toPad) = replay (Pads.ideal S) u ((a :: as).filterMap Act.toPad))
    (ht : TrueClaims S (a :: as)) : idealLeak S u as a = rowLeak (fun j ℓ => ZeroSum.pad S t ℓ j) as a := by
  unfold idealLeak
  dsimp only
  rw [← h]
  have hl := like (shownPads S (replay (Pads.real S) t ((a :: as).filterMap Act.toPad))) (fun j ℓ => ZeroSum.pad S t ℓ j) as
  have tk := @Like.takes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl a
  have ht := ht.2 t
  rcases a with (_ | _ | j) | p | ⟨p, r, g⟩ | ⟨p, m, σ⟩ | ⟨p, m, W, L, T, claim⟩
  · rfl
  · rfl
  all_goals
    have tk := tk rfl rfl
    refine Eq.trans ?_ ht
    simp only [rowLeak, Act.toRow, Option.map_some, Option.getD_some, Rows.leak]
    obtain ⟨h, h'⟩ | ⟨h, h'⟩ := (iff_iff_and_or_not_and_not.1 tk).symm
    · rw [if_neg h, if_neg h']; rfl
    rw [if_pos h, if_pos h']
  · have e := shownPads_real S t ((Act.pad (s := s) (Row := Row) (Cover := Cover) (.pad (.corrupt j)) :: as).filterMap Act.toPad)
      (j := j) (mem_insert_self _ _)
    simp only [claimed, Rows.Book.of, hl.covers, hl.opened]
    congr 2
    funext p
    split_ifs with hp
    · exact hl.rows p (by rw [hp, e])
    · rfl
  · rfl
  · rfl
  · rfl
  · simp only [claimed, hl.weights]
    rfl

theorem tail_of_filterMap {α β γ δ ε : Type} {sys : System β γ δ} {sys' : System β γ ε} {t : δ} {u : ε} (f : α → Option β) {a : α}
    {as : List α} (h : replay sys t ((a :: as).filterMap f) = replay sys' u ((a :: as).filterMap f)) :
    replay sys t (as.filterMap f) = replay sys' u (as.filterMap f) ∧
      ∀ x, f a = some x → sys (as.filterMap f) x t = sys' (as.filterMap f) x u := by
  rcases e : f a with _ | x
  · rw [List.filterMap_cons_none e] at h
    exact ⟨h, fun _ h => nomatch h⟩
  · rw [List.filterMap_cons_some e] at h
    obtain ⟨h1, h2⟩ := List.cons.inj h
    exact ⟨h2, fun y hy => Option.some.inj hy ▸ (Prod.mk.inj h1).2⟩

theorem told_eq {t u : Pads.Tape N A B Γ} (as : List (Act s Row Cover A B Γ))
    (h : replay (Pads.real S) t (as.filterMap Act.toPad) = replay (Pads.ideal S) u (as.filterMap Act.toPad))
    (ht : TrueClaims S as) :
    Rows.told (idealLeaks S u as) = Rows.told (Rows.leaks (as.filterMap (Act.toRow fun j ℓ => ZeroSum.pad S t ℓ j))) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have ih := ih (tail_of_filterMap _ h).1 ht.1
    rw [idealLeaks, idealLeak_eq S h ht, rowLeak]
    rcases e : a.toRow fun j ℓ => ZeroSum.pad S t ℓ j with _ | y
    · rw [List.filterMap_cons_none e, ← ih]
      rfl
    · rw [List.filterMap_cons_some e, Rows.leaks, Option.map_some, Option.getD_some]
      funext p m
      cases Rows.leak _ y <;> simp only [Rows.told, ih]

theorem replay_eq {t u : Tape s Row Cover A B Γ} (as : List (Act s Row Cover A B Γ))
    (h : replay (Pads.real S) t.1 (as.filterMap Act.toPad) = replay (Pads.ideal S) u.1 (as.filterMap Act.toPad))
    (h' : replay Rows.real t.2 (as.filterMap (Act.toRow fun j ℓ => ZeroSum.pad S t.1 ℓ j)) =
      replay Rows.ideal u.2 (as.filterMap (Act.toRow fun j ℓ => ZeroSum.pad S t.1 ℓ j)))
    (ht : TrueClaims S as) : replay (real S) t as = replay (ideal S) u as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨h1, h2⟩ := tail_of_filterMap _ h
    obtain ⟨h3, h4⟩ := tail_of_filterMap _ h'
    rw [replay, replay, ih h1 h3 ht.1]
    congr 2
    refine Prod.ext ?_ ?_
    · simp only [real, ideal]
      rcases e : a.toPad with _ | x
      · rfl
      · exact h2 x e
    · simp only [real, ideal, idealLeak_eq S h ht, rowLeak]
      rcases e : a.toRow fun j ℓ => ZeroSum.pad S t.1 ℓ j with _ | y
      · rfl
      · refine (h4 y e).trans ?_
        simp only [Rows.ideal, Option.map_some, Option.getD_some]
        cases Rows.leak _ y <;> simp only [Rows.simulator, told_eq S as h1 ht.1]

theorem shift [Fintype F] [Fintype Pair] [Fintype Cover] (hs : s.Fits) (as : List (Act s Row Cover A B Γ)) (ht : TrueClaims S as)
    (h : ∀ ℓ, ∃ j ∈ S ℓ, j ∉ Pads.fallen (as.filterMap Act.toPad)) :
    ∃ φ : Tape s Row Cover A B Γ ≃ Tape s Row Cover A B Γ, ∀ t, replay (real S) t as = replay (ideal S) (φ t) as := by
  obtain ⟨φ, hφ⟩ := Pads.shift S _ h
  choose ρ hρ using fun t : Pads.Tape N A B Γ => Rows.shift hs (as.filterMap (Act.toRow fun j ℓ => ZeroSum.pad S t ℓ j))
  exact ⟨φ.prodShear ρ, fun t => replay_eq S as (hφ t.1) (hρ t.1 t.2) ht⟩

set_option synthInstance.maxSize 1024 in
theorem claim : Claim := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S env n W hs hW =>
  chance_eq _ _ (fun as => TrueClaims S as ∧ ∀ ℓ, ∃ j ∈ S ℓ, j ∉ Pads.fallen (as.filterMap Act.toPad)) rfl
    (fun as h => shift S hs as h.1 h.2) env n W hW

end Glaze.Falls.Joined

end

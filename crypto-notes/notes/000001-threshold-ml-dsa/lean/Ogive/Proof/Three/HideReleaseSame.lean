import Ogive.Proof.Three.HideReleaseBase
/-! # Three signers on the box of terms: the check of a Release, and the books after it -/
noncomputable section
namespace Ogive.Three.Proof.Hide.Give
open Classical Finset Function Common Common.Hop Three.Front Terms
variable {Γ : Setting} {G : Tb Γ} {β : Books Γ} {e : Extra Γ} {s s' : St Γ} {a : Rho × Mat} {i : Γ.Party} {d₁ pb lb : Hash} {l : Listed (Ask .three Γ)} {P : Pool Γ}

theorem point_eq (b : Base G s) (n : ¬ s.hit) {x x' : Point .three Γ} {y : x.Ans} {y' : x'.Ans} (h : Has G s (atH x) y) (h' : Has G s (atH x') y') {d : Hash}
    (m : mark (atH x) y = some (.inl d) := by rfl) (m' : mark (atH x') y' = some (.inl d) := by rfl) : x = x' :=
  Sum.inl.inj (Sum.inr.inj (Cell.ora.inj (h.apart b n h' m m')))
theorem last_get {α : Type} {x : List α} {z : α} (h : z ∈ x.getLast?) : x[x.length - 1]? = some z := by rw [← List.getLast?_eq_getElem?]; exact h
/-- The digest pb of a Score names its list. -/
theorem pb_names (b : Base G s) (n : ¬ s.hit) (t : TidyLists late β e) (w : WiredLists G β e s a) (k : ℕ) : ∀ (k' : ℕ) y y' z z', (β.stages y)[k]? = some z →
    (β.stages y')[k']? = some z' → z.pb = z'.pb → y.2 = y'.2 := by
  have pre {y} {k : ℕ} {z} (h : (β.stages y)[k + 1]? = some z) : ∃ x, (β.stages y)[k]? = some x :=
    ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.1 h).1; omega)⟩
  have mixed {y y'} {z z' : Scored Γ} {k : ℕ} (h : (β.stages y)[0]? = some z) (h' : (β.stages y')[k + 1]? = some z') : z.rq ≠ z'.rq := fun c => by
    obtain ⟨x, p⟩ := pre h'
    obtain ⟨-, told, r, -⟩ := t.later _ _ _ _ p h'
    have := (t.first _ _ h).symm.trans (c.trans r); cases this
  induction k with
  | zero =>
    intro k' y y' z z' h h' c
    have := point_eq b n (w.pbs y 0 z h) (c ▸ w.pbs y' k' z' h') (d := z.pb)
    cases k'
    exacts [(Point.asked.inj this).1, (mixed h h' (Point.asked.inj this).2).elim]
  | succ k ih =>
    intro k' y y' z z' h h' c
    have := point_eq b n (w.pbs y (k + 1) z h) (c ▸ w.pbs y' k' z' h') (d := z.pb)
    cases k' with
    | zero => exact (mixed h' h (Point.asked.inj this).2.symm).elim
    | succ k' =>
      obtain ⟨x, p⟩ := pre h; obtain ⟨x', p'⟩ := pre h'
      exact ih k' y y' x x' p p' (by simpa only [p, p', Option.elim_some] using (Point.asked.inj this).1)
/-- **The check passes** unless a call has hit. -/
theorem sameCall (b : Base G s) (n : ¬ s.hit) (t : Tidy late β e) (w : WiredLists G β e s a) (g : β.gave (i, d₁) = none) {y z k told dd} {c : Told Γ}
    (hy : y ∈ (β.stages (i, d₁)).getLast?) (hz : z ∈ (e.digs (i, d₁)).getLast?)
    (h₁ : Has G s (atH (.asked ((β.stages (i, d₁)).getLast?.elim 0 (·.pb)) (.release k told))) pb)
    (h₂ : Has G s (atH (.claim z.d c.1 k (claimed k) c.2)) dd) (h₃ : Has G s (atH (.call dd k)) lb) : SameCall β e i d₁ pb (c, k, lb) := by
  have td := t.digests Bool.false_ne_true
  refine ⟨fun i' d' ⟨c', k', lb'⟩ m r => ?_, fun d' y' m r => ?_⟩
  · obtain rfl : lb' = lb := r
    obtain ⟨z', hz', dd', p, q⟩ := w.lbs _ _ m
    obtain ⟨rfl, rfl⟩ := Point.call.inj (point_eq b n h₃ q (d := lb'))
    obtain ⟨e₁, e₂, -, -, e₃⟩ := Point.claim.inj (point_eq b n h₂ p (d := dd))
    obtain ⟨e₄, e₅, e₆⟩ := td.stages _ _ _ _ _ _ (last_get hz) (last_get hz') e₁
    obtain rfl : d₁ = d' := e₄
    refine ⟨rfl, fun c => ?_, ?_, by rw [show c' = c from Prod.ext e₂.symm e₃.symm]⟩
    · rw [c, lbs_none td g] at m; cases m
    · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at e₆; exact e₆.symm
  · obtain ⟨x, hx, -⟩ := t.lists.gave _ _ m
    have := (Point.asked.inj (point_eq b n h₁ (r ▸ w.gave _ _ m) (d := pb))).1
    rw [Option.mem_def.1 hy, Option.mem_def.1 hx] at this
    obtain rfl : d₁ = d' := pb_names b n t.lists w _ _ _ _ _ _ (last_get hy) (last_get hx) this
    rw [g] at m; cases m

/-! ## The books after the check -/
/-- The notes with the label of this Release, and the books with its record and the seals σ. -/
abbrev labelled (e : Extra Γ) (i : Γ.Party) (d₁ : Hash) (c : Told Γ × ℕ × Hash) : Extra Γ := { e with gives := e.gives + 1, lbs := update e.lbs (i, d₁) (some c) }
abbrev given (β : Books Γ) (i : Γ.Party) (d₁ : Hash) (y : Gave Γ) (σ : Γ.Party × Hash → Option Key) : Books Γ :=
  { β with gave := update β.gave (i, d₁) (some y), sealed := σ }
variable {c : Told Γ} {k : ℕ}
theorem sent_self : Sent (labelled e i d₁ (c, k, lb)) i lb := ⟨d₁, _, update_self .., rfl⟩
theorem sent_cases {m lb'} (h : Sent (labelled e i d₁ (c, k, lb)) m lb') : Sent e m lb' ∨ m = i ∧ lb' = lb := by
  obtain ⟨d, x, p, q⟩ := h
  rcases update_some p with ⟨r, rfl⟩ | ⟨-, r⟩
  exacts [.inr ⟨congrArg Prod.fst r, q.symm⟩, .inl ⟨d, x, r, q⟩]
section
variable (t : Tidy late β e) (ha : β.at i d₁ = some (l, P)) (g : β.gave (i, d₁) = none) (sc : SameCall β e i d₁ pb (c, k, lb))
include t g in
theorem more_label : More β e β (labelled e i d₁ (c, k, lb)) := ⟨.rfl, .rfl, .rfl, .rfl, fun _ => id, .rfl, .update (lbs_none (t.digests Bool.false_ne_true) g) _⟩
include t g in
theorem more_given (y σ) : More β e (given β i d₁ y σ) (labelled e i d₁ (c, k, lb)) :=
  ⟨.rfl, .rfl, .rfl, .update g _, fun _ => id, .rfl, .update (lbs_none (t.digests Bool.false_ne_true) g) _⟩
include t ha in
theorem seated : Seated .three P.S := by
  obtain ⟨P₀, m, x, -⟩ := seat_pool (at_iff.1 ha).2
  exact x ▸ (t.blocks.pools _ _ m).1
include t ha sc
/-- A mask on lb belongs to another party of this list. -/
theorem filed_msk {pb' S p} (f : Filed β e (.msk pb' S p lb)) : S = P.S ∧ p ≠ P.p ∧ (e.lbs (P.S p, d₁)).map (·.2.2) = some lb ∧
    ∃ y, β.gave (P.S p, d₁) = some y ∧ y.pb = pb' := by
  obtain ⟨d, x, y, l', h₁, h₂, h₃, h₄, h₅, h₆⟩ := f
  obtain ⟨rfl, ne, -⟩ := sc.1 _ _ _ h₁ h₂
  obtain ⟨m, e₁, e₂, -⟩ := at_facts t.lists ha
  obtain rfl := t.lists.same _ _ _ _ _ m h₅
  obtain rfl : S = P.S := h₆.symm.trans e₁
  exact ⟨rfl, fun c => ne (c ▸ e₂), by rw [h₁, ← h₂]; rfl, y, h₃, h₄⟩
theorem filed_bld {S pid} (f : Filed β e (.bld S pid lb)) : S = P.S ∧ pid = l.pid := by
  obtain ⟨i', d, x, l', h₁, h₂, h₃, h₄, h₅⟩ := f
  obtain ⟨rfl, -⟩ := sc.1 _ _ _ h₁ h₂
  obtain ⟨m, e₁, -⟩ := at_facts t.lists ha
  obtain rfl := t.lists.same _ _ _ _ _ m h₃
  exact ⟨h₅.symm.trans e₁, h₄.symm⟩
/-- An honest party that has no Release on lb for this list has none at all. -/
theorem unsent {q} (ne : q ≠ P.p) (n : (e.lbs (P.S q, d₁)).map (·.2.2) ≠ some lb) : ¬ Sent (labelled e i d₁ (c, k, lb)) (P.S q) lb := fun h => by
  rcases sent_cases h with ⟨d, x, p, r⟩ | ⟨r, -⟩
  · obtain ⟨rfl, -⟩ := sc.1 _ _ _ p r
    exact n (by rw [p, ← r]; rfl)
  · exact ne (seated_inj (seated t ha) (r.trans (at_facts t.lists ha).2.2.1.symm))
omit ha sc
include g
theorem loose_label (x : Guard G β e s) : Loose G β (labelled e i d₁ (c, k, lb)) (fun h => ∃ pb S p, h = .msk pb S p lb) s :=
  ⟨x.core.more (more_label t g), fun h m => by
    have := (x.shut h m).2
    cases h <;> try exact .inl this
    rename_i pb' S p lb'
    by_cases r : lb' = lb
    · exact .inr ⟨pb', S, p, by rw [r]⟩
    · obtain ⟨q, h₁, h₂, h₃⟩ := this
      exact .inl ⟨q, h₁, h₂, fun y => (sent_cases y).elim h₃ fun y => r y.2⟩⟩
include ha sc
theorem loose_more (x : Guard G β e s) (b : Base G s) (f : ∀ h ∈ s.made, Filed β e h) {q} (ne : q ≠ P.p) (hq : P.S q ≠ Γ.u)
    (n : (e.lbs (P.S q, d₁)).map (·.2.2) ≠ some lb) : Loose G β (labelled e i d₁ (c, k, lb)) (fun _ => False) s :=
  ⟨(loose_label t g x).core, fun h m => .inl <| ((loose_label t g x).shut h m).elim id <| by
    rintro ⟨pb', S, p, rfl⟩
    obtain ⟨rfl, -, r, -⟩ := filed_msk t ha sc (f _ (b.paid.tidy.sub.subset m))
    exact ⟨q, fun c => n (c ▸ r), hq, unsent t ha sc ne n⟩⟩
omit sc
/-- The invariant after a Release. -/
theorem inv_given (v : Inv G β e s a) {y : Gave Γ} {σ z dd} (x : Guard G β (labelled e i d₁ (c, k, lb)) s')
    (m : Mid (fun h => h = .bld P.S l.pid lb ∨ h = .msk y.pb P.S P.p lb) s s') (hσ : ∀ x, σ x = none → β.sealed x = none)
    (hm : σ (i, d₁) = none → Hd.msk y.pb P.S P.p lb ∈ s'.made) (hz : z ∈ (e.digs (i, d₁)).getLast?)
    (h₁ : Has G s (atH (.asked ((β.stages (i, d₁)).getLast?.elim 0 (·.pb)) (.release y.n y.told))) y.pb)
    (h₂ : Has G s (atH (.claim z.d c.1 k (claimed k) c.2)) dd) (h₃ : Has G s (atH (.call dd k)) lb) :
    Inv G (given β i d₁ y σ) (labelled e i d₁ (c, k, lb)) s' a := by
  obtain ⟨hl, e₁, e₂, -⟩ := at_facts t.lists ha
  have w := v.lists.later m.later
  refine ⟨x.more ⟨.rfl, .rfl, .rfl, .update g _, fun _ => id, .rfl, .rfl⟩, fun h r => ?_, (blocks_mid v.blocks m (by simp)).congr,
    w.lists, w.digs, w.pbs, fun x y' r => ?_, fun x c' r => ?_, fun i' d c' y' l' P' r₁ r₂ r₃ r₄ => ?_⟩
  · rcases m.made h r with r | r | rfl | rfl
    · exact (more_given t g y σ).filed (v.filed h r)
    · exact filed_light r
    · exact ⟨i, d₁, _, l, update_self .., rfl, hl, rfl, e₁⟩
    · exact ⟨d₁, (c, k, lb), y, l, by rw [e₂]; exact update_self .., rfl, by rw [e₂]; exact update_self .., rfl, by rw [e₂]; exact hl, e₁⟩
  · rcases update_some r with ⟨rfl, rfl⟩ | ⟨-, r⟩
    exacts [h₁.later m.later, w.gave x y' r]
  · rcases update_some r with ⟨rfl, rfl⟩ | ⟨-, r⟩
    exacts [⟨z, hz, dd, h₂.later m.later, h₃.later m.later⟩, w.lbs x c' r]
  · rcases update_some r₁ with ⟨r, rfl⟩ | ⟨ne, r₁⟩
    · cases r
      obtain rfl : y = y' := Option.some.inj ((update_self (i, d₁) (some y) β.gave).symm.trans r₂)
      obtain ⟨rfl, rfl⟩ : l = l' ∧ P = P' := by simpa using ha.symm.trans r₃
      exact hm r₄
    · exact w.masked i' d c' y' l' P' r₁ ((update_of_ne ne ..).symm.trans r₂) r₃ (hσ _ r₄)
end
end Ogive.Three.Proof.Hide.Give

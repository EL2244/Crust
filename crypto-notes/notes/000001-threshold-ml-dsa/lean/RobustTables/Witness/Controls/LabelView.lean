import RobustTables.Witness.Controls.LabelPrepare

/-! # Control: the view left out of the label of a dispute -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
open MoulinTables.Witness (Same Steady)
variable {p : Profile} {X : Firm p}

/-- The label with the list alone in place of the view and its challenges. -/
def noView (d : X.Dispute) : X.Dispute := { d with view := { list := d.view.list }, chals := [] }
/-- The view after Mask on the first position, with the reported coin 0. -/
def maskedView (l : Listing p) : View p := ⟨l, 0, [([], 1)]⟩
/-- The label of a dispute at the height 0 after List. -/
def afterList (l : Listing p) (dl : p.Party → X.Opens) : X.Dispute := ⟨{ list := l }, [], 0, dl⟩
/-- Parties `a` and `b` prepare and send List, `b` also sends Mask, and both answer a dispute at the height 0 and sign. -/
def apartViews (a b : p.Party) (S : Finset p.Party) (msg : Bytes) (dl : p.Party → X.Opens) : X.Player (X.Both × X.Both) := do
  prepare [a, b]
  let _ ← plain (.list a (oneList S msg)); let _ ← plain (.list b (oneList S msg)); let _ ← plain (.step b 0 0 [] 1)
  quarrel a b 0 0 0 dl (0, [], [])

variable {r : Rules X} {C C' : Finset p.Party} {Q : ℕ} {G : Fix X} {key : Key} {ε : ℝ} {a b : p.Party} {S : Finset p.Party} {msg : Bytes} {c : Chal}
  {dl : p.Party → X.Opens}
theorem apartViews_ends (ok : X.Fine C C' ε) (three : Threes X) (hk : KeyTest key.2) (hQ : 0 < Q) (hc : Steady G.H key msg c) (ab : a ≠ b) (hC : a ∉ C ∧ b ∉ C)
    (hS : #S = p.T ∧ a ∈ S ∧ b ∈ S) (keep : ∀ d, (r.label d).view.list = d.view.list) :
    let d := afterList (oneList S msg) dl; let d' : X.Dispute := ⟨maskedView (oneList S msg), [c], 0, dl⟩
    Ends r C C' Q G key (fun ψ s => ψ = (sketchesOf r G C d a b, sketchesOf r G C d' b a) ∧ s.2.1.opened = ∅ ∧
      s.2.1.signed = {(b, a, r.label d', ψ.2), (a, b, r.label d, ψ.1)}) (apartViews a b S msg dl) ({}, {}, {}) := by
  intro d d'
  refine ends_then (prepare_ends ok three hk hQ (by simp [ab]) (by simp [hC])) fun _ F W V ⟨h, did⟩ => ?_
  dsimp only at h did
  have la := may_list ok three hS.1 hS.2.1 msg h.took (did a (by simp))
  refine on_list h.keyed la.1 la.2 fun _ W₁ m₁ _ _ => ?_
  have lb := may_list ok three hS.1 hS.2.2 msg (m₁.took.trans h.took) (m₁.joined ab.symm (did b (by simp)))
  refine on_list (m₁.key.trans h.keyed) lb.1 lb.2 fun _ W₂ m₂ _ _ => ?_
  refine on_step (l := oneList S msg) (o := { view := { list := oneList S msg } }) (v := maskedView (oneList S msg)) (m₂.key.trans (m₁.key.trans h.keyed))
    (by simp [m₂.lists]) rfl hc (by simp [oneList]) rfl fun _ W₃ V₃ _ m₃ _ _ => ?_
  have q : W₃.answered = (fun _ _ => none) ∧ W₃.signed = ∅ ∧ W₃.opened = ∅ := by simp [m₃.rest, m₂.rest, m₁.rest, h.quiet]
  refine (quarrel_ends (o := { view := { list := oneList S msg } }) (o' := ⟨maskedView (oneList S msg), [c], 0⟩) ab keep
    ⟨by simp [m₃.seen, m₂.seen, m₁.seen, ab, oneList], by simp [m₃.holds, m₂.holds, m₁.holds, oneList], by simp [q], hS.2.2⟩
    ⟨by simp [m₃.seen, oneList], by simp [m₃.holds, oneList], by simp [q], hS.2.1, le_rfl⟩ (.inl rfl)).mono fun ψ s t => ⟨t.1, t.2.1.trans q.2.2, ?_⟩
  rw [t.2.2, q.2.1]; simp [d, d', afterList]
/-- The two sketches differ by the weight times the pad of the Mask. -/
theorem sketches_view (ab : a ≠ b) (hS : a ∈ S ∧ b ∈ S) : let l := oneList S msg; let r : Rules X := { label := noView }
    sketchesOf r G C ⟨maskedView l, [c], 0, dl⟩ b a = sketchesOf r G C (afterList l dl) a b +
      (0, (G.late (.inl (.weights (afterList l dl))) : X.Weights).2.2.1 0 * X.R.up ((padsOf G C (.step (maskedView l)) s(a, b)).2.1 0)) := by
  intro l r
  have core (ω : X.Weights) (m : X.Both) : sketch ⟨maskedView l, [c], 0, dl⟩ ω (pairOf G C b (maskedView l) a) m =
      sketch (afterList l dl) ω (pairOf G C a { list := l } b) m + (0, ω.2.2.1 0 * X.R.up ((padsOf G C (.step (maskedView l)) s(a, b)).2.1 0)) := by
    have mk (i : Fin 16) : Masked (maskedView l) i ↔ i = 0 := by simp [Masked, done, maskedView]
    have t : trail (maskedView l) = [.list l, .step (maskedView l)] := rfl
    have t' : trail ({ list := l } : View p) = [.list l] := rfl
    have z : sent (maskedView l) = 0 ∧ done (maskedView l) = 0 := ⟨rfl, rfl⟩
    simp only [sketch, afterList, pairOf, t, t', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Pi.add_apply, Sym2.eq_swap (a := b)]
    refine Prod.ext ?_ ?_ <;> simp [dot, Firm.below, spread, Label.gather, mk, z, apply_ite X.R.up, ite_apply]
    ring
  rw [sketchesOf, sketchesOf, if_pos (by exact mem_erase.2 ⟨ab, hS.1⟩), if_pos (by exact mem_erase.2 ⟨ab.symm, hS.2⟩), Sym2.eq_swap (a := b)]
  exact core _ _

/-- **Played with no view in the label.** Two honest signers `a` and `b` of one list stand at different views, since `b` alone has sent Mask. Let the weight of
this Mask and its pad between them be nonzero. Then each run opens the honest pair and shows its pad under any label `L`. Under the true moves, the request
to open the pair is refused after the same script, with each label and all values. -/
theorem view_played (ok : X.Fine C C' ε) (three : Threes X) (hk : KeyTest key.2) (hQ : 0 < Q) (hc : Steady G.H key msg c) (ab : a ≠ b) (hC : a ∉ C ∧ b ∉ C)
    (hS : #S = p.T ∧ a ∈ S ∧ b ∈ S) (L : Label p) : let l := oneList S msg
    ((G.late (.inl (.weights (afterList l dl))) : X.Weights).2.2.1 0 ≠ 0 → (G.table (.pads (.step (maskedView l))) s(a, b)).2.1 0 ≠ 0 →
      ∀ y ∈ (fixed G.all (runBy { label := noView } C C' Q key (do unlock a b (afterList l dl) (← apartViews a b S msg dl) L) ({}, {}, {}))).support,
        y.1 = some (G.table (.pads L) s(a, b)) ∧ s(a, b) ∈ y.2.2.1.opened) ∧ ¬ Meets C s(a, b) ∧
    ∀ (d : X.Both × X.Both → X.Dispute) (ψ : X.Both × X.Both → X.Both × X.Both),
      ∀ y ∈ (fixed G.all (played C C' Q key (do let x ← apartViews a b S msg dl; unlock a b (d x) (ψ x) L))).support, y.1 = none ∧ y.2.2.1.opened = ∅ := by
  intro l
  have m : ¬ Meets C s(a, b) := by simp [Meets, hC]
  refine ⟨fun hω hπ => ?_, m, fun d ψ => ?_⟩
  · refine ends_then (P := fun y s => y = some (G.table (.pads L) s(a, b)) ∧ s(a, b) ∈ s.2.1.opened)
      (apartViews_ends ok three hk hQ hc ab hC hS fun _ => rfl) fun x F W V ⟨e, _, sg⟩ => ?_
    refine (unlock_opens L ab ?_ (by rw [sg]; exact ⟨.inr rfl, .inl rfl⟩)).mono fun y s t => ⟨t.1.trans (congrArg some (if_neg m)), t.2⟩
    rw [e, sketches_view ab hS.2, Ne, left_eq_add, Prod.mk_eq_zero, padsOf, if_neg m]
    exact fun z => mul_ne_zero hω (by rwa [map_ne_zero]) z.2
  · rw [← runBy_all]
    refine ends_then (P := fun y s => y = none ∧ s.2.1.opened = ∅) (apartViews_ends ok three hk hQ hc ab hC hS fun _ => rfl) fun x F W V ⟨_, op, sg⟩ => ?_
    exact unlock_shut _ _ L hC (fun e => by simpa [afterList] using congrArg (·.chals) e) op sg

end RobustTables.Witness.Controls

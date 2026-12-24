import RobustTables.Witness.Controls.LabelRounds

/-! # Control: the height left out of the label of a dispute -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
open MoulinTables.Witness (Steady)
open MoulinTables.Wire.Witness.Controls (release named drawn released_iff)
variable {p : Profile} {X : Firm p}

/-- The label with the height 0 in place of the height. -/
def noHeight (d : X.Dispute) : X.Dispute := { d with height := 0 }
/-- All parties of `js` prepare and send List, Mask and Release on one position. Then `a` answers a dispute at the height 0 and `b` at the height 1, on the
chain that the sums show, and both sign. It gives the view and the two sketches. -/
def apartHeights (js : List p.Party) (a b : p.Party) (msg : Bytes) (dl : p.Party → X.Opens) : X.Player (View p × X.Both × X.Both) := do
  prepare js
  let y ← rounds js (oneList js.toFinset msg)
  pure (y.1, ← quarrel a b 0 0 1 dl (named js.toFinset y.2 b))
/-- The sum under the weights of the pads of the pair `e` in the first body. -/
def bodySum (G : Fix X) (d : X.Dispute) (e : Sym2 p.Party) : X.R.K :=
  ∑ l ∈ d.view.list.signers, (G.late (.inl (.weights d)) : X.Weights).2.2.2.2 0 l * (G.table (.pads (.step d.view)) e).2.2.2 0 l

variable {C C' : Finset p.Party} {Q : ℕ} {G : Fix X} {key : Key} {ε : ℝ} {a b : p.Party} {msg : Bytes} {c : Chal} {dl : p.Party → X.Opens} {F : X.Front}
  {W : X.Held} {V : Vault p}
theorem pairOf_swap (v : View p) : pairOf G C b v a = pairOf G C a v b := by
  simp only [pairOf, Pi.list_sum_apply, List.map_map, trail, List.map_cons, Function.comp_def, Label.gather, Sym2.eq_swap (a := b)]

/-- **Six moves from a stated state, with no height in the label.** Two honest signers `a` and `b` hold one list at one view. The first answers a dispute at the
height 0, and the second at a height `h > 0` on its true chain. If the pads of the pair have different sums at the two heights, each run opens the honest pair
and shows its pad under any label `L`. Under all rules the request to open the pair is refused, with each label and all values. -/
theorem height_moves {n h : ℕ} {o : Open p} (ab : a ≠ b) (hC : a ∉ C ∧ b ∉ C) (hh : 0 < h ∧ h ≤ o.sent)
    (held : ∀ j ∈ [a, b], W.seen j n = some o ∧ (j, n) ∈ W.holds ∧ W.answered j n = none ∧ j ∈ o.view.list.signers) (quiet : W.signed = ∅ ∧ W.opened = ∅)
    (L : Label p) : let d : X.Dispute := ⟨o.view, o.chals, 0, dl⟩; let ω : X.Weights := G.late (.inl (.weights d)); let π := pairOf G C a o.view b
    let ch := (W.desk.setting o.chals).chain C' (bodyView o.view (h - 1)) (drawn G.table o.view) (.ofNat 16 (h - 1)) b
    (dot ω (below 0 π) ≠ dot ω (below h π) →
      ∀ y ∈ (fixed G.all (runBy { label := noHeight } C C' Q key (do unlock a b d (← quarrel a b n 0 h dl ch) L) (F, W, V))).support,
        y.1 = some (G.table (.pads L) s(a, b)) ∧ s(a, b) ∈ y.2.2.1.opened) ∧ ¬ Meets C s(a, b) ∧
    ∀ (e : X.Both × X.Both → X.Dispute) (ψ : X.Both × X.Both → X.Both × X.Both),
      ∀ y ∈ (fixed G.all (runBy {} C C' Q key (do let x ← quarrel a b n 0 h dl ch; unlock a b (e x) (ψ x) L) (F, W, V))).support,
        y.1 = none ∧ y.2.2.1.opened = ∅ := by
  intro d ω π ch
  have m : ¬ Meets C s(a, b) := by simp [Meets, hC]
  have ha := held a (by simp); have hb := held b (by simp)
  have run (r : Rules X) (keep : ∀ d, (r.label d).view.list = d.view.list) := quarrel_ends (C := C) (C' := C') (Q := Q) (G := G) (key := key) (F := F) (V := V)
    (dl := dl) (ch := ch) ab keep ⟨ha.1, ha.2.1, ha.2.2.1, hb.2.2.2⟩ ⟨hb.1, hb.2.1, hb.2.2.1, ha.2.2.2, hh.2⟩ (.inr rfl)
  refine ⟨fun ne => ?_, m, fun e ψ => ?_⟩
  · refine ends_then (P := fun y s => y = some (G.table (.pads L) s(a, b)) ∧ s(a, b) ∈ s.2.1.opened) (run _ fun _ => rfl) fun x F W V ⟨e, _, sg⟩ => ?_
    refine (unlock_opens L ab ?_ (by rw [sg]; exact ⟨.inr (.inl rfl), .inl rfl⟩)).mono fun y s t => ⟨t.1.trans (congrArg some (if_neg m)), t.2⟩
    simp only [e, sketchesOf, mem_erase, ne_eq, ab, ab.symm, ha.2.2.2, hb.2.2.2, not_false_eq_true, and_self, if_true, sketch, noHeight, pairOf_swap (b := b),
      Sym2.eq_swap (a := b), sub_left_inj]
    exact ne
  · refine ends_then (P := fun y s => y = none ∧ s.2.1.opened = ∅) (run _ fun _ => rfl) fun x F W V ⟨_, op, sg⟩ => ?_
    rw [quiet.1, LawfulSingleton.insert_empty_eq] at sg
    exact unlock_shut _ _ L hC (fun e => hh.1.ne (congrArg (·.height) e)) (op.trans quiet.2) sg

theorem sums_apart {l : Listing p} {toss D} (hC : ¬ Meets C s(a, b)) : let d : X.Dispute := ⟨release l toss 1 D 0, [c], 0, dl⟩
    let ω : X.Weights := G.late (.inl (.weights d)); let π := pairOf G C a d.view b
    dot ω (below 1 π) = dot ω (below 0 π) + (bodySum G d s(a, b), 0) := by
  have t : trail (release l toss 1 D 0) = [.list l, .step ⟨l, toss, [([], 1)]⟩, .step (release l toss 1 D 0)] := rfl
  have r₁ (i) : ¬ Wire.Released (⟨l, toss, [([], 1)]⟩ : View p) i := by simp [Wire.Released, done]
  refine Prod.ext ?_ (add_zero _).symm
  simp only [dot, Firm.below, Prod.fst_add, add_assoc, add_right_inj, Nat.lt_one_iff, Fin.val_eq_zero_iff, Nat.not_lt_zero, if_false, Pi.zero_apply, mul_zero,
    sum_const_zero, zero_add]
  rw [sum_eq_single 0 (fun i _ hi => by simp [hi]) (by simp)]
  simp [bodySum, pairOf, t, spread, Label.gather, r₁, released_iff, padsOf, hC]

/-- **Played with no height in the label.** No party is corrupt, and the `T` parties of `js` serve a list on true values. Two of them answer a dispute at the
heights 0 and 1. Each run in which the pads of this pair in the first body have a nonzero sum under the weights opens the honest pair and shows its pad under any
label `L`. Under the true moves, the request to open the pair is refused after the same script, with each label and all values. -/
theorem height_played (ok : X.Fine ∅ C' ε) (three : Threes X) (hk : KeyTest key.2) (hQ : 0 < Q) (hc : Steady G.H key msg c) {js : List p.Party} (nd : js.Nodup)
    (hT : js.length = p.T) (ab : a ≠ b) (hS : a ∈ js ∧ b ∈ js) (L : Label p) :
    (∀ y ∈ (fixed G.all (runBy { label := noHeight } ∅ C' Q key (do
        let x ← apartHeights js a b msg dl; pure (x.1, ← unlock a b ⟨x.1, [c], 0, dl⟩ x.2 L)) ({}, {}, {}))).support,
      y.1.1.list = oneList js.toFinset msg ∧
        (bodySum G ⟨y.1.1, [c], 0, dl⟩ s(a, b) ≠ 0 → y.1.2 = some (G.table (.pads L) s(a, b)) ∧ s(a, b) ∈ y.2.2.1.opened)) ∧
    ∀ (e : View p × X.Both × X.Both → X.Dispute) (ψ : View p × X.Both × X.Both → X.Both × X.Both),
      ∀ y ∈ (fixed G.all (played ∅ C' Q key (do let x ← apartHeights js a b msg dl; unlock a b (e x) (ψ x) L))).support, y.1 = none ∧ y.2.2.1.opened = ∅ := by
  have ahead (r : Rules X) {β : Type} {P : β → X.State → Prop} {f : View p × X.Both × X.Both → X.Player β}
      (nx : ∀ toss D F W V, let o : Open p := ⟨release (oneList js.toFinset msg) toss 1 D 0, [c], 1⟩
        (∀ j ∈ [a, b], W.seen j 0 = some o ∧ (j, 0) ∈ W.holds ∧ W.answered j 0 = none ∧ j ∈ o.view.list.signers) → W.signed = ∅ ∧ W.opened = ∅ →
        Ends r ∅ C' Q G key P (quarrel a b 0 0 1 dl ((W.desk.setting o.chals).chain C' (bodyView o.view (1 - 1)) (drawn G.table o.view) (.ofNat 16 (1 - 1)) b) >>=
          fun x => f (o.view, x)) (F, W, V)) : Ends r ∅ C' Q G key P (apartHeights js a b msg dl >>= f) ({}, {}, {}) := by
    refine ends_seq (ends_then (prepare_ends ok three hk hQ nd (by simp)) fun _ F W V t => ?_)
    obtain ⟨h, did⟩ := t
    refine ends_then (rounds_ends ok three nd hT hc h did) fun y F' W' V' t => ?_
    obtain ⟨v, m⟩ := y
    obtain ⟨⟨toss, D, e⟩, k, st⟩ := t
    dsimp only at e k st h ⊢
    subst e
    have body : bodyView (release (oneList js.toFinset msg) toss 1 [D] 0) (1 - 1) = release (oneList js.toFinset msg) toss 1 [D] 0 := by
      simp [bodyView, release, upTo, List.range', Wire.Released, done, sent]
    have := nx toss [D] F' W' V' (fun j hj => ?_) ⟨k.2.2.2.2.2.1.trans h.quiet.2.1, k.2.2.2.2.2.2.trans h.quiet.2.2⟩
    · dsimp only at this
      rw [body, show W'.desk.setting = _ from k.2.1] at this
      rw [show named js.toFinset m b = _ from (st b hS.2).2]
      exact ends_seq fun z hz => ends_pure fun y hy => this y (mem_seq.2 ⟨z, hz, hy⟩)
    · have mem : j ∈ js := by rcases List.mem_pair.1 hj with rfl | rfl; exacts [hS.1, hS.2]
      exact ⟨(st j mem).1.2.1, (st j mem).1.2.2, by rw [show W'.answered = _ from k.2.2.2.2.1, h.quiet.1], List.mem_toFinset.2 mem⟩
  have m : ¬ Meets ∅ s(a, b) := by simp [Meets]
  refine ⟨ahead _ (P := fun (y : View p × Option (L.Msg X.R)) s => y.1.list = oneList js.toFinset msg ∧
    (bodySum G ⟨y.1, [c], 0, dl⟩ s(a, b) ≠ 0 → y.2 = some (G.table (.pads L) s(a, b)) ∧ s(a, b) ∈ s.2.1.opened)) fun toss D F W V held quiet y hy => ?_, fun e ψ => ?_⟩
  · obtain ⟨x, hx, hy⟩ := mem_seq.1 hy
    obtain ⟨z, hz, hy⟩ := mem_seq.1 hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
    refine ⟨rfl, fun ne => ?_⟩
    refine (height_moves (C' := C') (Q := Q) (key := key) (dl := dl) ab (by simp) ⟨one_pos, le_rfl⟩ held quiet L).1 (fun e => ne ?_) z (mem_seq.2 ⟨x, hx, hz⟩)
    exact (Prod.mk_eq_zero.1 (left_eq_add.1 (e.trans (sums_apart m)))).1
  · rw [← runBy_all]
    exact ahead _ (P := fun y s => y = none ∧ s.2.1.opened = ∅) fun toss D F W V held quiet =>
      (height_moves (C' := C') (Q := Q) (G := G) (key := key) (dl := dl) ab (by simp) ⟨one_pos, le_rfl⟩ held quiet L).2.2 (fun x => e (_, x)) fun x => ψ (_, x)

end RobustTables.Witness.Controls

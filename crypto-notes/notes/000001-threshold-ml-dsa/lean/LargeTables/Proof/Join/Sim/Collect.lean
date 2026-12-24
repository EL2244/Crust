import LargeTables.Proof.Join.Sim.Take

/-! # A collected result -/
noncomputable section
namespace LargeTables.Run.Sim
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open LargeTables.Wire (Mine Desk Stock Named Move With keyPoints still)
open MoulinTables (Name Item Shares KeyTest)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {ν : Shares → PMF Pair} {key : KeyOnly.Key} {dealer : Bool}
variable {s s₂ : F.Home} {f f₂ : F.setting.Func} {d : F.Dg → Option (Items F)} {D : Desk F.rings} {w w' : Stock F.rings}

theorem sameAt_refl (m : Mine F.rings) (y : Item) : SameAt m m y := by cases y <;> simp [SameAt]
theorem sameAt_trans {a b c : Mine F.rings} {y : Item} (h : SameAt a b y) (h' : SameAt b c y) : SameAt a c y := by
  cases y; exacts [⟨h.1.trans h'.1, h.2.trans h'.2⟩, ⟨h.1.trans h'.1, h.2.trans h'.2⟩, h.trans h']
theorem sameAt_symm {a b : Mine F.rings} {y : Item} (h : SameAt a b y) : SameAt b a y := by
  cases y; exacts [⟨h.1.symm, h.2.symm⟩, ⟨h.1.symm, h.2.symm⟩, h.symm]
theorem fold_key (L : List Item) (B : Book p) (j) : (L.foldl (fun B y => still C N B (.hold j y)) B).key = B.key := by
  induction L generalizing B with
  | nil => rfl
  | cons y L ih =>
    refine (ih _).trans ?_
    rcases e : B.key with _ | k
    · simp [still, Book.step, e, Prog.pure_eq]
    · simp only [still, Book.step, e, Book.act, Prog.pure_eq]; split_ifs <;> exact e
/-- The link after party j has collected a batch of items. -/
theorem Link.held (ok : Setup F X C C') (h : Link C C' X key dealer s f d D w) {j n o g m kid e out} (rn : s.runs j n = some o) (ps : f.passed j n = some g)
    (hs : s.stage j = .stored kid) (hm : size? o = some m) (hd : d g = none ∨ d g = some e) (hw : Held j (o.items g) (target C' key f g o m e) w w')
    (mv : Moves C C' N X (star C' dealer key) (shownKey key) (s, f) (collected C N s j n o g (refill C' f g (itemSlots key.2 f g m e) j), f))
    (hj : j ∉ C) (new : ∀ z, Under F g z → s.desk.book.mark j z = none) :
    Link C C' X key dealer (collected C N s j n o g (refill C' f g (itemSlots key.2 f g m e) j)) f (update d g (some e))
      (collected C N { s with desk := D } j n o g out).desk w' := by
  have hk := (h.stored j kid hs).1
  have fh := fold_hold C N s.desk.book hk hj (o.items g) fun y hy => ⟨by simp [h.made], new y (under_items hy)⟩
  have po : Passed f o g := Holds.passed h.reach.1 ⟨n, h.reach.2.runs j n o rn, ps⟩
  have rs (i k) (a : s.runs i k = none) : (collected C N s j n o g (refill C' f g (itemSlots key.2 f g m e) j)).runs i k = none := by
    refine (put_apply (G := F.setting) ..).trans ?_; split_ifs; exacts [rfl, a]
  refine ⟨h.reach.step ok rewrites_star mv, (fold_key ..).trans (h.copy.trans (fold_key ..).symm), fun a => absurd (h.copy ▸ (fold_key ..).symm.trans a) hk,
    fun k a => h.pub k ((fold_key ..).symm.trans a), ?_, ?_, ?_, fun i kid' a => ⟨fun b => hk ((fold_key ..).symm.trans b), ?_⟩, fun i y a => ?_, hw.shared ▸ h.shared,
    fun a b => ?_, fun g' => ?_⟩
  · obtain ⟨⟨B, c, sh, mi⟩, V, sd, wi⟩ := w'
    obtain ⟨-, ⟨e₁, e₂⟩, e₃, -⟩ := hw
    dsimp only at e₁ e₂ e₃ ⊢
    rw [e₁, e₂, e₃, h.desk]; simp only [collected, fh, adjust]
  · simp only [collected, fh]; intro i k op a
    refine ⟨(h.listed i k op a).1, fun y hy => ?_⟩
    have := (h.listed i k op a).2 y hy
    by_cases hi : i = j
    · subst hi; simp only [update_self]; split_ifs; exacts [nofun, this]
    · simpa only [update_of_ne hi] using this
  · simp only [collected, fh]; exact h.made
  · by_cases hi : i = j
    · subst hi; simp only [collected, update_self, learn_key]; exact hw.key.trans (h.stored i kid' a).2
    · simp only [collected, update_of_ne hi, hw.others i hi]; exact (h.stored i kid' a).2
  · simp only [collected, fh] at a
    by_cases hi : i = j
    · subst hi
      simp only [update_self] at a
      by_cases hy : y ∈ o.items g
      · refine ⟨⟨kid, hs⟩, ?_, g, n, under_items hy, ps, (put_apply (G := F.setting) ..).trans (if_pos ⟨rfl, rfl⟩)⟩
        have := hw.mine y; rw [if_pos hy] at this
        simp only [collected, update_self]; exact sameAt_trans this (sameAt_symm (learn_at _ _ hy))
      · rw [if_neg hy] at a
        obtain ⟨b, c, g', n', u, ps', rn'⟩ := h.marks i y a
        refine ⟨b, ?_, g', n', u, ps', rs _ _ rn'⟩
        have := hw.mine y; rw [if_neg hy] at this
        simp only [collected, update_self]
        exact sameAt_trans this (sameAt_trans c (sameAt_symm (learn_off _ _ fun u' => a (new y u'))))
    · rw [update_of_ne hi] at a
      obtain ⟨b, c, g', n', u, ps', rn'⟩ := h.marks i y a
      exact ⟨b, by simp only [collected, update_of_ne hi, hw.others i hi]; exact c, g', n', u, ps', rs _ _ rn'⟩
  · obtain ⟨g₁, o₁, g₂, x, y, z⟩ := h.future (hw.shared ▸ a) b
    refine ⟨g₁, o₁, g₂, x, y, fun i => ?_⟩
    by_cases hi : i = j
    · subst hi; exact hw.key.trans (z i)
    · rw [hw.others i hi]; exact z i
  · by_cases hg : g' = g
    · subst hg
      refine ⟨fun a => by simp at a, fun e' a => ⟨o, m, po, hm, fun z hz => ?_⟩⟩
      obtain rfl : e = e' := by simpa using a
      rw [hw.book, hw.wires, if_pos hz]; exact ⟨.inr hz, rfl⟩
    · have off (z) (u : Under F g' z) : z ∉ o.items g := fun hz => hg (under_unique u (under_items hz))
      rw [update_of_ne hg]
      refine ⟨fun a z u => ?_, fun e' a => ?_⟩
      · rw [hw.book, hw.wires, if_neg (off z u)]
        exact ⟨fun b => b.elim ((h.drawn g').1 a z u).1 (off z u), ((h.drawn g').1 a z u).2⟩
      · obtain ⟨o', m', x, y, all⟩ := (h.drawn g').2 e' a
        refine ⟨o', m', x, y, fun z hz => ?_⟩
        rw [hw.book, hw.wires, if_neg (off z (under_items hz))]; exact ⟨.inl (all z hz).1, (all z hz).2⟩

end LargeTables.Run.Sim

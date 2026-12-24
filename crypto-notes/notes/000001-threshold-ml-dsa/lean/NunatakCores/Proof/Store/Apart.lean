import NunatakCores.Proof.Store.ApartRel
/-! # A blind attempt shows the same on originals and on copies -/
noncomputable section
namespace NunatakCores.Store
open Classical Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} {Q k : ℕ} {s : Seen p} (g : Bytes → Out) (key : Key)

theorem newCore_shift (v : p.Named) (f : Vec 6 Fq ≃ Vec 6 Fq) : (newCore v).map (fun x => f x.xi) = unif _ := by
  rw [← unif_map_equiv f]
  simp only [newCore, bind, pure, PMF.map_bind, PMF.pure_map, PMF.bind_const]
  rfl
theorem again_shift (B : Birth p) (f : Vec 5 Fq ≃ Vec 5 Fq) : B.again.map (fun x => f x.xi) = unif _ := by
  rw [← unif_map_equiv f]
  simp only [Birth.again, bind, pure, PMF.map_bind, PMF.pure_map, PMF.bind_const]
  rfl
theorem copied_iff {a : Name} (n : (s.tries a).number = some k) (c : Bool) : Copied (modes k (.blind c)) s a ↔ c = true := by
  simp only [Copied, n, Option.some.injEq, exists_eq_left', modes_at]
  cases c <;> simp [Mode.Copies]
/-- The cell that attempt `k` reads for an item that it holds is not yet drawn. -/
theorem Waits.home {c : Bool} {u : Cells p} (w : Waits k c s u) {a : Name} (n : (s.tries a).number = some k) {o : Pos p}
    (h : s.hold (itemAt (s.tries a).plan o) = .held a) :
    u (home (modes k (.blind c)) s a o) = lawOf s (itemAt (s.tries a).plan o) ∧
      (home (modes k (.blind c)) s a o = .copy a o ∨ home (modes k (.blind c)) s a o = orig (s.tries a).plan o) := by
  unfold Store.home
  split_ifs with e
  · exact ⟨(w a o n h).2 ((copied_iff n c).1 e), .inl rfl⟩
  · exact ⟨(w a o n h).1, .inr rfl⟩
/-- An opening by attempt `k`: a uniform value, or a shift of the value in a cell that is drawn now. -/
theorem opening {γ δ : Type} [Fintype γ] [Nonempty γ] {l : PMF δ} {put : δ → Val p} {f : Val p → γ}
    (hl : l.map (fun x => f (put x)) = unif γ) (P : Prop) [Decidable P] {i : Cell p} {u : Cells p} (hu : u i = l.map put) :
    ∃ v : δ → Cells p, (∀ x j, j ≠ i → v x j = u j) ∧
      lawWith (store fun _ => True) (if P then sample (unif γ) else f <$> getCell i : Prg p γ) u = l.map fun x => (f (put x), v x) := by
  split_ifs
  · exact ⟨fun _ => u, fun _ _ _ => rfl, by rw [lawWith_sample, ← hl, PMF.map_comp]; rfl⟩
  · exact ⟨fun x => update u i (.pure (put x)), fun _ _ e => update_of_ne e .., by
      rw [lawWith_map, law_get, hu, PMF.map_comp, PMF.map_comp]; rfl⟩

/-- The cells after a blind entry. -/
def entered' (c : Bool) (a : Name) (σ : Setting p) (u : Cells p) : Cells p :=
  update (if c then extend (.copy a) (laws σ) u else u) (.dither a) ((unif High).map asD)
theorem law_blind {c : Bool} {a π R} (h : s.Allows Q (.enter a π R)) (e : s.count = k) {u : (Name → Pair) × Cells p}
    (un : Unread s u.2) : onStore (fun _ => True) (code g key (modes k (.blind c)) (· = k)) (.enter a π R) s u =
      ((p.cells <$> unif (Vec 6 Fq)).bind fun own => Stock.key.map (own, ·)).map fun r =>
        (r.1, update u.1 a r.2, entered' c a (s.setting π R) u.2) := by
  have put : lawWith (store fun _ => True) (putItems ((Mode.blind c).target a π) (s.setting π R)) u.2 =
      .pure ((), if c then extend (.copy a) (laws (s.setting π R)) u.2 else u.2) := by
    cases c
    · rw [target_false, law_putItems_late (orig_injective π), un.extend h]; rfl
    · rw [target_true, law_putItems_late (copy_injective a)]; rfl
  simp only [onStore, code, e, modes_at, entering, lawWith_seq, lawWith_sample, PMF.bind_map, comp_def, put, PMF.pure_bind,
    putDither, law_put_late (fun _ => True) trivial, lawWith_pure, PMF.map_bind, PMF.pure_map, PMF.map_comp, entered']
  rfl
theorem entered_item (c : Bool) (a : Name) (σ : Setting p) (u : Cells p) {i : Cell p} (h : ∀ o, i ≠ .copy a o) (h' : i ≠ .dither a) :
    entered' c a σ u i = u i := by
  rw [entered', update_of_ne h']
  split_ifs
  · exact extend_apply' _ _ _ fun ⟨o, e⟩ => h o e.symm
  · rfl
theorem Rel.enter {c c' : Bool} {u u' : (Name → Pair) × Cells p} (rel : Rel k c c' s u u') (w : s.Wf Q) {a π R}
    (h : s.Allows Q (.enter a π R)) (e : s.count = k) (own : Option (Vec 6 ℕ)) (m : Pair) :
    Rel k c c' (s.note (.enter a π R) own) (update u.1 a m, entered' c a (s.setting π R) u.2)
      (update u'.1 a m, entered' c' a (s.setting π R) u'.2) := by
  have none (a') : (s.tries a').number ≠ some k := fun n => absurd (w.below a' k n) (by omega)
  have same (i) : u.2 i = u'.2 i := rel.agree i fun ⟨a', n, _⟩ => none a' n
  have un := rel.unread e.le
  have t : (s.note (.enter a π R) own).tries a = { number := s.count, plan := π, setting := s.setting π R, own } := update_self ..
  have waits (c : Bool) (u : Cells p) (un : Unread s u) : Waits k c (s.note (.enter a π R) own) (entered' c a (s.setting π R) u) := by
    intro a' o n _
    obtain rfl : a' = a := by
      by_contra f
      exact none a' ((congrArg Try.number (update_of_ne f ..)).symm.trans n)
    have l := live_of_takes (h.2.2 _ (names_at π o))
    rw [t, lawOf_note h _ l.born]
    refine ⟨(entered_item c a' _ u (i := .item (itemAt π o)) nofun nofun).trans (un _ l), fun z => ?_⟩
    rw [entered', update_of_ne (show Cell.copy a' o ≠ .dither a' from nofun), if_pos z, (copy_injective _).extend_apply, laws_setting]
  refine ⟨by rw [rel.masks], fun i hi => ?_, fun z => absurd z (by show ¬ s.count + 1 ≤ k; omega), waits c _ un,
    waits c' _ fun y hy => (same _).symm.trans (un y hy)⟩
  by_cases d : i = .dither a
  · simp only [d, entered', update_self]
  · have f (o) : i ≠ .copy a o := fun z => hi ⟨a, by rw [t, e], .inl ⟨o, z⟩⟩
    exact (entered_item _ _ _ _ f d).trans ((same i).trans (entered_item _ _ _ _ f d).symm)

theorem apart_step {c c' : Bool} {x : Ask p} {u u' : (Name → Pair) × Cells p} (w : s.Wf Q) (h : s.Allows Q x)
    (rel : Rel k c c' s u u') (d : ¬ Whole k s) :
    Coupled (fun r r' => Whole k (s.note x r.1) ∨ r.1 = r'.1 ∧ Rel k c c' (s.note x r.1) r.2 r'.2) 1 0
      (onStore (fun _ => True) (code g key (modes k (.blind c)) (· = k)) x s u)
      (onStore (fun _ => True) (code g key (modes k (.blind c')) (· = k)) x s u') := by
  by_cases e : (∃ a π R, x = .enter a π R) ∧ s.count = k
  · obtain ⟨⟨a, π, R, rfl⟩, e⟩ := e
    have un := rel.unread e.le
    have un' : Unread s u'.2 := fun y hy => (rel.agree _ fun ⟨a', n, _⟩ => absurd (w.below a' k n) (by omega)).symm.trans (un y hy)
    rw [law_blind g key h e un, law_blind g key h e un']
    exact coupled_maps _ _ _ fun r => .inr ⟨rfl, rel.enter w h e r.1 r.2⟩
  by_cases e' : ∀ a, about x = some a → (s.tries a).number ≠ some k
  · exact (rel.other g key w h e e').mono (fun _ _ => .inr) le_rfl le_rfl
  push Not at e'
  obtain ⟨a, ab, n⟩ := e'
  have off {c : Bool} {o : Pos p} {u v : Cells p} (wt : Waits k c s u) (hy : s.hold (itemAt (s.tries a).plan o) = .held a)
      (hv : ∀ j, j ≠ home (modes k (.blind c)) s a o → v j = u j) (i) (h1 : i ≠ .copy a o) (h2 : i ≠ orig (s.tries a).plan o) :
      v i = u i := hv i fun z => (wt.home n hy).2.elim (fun y => h1 (z.trans y)) fun y => h2 (z.trans y)
  cases x <;> cases ab
  · exact .of_forall _ fun _ _ r => .inl (.of_spoil n _)
  · rename_i msg ρ
    have fl : ∃ j, (s.tries a).number = some j ∧ j = k := ⟨k, n, rfl⟩
    simp only [onStore, code, if_pos fl, lawWith_map, lawWith_sample, PMF.map_comp]
    refine coupled_maps _ _ _ fun v => .inr ⟨rfl, rel.masks, fun i hi => rel.agree i fun z => hi (z.note h _), fun z => ?_,
      rel.left.keep h _ e fun _ _ _ _ _ => ⟨rfl, rfl⟩, rel.right.keep h _ e fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩
    exact absurd ((w.below a k n).trans_le z) (lt_irrefl k)
  · rename_i b ch
    have hy : s.hold (itemAt (s.tries a).plan b.succ) = .held a := h.2
    have hl : (newCore (s.named ((s.tries a).plan.block b))).map
        (fun x => (fun v : Val p => lowOf (p := p) key.2 (s.tries a).round.J ch v.2.1.xi) (asC x)) = unif _ :=
      newCore_shift _ ((Equiv.addRight ((16 : Fq) • p.moved (s.tries a).round.J)).trans
        (Equiv.subRight ((16 : Fq) • scale ch (modq key.2.2))))
    obtain ⟨v, hv, e1⟩ := opening (f := fun v : Val p => lowOf (p := p) key.2 (s.tries a).round.J ch v.2.1.xi) hl
      (Copied (modes k (.blind c)) s a ∧ (s.tries a).chal ≠ some ch) (rel.left.home n hy).1
    obtain ⟨v', hv', e2⟩ := opening (f := fun v : Val p => lowOf (p := p) key.2 (s.tries a).round.J ch v.2.1.xi) hl
      (Copied (modes k (.blind c')) s a ∧ (s.tries a).chal ≠ some ch) (rel.right.home n hy).1
    simp only [onStore, code, lawWith_map, e1, e2, PMF.map_comp]
    exact coupled_maps _ _ _ fun z => .inr ⟨rfl, rel.read w h _ n (o := b.succ) rfl rfl rfl (off rel.left hy (hv z))
      (off rel.right hy (hv' z))⟩
  · rename_i ch
    have hy : s.hold (itemAt (s.tries a).plan 0) = .held a := h.2
    have hl : (s.births (s.tries a).plan.nonce).again.map
        (fun x => (fun v : Val p => v.1.xi + (8 : Fq) • scale ch (modq key.2.1)) (asN x)) = unif _ :=
      again_shift _ (Equiv.addRight ((8 : Fq) • scale ch (modq key.2.1)))
    obtain ⟨v, hv, e1⟩ := opening (f := fun v : Val p => v.1.xi + (8 : Fq) • scale ch (modq key.2.1)) hl
      (Copied (modes k (.blind c)) s a ∧ (s.tries a).chal ≠ some ch) (rel.left.home n hy).1
    obtain ⟨v', hv', e2⟩ := opening (f := fun v : Val p => v.1.xi + (8 : Fq) • scale ch (modq key.2.1)) hl
      (Copied (modes k (.blind c')) s a ∧ (s.tries a).chal ≠ some ch) (rel.right.home n hy).1
    simp only [onStore, code, lawWith_map, e1, e2, PMF.map_comp]
    exact coupled_maps _ _ _ fun z => .inr ⟨rfl, rel.read w h _ n (o := 0) rfl rfl rfl (off rel.left hy (hv z))
      (off rel.right hy (hv' z))⟩
  · exact (d (.of_release h n)).elim

theorem apart : Apart := by
  intro p Q k g key α D F one
  have le (c c' : Bool) : worth g key (modes k (.blind c)) (· = k) Q (fun _ => True) D (onLost k F) ≤
      worth g key (modes k (.blind c')) (· = k) Q (fun _ => True) D (onLost k F) :=
    value_le (Rel := Rel k c c') (Doom := Whole k) (fun _ _ r _ h d => d.note h r) (fun _ _ _ _ w h rel d => apart_step g key w h rel d)
      ⟨rfl, fun _ _ => rfl, fun _ => unread_first, nofun, nofun⟩ D (fun r => mul_le_one' (one r) (ind_le_one _))
      fun a _ w d => d.onLost_zero F a w
  exact le_antisymm (le _ _) (le _ _)
end NunatakCores.Store

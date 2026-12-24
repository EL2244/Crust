import NunatakCores.Plain.Proof.Store.ApartRel
import NunatakCores.Proof.Store.Apart
/-! # A blind attempt shows the same on originals and on copies -/
noncomputable section
namespace NunatakCores.Plain.Store
open Classical Function Common Common.KeyOnly
open NunatakCores.Store hiding lawOf laws laws_setting Mode modes mix_eq Copied home putItems getDraw reading entering lowOf code Touched
  within_putItems within_getDraw within_reading target_real target_copy target_redraw target_false target_true within_code worth worth_late
  Link Flat Apart stepBlind_of value_image each_laws law_putItems law_reading
  Marks newHold hold_note about entered lawOf_note count_note count_le try_note Live live_of_takes touched_about touched_own touched_other
  Unread unread_first law_nonce law_block born_law Whole Dead Waits Rel again_shift copied_iff entered' law_blind entered_item apart_step apart
  number_back marks_other held_back not_copy not_item modes_below modes_at modes_ne code_congr law_putItems_late unread_run redraw_eq hold_final
  tries_final all_final
open scoped ENNReal
variable {p : Profile} {ω : Widths} {Q k : ℕ} {s : Seen p} (g : Bytes → Out) (key : Key)

theorem again_shift (B : Born p) (f : Vec 5 Fq ≃ Vec 5 Fq) : B.again.map (fun x => f x.xi) = unif _ := by
  rw [← unif_map_equiv f]
  obtain ⟨v, _ | a⟩ := B <;> simp only [Born.again, newNonce, bind, pure, PMF.map_bind, PMF.pure_map, PMF.bind_const] <;> rfl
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
/-- The cells after a blind entry. -/
def entered' (c : Bool) (a : Name) (σ : Start p) (u : Cells p) : Cells p :=
  update (if c then extend (.copy a) (laws σ) u else u) (.dither a) ((unif High).map asD)
theorem law_blind {c : Bool} {a π} (h : s.Allows ω Q (.enter a π)) (e : s.count = k) {u : (Name → Pair) × Cells p}
    (un : Unread s u.2) : onStore (fun _ => True) (code ω g key (modes k (.blind c)) (· = k) (turnAt k .put)) (.enter a π) s u =
      ((unif (Vec 6 Fq)).bind fun own => ω.masks.map (own, ·)).map fun r =>
        (r.1, update u.1 a r.2, entered' c a (s.start π) u.2) := by
  have put : lawWith (store fun _ => True) (putItems ((Mode.blind c).target a π) (s.start π)) u.2 =
      .pure ((), if c then extend (.copy a) (laws (s.start π)) u.2 else u.2) := by
    cases c
    · rw [target_false, law_putItems_late (orig_injective π), un.extend h]; rfl
    · rw [target_true, law_putItems_late (copy_injective a)]; rfl
  simp only [onStore, code, e, modes_at, entering, lawWith_seq, lawWith_sample, PMF.bind_map, comp_def, put, PMF.pure_bind,
    putDither, law_put_late (fun _ => True) trivial, lawWith_pure, PMF.map_bind, PMF.pure_map, PMF.map_comp, entered']
  rfl
theorem entered_item (c : Bool) (a : Name) (σ : Start p) (u : Cells p) {i : Cell p} (h : ∀ o, i ≠ .copy a o) (h' : i ≠ .dither a) :
    entered' c a σ u i = u i := by
  rw [entered', update_of_ne h']
  split_ifs
  · exact extend_apply' _ _ _ fun ⟨o, e⟩ => h o e.symm
  · rfl
theorem Rel.enter {c c' : Bool} {u u' : (Name → Pair) × Cells p} (rel : Rel k c c' s u u') (w : s.Wf ω Q) {a π}
    (h : s.Allows ω Q (.enter a π)) (e : s.count = k) (own : Vec 6 Fq) (m : Pair) :
    Rel k c c' (s.note (.enter a π) own) (update u.1 a m, entered' c a (s.start π) u.2)
      (update u'.1 a m, entered' c' a (s.start π) u'.2) := by
  have none (a') : (s.tries a').number ≠ some k := fun n => absurd (w.below a' k n) (by omega)
  have same (i) : u.2 i = u'.2 i := rel.agree i fun ⟨a', n, _⟩ => none a' n
  have un := rel.unread e.le
  have t : (s.note (.enter a π) own).tries a = { number := s.count, plan := π, own } := update_self ..
  have waits (c : Bool) (u : Cells p) (un : Unread s u) : Waits k c (s.note (.enter a π) own) (entered' c a (s.start π) u) := by
    intro a' o n _
    obtain rfl : a' = a := by
      by_contra f
      exact none a' ((congrArg Try.number (update_of_ne f ..)).symm.trans n)
    have l := live_of_takes (h.2.2 _ (names_at π o))
    rw [t, lawOf_note h _ l.born nofun]
    refine ⟨(entered_item c a' _ u (i := .item (itemAt π o)) nofun nofun).trans (un _ l), fun z => ?_⟩
    rw [entered', update_of_ne (show Cell.copy a' o ≠ .dither a' from nofun), if_pos z, (copy_injective _).extend_apply, laws_setting]
  refine ⟨by rw [rel.masks], fun i hi => ?_, fun z => absurd z (by show ¬ s.count + 1 ≤ k; omega), waits c _ un,
    waits c' _ fun y hy => (same _).symm.trans (un y hy)⟩
  by_cases d : i = .dither a
  · simp only [d, entered', update_self]
  · have f (o) : i ≠ .copy a o := fun z => hi ⟨a, by rw [t, e], .inl ⟨o, z⟩⟩
    exact (entered_item _ _ _ _ f d).trans ((same i).trans (entered_item _ _ _ _ f d).symm)

/-- The cells after `g` has shown on the nonce of attempt `k`. -/
def arced (c : Bool) (a m : Name) (l : PMF (Val p)) (u : Cells p) : Cells p :=
  update (if c then update u (.copy a 0) l else u) (.item (.nonce m)) l
theorem law_arc {c : Bool} {u : (Name → Pair) × Cells p} (w : s.Wf ω Q) {m a : Name} (ha : s.hold (.nonce m) = .held a)
    (n : (s.tries a).number = some k) (v U) :
    onStore (fun _ => True) (code ω g key (modes k (.blind c)) (· = k) (turnAt k .put)) (.arc m v U) s u =
      (unif _).map fun r => (r, u.1, arced c a m ((turned (s.births m).first v U r).map asN) u.2) := by
  have t : turnAt k .put (s.tries a).number = .put := if_pos n
  cases c <;>
    simp only [onStore, code, Seen.holder_eq ha, t, arcing, home, copied_iff n, lawWith_seq, lawWith_map, lawWith_sample, PMF.bind_map,
      comp_def, law_put_late (fun _ => True) trivial, PMF.pure_bind, lawWith_pure, PMF.pure_map, PMF.map_bind, PMF.bind_bind, arced, orig,
      itemAt_zero, (w.holder ha).2, Bool.false_eq_true, if_false, if_true] <;> rfl
theorem Rel.arc {c c' : Bool} {u u' : (Name → Pair) × Cells p} (rel : Rel k c c' s u u') (w : s.Wf ω Q) {m a : Name} {v U}
    (h : s.Allows ω Q (.arc m v U)) (ha : s.hold (.nonce m) = .held a) (n : (s.tries a).number = some k) (r) :
    Rel k c c' (s.note (.arc m v U) r) (u.1, arced c a m ((turned (s.births m).first v U r).map asN) u.2)
      (u'.1, arced c' a m ((turned (s.births m).first v U r).map asN) u'.2) := by
  have off (c : Bool) (l) (u : Cells p) {i} (h1 : i ≠ .copy a 0) (h2 : i ≠ .item (.nonce m)) : arced c a m l u i = u i := by
    rw [arced, update_of_ne h2]; split_ifs
    exacts [update_of_ne h1 .., rfl]
  have waits {c : Bool} {u : Cells p} (wt : Waits k c s u) :
      Waits k c (s.note (.arc m v U) r) (arced c a m ((turned (s.births m).first v U r).map asN) u) := by
    intro a' o n' hy
    obtain rfl := w.unique a a' k n n'
    have pn := (w.holder ha).2
    change s.hold (itemAt (s.tries a).plan o) = _ at hy
    show _ = lawOf _ (itemAt (s.tries a).plan o) ∧ (_ → _ = lawOf _ (itemAt (s.tries a).plan o))
    induction o using Fin.cases with
    | zero =>
      have l : lawOf (s.note (.arc m v U) r) (.nonce m) = (turned (s.births m).first v U r).map asN := by
        simp only [lawOf, Seen.note, update_self, turned]
      simp only [Seen.note] at l ⊢
      rw [itemAt_zero, pn, l]
      exact ⟨update_self .., fun e => by rw [arced, update_of_ne (by nofun), if_pos e, update_self]⟩
    | succ b =>
      rw [off c _ u (i := .copy a b.succ) (fun e => Fin.succ_ne_zero b (copy_injective a e)) nofun]
      exact ⟨(off c _ u (i := .item (.block _)) nofun nofun).trans (wt a _ n hy).1, (wt a _ n hy).2⟩
  refine ⟨rel.masks, fun i hi => ?_, fun z => absurd ((w.below a k n).trans_le z) (lt_irrefl k), waits rel.left, waits rel.right⟩
  by_cases e : i = .item (.nonce m)
  · simp only [e, arced, update_self]
  · have f : i ≠ .copy a 0 := fun z => hi ⟨a, n, .inl ⟨0, z⟩⟩
    exact (off _ _ _ f e).trans ((rel.agree i fun z => hi (z.note h r)).trans (off _ _ _ f e).symm)

theorem apart_step {c c' : Bool} {x : Ask p} {u u' : (Name → Pair) × Cells p} (w : s.Wf ω Q) (h : s.Allows ω Q x)
    (rel : Rel k c c' s u u') (d : ¬ Whole k s) :
    Coupled (fun r r' => Whole k (s.note x r.1) ∨ r.1 = r'.1 ∧ Rel k c c' (s.note x r.1) r.2 r'.2) 1 0
      (onStore (fun _ => True) (code ω g key (modes k (.blind c)) (· = k) (turnAt k .put)) x s u)
      (onStore (fun _ => True) (code ω g key (modes k (.blind c')) (· = k) (turnAt k .put)) x s u') := by
  by_cases e : (∃ a π, x = .enter a π) ∧ s.count = k
  · obtain ⟨⟨a, π, rfl⟩, e⟩ := e
    have un := rel.unread e.le
    have un' : Unread s u'.2 := fun y hy => (rel.agree _ fun ⟨a', n, _⟩ => absurd (w.below a' k n) (by omega)).symm.trans (un y hy)
    rw [law_blind g key h e un, law_blind g key h e un']
    exact coupled_maps _ _ _ fun r => .inr ⟨rfl, rel.enter w h e r.1 r.2⟩
  by_cases e' : ∀ a, about s x = some a → (s.tries a).number ≠ some k
  · exact (rel.other g key _ w h e e').mono (fun _ _ => .inr) le_rfl le_rfl
  push Not at e'
  obtain ⟨a, ab, n⟩ := e'
  have off {c : Bool} {o : Pos p} {u v : Cells p} (wt : Waits k c s u) (hy : s.hold (itemAt (s.tries a).plan o) = .held a)
      (hv : ∀ j, j ≠ home (modes k (.blind c)) s a o → v j = u j) (i) (h1 : i ≠ .copy a o) (h2 : i ≠ orig (s.tries a).plan o) :
      v i = u i := hv i fun z => (wt.home n hy).2.elim (fun y => h1 (z.trans y)) fun y => h2 (z.trans y)
  cases x <;> cases ab
  · rename_i m v U
    obtain ⟨a, ha⟩ := h.1
    have law {c : Bool} {u : (Name → Pair) × Cells p} := law_arc (ω := ω) g key (c := c) (u := u) w ha (Seen.holder_eq ha ▸ n) v U
    rw [law, law]
    exact coupled_maps _ _ _ fun r => .inr ⟨rfl, rel.arc w h ha (Seen.holder_eq ha ▸ n) r⟩
  · exact .of_forall _ fun _ _ r => .inl (.of_spoil n _)
  · rename_i msg ρ
    have fl : ∃ j, (s.tries a).number = some j ∧ j = k := ⟨k, n, rfl⟩
    simp only [onStore, code, if_pos fl, lawWith_map, lawWith_sample, PMF.map_comp]
    refine coupled_maps _ _ _ fun v => .inr ⟨rfl, rel.masks, fun i hi => rel.agree i fun z => hi (z.note h _), fun z => ?_,
      rel.left.keep h _ e nofun fun _ _ _ _ _ => ⟨rfl, rfl⟩, rel.right.keep h _ e nofun fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩
    exact absurd ((w.below a k n).trans_le z) (lt_irrefl k)
  · rename_i b ch
    have hy : s.hold (itemAt (s.tries a).plan b.succ) = .held a := h.2
    have hl : (newCore (s.named ((s.tries a).plan.block b))).map
        (fun x => (fun v : Val p => lowOf key.2 (s.scene ω key.1.2 a (s.tries a).known).D ch v.2.1.xi) (asC x)) = unif _ :=
      newCore_shift _ ((Equiv.addRight ((16 : Fq) • (s.scene ω key.1.2 a (s.tries a).known).D)).trans
        (Equiv.subRight ((16 : Fq) • scale ch (modq key.2.2))))
    obtain ⟨v, hv, e1⟩ := opening (f := fun v : Val p => lowOf key.2 (s.scene ω key.1.2 a (s.tries a).known).D ch v.2.1.xi) hl
      (Copied (modes k (.blind c)) s a ∧ (s.tries a).chal ≠ some ch) (rel.left.home n hy).1
    obtain ⟨v', hv', e2⟩ := opening (f := fun v : Val p => lowOf key.2 (s.scene ω key.1.2 a (s.tries a).known).D ch v.2.1.xi) hl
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

theorem apart {α : Type} (D : Asker p α) {F : α × Seen p → ℝ≥0∞} (one : ∀ r, F r ≤ 1) (c c' : Bool) :
      worth ω g key (modes k (.blind c)) (· = k) (turnAt k .put) Q (fun _ => True) D (onLost k F) ≤
      worth ω g key (modes k (.blind c')) (· = k) (turnAt k .put) Q (fun _ => True) D (onLost k F) :=
    value_le (Rel := Rel k c c') (Doom := Whole k) (fun _ _ r _ h d => d.note h r) (fun _ _ _ _ w h rel d => apart_step g key w h rel d)
      ⟨rfl, fun _ _ => rfl, fun _ => unread_first, nofun, nofun⟩ D (fun r => mul_le_one' (one r) (ind_le_one _))
      fun a _ w d => d.onLost_zero F a w
end NunatakCores.Plain.Store

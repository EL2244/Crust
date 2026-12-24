import Refine.StatelessKeygen.Proof.ReadHeld
import Refine.StatelessKeygen.Proof.KeySets
/-! # The final state, read from a disk -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 Gives branch_ok branch_err try_err)
open Refine.Nunatak (RustTag)

variable (r : bytes.Reader) (i : Inside r)
include i

omit i in
theorem grid_set {T : Type} [Inhabited T] (t : Std.Array (Std.Array T 4#usize) 4#usize) (W k : Usize) (hW : W.val < 4)
    (hk : k.val < 4) (u : T) (a b : ℕ) : ((t.set W ((t.val[W.val]!).set k u)).val[a]!).val[b]! =
      if a = W.val ∧ b = k.val then u else (t.val[a]!).val[b]! := by
  rw [Array.set_val_eq, Nunatak.set_at _ _ _ _ (by simpa using hW)]
  by_cases c : a = W.val
  · rw [if_pos c, Array.set_val_eq, Nunatak.set_at _ _ _ _ (by simpa using hk), c]; simp
  · rw [if_neg c, if_neg fun d => c d.1]
omit i in
theorem sets_update {t : RustSets} {s : RustSums} (g : GoodSets t s) (W k : Usize) (hW : W.val < 4) (hk : k.val < 4)
    (u : alloc.vec.Vec RustTag) (h : Std.Array U8 64#usize) (hu : u.val.length = 2816 ∧ ∀ x ∈ u.val, Low x.val) :
    let t' := t.set W ((t.val[W.val]!).set k u); let s' := s.set W ((s.val[W.val]!).set k (some h))
    GoodSets t' s' ∧ toSets t' s' = (toSets t s).put W.val k.val (tagged u.val, bytes h.val) := by
  refine ⟨fun a ha b hb => ?_, funext₂ fun a b => ?_⟩
  · rw [grid_set t W k hW hk, grid_set s W k hW hk]
    by_cases c : a = W.val ∧ b = k.val
    · rw [if_pos c, if_pos c]; exact (if_neg (by simp)).mpr hu
    · rw [if_neg c, if_neg c]; exact g a ha b hb
  · simp only [toSets, Sets.put, grid_set t W k hW hk, grid_set s W k hW hk]
    by_cases c : a = W.val ∧ b = k.val
    · simp only [c, hW, hk, and_self, if_true, Option.map_some]
    · simp only [c, if_false]
/-- The fields of a final state that reading sets leaves alone. -/
def SameLast (a b : keygen.disk.Last) : Prop := b.replies = a.replies ∧ b.finals = a.finals
theorem read_set_into (s : keygen.disk.Last) (W g lower : Usize) (hW : W.val < 4) (hg : g.val < 4) (hl : lower.val < 4)
    (good : GoodSets s.tags s.sums) : keygen.disk.Last.read_set s W g lower r ⦃
      Into r (readSet (toSets s.tags s.sums W.val lower.val)) fun s' x => SameLast s s' ∧ GoodSets s'.tags s'.sums ∧
        toSets s'.tags s'.sums = x.elim (toSets s.tags s.sums) ((toSets s.tags s.sums).put W.val g.val) ⦄ := by
  have sets : keygen.disk.SET_BYTES = ok 76032#usize := ok_of _ (by unfold keygen.disk.SET_BYTES; step*)
  have ix {T : Type} [Inhabited T] (a : Std.Array T 4#usize) (k : Usize) (h : k.val < 4) : a.index_usize k = ok a.val[k.val]! := by
    simp [Array.index_usize, h]
  have mx {T : Type} [Inhabited T] (a : Std.Array T 4#usize) (k : Usize) (h : k.val < 4) :
      a.index_mut_usize k = ok (a.val[k.val]!, a.set k) := by simp [Array.index_mut_usize, ix a k h]
  have up {T : Type} (a : Std.Array T 4#usize) (k : Usize) (h : k.val < 4) (x : T) : a.update k x = ok (a.set k x) := by
    simp [Array.update, h]; rfl
  have same {T : Type} [Inhabited T] (a : Std.Array T 4#usize) (k : Usize) (h : k.val < 4) : a.set k a.val[k.val]! = a := by
    apply Std.Array.ext; simp [h]
  have ms : massert (g < 4#usize) = ok () := by simp [massert, hg]
  unfold keygen.disk.Last.read_set readSet
  refine into_try (byte_took r i) fun v _ r₁ e i₁ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  split
  · exact into_ok ⟨⟨rfl, rfl⟩, good, rfl⟩ i₁
  · simp only [bind_tc_ok, sets]
    refine into_try (take_took r₁ 76032#usize i₁) fun x _ r₂ ⟨e, _⟩ i₂ => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine spec_bind (read_key_tags_spec x) fun o ho => ?_
    cases o with
    | none =>
      rw [must_no ho]
      simp only [core.option.Option.ok_or, bind_tc_ok, branch_err, try_err]
      exact into_err i₂
    | some u =>
      rw [must_yes ho.1]
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, core.option.Option.ok_or, ix _ _ hW, ms, mx _ _ hW, mx _ _ hg,
        same _ _ hW, same _ _ hg]
      refine into_try (view_took r₂ i₂) fun h _ r₃ e i₃ => ?_
      subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, up _ _ hg]
      have := sets_update good W g hW hg u h ho.2.2
      exact into_ok ⟨⟨rfl, rfl⟩, this.1, ho.2.1 ▸ this.2⟩ i₃
  · have e : toSets s.tags s.sums W.val lower.val = ((s.sums.val[W.val]!).val[lower.val]!).map fun h =>
        (tagged ((s.tags.val[W.val]!).val[lower.val]!).val, bytes h.val) := if_pos ⟨hW, hl⟩
    have gd := good _ hW _ hl
    simp only [uncurry_apply_pair, bind_tc_ok, ix _ _ hW, ix _ _ hl, ms, mx _ _ hW, mx _ _ hg,
      same _ _ hW, same _ _ hg, up _ _ hg, vec_copy, e]
    cases c : (s.sums.val[W.val]!).val[lower.val]! with
    | none => rw [must_no (by simp)]; exact into_err i₁
    | some h =>
      rw [c, if_neg (by simp)] at gd
      rw [must_yes (by simp)]
      have := sets_update good W g hW hg _ h gd
      exact into_ok ⟨⟨rfl, rfl⟩, this.1, this.2⟩ i₁
  · rename_i h0 h1 h2
    have h0 : v ≠ 0#u8 := h0
    have h1 : v ≠ 1#u8 := h1
    have h2 : v ≠ 2#u8 := h2
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ v.val by scalar_tac)
    rw [hn]; exact into_err i₁
theorem read_both_into (s : keygen.disk.Last) (me W : Usize) (hm : me.val < 4) (hW : W.val < 4) (ne : W.val ≠ me.val)
    (good : GoodSets s.tags s.sums) (none' : ∀ g, toSets s.tags s.sums W.val g = none) : keygen.disk.Last.read_both s me W r ⦃
      Into r (do let a ← readSet none; let b ← readSet a; pure (a, b)) fun s' x => SameLast s s' ∧ GoodSets s'.tags s'.sums ∧
        toSets s'.tags s'.sums = fun w g => if w = W.val then
          if g = (givers me.val W.val).1 then x.1 else if g = (givers me.val W.val).2 then x.2 else none
        else toSets s.tags s.sums w g ⦄ := by
  obtain ⟨-, lt, l4, -⟩ := givers_facts hm hW ne
  unfold keygen.disk.Last.read_both
  refine spec_bind (givers_spec me W hm hW ne) fun g ⟨g0, g1⟩ => ?_
  have i0 : g.index_usize 0#usize = ok g.val[0]! := by simp [Array.index_usize]
  have i1 : g.index_usize 1#usize = ok g.val[1]! := by simp [Array.index_usize]
  simp only [bind_tc_ok, i0, i1]
  generalize g.val[0]! = a at *
  generalize g.val[1]! = b at *
  rw [← g0, ← g1] at lt ⊢
  rw [← g1] at l4
  refine spec_bind (read_set_into r i s W a a hW (by omega) (by omega) good) ?_
  rintro ⟨y, s₁, r₁⟩ g
  rw [none'] at g
  obtain ⟨k1, k2, ⟨x, rfl, e, f1, f2, f3⟩ | ⟨rfl, e⟩⟩ := g.cases
  · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine spec_mono (read_set_into r₁ k2 s₁ W b a hW l4 (by omega) f2) fun z g => Took.next e k1 ?_
    have ea : toSets s₁.tags s₁.sums W.val a.val = x := by rw [f3]; cases x <;> simp [none', Sets.put]
    rw [ea] at g
    refine Took.map g fun s₂ y ⟨h1, h2, h3⟩ => ⟨⟨h1.1.trans f1.1, h1.2.trans f1.2⟩, h2, funext₂ fun w k => ?_⟩
    rw [h3, f3]
    have : a.val ≠ b.val := by omega
    by_cases w = W.val <;> by_cases k = a.val <;> by_cases k = b.val <;> cases x <;> cases y <;> simp_all [Sets.put]
  · simp only [uncurry_apply_pair, branch_err, try_err, bind_tc_ok]
    exact (spec_ok _).2 (Took.stop e k1 k2)
theorem last_read_took (me : Usize) (hm : me.val < 4) : keygen.disk.Last.read me r ⦃ y r' =>
    Took r (Last.read me.val) (fun a b => toLast a = b ∧ GoodLast a) y r' ⦄ := by
  unfold keygen.disk.Last.read Last.read
  refine took_try (read_replies_took r i) fun x _ r₁ ⟨e, hx⟩ i₁ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine took_try (read_sigs_took r₁ i₁) fun f _ r₂ ⟨e, hf⟩ i₂ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, keys.no_key_tags, keys.no_sets]
  have e (W : ℕ) : (do let a ← readSet none; let b ← readSet a; pure (W, a, b) : Reads _) =
      (W, ·) <$> (do let a ← readSet none; let b ← readSet a; pure (a, b)) := by
    simp only [reads_map, reads_assoc, reads_pure]
  simp only [e]
  unfold keygen.disk.Last.read_sets keygen.disk.Last.read_sets_loop
  rw [parties_eq]
  refine spec_bind (others_loop me _ (fun s W r => keygen.disk.Last.read_both s me W r)
    (fun _ => do let a ← readSet none; let b ← readSet a; pure (a, b))
    (fun s l => s.replies = x ∧ s.finals = f ∧ GoodSets s.tags s.sums ∧ toSets s.tags s.sums = fun W g => (l.lookup W).bind fun y =>
      if g = (givers me.val W).1 then y.1 else if g = (givers me.val W).2 then y.2 else none) _ i₂ ⟨rfl, rfl, ?_, ?_⟩ ?_ ?_ ?_) ?_
  · intro a ha b hb
    interval_cases a <;> interval_cases b <;> exact (if_pos rfl).mpr rfl
  · funext a b
    by_cases c : a < 4 ∧ b < 4
    · obtain ⟨ha, hb⟩ := c
      interval_cases a <;> interval_cases b <;> rfl
    · exact if_neg c
  · rintro s W r l hW ne i ⟨h1, h2, h3, h4⟩ hl
    have no : l.lookup W.val = none := List.lookup_eq_none_iff.2 fun x hx => by have := hl x hx; simp; omega
    refine spec_mono (read_both_into r i s me W hm hW ne h3 fun g => by rw [h4]; simp [no]) fun z g => Took.imp g ?_
    rintro s' y ⟨k1, k2, k3⟩
    refine ⟨k1.1.trans h1, k1.2.trans h2, k2, funext₂ fun a b => ?_⟩
    rw [k3, h4, lookup_snoc l _ _ hl]
    dsimp only
    split_ifs <;> simp_all
  · intro k it it' s r l _ en
    simp only [keygen.disk.Last.read_sets_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    split
    · congr 1; funext ⟨y, _, _⟩; cases y <;> simp only [uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok]
    · rfl
  · intros; simp only [keygen.disk.Last.read_sets_loop.body, *, bind_tc_ok, uncurry_apply_pair]
  rintro ⟨y, s, r₃⟩ g
  obtain ⟨k1, k2, ⟨l, rfl, e, h1, h2, h3, h4⟩ | ⟨rfl, e⟩⟩ := g.cases
  · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine spec_mono (took_try (read_flag_took r₃ k2) fun b _ r₄ e i₄ => ?_) fun ⟨_, _⟩ g => Took.next e k1 g
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact took_ok ⟨by rw [toLast, h1, h2, h4], h1 ▸ hx, h2 ▸ hf, h3⟩ i₄
  · simp only [uncurry_apply_pair, branch_err, try_err, bind_tc_ok]
    exact (spec_ok _).2 (Took.stop e k1 k2)

end Refine.StatelessKeygen

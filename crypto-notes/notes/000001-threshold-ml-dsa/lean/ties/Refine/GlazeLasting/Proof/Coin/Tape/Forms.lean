import Refine.GlazeLasting.Proof.Coin.Tape.Small
import Refine.Glaze.Proof.Comb
/-! # The forms of the comb -/
noncomputable section
namespace Refine.GlazeLasting.Coin
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting ControlFlow
open Glaze (F)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)

/-- One pass on one bit. -/
def pass (bit : ℕ) (f : ℕ → F) (s : ℕ) : F := if s &&& bit ≠ 0 then f s - f (s ^^^ bit) else f s
theorem hat_three (f : ℕ → F) : ∀ s < 8, pass 4 (pass 2 (pass 1 f)) s = hat 3 f s := by
  intro s hs
  interval_cases s <;> simp +decide [pass, hat, Finset.sum_range_succ, List.range_succ, List.filter_cons] <;> ring
theorem hat_four (f : ℕ → F) : ∀ s < 16, pass 8 (pass 4 (pass 2 (pass 1 f))) s = hat 4 f s := by
  intro s hs
  interval_cases s <;> simp +decide [pass, hat, Finset.sum_range_succ, List.range_succ, List.filter_cons] <;> ring

theorem pass_spec (v : Slice U64) {n f} (h : Has v.val n f) (bit : Usize)
    (hb : ∀ s < n, s &&& bit.val ≠ 0 → s ^^^ bit.val < s ∧ (s ^^^ bit.val) &&& bit.val = 0) :
    program.on_products_loop0_loop0 ⟨0#usize, v.len⟩ v bit ⦃ r => Has r.val n (pass bit.val f) ⦄ := by
  unfold program.on_products_loop0_loop0
  have e := h.1
  refine index_loop _ (fun k (y : Slice U64) => Has y.val n fun j => if j < k then pass bit.val f j else f j) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · intro s it it' y hs nx hy
    have hs : s.val < n := by simpa [e] using hs
    have := hy.1
    simp only [program.on_products_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    split
    · rename_i c
      have c : s.val &&& bit.val ≠ 0 := by
        intro z; apply (bne_iff_ne.1 c); exact UScalar.eq_of_val_eq (by simpa using z)
      obtain ⟨b1, b2⟩ := hb _ hs c
      have x : (s ^^^ bit).val = s.val ^^^ bit.val := by simp
      step as ⟨a, ha⟩; step as ⟨b, hb'⟩
      have wa : Word a (f s.val) := by have := hy.get (i := s.val) (by omega); rw [if_neg (by omega)] at this; exact ha ▸ this
      have wb : Word b (f (s.val ^^^ bit.val)) := by
        have := hy.get (i := (s ^^^ bit).val) (by omega)
        exact Word.congr (hb' ▸ this) (by rw [if_pos (by omega), pass, x, if_neg (by simpa using b2)])
      step as ⟨d, hd⟩; step as ⟨z, hz⟩
      refine ⟨_, rfl, ?_⟩
      rw [hz, Slice.set_val_eq]
      refine (hy.set s.val hd).congr fun j hj => ?_
      by_cases q : j = s.val
      · subst q; simp [pass, c]
      · rw [Function.update_of_ne q]; exact if_congr (by omega) rfl rfl
    · rename_i c
      have c : s.val &&& bit.val = 0 := by simpa using c
      refine (spec_ok _).2 ⟨_, rfl, hy.congr fun j hj => ?_⟩
      by_cases q : j = s.val
      · subst q; simp [pass, c]
      · exact if_congr (by omega) rfl rfl
  · intro it it' y nx hy
    simp only [program.on_products_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hy.congr fun j hj => if_pos (by simp; omega)⟩
def passes : ℕ → (ℕ → F) → ℕ → F | 0, f => f | k + 1, f => pass (2 ^ k) (passes k f)
theorem on_products_spec (v : Slice U64) {e f} (he : e = 3 ∨ e = 4) (h : Has v.val (2 ^ e) f) :
    program.on_products v ⦃ r => Has r.val (2 ^ e) (hat e f) ⦄ := by
  have all : ∀ k < 4, ∀ s < 16, s &&& 2 ^ k ≠ 0 → s ^^^ 2 ^ k < s ∧ (s ^^^ 2 ^ k) &&& 2 ^ k = 0 := by decide
  have top : 2 ^ e ≤ 16 := by rcases he with rfl | rfl <;> omega
  unfold program.on_products program.on_products_loop0
  refine loop.spec_decr_nat (fun x => 64 - x.2.val) (fun x => ∃ k ≤ e, x.2.val = 2 ^ k ∧ Has x.1.val (2 ^ e) (passes k f)) _ _ _ ?_ ⟨0, by omega, rfl, h⟩
  rintro ⟨y, bit⟩ ⟨k, hk, hb, hy⟩
  dsimp only at hb hy ⊢
  have := hy.1
  unfold program.on_products_loop0.body
  dsimp only
  split
  · rename_i c
    have c : 2 ^ k < 2 ^ e := by scalar_tac
    have lt : k < e := (Nat.pow_lt_pow_iff_right (by omega)).1 c
    have pos : 0 < 2 ^ k := Nat.two_pow_pos k
    step with pass_spec y hy bit (fun s hs => hb ▸ all k (by omega) s (by omega)) as ⟨z, hz⟩
    step as ⟨b, hb'⟩
    exact ⟨⟨k + 1, lt, by rw [hb', hb, pow_succ], by rw [hb] at hz; exact hz⟩, by omega⟩
  · rename_i c
    have c : 2 ^ e ≤ 2 ^ k := by scalar_tac
    obtain rfl : k = e := le_antisymm hk ((Nat.pow_le_pow_iff_right (by omega)).1 c)
    refine (spec_ok _).2 (hy.congr ?_)
    rcases he with rfl | rfl
    exacts [hat_three f, hat_four f]

abbrev Both := Std.Array (alloc.vec.Vec U64) 2#usize
/-- Both lists of each of the eight sets hold n I values. -/
def Eight (v : List Both) (n : ℕ → ℕ) (f : ℕ → ℕ → ℕ → F) : Prop :=
  v.length = 8 ∧ ∀ I < 8, Has (v[I]!.val[0]!).val (n I) (f I 1) ∧ Has (v[I]!.val[1]!).val (n I) (f I 2)
theorem Eight.get {v n f} (h : Eight v n f) {I} (hI : I < v.length) :
    Has (v[I].val[0]'(by simp)).val (n I) (f I 1) ∧ Has (v[I].val[1]'(by simp)).val (n I) (f I 2) := by
  have := h.2 I (h.1 ▸ hI)
  rwa [getElem!_pos v I hI, getElem!_pos _ 0 (by simp), getElem!_pos _ 1 (by simp)] at this
theorem Eight.set {v n f n' f'} (h : Eight v n f) {I} (a : Both) (h0 : Has (a.val[0]!).val (n' I) (f' I 1)) (h1 : Has (a.val[1]!).val (n' I) (f' I 2))
    (e : ∀ J < 8, J ≠ I → n' J = n J ∧ f' J = f J) : Eight (v.set I a) n' f' := by
  have := h.1
  refine ⟨by simp [h.1], fun J hJ => ?_⟩
  by_cases q : J = I
  · subst q; rw [getElem!_pos (v.set J a) J (by simp; omega), List.getElem_set_self]; exact ⟨h0, h1⟩
  · rw [(e J hJ q).1, (e J hJ q).2, getElem!_pos (v.set I a) J (by simp; omega), List.getElem_set_ne (Ne.symm q), ← getElem!_pos v J (by omega)]
    exact h.2 J hJ
theorem Eight.congr {v n f n' f'} (h : Eight v n f) (e : ∀ I < 8, n I = n' I ∧ ∀ p, ∀ j < n I, f I p j = f' I p j) : Eight v n' f' :=
  ⟨h.1, fun I hI => (e I hI).1 ▸ ⟨(h.2 I hI).1.congr ((e I hI).2 1), (h.2 I hI).2.congr ((e I hI).2 2)⟩⟩

theorem read_eight (t : Slice U64) {T : ℕ → ℕ} (ht : ∀ i, (hi : i < t.val.length) → t.val[i].val = T i ∧ T i < 2 ^ 63) (h : Usize)
    (hh : 8 * h.val + 8 ≤ t.val.length) (hl : t.val.length ≤ 128) :
    program.forms_loop0_loop0 ⟨0#usize, 8#usize⟩ t h (Array.repeat 8#usize moulin_core.field.Fp.ZERO) ⦃ c => Has c.val 8 fun l => (T (l + 8 * h.val) : ℕ) ⦄ := by
  unfold program.forms_loop0_loop0
  refine index_loop _ (fun k (y : Std.Array U64 8#usize) => Has y.val 8 fun l => if l < k then ((T (l + 8 * h.val) : ℕ) : F) else 0) _ _ _ _ (by simp)
    ((Has.replicate (n := 8) word_zero).congr fun _ _ => (if_neg (Nat.not_lt_zero _)).symm) ?_ ?_
  · intro l it it' y hs nx hy
    have hs : l.val < 8 := hs
    simp only [program.forms_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨x, hx⟩
    have := ht b.val (by omega)
    step with signed (x := x) (by rw [hx]; omega) as ⟨z, hz⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [hw, Array.set_val_eq]
    refine (hy.set l.val hz).congr fun j hj => ?_
    by_cases q : j = l.val
    · subst q; rw [Function.update_self, if_pos (by omega), hx, this.1, hb, ha]
    · rw [Function.update_of_ne q]; exact if_congr (by omega) rfl rfl
  · intro it it' y nx hy
    simp only [program.forms_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hy.congr fun j hj => if_pos hj⟩
theorem push_eight {g : ℕ → ℕ → F} {h : ℕ} (hh : h ≤ 16) (out : alloc.vec.Vec Both) (ho : Eight out.val (fun _ => h) fun I p j => g j I ^ p)
    (c : Std.Array U64 8#usize) (hc : Has c.val 8 (g h)) :
    program.forms_loop0_loop1 ⟨0#usize, 8#usize⟩ out c ⦃ r => Eight r.val (fun _ => h + 1) fun I p j => g j I ^ p ⦄ := by
  unfold program.forms_loop0_loop1
  refine index_loop _ (fun k (y : alloc.vec.Vec Both) => Eight y.val (fun I => if I < k then h + 1 else h) fun I p j => g j I ^ p) _ _ _ _ (by simp)
    (by simpa using ho) ?_ ?_
  · intro s it it' y hs nx hy
    have hs : s.val < 8 := hs
    have := hy.1
    obtain ⟨g0, g1⟩ := hy.get (I := s.val) (by omega)
    rw [if_neg (by omega)] at g0 g1
    have l0 := g0.1; have l1 := g1.1
    have wc := hc.get (i := s.val) (by simp; omega)
    simp only [program.forms_loop0_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, ab, ha, hab⟩; step as ⟨v, vb, hv, hvb⟩; step as ⟨f, hf⟩
    step with alloc.vec.Vec.push_spec v f (by rw [hv, ha]; scalar_tac) as ⟨v1, h1⟩
    have : s.val < (ab (vb v1)).val.length := by simp [hab]; omega
    step as ⟨a2, ab2, ha2, hab2⟩; step as ⟨v2, vb2, hv2, hvb2⟩; step as ⟨f1, hf1⟩; step as ⟨f2, hf2⟩
    step with MoulinUnaided.fp_mul (hf1 ▸ wc) (hf2 ▸ wc) as ⟨f3, h3⟩
    have e2 : v2.val = (y.val[s.val].val[1]'(by simp)).val := by simp [hv2, ha2, hab, hvb, ha]
    step with alloc.vec.Vec.push_spec v2 f3 (by rw [e2]; scalar_tac) as ⟨v3, h3'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hab2, hab, alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, List.set_set]
    refine hy.set _ ?_ ?_ fun J hJ q => ⟨if_congr (by omega) rfl rfl, rfl⟩
    · have : ((vb2 v3).val[0]!).val = (y.val[s.val].val[0]'(by simp)).val ++ [f] := by simp [hvb2, ha2, hab, hvb, h1, hv, ha]
      rw [this, if_pos (by omega)]
      exact g0.push (by simpa [hf] using wc)
    · have : ((vb2 v3).val[1]!).val = (y.val[s.val].val[1]'(by simp)).val ++ [f3] := by simp [hvb2, h3', e2]
      rw [this, if_pos (by omega)]
      exact g1.push (by simpa [sq] using h3)
  · intro it it' y nx hy
    simp only [program.forms_loop0_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hy.congr fun I hI => ⟨if_pos hI, fun _ _ _ => rfl⟩⟩

theorem both_clone (a : Both) (h : ∀ x ∈ a.val, x = alloc.vec.Vec.new U64) :
    (core.clone.CloneArray 2#usize (core.clone.CloneallocvecVec moulin_core.field.Fp.Insts.CoreCloneClone)).clone a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec (core.clone.CloneallocvecVec moulin_core.field.Fp.Insts.CoreCloneClone) a
    fun x hx => by
      obtain ⟨y, e, rfl⟩ := spec_imp_exists (Slice.clone_spec (s := x.slice) (clone := moulin_core.field.Fp.Insts.CoreCloneClone.clone) fun _ _ => rfl)
      simp [core.clone.CloneallocvecVec, alloc.vec.CloneVec.clone, e])
  exact e
theorem forms_spec (t : Slice U64) {T : ℕ → ℕ} {e} (he : e = 3 ∨ e = 4) (hl : t.val.length = 8 * 2 ^ e)
    (ht : ∀ i, (hi : i < t.val.length) → t.val[i].val = T i ∧ T i < 2 ^ 63) :
    program.forms t ⦃ r => Eight r.val (fun _ => 2 ^ e) fun I p => hat e fun h => hat 3 (fun l => (T (l + 8 * h) : ℕ)) I ^ p ⦄ := by
  have top : 2 ^ e ≤ 16 := by rcases he with rfl | rfl <;> omega
  unfold program.forms
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (both_clone _ (by simp [Array.make]))) fun out ho => ?_
  step as ⟨n, hn⟩
  have hn : n.val = 2 ^ e := by rw [hn]; simp [hl]
  refine spec_bind (Pₘ := fun r => Eight r.val (fun _ => 2 ^ e) fun I p h => hat 3 (fun l => (T (l + 8 * h) : ℕ)) I ^ p) ?_ fun o1 h1 => ?_
  · unfold program.forms_loop0
    refine index_loop _ (fun k (y : alloc.vec.Vec Both) => Eight y.val (fun _ => k) fun I p h => hat 3 (fun l => (T (l + 8 * h) : ℕ)) I ^ p) _ _ _ _ (by simp)
      ⟨by simp [ho.1], fun I hI => ?_⟩ ?_ ?_
    · rw [ho.1, getElem!_pos _ I (by simpa), List.getElem_replicate]; exact ⟨Has.nil, Has.nil⟩
    · intro h it it' y hs nx hy
      simp only [program.forms_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
      step with read_eight t ht h (by omega) (by omega) as ⟨c, hc⟩
      simp only [Array.to_slice_mut, Std.uncurry_apply_pair]
      step with on_products_spec (e := 3) c.to_slice (.inl rfl) (by rw [Array.val_to_slice]; exact hc) as ⟨s, hs'⟩
      have e2 : (c.from_slice s).val = s.val := Array.from_slice_val _ _ hs'.1
      step with push_eight (g := fun h I => hat 3 (fun l => (T (l + 8 * h) : ℕ)) I) (by omega) y hy (c.from_slice s) (e2 ▸ hs') as ⟨z, hz⟩
      exact ⟨_, rfl, hz⟩
    · intro it it' y nx hy
      simp only [program.forms_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hn ▸ hy⟩
  · unfold program.forms_loop1
    refine index_loop _ (fun k (y : alloc.vec.Vec Both) => Eight y.val (fun _ => 2 ^ e) fun I p =>
      if I < k then hat e fun h => hat 3 (fun l => (T (l + 8 * h) : ℕ)) I ^ p else fun h => hat 3 (fun l => (T (l + 8 * h) : ℕ)) I ^ p) _ _ _ _ (by simp)
      (by simpa using h1) ?_ ?_
    · intro s it it' y hs nx hy
      have hs : s.val < 8 := hs
      have := hy.1
      obtain ⟨g0, g1⟩ := hy.get (I := s.val) (by omega)
      rw [if_neg (by omega)] at g0 g1
      simp only [program.forms_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, Std.lift, alloc.vec.Vec.deref_mut]
      step as ⟨a, ab, ha, hab⟩; step as ⟨v, vb, hv, hvb⟩
      step with on_products_spec v.slice he (show Has v.val _ _ by rw [hv, ha]; exact g0) as ⟨s1, q1⟩
      have : s.val < (ab (vb ⟨s1⟩)).val.length := by simp [hab]; omega
      step as ⟨a2, ab2, ha2, hab2⟩; step as ⟨v2, vb2, hv2, hvb2⟩
      have e2 : v2.val = (y.val[s.val].val[1]'(by simp)).val := by simp [hv2, ha2, hab, hvb, ha]
      step with on_products_spec v2.slice he (show Has v2.val _ _ by rw [e2]; exact g1) as ⟨s3, q3⟩
      refine ⟨_, rfl, ?_⟩
      rw [hab2, hab, alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, List.set_set]
      refine hy.set _ ?_ ?_ fun J hJ q => ⟨rfl, funext fun p => if_congr (by omega) rfl rfl⟩
      · have : ((vb2 ⟨s3⟩).val[0]!).val = s1.val := by simp [hvb2, ha2, hab, hvb]
        rw [this, if_pos (by omega)]; exact q1
      · have : ((vb2 ⟨s3⟩).val[1]!).val = s3.val := by simp [hvb2]
        rw [this, if_pos (by omega)]; exact q3
    · intro it it' y nx hy
      simp only [program.forms_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hy.congr fun I hI => ⟨rfl, fun _ _ _ => by rw [if_pos (show I < (8#usize).val from hI)]⟩⟩
/-- Entry I holds the factors of F_I and of F2_I. -/
def FormsAre (v : List Both) (d : ℕ) : Prop := v.length = 8 ∧ ∀ I, (hI : I < v.length) →
  Holding (v[I].val[0]'(by simp)).val (form d I 1) ∧ Holding (v[I].val[1]'(by simp)).val (form d I 2)
theorem forms_of_spec (i : Usize) (hi : i.val = 6 ∨ i.val = 7) : program.forms_of i ⦃ r => FormsAre r.val i.val ⦄ := by
  have key (t : Slice U64) {d} (hd : d = 6 ∨ d = 7) (ht : nats t.val = comb d) (hl : (comb d).length = 8 * 2 ^ (d - 3)) (hb : ∀ x ∈ comb d, x < 2 ^ 63) :
      program.forms t ⦃ r => FormsAre r.val d ⦄ := by
    have l : t.val.length = (comb d).length := by rw [← ht]; simp [nats]
    refine spec_mono (forms_spec t (T := fun i => (comb d)[i]!) (e := d - 3) (by omega) (l.trans hl) fun j hj => ?_) fun r hr =>
      ⟨hr.1, fun I hI => ⟨(hr.get hI).1.holding_map, (hr.get hI).2.holding_map⟩⟩
    rw [getElem!_pos _ j (l ▸ hj)]
    exact ⟨by simp [← ht, nats], hb _ (List.getElem_mem _)⟩
  unfold program.forms_of
  simp only [Std.lift, bind_tc_ok]
  rcases hi with h | h
  · rw [if_pos (UScalar.eq_of_val_eq h), h]
    exact key _ (.inl rfl) (by rw [Array.val_to_slice]; unfold program.COMB_64; decide +kernel) (by decide +kernel) (by decide +kernel)
  · rw [if_neg fun q => absurd (q ▸ h) (by decide), h]
    exact key _ (.inr rfl) (by rw [Array.val_to_slice]; exact Glaze.Cm.table) (by decide +kernel) (by decide +kernel)

end Refine.GlazeLasting.Coin

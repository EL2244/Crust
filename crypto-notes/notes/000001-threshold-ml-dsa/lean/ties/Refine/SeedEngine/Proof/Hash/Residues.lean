import Refine.SeedEngine.Statement.Bytes
import Refine.Mldsa.Proof.Keccak
import Refine.Mldsa.Proof.Wipe
/-! # BelowQ, many values at a time -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar seed_engine
open Refine.Mldsa (Gives read squeeze_spec array_zeroize_returns)

/-- A loop whose measure is no function of its state. -/
theorem ghost_loop {σ β : Type} (body : σ → Result (ControlFlow σ β)) (I : ℕ → σ → Prop) (post : β → Prop)
    (hs : ∀ m s, I m s → body s ⦃ r => (∃ s' m', r = cont s' ∧ m' < m ∧ I m' s') ∨ ∃ y, r = done y ∧ post y ⦄)
    (m : ℕ) (s : σ) (h : I m s) : loop body s ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => sInf {m | I m x}) (fun x => ∃ m, I m x) _ _ _ ?_ ⟨m, h⟩
  intro x hx
  refine spec_mono (hs _ x (Nat.sInf_mem hx)) ?_
  rintro _ (⟨s', m', rfl, h1, h2⟩ | ⟨y, rfl, h1⟩)
  · exact ⟨⟨m', h2⟩, (Nat.sInf_le h2).trans_lt h1⟩
  · exact h1

theorem belowQ_now {t i} (h : triple t i < q) : belowQ t i = some (triple t i, i + 3) := by
  have e : ∃ k, triple t (i + 3 * k) < q := ⟨0, h⟩
  rw [belowQ, dif_pos e, (Nat.find_eq_zero e).2 h]; rfl
theorem belowQ_later {t i} (h : ¬ triple t i < q) : belowQ t i = belowQ t (i + 3) := by
  have a : ∀ k, i + 3 * (k + 1) = i + 3 + 3 * k := fun k => by omega
  by_cases e : ∃ k, triple t (i + 3 + 3 * k) < q
  · have e' : ∃ k, triple t (i + 3 * k) < q := let ⟨k, hk⟩ := e; ⟨k + 1, a k ▸ hk⟩
    have f : Nat.find e' = Nat.find e + 1 := by
      rw [Nat.find_eq_iff]
      refine ⟨a _ ▸ Nat.find_spec e, fun k hk => ?_⟩
      cases k with
      | zero => exact h
      | succ k => rw [a]; exact Nat.find_min e (by omega)
    rw [belowQ, belowQ, dif_pos e, dif_pos e', f, a]
  · rw [belowQ, belowQ, dif_neg e, dif_neg]
    rintro ⟨k, hk⟩
    cases k with
    | zero => exact h hk
    | succ k => exact e ⟨k, a k ▸ hk⟩
theorem belowQ_facts {t i x j} (e : belowQ t i = some (x, j)) : x < q ∧ i + 3 ≤ j := by
  unfold belowQ at e
  split at e
  · rename_i h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact ⟨Nat.find_spec h, by omega⟩
  · cases e
theorem manyBelowQ_facts {t n i l j} (e : manyBelowQ t n i = some (l, j)) : l.length = n ∧ (∀ x ∈ l, x < q) ∧ i + 3 * n ≤ j := by
  induction n generalizing i l with
  | zero => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); simp
  | succ n ih =>
    rw [manyBelowQ, Option.bind_eq_some_iff] at e
    obtain ⟨⟨x, k⟩, e1, e2⟩ := e
    obtain ⟨⟨l', j'⟩, e3, e4⟩ := Option.map_eq_some_iff.1 e2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e4
    obtain ⟨a, b⟩ := belowQ_facts e1
    obtain ⟨c, d, f⟩ := ih e3
    exact ⟨by simp [c], by simpa using ⟨a, d⟩, by dsimp only at f; omega⟩
/-- The values under q among c strings from place i on. -/
def kept (t : Tape) (i c : ℕ) : List ℕ := ((List.range c).map fun k => triple t (i + 3 * k)).filter (· < q)
theorem kept_succ (t i c) : kept t i (c + 1) = kept t i c ++ if triple t (i + 3 * c) < q then [triple t (i + 3 * c)] else [] := by
  simp only [kept, List.range_succ, List.map_append, List.filter_append, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil,
    decide_eq_true_iff]
theorem kept_le (t i c) : (kept t i c).length ≤ c := (List.length_filter_le ..).trans (by simp)
theorem many_pass {t r i l j} (e : manyBelowQ t r i = some (l, j)) (c : ℕ) (h : c ≤ r) :
    ∃ l', l = kept t i c ++ l' ∧ manyBelowQ t (r - (kept t i c).length) (i + 3 * c) = some (l', j) := by
  induction c with
  | zero => exact ⟨l, rfl, e⟩
  | succ c ih =>
    obtain ⟨l', e1, e2⟩ := ih (by omega)
    have := kept_le t i c
    obtain ⟨u, hu⟩ : ∃ u, r - (kept t i c).length = u + 1 := ⟨r - (kept t i c).length - 1, by omega⟩
    rw [hu, manyBelowQ] at e2
    rw [kept_succ, show i + 3 * (c + 1) = i + 3 * c + 3 by omega]
    split
    · rename_i p
      rw [belowQ_now p, Option.bind_some] at e2
      obtain ⟨⟨l'', j'⟩, e3, e4⟩ := Option.map_eq_some_iff.1 e2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e4
      refine ⟨l'', by simp [e1], ?_⟩
      rw [List.length_append, List.length_singleton, show r - ((kept t i c).length + 1) = u by omega]; exact e3
    · rename_i p
      rw [belowQ_later p] at e2
      exact ⟨l', by simp [e1], by rw [List.append_nil, hu, manyBelowQ]; exact e2⟩
theorem triple_eq (t : Tape) (i : ℕ) : triple t i = (t i).val + (t (i + 1)).val * 2 ^ 8 + (t (i + 2)).val % 128 * 2 ^ 16 := by
  have : read t i 3 = [t i, t (i + 1), t (i + 2)] := by simp [Refine.Mldsa.read, List.ofFn_succ]
  rw [triple, this, number_cons, number_cons, number_cons]
  have := (t i).isLt; have := (t (i + 1)).isLt; have := (t (i + 2)).isLt
  show (_ + 256 * (_ + 256 * (_ + 256 * 0))) % _ = _
  omega

theorem fill_spec (X : ℕ → ℕ) (out : Slice U32) (b : Array U8 408#usize) (a c : Usize) (hc : c.val ≤ 136) (ha : a.val + c.val ≤ out.val.length)
    (hb : ∀ k < c.val, X k = (b.val[3 * k]!).val + (b.val[3 * k + 1]!).val * 2 ^ 8 + (b.val[3 * k + 2]!).val % 128 * 2 ^ 16) :
    hash.residues_loop0_loop0 ⟨0#usize, c⟩ out b a 0#u32 ⦃ r w => r.val.length = out.val.length ∧ r.val.take a.val = out.val.take a.val ∧
      (∀ k < c.val, (r.val[a.val + k]!).val = X k) ∧ (w.val >>> 31 = 0 ↔ ∀ k < c.val, X k < q) ⦄ := by
  unfold hash.residues_loop0_loop0
  refine index_loop _ (fun n (x : Slice U32 × U32) => x.1.val.length = out.val.length ∧ x.1.val.take a.val = out.val.take a.val ∧
      (∀ k < n, (x.1.val[a.val + k]!).val = X k) ∧ (x.2.val >>> 31 = 0 ↔ ∀ k < n, X k < q)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨o, w⟩ hi e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [hash.residues_loop0_loop0.body, e, bind_tc_ok]
    have hq : mldsa.ring.Q.val = 8380417 := by simp [mldsa.ring.Q]
    step*
    have b0 : i3.val = (b.val[3 * i.val]!).val := by
      rw [i3_post, U8.cast_U32_val_eq, i2_post, ← i1_post, getElem!_pos]
    have b1 : i7.val = (b.val[3 * i.val + 1]!).val := by
      rw [i7_post, U8.cast_U32_val_eq, i6_post, ← i4_post, ← i5_post, getElem!_pos]
    have b2 : i13.val = (b.val[3 * i.val + 2]!).val := by
      rw [i13_post, U8.cast_U32_val_eq, i12_post, ← i10_post, ← i11_post, getElem!_pos]
    have l0 : (b.val[3 * i.val]!).val < 2 ^ 8 := UScalar.hBounds _
    have l1 : (b.val[3 * i.val + 1]!).val < 2 ^ 8 := UScalar.hBounds _
    have e8 : i8.val = i7.val * 2 ^ 8 := by rw [i8_post, Nat.shiftLeft_eq, U32.size_eq]; omega
    have e9 : i9.val = i3.val + i7.val * 2 ^ 8 := by rw [i9_post]; exact or_high (by omega) e8
    have e14 : i14.val = i13.val % 2 ^ 7 := by rw [i14_post]; exact and_low rfl
    have e15 : i15.val = i14.val * 2 ^ 16 := by rw [i15_post, Nat.shiftLeft_eq, U32.size_eq]; omega
    have ex : x.val = X i.val := by
      rw [x_post, or_high (k := 16) (by omega) e15, hb _ hi]; omega
    have xl : x.val < 2 ^ 23 := by rw [ex, hb _ hi]; omega
    have e18 : i18.val >>> 31 = if i17.val < x.val then 1 else 0 := by
      rw [i18_post]; exact top_of_sub (ty := .U32) (k := 31) rfl (by omega) (by omega)
    refine ⟨_, rfl, by simp [s_post, h1], ?_, fun k hk => ?_, ?_⟩
    · rw [s_post, Slice.set_val_eq, List.take_set_of_le (by omega), h2]
    · rw [s_post, Slice.set_val_eq]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | rfl
      · rw [← h3 k c]; simp_lists
      · rw [← ex]; simp_lists
    · rw [over1_post, UScalar.val_or, Nat.shiftRight_or_distrib, Nat.or_eq_zero_iff, h4, Nat.forall_lt_succ_right, e18, ← ex]
      have : q = 8380417 := rfl
      refine and_congr_right fun _ => ?_
      split <;> omega
  · rintro it it' ⟨o, w⟩ e h
    simp only [hash.residues_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem press_spec (t p) (out : Slice U32) (a c : Usize) (ha : a.val + c.val ≤ out.val.length)
    (hb : ∀ k < c.val, (out.val[a.val + k]!).val = triple t (p + 3 * k)) :
    hash.residues_loop0_loop1 ⟨0#usize, c⟩ out a a ⦃ r a' => r.val.length = out.val.length ∧ a'.val = a.val + (kept t p c.val).length ∧
      nats (r.val.take a'.val) = nats (out.val.take a.val) ++ kept t p c.val ⦄ := by
  unfold hash.residues_loop0_loop1
  refine index_loop _ (fun n (x : Slice U32 × Usize) => x.1.val.length = out.val.length ∧ x.2.val = a.val + (kept t p n).length ∧
      nats (x.1.val.take x.2.val) = nats (out.val.take a.val) ++ kept t p n ∧
      ∀ k < c.val, n ≤ k → (x.1.val[a.val + k]!).val = triple t (p + 3 * k)) _ _ _ _ (by simp)
      ⟨rfl, rfl, by simp [kept], fun k hk _ => hb k hk⟩ ?_ ?_
  · rintro i it it' ⟨o, w⟩ hi e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [hash.residues_loop0_loop1.body, e, bind_tc_ok]
    have hq : mldsa.ring.Q.val = 8380417 := by simp [mldsa.ring.Q]
    have hk := kept_le t p i.val
    step as ⟨i1, hi1⟩
    step as ⟨x, hx⟩
    step as ⟨s, hs⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    have ex : x.val = triple t (p + 3 * i.val) := by
      rw [← h4 _ hi le_rfl, hx, ← hi1, getElem!_pos]
    have xl : x.val < 2 ^ 23 := by rw [ex]; exact Nat.mod_lt _ (by norm_num)
    have e5 : i5.val = if x.val < q then 1 else 0 := by
      have : i3.val = if x.val < q then 1 else 0 := by
        rw [hi3, hi2, show q = mldsa.ring.Q.val from hq.symm]; exact top_of_sub (ty := .U32) (k := 31) rfl (by omega) (by omega)
      rw [hi5, hi4, U32.cast_Usize_val_eq, this]
    have l5 : i5.val ≤ 1 := by rw [e5]; split <;> omega
    have := out.property
    step as ⟨a1, ha1⟩
    have wl : w.val < o.val.length := by omega
    refine ⟨_, rfl, by simp [hs, h1], ?_, ?_, fun k hk hk' => ?_⟩
    · dsimp only
      rw [ha1, e5, kept_succ, ← ex, h2]
      split <;> simp [Nat.add_assoc]
    · dsimp only
      rw [ha1, e5, kept_succ, ← ex, hs, Slice.set_val_eq, ← List.append_assoc, ← h3]
      split
      · rw [List.take_succ_eq_append_getElem (by simpa using wl), List.take_set_of_le le_rfl]
        simp [nats]
      · rw [Nat.add_zero, List.take_set_of_le le_rfl, List.append_nil]
    · dsimp only
      rw [← h4 k hk (by omega), hs, Slice.set_val_eq]
      simp_lists
  · rintro it it' ⟨o, w⟩ e h
    simp only [hash.residues_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.1, h.2.1, h.2.2.1⟩

theorem residues_spec {t i l j} (st : mldsa.keccak.Stream) (out : Slice U32) (h : Gives st t i)
    (e : manyBelowQ t out.val.length i = some (l, j)) : hash.residues st out ⦃ st' r => nats r.val = l ∧ Gives st' t j ⦄ := by
  have key : hash.residues_loop0 st out (Array.repeat 408#usize 0#u8) 0#usize ⦃ st' r _ => nats r.val = l ∧ Gives st' t j ⦄ := by
    unfold hash.residues_loop0
    refine ghost_loop _ (fun m (x : mldsa.keccak.Stream × Slice U32 × Array U8 408#usize × Usize) => ∃ p l', m = j - p ∧ Gives x.1 t p ∧
      x.2.1.val.length = out.val.length ∧ x.2.2.2.val ≤ out.val.length ∧ l = nats (x.2.1.val.take x.2.2.2.val) ++ l' ∧
      manyBelowQ t (out.val.length - x.2.2.2.val) p = some (l', j)) _ ?_ _ _ ⟨i, l, rfl, h, rfl, by simp, by simp [nats], by simpa using e⟩
    rintro m ⟨s, o, b, a⟩ ⟨p, l', rfl, h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5 ⊢
    unfold hash.residues_loop0.body
    dsimp only
    split
    · rename_i ha
      have ha : a.val < out.val.length := by scalar_tac
      step as ⟨i2, hi2⟩
      apply spec_bind (Pₘ := fun c : Usize => 0 < c.val ∧ c.val ≤ 136 ∧ a.val + c.val ≤ out.val.length)
      · split
        · step as ⟨c, hc⟩
          scalar_tac
        · rw [spec_ok]; scalar_tac
      rintro c ⟨c0, c1, c2⟩
      step as ⟨i3, hi3⟩
      step as ⟨s1, back, hs1, hs2, hs3⟩
      step with squeeze_spec s s1 h1 as ⟨s2, s3, g1, g2, g3⟩
      have l1 : s1.val.length = 3 * c.val := by rw [← hi3, ← hs2]
      rw [l1] at g1 g2 g3
      have rd : ∀ n < 3 * c.val, ((back s3).val[n]!).val = (t (p + n)).val := fun n hn => by
        have : (back s3).val[n]! = s3.val[n]! := by rw [hs3]; simp_lists
        have e := congrArg (fun y => (y.getD n 0).val) g2
        rw [bytes_getD (by omega)] at e
        rw [this, getElem!_pos s3.val n (by omega), e]
        simp [Refine.Mldsa.read, List.getD_eq_getElem?_getD, hn]
      step with fill_spec (fun k => triple t (p + 3 * k)) o (back s3) a c c1 (by omega) (fun k hk => by
        rw [triple_eq, rd _ (by omega), rd _ (by omega), rd _ (by omega), Nat.add_assoc p, Nat.add_assoc p]) as ⟨o1, w, f1, f2, f3, f4⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      obtain ⟨l'', m1, m2⟩ := many_pass h5 c.val (by omega)
      have far := (manyBelowQ_facts h5).2.2
      have kl := kept_le t p c.val
      split
      · rename_i z
        have all : ∀ k < c.val, triple t (p + 3 * k) < q := f4.1 (by rw [← hi4, ← hi5, z]; rfl)
        have ek : kept t p c.val = (List.range c.val).map fun k => triple t (p + 3 * k) :=
          List.filter_eq_self.2 fun x hx => by
            obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
            exact decide_eq_true (all k (List.mem_range.1 hk))
        have el : (kept t p c.val).length = c.val := by simp [ek]
        step as ⟨a1, ha1⟩
        refine .inl ⟨_, _, rfl, ?_, p + 3 * c.val, l'', rfl, g3, f1.trans h2, by dsimp only; omega, ?_, ?_⟩
        · omega
        · dsimp only
          rw [h4, m1, ha1, List.take_add, nats_append, f2, List.append_assoc, ek]
          congr 2
          refine List.ext_getElem (by simp; omega) fun k k1 k2 => ?_
          have hk : k < c.val := by simpa using k1
          have := f3 k hk
          rw [getElem!_pos o1.val _ (by omega)] at this
          simp [nats, this]
        · dsimp only
          rw [ha1, ← Nat.sub_sub]; rwa [el] at m2
      · step with press_spec t p o1 a c (by omega) f3 as ⟨o2, a1, u1, u2, u3⟩
        refine .inl ⟨_, _, rfl, ?_, p + 3 * c.val, l'', rfl, g3, u1.trans (f1.trans h2), by dsimp only; omega, ?_, ?_⟩
        · omega
        · dsimp only
          rw [h4, m1, u3, f2, List.append_assoc]
        · dsimp only
          rwa [u2, ← Nat.sub_sub]
    · rename_i ha
      have ha : a.val = out.val.length := by scalar_tac
      rw [ha, Nat.sub_self] at h5
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h5)
      rw [ha, ← h2, List.take_length, List.append_nil] at h4
      exact (spec_ok _).2 (.inr ⟨_, rfl, h4.symm, h1⟩)
  unfold hash.residues
  step with key as ⟨u, r, b, h1, h2⟩
  obtain ⟨y, hy⟩ := array_zeroize_returns (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) b
  rw [hy, bind_tc_ok, spec_ok]
  exact ⟨h1, h2⟩

end Refine.SeedEngine.Proof

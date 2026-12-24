import Refine.SeedEngine.Proof.Short.Residues
import Refine.SeedEngine.Proof.Wire
import Refine.SeedEngine.Proof.Hash
/-! # BelowP, the reader of ten bits, and elements from residues -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar seed_engine Finset Residue
open Refine.Mldsa (Gives read squeeze_spec array_zeroize_returns)
open Pads (good good_succ good_le)

theorem manyBelowP_facts {t n i l j} (e : manyBelowP t n i = some (l, j)) : l.length = n ∧ (∀ x ∈ l, x < 1021) ∧ i + 2 * n ≤ j :=
  Pads.manyBelowP_facts e

theorem press_short (X : ℕ → ℕ) (out : Slice U32) (b : Array U8 272#usize) (a c : Usize) (hc : c.val ≤ 136)
    (ha : a.val + c.val ≤ out.val.length) (hb : ∀ k < c.val, X k = (b.val[2 * k]!).val + (b.val[2 * k + 1]!).val % 4 * 2 ^ 8) :
    fp.residues_loop0_loop0 ⟨0#usize, c⟩ out b a ⦃ r a' => r.val.length = out.val.length ∧ a'.val = a.val + (good 1021 X c.val).length ∧
      nats (r.val.take a'.val) = nats (out.val.take a.val) ++ good 1021 X c.val ⦄ := by
  unfold fp.residues_loop0_loop0
  refine index_loop _ (fun n (x : Slice U32 × Usize) => x.1.val.length = out.val.length ∧ x.2.val = a.val + (good 1021 X n).length ∧
      nats (x.1.val.take x.2.val) = nats (out.val.take a.val) ++ good 1021 X n) _ _ _ _ (by simp) ⟨rfl, rfl, by simp [good]⟩ ?_ ?_
  · rintro i it it' ⟨o, w⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [fp.residues_loop0_loop0.body, e, bind_tc_ok]
    have hq := Pads.mod_val
    have hk := good_le 1021 X i.val
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    step as ⟨i8, hi8, _⟩
    step as ⟨i9, hi9, _⟩
    step as ⟨x, hx, _⟩
    step as ⟨s, hs⟩
    step as ⟨i10, hi10⟩
    step as ⟨i11, hi11, _⟩
    step as ⟨i12, hi12⟩
    step as ⟨i13, hi13⟩
    have b0 : i3.val = (b.val[2 * i.val]!).val := by rw [hi3, U8.cast_U32_val_eq, hi2, ← hi1, getElem!_pos]
    have b1 : i7.val = (b.val[2 * i.val + 1]!).val := by rw [hi7, U8.cast_U32_val_eq, hi6, ← hi4, ← hi5, getElem!_pos]
    have l0 : (b.val[2 * i.val]!).val < 2 ^ 8 := UScalar.hBounds _
    have e8 : i8.val = i7.val % 2 ^ 2 := by rw [hi8]; exact and_low rfl
    have e9 : i9.val = i8.val * 2 ^ 8 := by rw [hi9, Nat.shiftLeft_eq, U32.size_eq]; omega
    have ex : x.val = X i.val := by rw [hx, or_high (k := 8) (by omega) e9, hb _ hi]; omega
    have xl : x.val < 2 ^ 10 := by rw [ex, hb _ hi]; omega
    have e5 : i13.val = if x.val < 1021 then 1 else 0 := by
      have : i11.val = if x.val < 1021 then 1 else 0 := by
        rw [hi11, hi10, ← hq]; exact top_of_sub (ty := .U32) (k := 31) rfl (by omega) (by omega)
      rw [hi13, hi12, U32.cast_Usize_val_eq, this]
    have l5 : i13.val ≤ 1 := by rw [e5]; split <;> omega
    have := out.property
    step as ⟨a1, ha1⟩
    have wl : w.val < o.val.length := by omega
    refine ⟨_, rfl, by simp [hs, h1], ?_, ?_⟩
    · dsimp only
      rw [ha1, e5, good_succ, ← ex, h2]
      split <;> simp [Nat.add_assoc]
    · dsimp only
      rw [ha1, e5, good_succ, ← ex, hs, Slice.set_val_eq, ← List.append_assoc, ← h3]
      split
      · rw [List.take_succ_eq_append_getElem (by simpa using wl), List.take_set_of_le le_rfl]
        simp [nats]
      · rw [Nat.add_zero, List.take_set_of_le le_rfl, List.append_nil]
  · rintro it it' ⟨o, w⟩ e h
    simp only [fp.residues_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem fp.residues_spec {t i l j} (st : mldsa.keccak.Stream) (out : Slice U32) (h : Gives st t i)
    (e : manyBelowP t out.val.length i = some (l, j)) : fp.residues st out ⦃ st' r => nats r.val = l ∧ Gives st' t j ⦄ := by
  have key : fp.residues_loop0 st out (Array.repeat 272#usize 0#u8) 0#usize ⦃ st' r _ => nats r.val = l ∧ Gives st' t j ⦄ := by
    unfold fp.residues_loop0
    refine ghost_loop _ (fun m (x : mldsa.keccak.Stream × Slice U32 × Array U8 272#usize × Usize) => ∃ p l', m = j - p ∧ Gives x.1 t p ∧
      x.2.1.val.length = out.val.length ∧ x.2.2.2.val ≤ out.val.length ∧ l = nats (x.2.1.val.take x.2.2.2.val) ++ l' ∧
      manyBelowP t (out.val.length - x.2.2.2.val) p = some (l', j)) _ ?_ _ _ ⟨i, l, rfl, h, rfl, by simp, by simp [nats], by simpa using e⟩
    rintro m ⟨s, o, b, a⟩ ⟨p, l', rfl, h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5 ⊢
    unfold fp.residues_loop0.body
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
      have l1 : s1.val.length = 2 * c.val := by rw [← hi3, ← hs2]
      rw [l1] at g1 g2 g3
      have rd : ∀ n < 2 * c.val, ((back s3).val[n]!).val = (t (p + n)).val := fun n hn => by
        have : (back s3).val[n]! = s3.val[n]! := by rw [hs3]; simp_lists
        have e := congrArg (fun y => (y.getD n 0).val) g2
        rw [bytes_getD (by omega)] at e
        rw [this, getElem!_pos s3.val n (by omega), e]
        simp [Refine.Mldsa.read, List.getD_eq_getElem?_getD, hn]
      step with press_short (fun k => double t (p + 2 * k)) o (back s3) a c c1 (by omega) (fun k hk => by
        rw [Pads.double_eq, rd _ (by omega), rd _ (by omega), Nat.add_assoc p]) as ⟨o2, a1, u1, u2, u3⟩
      obtain ⟨l'', m1, m2⟩ := Pads.short_pass h5 c.val (by omega)
      have far := (manyBelowP_facts h5).2.2
      have kl := good_le 1021 (fun k => double t (p + 2 * k)) c.val
      refine .inl ⟨_, _, rfl, ?_, p + 2 * c.val, l'', rfl, g3, u1.trans h2, by dsimp only; omega, ?_, ?_⟩
      · omega
      · dsimp only
        rw [h4, m1, u3, List.append_assoc]
      · dsimp only
        rwa [u2, ← Nat.sub_sub]
    · rename_i ha
      have ha : a.val = out.val.length := by scalar_tac
      rw [ha, Nat.sub_self] at h5
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h5)
      rw [ha, ← h2, List.take_length, List.append_nil] at h4
      exact (spec_ok _).2 (.inr ⟨_, rfl, h4.symm, h1⟩)
  unfold fp.residues
  step with key as ⟨u, r, b, h1, h2⟩
  obtain ⟨y, hy⟩ := array_zeroize_returns (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) b
  rw [hy, bind_tc_ok, spec_ok]
  exact ⟨h1, h2⟩

theorem over_short (v : alloc.vec.Vec U32) (n : Usize) (h : v.val.length = n.val) :
    fp.take_loop ⟨0#usize, n⟩ v false ⦃ r => (r = false ↔ ∀ x ∈ nats v.val, x < 1021) ⦄ := by
  unfold fp.take_loop
  refine index_loop _ (fun i r => r = false ↔ ∀ x ∈ (nats v.val).take i, x < 1021) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e hr
    simp only [fp.take_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    refine ⟨_, rfl, ?_⟩
    have hq := Pads.mod_val
    rw [List.take_succ_eq_append_getElem (by simp; omega), List.forall_mem_append, ← hr, Bool.or_eq_false_iff]
    simp [nats, ← hx, ← hq]
  · intro it it' r e hr
    simp only [fp.take_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp; omega)] at hr⟩
theorem fp.take_spec (w : Words64) (b : Slice U8) (count : Usize) (h : count.val < 2 ^ 56) :
    fp.take b count ⦃ r => Matches Hold r (orElse .Malformed (unpackS count.val (bytes b.val))) ⦄ := by
  unfold fp.take
  step as ⟨r, hr⟩
  have hr : Matches Hold r (orElse .Malformed (unpack 10 count.val (bytes b.val))) := hr
  rcases Take.cases hr with ⟨rfl, e⟩ | ⟨v, l, rfl, e, hv⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
    refine (spec_ok _).2 (Take.refuse ?_)
    rw [unpackS, e]; rfl
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    have hv : nats v.val = l := hv
    step with over_short v count (by rw [← Take.unpack_length e, ← hv, nats_length]) as ⟨o, ho⟩
    rw [hv] at ho
    split
    · refine (spec_ok _).2 (Take.refuse ?_)
      rw [unpackS, e, Option.filter_some, if_neg]
      intro c
      have := ho.2 (by simpa using c)
      simp_all
    · refine (spec_ok _).2 (Take.accept ?_ hv)
      rw [unpackS, e, Option.filter_some, if_pos]
      simp_all

theorem degreeP_val : fp.DEGREE.val = 26 := by unfold fp.DEGREE; rfl
/-- Element i holds the words from 26 i on. -/
theorem fp.elements_words (v : Slice U32) : fp.elements v ⦃ r => r.val.length = v.val.length / 26 ∧
    ∀ i < r.val.length, (r.val[i]!).val = (v.val.drop (26 * i)).take 26 ⦄ := by
  unfold fp.elements fp.elements_loop
  have d := degreeP_val
  step as ⟨n, hn⟩
  have hn : n.val = v.val.length / 26 := by rw [hn, d]; simp
  refine spec_bind (alloc.vec.from_elem_spec _ _ n rfl) fun out ⟨ho, lo⟩ => ?_
  have lo : out.len.val = n.val := by simpa using lo
  refine index_loop _ (fun k (r : alloc.vec.Vec fp.P) => r.val.length = n.val ∧
    ∀ i < k, (r.val[i]!).val = (v.val.drop (26 * i)).take 26) _ _ _ _ (by simp) ⟨by simp [ho], by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    have := v.property
    simp only [fp.elements_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_mut_slice_index]
    step as ⟨p, back, hp, hb⟩
    simp only [Array.to_slice_mut, lift, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    rw [d] at e1 e3
    step as ⟨s1, hs, ls⟩
    have ls : s1.val.length = 26 := by have : s1.val.length = _ := ls; omega
    step as ⟨s2, h2'⟩
    have hl : s2.val.length = 26 := by rw [h2', ls]
    refine ⟨_, rfl, by simp [hb, h1], fun k hk => ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq]
    by_cases c : k = i.val
    · subst c
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some, Array.from_slice_val _ _ hl, h2', hs,
        List.slice, e1, show i3.val - 26 * i.val = 26 by omega]
    · rw [← h2 k (by omega), List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c), ← List.getElem!_eq_getElem?_getD]
  · rintro it it' x e ⟨h1, h2⟩
    simp only [fp.elements_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1.trans hn, fun i hi => h2 i (by omega)⟩
theorem fp.elements_spec (v : Slice U32) (h : RedS v.val) :
    fp.elements v ⦃ r => RedPs r.val ∧ elsP r.val = pList (v.val.length / 26) (nats v.val) ⦄ := by
  refine spec_mono (fp.elements_words v) fun r ⟨h1, h2⟩ => ⟨fun a ha x hx => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have := h2 i hi
    rw [getElem!_pos r.val i hi] at this
    rw [this] at hx
    exact h x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  · refine List.ext_getElem (by simp [elsP, pList, h1]) fun i k1 k2 => ?_
    have hi : i < r.val.length := by simpa [elsP] using k1
    have := h2 i hi
    rw [getElem!_pos r.val i hi] at this
    simp [elsP, pList, elP, this, nats, List.map_take, List.map_drop]

end Refine.SeedEngine.Proof

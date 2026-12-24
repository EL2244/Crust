import Refine.SeedEngineFirm.Proof.Fit.Solve
/-! # The holders that the equations leave unmarked -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Fit
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Polynomial (eval)
variable {fd : firm.fit.Field} {A : Type} [_root_.Field A] {L : Laws fd A} {n : ℕ} {x u : ℕ → A}

theorem along_at {α : Type} [Inhabited α] {Q : α → ℕ → Prop} {d : List α} {l : List ℕ} (h : List.Forall₂ Q d l) {i : ℕ} (hi : i < l.length) :
    Q d[i]! l[i]! := by
  have := (List.forall₂_iff_get.1 h).2 i (h.length_eq ▸ hi) hi
  rwa [getElem!_pos d i (h.length_eq ▸ hi), getElem!_pos l i hi]
theorem listed_at {U i : ℕ} (hi : i < (listed U).length) : (listed U)[i]! ∈ members U := by
  rw [getElem!_pos _ i hi]; exact mem_listed'.1 (List.getElem_mem hi)
theorem nats_bang {ty} (l : List (UScalar ty)) (i : ℕ) : (l[i]!).val = (nats l)[i]! := by
  by_cases h : i < l.length <;> simp [nats, h]
theorem take_next {l : List ℕ} {i : ℕ} (hi : i < l.length) : l.take (i + 1) = l.take i ++ [l[i]!] := by
  rw [List.take_add_one, getElem!_pos l i hi, List.getElem?_eq_getElem hi]; rfl
theorem shift_one {a : U32} {j : ℕ} (hj : j < 32) (h : a.val = 1 <<< j % U32.size) : members a.val = {j} := by
  rw [h, Nat.one_shiftLeft, U32.size, U32.numBits, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (show j < UScalarTy.U32.numBits from hj)),
    members_pow hj]

theorem powers_spec {a y} (ha : L.Is a y) (d : Usize) (hd : d.val < 2 ^ 20) : firm.fit.powers fd a d ⦃ r => Row L r.val (d.val + 1) (y ^ ·) ⦄ := by
  unfold firm.fit.powers firm.fit.powers_loop
  have := @usize_big
  simp only [Std.lift, bind_tc_ok]
  refine index_loop _ (fun i (v : alloc.vec.Vec k.K) => Row L v.val (i + 1) (y ^ ·)) _ _ _ _ (by simp) ⟨rfl, fun i hi => ?_⟩ ?_ ?_
  · obtain rfl : i = 0 := by simpa using hi
    simpa [alloc.slice.Slice.into_vec, Array.make] using L.one
  · intro i it it' v hi e hv
    simp only [firm.fit.powers_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, vec_at v i (by rw [hv.1]; omega)]
    step with L.mul (hv.2 i.val (by omega)) ha as ⟨p, hp⟩
    step with alloc.vec.Vec.push_spec v p (by rw [hv.1]; omega) as ⟨w, hw⟩
    exact ⟨_, rfl, hw ▸ hv.push hp (pow_succ ..) fun _ _ => rfl⟩
  · intro it it' v e hv
    simp only [firm.fit.powers_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
theorem equation_spec {b a y} (p : Slice k.K) (t : Usize) {d : ℕ} (hp : Row L p.val (d + t.val + 1) (a ^ ·)) (hb : L.Is b y) (hd : d + t.val < 2 ^ 20) :
    firm.fit.equation fd p b t ⦃ r => Row L r.val (d + t.val + 1 + t.val + 1) (welch d t.val a y) ⦄ := by
  unfold firm.fit.equation
  have := @usize_big
  step with toVec_spec k.K.Insts.CoreCloneClone (fun _ => rfl) p as ⟨row, hrow⟩
  have main : firm.fit.equation_loop ⟨0#usize, t⟩ fd p b row ⦃ r => Row L r.val (d + t.val + 1 + t.val) (welch d t.val a y) ⦄ := by
    unfold firm.fit.equation_loop
    refine index_loop _ (fun i (v : alloc.vec.Vec k.K) => Row L v.val (d + t.val + 1 + i) (welch d t.val a y)) _ _ _ _ (by simp)
      (hrow ▸ hp.congr fun i hi => by rw [welch, if_pos hi]) ?_ ?_
    · intro i it it' v hi e hv
      simp only [firm.fit.equation_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at p i (by rw [hp.1]; omega)]
      step with L.mul hb (hp.2 i.val (by omega)) as ⟨q, hq⟩
      step with L.sub L.zero hq as ⟨s, hs⟩
      step with alloc.vec.Vec.push_spec v s (by rw [hv.1]; omega) as ⟨w, hw⟩
      exact ⟨_, rfl, hw ▸ hv.push hs (by rw [welch, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]) fun _ _ => rfl⟩
    · intro it it' v e hv
      simp only [firm.fit.equation_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hv⟩
  step with main as ⟨v, hv⟩
  simp only [slice_at p t (by rw [hp.1]; omega), bind_tc_ok]
  step with L.mul hb (hp.2 t.val (by omega)) as ⟨q, hq⟩
  exact spec_mono (alloc.vec.Vec.push_spec v q (by rw [hv.1]; omega)) fun w hw =>
    hw ▸ hv.push hq (by rw [welch, if_neg (by omega), if_neg (by omega)]) fun _ _ => rfl
theorem Rows.push {v h} {M : ℕ → ℕ → A} {a : alloc.vec.Vec k.K} (r : Rows L v h n M) (ha : Row L a.val n (M h)) : Rows L (v ++ [a]) (h + 1) n M :=
  ⟨by simp [r.1], fun i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
    · simpa [List.getElem?_append_left (r.1 ▸ c)] using r.2 i c
    · have : (v ++ [a])[i]! = a := by simp [← r.1]
      rwa [this]⟩
theorem equations_spec (f t : Usize) (hs : Slice Usize) (y : Slice k.K) (hn : hs.val.length = n) (h32 : n ≤ 32) (hy : Row L y.val n u)
    (hx : ∀ i < n, firm.fit.Field.holder fd hs.val[i]! ⦃ r => L.Is r (x i) ⦄) (hd : f.val + t.val < 2 ^ 20) :
    firm.fit.equations fd f hs y t ⦃ a b => Rows L a.val n (f.val + t.val + 1 + t.val + 1) (fun i => welch f.val t.val (x i) (u i)) ∧
      Rows L b.val n (f.val + t.val + 1) fun i => (x i ^ ·) ⦄ := by
  unfold firm.fit.equations firm.fit.equations_loop
  have := @usize_big
  refine index_loop _ (fun i (v : alloc.vec.Vec (alloc.vec.Vec k.K) × alloc.vec.Vec (alloc.vec.Vec k.K)) =>
    Rows L v.1.val i (f.val + t.val + 1 + t.val + 1) (fun i => welch f.val t.val (x i) (u i)) ∧ Rows L v.2.val i (f.val + t.val + 1) fun i => (x i ^ ·))
    _ _ _ _ (by simp) ⟨⟨rfl, nofun⟩, rfl, nofun⟩ ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi e ⟨ha, hb⟩
    have hi : i.val < n := by simpa [hn] using hi
    dsimp only at ha hb
    simp only [firm.fit.equations_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at hs i (by omega), slice_at y i (by rw [hy.1]; omega)]
    step with hx _ hi as ⟨p, hp⟩
    step as ⟨s, hs⟩
    step with powers_spec hp s (by omega) as ⟨w, hw⟩
    rw [hs] at hw
    step with equation_spec w.deref t (by simpa using hw) (hy.2 _ hi) hd as ⟨v, hv⟩
    step with alloc.vec.Vec.push_spec a v (by rw [ha.1]; omega) as ⟨a1, h1⟩
    step with alloc.vec.Vec.push_spec b w (by rw [hb.1]; omega) as ⟨b1, h2⟩
    exact ⟨_, rfl, h1 ▸ ha.push hv, h2 ▸ hb.push hw⟩
  · rintro it it' ⟨a, b⟩ e h
    simp only [firm.fit.equations_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hn] using h⟩
theorem unmarked_at_spec (found p : Slice k.K) (a t : Usize) {d : ℕ} {z : ℕ → A} {c : A} (ha : a.val = d + t.val + 1)
    (hz : Row L found.val (d + t.val + 1 + t.val) z) (hp : Row L p.val (d + t.val + 1) (c ^ ·)) :
    firm.fit.unmarked_at fd found a p t ⦃ r => r = decide ((locat d t.val z).eval c ≠ 0) ⦄ := by
  unfold firm.fit.unmarked_at
  simp only [slice_at p t (by rw [hp.1]; omega), bind_tc_ok]
  step with L.sub L.zero (hp.2 t.val (by omega)) as ⟨m, hm⟩
  have main : firm.fit.unmarked_at_loop ⟨0#usize, t⟩ fd found a p m ⦃ r => L.Is r (-(locat d t.val z).eval c) ⦄ := by
    unfold firm.fit.unmarked_at_loop
    refine index_loop _ (fun i (v : k.K) => L.Is v (-(c ^ t.val + ∑ j ∈ range i, z (d + t.val + 1 + j) * c ^ j))) _ _ _ _ (by simp)
      (by simpa using hm) ?_ ?_
    · intro i it it' v hi e hv
      have := found.property
      have l := hz.1
      simp only [firm.fit.unmarked_at_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at p i (by rw [hp.1]; omega)]
      step as ⟨j, hj⟩
      simp only [slice_at found j (by omega), bind_tc_ok]
      step with L.mul (hz.2 j.val (by omega)) (hp.2 i.val (by omega)) as ⟨q, hq⟩
      step with L.sub hv hq as ⟨s, hs⟩
      refine ⟨_, rfl, ?_⟩
      rwa [sum_range_succ, ← add_assoc, neg_add', ← ha, ← hj, ha]
    · intro it it' v e hv
      simp only [firm.fit.unmarked_at_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [eval_locat]⟩
  step with main as ⟨v, hv⟩
  rw [words_ne]
  exact (spec_ok _).2 (by simp only [ne_eq, L.null hv, neg_eq_zero])
/-- The equations of the holders in T hold for z. -/
def Meets' (d t : ℕ) (x u : ℕ → A) (T : Finset ℕ) (z : ℕ → A) : Prop := ∀ l ∈ T, (numer d t z).eval (x l) = u l * (locat d t z).eval (x l)
theorem unmarked_spec (f t : Usize) (hs : Slice Usize) (y : Slice k.K) {T : ℕ} (hT : nats hs.val = listed T) (h0 : 0 < #(members T))
    (hy : List.Forall₂ (fun a l => L.Is a (u l)) y.val (listed T))
    (hx : ∀ j : Usize, j.val ∈ members T → firm.fit.Field.holder fd j ⦃ r => L.Is r (x j.val) ⦄) (hd : f.val + t.val < 2 ^ 20) :
    firm.fit.unmarked fd f hs y t ⦃ r => ∃ z, members r.val = {l ∈ members T | (locat f.val t.val z).eval (x l) ≠ 0} ∧
      ((∃ z0, Meets' f.val t.val x u (members T) z0) → Meets' f.val t.val x u (members T) z) ⦄ := by
  unfold firm.fit.unmarked
  have := @usize_big
  have ln : hs.val.length = (listed T).length := by rw [← hT, nats_length]
  have at' (i : ℕ) : (hs.val[i]!).val = (listed T)[i]! := by rw [nats_bang, hT]
  step with equations_spec (x := fun i => x (listed T)[i]!) (u := fun i => u (listed T)[i]!) f t hs y ln (listed_le T)
    ⟨hy.length_eq, fun i hi => along_at hy hi⟩ (fun i hi => at' i ▸ hx _ (at' i ▸ listed_at hi)) hd as ⟨rows, pw, h1, h2⟩
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  step with solve_spec rows.slice h1 (by rwa [listed_length]) as ⟨found, rest, z, z1, z2⟩
  have iff (z : ℕ → A) : Solves (f.val + t.val + 1 + t.val) (listed T).length (fun i => welch f.val t.val (x (listed T)[i]!) (u (listed T)[i]!)) z ↔
      Meets' f.val t.val x u (members T) z := by
    simp only [Solves, miss_welch f.val t.val (fun i => x (listed T)[i]!) (fun i => u (listed T)[i]!)]
    refine ⟨fun h l hl => ?_, fun h i hi => h _ (listed_at hi)⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_listed'.2 hl)
    simpa only [getElem!_pos (listed T) i hi] using h i hi
  unfold firm.fit.unmarked_loop
  refine index_loop _ (fun i (v : U32) => members v.val = {l ∈ ((listed T).take i).toFinset | (locat f.val t.val z).eval (x l) ≠ 0}) _ _ _ _ (by simp)
    (by simp [members_zero]) ?_ ?_
  · intro i it it' v hi e hv
    have hi : i.val < (listed T).length := by simpa [ln] using hi
    have lt := (mem_members.1 (listed_at hi)).1
    simp only [firm.fit.unmarked_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, vec_at pw i (by rw [h2.1]; omega),
      slice_at hs i (by omega)]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step with unmarked_at_spec found.deref (pw.val[i.val]!).deref b t (d := f.val) (by omega) (by simpa using z1) (deref_val _ ▸ h2.2 _ hi) as ⟨c, hc⟩
    simp only [Std.lift, bind_tc_ok]
    step with U32.ShiftLeft_spec _ hs.val[i.val]! (by rw [at']; exact lt) as ⟨s, s1, _⟩
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, members_or, hv, take_next hi, List.toFinset_append, filter_union]
    congr 1
    rw [UScalar.cast_fromBool_val_eq, at', hc] at s1
    generalize (listed T)[i.val]! = l at s1 lt ⊢
    by_cases c0 : (locat f.val t.val z).eval (x l) = 0
    · rw [show s.val = 0 by simpa [c0] using s1, members_zero]; simp [filter_singleton, c0]
    · rw [shift_one lt (by simpa [c0] using s1)]; simp [filter_singleton, c0]
  · intro it it' v e hv
    simp only [firm.fit.unmarked_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, z, ?_, fun z0 h => (iff z).1 (z2 z0 ((iff z0).2 h))⟩
    rwa [List.take_of_length_le (by simp [ln]), listed_toFinset] at hv

end Refine.SeedEngineFirm.Proof.Fit

import Refine.SeedEngine.Proof.Setup.Base
/-! # The set-up: how many keys one holder sends to another -/
noncomputable section
namespace Refine.SeedEngine.Proof.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Common (Bytes)
open Refine.Mldsa (Gives Took read)
variable {t : Ground}

theorem big (W : Words64) : Usize.max = 2 ^ 64 - 1 := by
  have := Usize.bounds_eq; unfold Words64 at W; simp [Usize.max, Usize.numBits, W]
/-- A table with the value f j v at place n j + v. -/
def Table (n : ℕ) (p : alloc.vec.Vec Usize) (f : ℕ → ℕ → ℕ) : Prop :=
  p.val.length = n * n ∧ ∀ j < n, ∀ v < n, (p.val[n * j + v]!).val = f j v
theorem place_lt {n j v : ℕ} (hj : j < n) (hv : v < n) : n * j + v < n * n := by nlinarith
theorem place_inj {n j v a b : ℕ} (hv : v < n) (hb : b < n) (e : n * j + v = n * a + b) : j = a ∧ v = b := by
  have h1 : (n * j + v) / n = (n * a + b) / n := by rw [e]
  rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, Nat.div_eq_of_lt hb] at h1
  have : j = a := by omega
  subst this
  exact ⟨rfl, by omega⟩
theorem Table.at {n p f} (T : Table n p f) {j v : ℕ} (hj : j < n) (hv : v < n) {i : ℕ} (e : i = n * j + v) (hi : i < p.val.length) :
    (p.val[i]).val = f j v := by
  subst e; rw [← T.2 j hj v hv, getElem!_pos]
theorem Table.set {n p f} (T : Table n p f) {a b : ℕ} (ha : a < n) (hb : b < n) (i x : Usize) (e : i.val = n * a + b) :
    Table n (p.set i x) fun j v => if j = a ∧ v = b then x.val else f j v := by
  have hi : i.val < p.val.length := by rw [T.1, e]; exact place_lt ha hb
  refine ⟨by simpa using T.1, fun j hj v hv => ?_⟩
  dsimp only
  split
  · rename_i c
    rw [c.1, c.2, ← e]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hi]
  · rename_i c
    have : i.val ≠ n * j + v := fun h => c (by have := place_inj hb hv (e ▸ h); omega)
    rw [← T.2 j hj v hv]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne this]
theorem Table.congr {n p f g} (T : Table n p f) (h : ∀ j < n, ∀ v < n, f j v = g j v) : Table n p g :=
  ⟨T.1, fun j hj v hv => h j hj v hv ▸ T.2 j hj v hv⟩
theorem Table.const (n x : Usize) (p : alloc.vec.Vec Usize) {m : ℕ} (e : p.val = List.replicate m x) (hm : m = n.val * n.val) :
    Table n.val p fun _ _ => x.val := by
  refine ⟨by simp [e, hm], fun j hj v hv => ?_⟩
  have := place_lt hj hv
  rw [e, getElem!_pos _ _ (by simpa [hm] using this)]; simp

/-- j sends the key for U to v. -/
def Goes (n j v U : ℕ) : Prop := U.testBit v = false ∧ maker n U = j ∧ v ≠ j ∧ v ≠ next n U
theorem sends_count (t : Ground) (j v : ℕ) :
    (sends t j v).length = ((keyed t).map (·.set)).countP fun U => Goes t.n.val j v U := by
  rw [sends, heldBy, List.filter_filter, ← List.countP_eq_length_filter, List.countP_map]
  refine List.countP_congr fun u _ => ?_
  simp only [Function.comp, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  unfold Goes; tauto

theorem sent0_spec (W : Words64) (V : t.Good) (all crews : alloc.vec.Vec U32) (ha : nats all.val = Kin.setsOn t.toTerms t.on)
    (hc : nats crews.val = Kin.crewsOn t.toTerms t.on) :
    setup.sent_loop0 t.toTerms ⟨0#usize, crews.len⟩ all crews ⦃ r => nats r.val = (keyed t).map (·.set) ⦄ := by
  have hn : t.n.val ≤ 31 := V.valid.2.2.1
  have hl := family_length V
  have lc : crews.val.length = (Kin.crewsOn t.toTerms t.on).length := by rw [← hc, nats_length]
  simp only [keyed, List.length_append, List.length_map] at hl
  unfold setup.sent_loop0
  refine index_loop _ (fun i x => nats x.val = Kin.setsOn t.toTerms t.on ++ ((Kin.crewsOn t.toTerms t.on).take i).map fun B => 2 ^ t.n.val - 1 - B) _ _ _ _
    (by simp) (by simpa using ha) ?_ ?_
  · intro i it it' x hi e I
    have hi : i.val < crews.val.length := by simpa using hi
    have lx : x.val.length < Usize.max := by
      have := congrArg List.length I
      simp only [nats_length, List.length_append, List.length_map, List.length_take] at this
      rw [big W]; omega
    simp only [setup.sent_loop0.body, e, bind_tc_ok]
    step as ⟨B, hB⟩
    have eB : B.val = (Kin.crewsOn t.toTerms t.on)[i.val]'(lc ▸ hi) := by simp [hB, ← hc, nats]
    step as ⟨x1, h1⟩
    step as ⟨x2, h2, _⟩
    have p : 2 ^ t.n.val ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) hn
    have q : 0 < 2 ^ t.n.val := Nat.two_pow_pos _
    have e2 : x2.val = 2 ^ t.n.val := by
      rw [h2]; simp [Nat.shiftLeft_eq, U32.size, U32.numBits]; omega
    step as ⟨x3, h3⟩
    step as ⟨x4, h4⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    have := outside_val (B := B) (x := x1) (y := x3) (z := x4) hn (eB ▸ crews_lt (List.getElem_mem _)) h1 (by omega) h4
    rw [hy, nats_append, I, List.take_add_one, List.getElem?_eq_getElem (lc ▸ hi), List.map_append, List.append_assoc]
    congr 2
    simp [nats, this, eB]
  · intro it it' x e I
    simp only [setup.sent_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [I, List.take_of_length_le (by simp [lc])]
    simp [keyed, Function.comp_def]

theorem sent2_spec (W : Words64) (hn : t.n.val ≤ 31) (all : alloc.vec.Vec U32) (out : alloc.vec.Vec Usize) (i a b : Usize) {U : ℕ} {f}
    (hi : i.val < all.val.length) (hU : (all.val[i.val]).val = U) (ha : a.val = maker t.n.val U) (hb : b.val = next t.n.val U)
    (ha' : a.val < t.n.val) (T : Table t.n.val out f) (hf : ∀ j v, f j v ≤ 2 ^ 32) :
    setup.sent_loop1_loop0 t.toTerms ⟨0#usize, t.n⟩ all out i a b
      ⦃ r => Table t.n.val r fun j v => f j v + if Goes t.n.val j v U then 1 else 0 ⦄ := by
  unfold setup.sent_loop1_loop0
  refine index_loop _ (fun k x => Table t.n.val x fun j v => f j v + if v < k ∧ Goes t.n.val j v U then 1 else 0) _ _ _ _
    (by simp) (by simpa using T) ?_ ?_
  · intro v it it' x hv e I
    simp only [setup.sent_loop1_loop0.body, e, bind_tc_ok]
    step as ⟨x1, h1⟩
    step as ⟨x2, h2, _⟩
    step as ⟨x3, h3⟩
    have bit := bit_test h2 h3
    rw [h1, hU] at bit
    have skip (c : ∀ j, ¬ Goes t.n.val j v.val U) :
        Table t.n.val x fun j w => f j w + if w < v.val + 1 ∧ Goes t.n.val j w U then 1 else 0 :=
      I.congr fun j _ w _ => by
        by_cases d : w = v.val
        · subst d; simp [c]
        · simp [show w < v.val + 1 ↔ w < v.val by omega]
    split
    · rename_i c0
      have c0 : U.testBit v.val = false := by
        have : x3.val = 0 := by simp [c0]
        cases hh : U.testBit v.val <;> simp_all
      split
      · rename_i c1
        have c1 : v.val ≠ a.val := by simpa [nums] using c1
        split
        · rename_i c2
          have c2 : v.val ≠ b.val := by simpa [nums] using c2
          have pl := place_lt ha' hv
          have nn : t.n.val * t.n.val ≤ 31 * 31 := Nat.mul_le_mul hn hn
          have big := big W
          step as ⟨x4, h4⟩
          step as ⟨x5, h5⟩
          have e5 : x5.val = t.n.val * a.val + v.val := by omega
          have l5 : x5.val < x.val.length := by rw [I.1]; omega
          step as ⟨x6, back, h6, h7⟩
          have e6 := I.at ha' hv e5 l5
          rw [← h6] at e6
          have := hf a.val v.val
          have e6 : x6.val = f a.val v.val := by simpa using e6
          step as ⟨x7, h8⟩
          refine ⟨_, rfl, ?_⟩
          rw [h7]
          refine (I.set ha' hv x5 x7 e5).congr fun j _ w _ => ?_
          by_cases d : w = v.val
          · subst d
            by_cases d' : j = a.val
            · subst d'
              have : Goes t.n.val a.val v.val U := ⟨c0, ha.symm, c1, hb ▸ c2⟩
              simp [this, h8, e6]
            · have : ¬ Goes t.n.val j v.val U := fun g => d' (by rw [ha, g.2.1])
              simp [this, d']
          · simp [d, show w < v.val + 1 ↔ w < v.val by omega]
        · rename_i c2
          have c2 : v.val = b.val := by simpa [nums] using c2
          exact (spec_ok _).2 ⟨_, rfl, skip fun j g => g.2.2.2 (hb ▸ c2)⟩
      · rename_i c1
        have c1 : v.val = a.val := by simpa [nums] using c1
        exact (spec_ok _).2 ⟨_, rfl, skip fun j g => g.2.2.1 (by rw [c1, ha, g.2.1])⟩
    · rename_i c0
      refine (spec_ok _).2 ⟨_, rfl, skip fun j g => c0 ?_⟩
      rw [g.1] at bit
      exact UScalar.eq_of_val_eq (by simpa using bit)
  · intro it it' x e I
    simp only [setup.sent_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I.congr fun j _ v hv => by simp [hv]⟩

theorem sent1_spec (W : Words64) (V : t.Good) (all : alloc.vec.Vec U32) (out : alloc.vec.Vec Usize)
    (ha : nats all.val = (keyed t).map (·.set)) (T : Table t.n.val out fun _ _ => 0) :
    setup.sent_loop1 t.toTerms ⟨0#usize, all.len⟩ all out ⦃ r => Table t.n.val r fun j v => (sends t j v).length ⦄ := by
  have hn : t.n.val ≤ 31 := V.valid.2.2.1
  have hl := family_length V
  have la : all.val.length = (keyed t).length := by simpa using congrArg List.length ha
  unfold setup.sent_loop1
  refine index_loop _ (fun k x => Table t.n.val x fun j v => (((keyed t).map (·.set)).take k).countP fun U => Goes t.n.val j v U)
    _ _ _ _ (by simp) (by simpa using T) ?_ ?_
  · intro i it it' x hi e I
    have hi : i.val < all.val.length := by simpa using hi
    have hu := List.getElem_mem (la ▸ hi : i.val < (keyed t).length)
    have eU : (all.val[i.val]).val = ((keyed t)[i.val]'(la ▸ hi)).set := by
      have := congrArg (·[i.val]?) ha
      simpa [nats, hi, la ▸ hi] using this
    simp only [setup.sent_loop1.body, e, bind_tc_ok]
    step as ⟨U, hU⟩
    rw [← hU] at eU
    step with makers_spec t.n U (by omega) (eU ▸ family_outside V hu) as ⟨a, b, h1, h2⟩
    step with sent2_spec W hn all x i a b hi (U := U.val) (by rw [hU]) h1 h2 (by rw [h1, eU]; exact (makers_hold V hu).1) I
      (fun j v => List.countP_le_length.trans (by simp; omega)) as ⟨y, hy⟩
    refine ⟨_, rfl, hy.congr fun j _ v _ => ?_⟩
    rw [List.take_add_one, List.countP_append, List.getElem?_eq_getElem (by simpa using la ▸ hi)]
    simp [eU, List.countP_cons]
  · intro it it' x e I
    simp only [setup.sent_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, I.congr fun j _ v _ => ?_⟩
    rw [List.take_of_length_le (by simp [la]), sends_count]

theorem sent_spec (W : Words64) (V : t.Good) : setup.sent t.toTerms t.on ⦃ r => Table t.n.val r fun j v => (sends t j v).length ⦄ := by
  have hn : t.n.val ≤ 31 := V.valid.2.2.1
  have hf := V.valid.1
  have hf' := V.valid.2.1
  have nn : t.n.val * t.n.val ≤ 31 * 31 := Nat.mul_le_mul hn hn
  have big := big W
  unfold setup.sent
  refine spec_bind (Pₘ := fun x : alloc.vec.Vec U32 × alloc.vec.Vec U32 =>
    nats x.1.val = Kin.setsOn t.toTerms t.on ∧ nats x.2.val = Kin.crewsOn t.toTerms t.on) ?_ ?_
  · obtain ⟨t, _ | F⟩ := t
    · dsimp only at hn hf hf'
      step with sets_spec W t.n t.f 0#u32 hf (by omega) hn as ⟨all, ha⟩
      step with covers_spec W t V.valid as ⟨crews, hc⟩
      exact ⟨by simpa [Kin.setsOn] using ha, hc⟩
    · simp only [family.Family.impl.sets, bind_tc_ok]
      step with alloc.slice.Slice.to_vec_spec core.clone.CloneU32 _ (fun _ _ => rfl) as ⟨all, ha⟩
      step with family_covers_spec W F t (V.1 F rfl) V.2 as ⟨crews, hc⟩
      exact ⟨by rw [show all.val = F.sets.val from (congrArg (·.val) ha.symm).trans (deref_val _)]; rfl, hc⟩
  rintro ⟨all, crews⟩ ⟨ha, hc⟩
  step with sent0_spec W V all crews ha hc as ⟨all1, h1⟩
  step as ⟨m, hm⟩
  step with alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize m rfl as ⟨out, o1, o2⟩
  exact sent1_spec W V all1 out h1 (Table.const t.n 0#usize out o1 hm)

end Refine.SeedEngine.Proof.Setup

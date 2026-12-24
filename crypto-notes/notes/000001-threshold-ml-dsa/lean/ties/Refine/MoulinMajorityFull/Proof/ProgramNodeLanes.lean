import Refine.MoulinMajorityFull.Proof.CircuitPath
import Refine.MoulinMajorityFull.Proof.ProgramNodeEval
open Moulin moulin_majority_full.program
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Node
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull
open moulin_majority_full.program (Program Wire)
variable {c : program.Program}

theorem kept_spec : program.KEPT ⦃ r => r.val = 2 ^ 31 ⦄ := by
  unfold program.KEPT
  step as ⟨r, hr⟩
  rw [hr, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]), one_mul]
theorem none_val : program.NONE.val = 2 ^ 32 - 1 := by unfold program.NONE; rfl

theorem lane_spec (b : program.By) (mb : By) (hb : IsBy b mb) (kept shown : Slice field.Fp) (ys : Ys) (i : Usize)
    (hk : ∀ x ∈ kept.val, FpOk x) (hs : ∀ x ∈ shown.val, FpOk x) (hys : ∀ j < shown.val.length, ys j = fpOf shown.val[j]!)
    (hkr : ∀ s f, mb = .kept s f → f + i.val < kept.val.length) (hsr : ∀ f, mb = .shown f → f + i.val < shown.val.length) :
    b.lane kept shown i ⦃ r => FpOk r ∧ fpOf r = mb.lane (kept.val.map fpOf) ys i.val ⦄ := by
  unfold program.By.lane
  cases mb with
  | num s =>
    obtain ⟨h1, h2, h3⟩ := hb
    rw [if_pos (UScalar.eq_of_val_eq (by rw [h1, none_val])), spec_ok]
    exact ⟨h2, h3⟩
  | kept s f =>
    obtain ⟨h1, h2, h3, h4⟩ := hb
    rw [if_neg (fun e => by have := congrArg UScalar.val e; rw [none_val] at this; omega)]
    step with kept_spec as ⟨k, ek⟩
    rw [if_pos (by scalar_tac)]
    step with kept_spec as ⟨k2, ek2⟩
    step as ⟨d, ed⟩
    step as ⟨d2, ed2⟩
    have ed2 : d2.val = f := by rw [ed2, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]; omega
    step as ⟨j, ej⟩
    have hj : j.val < kept.val.length := by have := hkr s f rfl; omega
    step as ⟨x, ex⟩
    have hx : FpOk x := hk x (by rw [ex]; exact List.getElem_mem _)
    step with fp_mul_spec b.scale x h3 hx as ⟨r, hr1, hr2⟩
    refine ⟨hr1, ?_⟩
    rw [hr2, h4]
    have hj' : f + i.val < kept.val.length := by omega
    simp [By.lane, ex, ej, ed2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
  | shown f =>
    obtain ⟨h1, h2, h3⟩ := hb
    rw [if_neg (fun e => by have := congrArg UScalar.val e; rw [none_val] at this; omega)]
    step with kept_spec as ⟨k, ek⟩
    rw [if_neg (by scalar_tac)]
    step as ⟨d, ed⟩
    have ed : d.val = f := by rw [ed, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]; omega
    step as ⟨j, ej⟩
    have hj : j.val < shown.val.length := by have := hsr f rfl; omega
    step as ⟨x, ex⟩
    have hx : FpOk x := hs x (by rw [ex]; exact List.getElem_mem _)
    have hs1 : FpOk b.scale := by show b.scale.val < _; rw [h3]; decide
    step with fp_mul_spec b.scale x hs1 hx as ⟨r, hr1, hr2⟩
    refine ⟨hr1, ?_⟩
    rw [hr2]
    have e1 : fpOf b.scale = 1 := by simp [fpOf, h3]
    rw [e1, one_mul, By.lane, hys _ (by omega), ← ed, ← ej, ex]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]

def At (p : List field.Fp) (w : ℕ) (x : Fp) : Prop := ∃ y, p[w]? = some y ∧ FpOk y ∧ fpOf y = x
theorem At.set_ne {p : List field.Fp} {w : ℕ} {x : Fp} (h : At p w x) {k : ℕ} (hk : k ≠ w) (y : field.Fp) :
    At (p.set k y) w x := by
  obtain ⟨z, hz, h1, h2⟩ := h; exact ⟨z, by rw [List.getElem?_set_ne hk]; exact hz, h1, h2⟩

theorem lanes_one_spec (c : program.Program) (s : secret.Secret (alloc.vec.Vec field.Fp)) (out len : Usize)
    (w : program.Wires) (b : program.By) (v : Wv) (mb : By) (val : ℕ → Fp) (ys : Ys) (a : ℕ → Fp)
    (hw : IsW c w v) (hb : IsBy b mb) (hlen : len.val ≤ v.len)
    (hol : out.val + len.val ≤ (s : alloc.vec.Vec field.Fp).val.length)
    (hread : ∀ i < len.val, v.get (c.lists.val.map (·.val)) i < out.val ∧
      At (s : alloc.vec.Vec field.Fp).val (v.get (c.lists.val.map (·.val)) i) (val (v.get (c.lists.val.map (·.val)) i)))
    (hk : ∀ x ∈ c.kept.val, FpOk x) (hs : ∀ x ∈ c.values.val, FpOk x)
    (hys : ∀ j < c.values.val.length, ys j = fpOf c.values.val[j]!)
    (hkr : ∀ s f, mb = .kept s f → f + len.val ≤ c.kept.val.length) (hsr : ∀ e ∈ mb.reads len.val, e < c.values.val.length)
    (ha : ∀ i < len.val, At (s : alloc.vec.Vec field.Fp).val (out.val + i) (a i)) (hout : out.val ≤ 2 ^ 32) :
    Program.evaluate_loop1_loop0 ⟨0#usize, len⟩ s c.lists c.kept c.values out w b ⦃ s' =>
      (s' : alloc.vec.Vec field.Fp).val.length = (s : alloc.vec.Vec field.Fp).val.length ∧
      (∀ x, (x < out.val ∨ out.val + len.val ≤ x) → (s' : alloc.vec.Vec field.Fp).val[x]? = (s : alloc.vec.Vec field.Fp).val[x]?) ∧
      ∀ i < len.val, At (s' : alloc.vec.Vec field.Fp).val (out.val + i)
        (a i + mb.lane (c.kept.val.map fpOf) ys i * val (v.get (c.lists.val.map (·.val)) i)) ⦄ := by
  unfold Program.evaluate_loop1_loop0
  refine Loop.range_loop _ len.val (fun j (t : secret.Secret (alloc.vec.Vec field.Fp)) =>
      (t : alloc.vec.Vec field.Fp).val.length = (s : alloc.vec.Vec field.Fp).val.length ∧
      (∀ x, (x < out.val ∨ out.val + len.val ≤ x) → (t : alloc.vec.Vec field.Fp).val[x]? = (s : alloc.vec.Vec field.Fp).val[x]?) ∧
      (∀ i < len.val, i < j → At (t : alloc.vec.Vec field.Fp).val (out.val + i)
        (a i + mb.lane (c.kept.val.map fpOf) ys i * val (v.get (c.lists.val.map (·.val)) i))) ∧
      ∀ i < len.val, j ≤ i → At (t : alloc.vec.Vec field.Fp).val (out.val + i) (a i)) _ _ _ rfl (Nat.zero_le _)
    ⟨rfl, fun _ _ => rfl, fun i _ h => absurd h (Nat.not_lt_zero _), fun i hi _ => ha i hi⟩ ?_ ?_
  · intro i it it' t hi e ⟨t1, t2, t3, t4⟩
    unfold Program.evaluate_loop1_loop0.body
    simp only [e, bind_tc_ok]
    obtain ⟨rfl, hv⟩ := id hw
    have hiw : i.val < w.len.val := by have : (wv w).len = w.len.val := rfl; omega
    obtain ⟨hr1, hr2⟩ := hread i.val hi
    have hrun : w.listed.val = 0 → w.at.val + w.step.val * i.val < 2 ^ 32 := fun e0 => by
      have : (wv w).get (c.lists.val.map (·.val)) i.val = w.at.val + w.step.val * i.val := by simp [wv, Wv.get, e0]
      omega
    have hlist : w.listed.val ≠ 0 → w.at.val + i.val < (alloc.vec.Vec.deref c.lists).val.length := fun e0 => by
      have := (hv e0 (by omega)).2.1; rw [deref_val]; omega
    step with wire_spec w _ i hiw hrun hlist as ⟨wire, ewire⟩
    rw [deref_val] at ewire
    step as ⟨hlt⟩
    simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    step as ⟨p, ep⟩
    have hp : p.val < (t : alloc.vec.Vec field.Fp).val.length := by omega
    step as ⟨f, ef⟩
    obtain ⟨y0, hy0, hy1, hy2⟩ := t4 i.val hi le_rfl
    have ef : f = y0 := by rw [ef]; rw [← ep] at hy0; exact (List.getElem?_eq_some_iff.1 hy0).2
    have hwo : wire.val < out.val := hlt
    have hwl : wire.val < (t : alloc.vec.Vec field.Fp).val.length := by omega
    step as ⟨f1, ef1⟩
    obtain ⟨y1, hy1', hy1a, hy1b⟩ := hr2
    have ef1 : f1 = y1 := by
      simp only [← ewire] at hy1'
      rw [ef1]; have := t2 wire.val (.inl hwo)
      rw [← this] at hy1'; exact (List.getElem?_eq_some_iff.1 hy1').2
    rw [← ef] at hy1 hy2
    rw [← ef1] at hy1a hy1b
    have hkr' : ∀ s f, mb = .kept s f → f + i.val < (alloc.vec.Vec.deref c.kept).val.length := fun s f e0 => by
      rw [deref_val]; have := hkr s f e0; omega
    have hsr' : ∀ f, mb = .shown f → f + i.val < (alloc.vec.Vec.deref c.values).val.length := fun f e0 => by
      rw [deref_val]; subst e0; have := hsr (f + len.val - 1) (by simp [By.reads]; omega); omega
    step with lane_spec b mb hb _ _ ys i (by rw [deref_val]; exact hk) (by rw [deref_val]; exact hs)
      (by rw [deref_val]; exact hys) hkr' hsr' as ⟨f2, hf2a, hf2b⟩
    step with fp_mul_spec f1 f2 hy1a hf2a as ⟨f3, hf3a, hf3b⟩
    step with fp_add_spec f f3 hy1 hf3a as ⟨f4, hf4a, hf4b⟩
    simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
    step as ⟨q, eq⟩
    have hq : q.val < (t : alloc.vec.Vec field.Fp).val.length := by omega
    step as ⟨x, back, ex, eback⟩
    have hv' : (back f4 : alloc.vec.Vec field.Fp).val = (t : alloc.vec.Vec field.Fp).val.set (out.val + i.val) f4 := by
      rw [eback, alloc.vec.Vec.set_val_eq, eq]
    refine ⟨back f4, rfl, ?_, ?_, ?_, ?_⟩
    · rw [hv', List.length_set, t1]
    · intro x hx; rw [hv', List.getElem?_set_ne (by omega), t2 x hx]
    · intro j hj hj'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
      · rw [hv']; exact (t3 j hj hj').set_ne (by omega) f4
      · rw [hv']; refine ⟨f4, List.getElem?_set_self (by omega), hf4a, ?_⟩
        rw [hf4b, hy2, hf3b, hy1b, hf2b, deref_val, mul_comm]
    · intro j hj hj'
      rw [hv']; exact (t4 j hj (by omega)).set_ne (by omega) f4
  · intro it t e ⟨t1, t2, t3, t4⟩
    unfold Program.evaluate_loop1_loop0.body
    simp only [e, bind_tc_ok]
    exact ⟨t, rfl, t1, t2, fun i hi => t3 i hi hi⟩

theorem lanes_all_spec (c : program.Program) (s : secret.Secret (alloc.vec.Vec field.Fp)) (first b out len : Usize)
    (l : List (Wv × By)) (val : ℕ → Fp) (ys : Ys) (a : ℕ → Fp) (hfb : first.val ≤ b.val) (hb : b.val ≤ c.inputs.val.length)
    (hl : List.Forall₂ (fun z y => IsW c z.1 y.1 ∧ IsBy z.2 y.2) ((c.inputs.val.drop first.val).take (b.val - first.val)) l)
    (hz : ∀ z ∈ l, len.val ≤ z.1.len ∧ (∀ i < len.val, z.1.get (c.lists.val.map (·.val)) i < out.val ∧
      At (s : alloc.vec.Vec field.Fp).val (z.1.get (c.lists.val.map (·.val)) i) (val (z.1.get (c.lists.val.map (·.val)) i))) ∧
      (∀ e ∈ z.2.reads len.val, e < c.values.val.length) ∧ ∀ s f, z.2 = .kept s f → f + len.val ≤ c.kept.val.length)
    (hk : ∀ x ∈ c.kept.val, FpOk x) (hs : ∀ x ∈ c.values.val, FpOk x) (hys : ∀ j < c.values.val.length, ys j = fpOf c.values.val[j]!)
    (hol : out.val + len.val ≤ (s : alloc.vec.Vec field.Fp).val.length)
    (ha : ∀ i < len.val, At (s : alloc.vec.Vec field.Fp).val (out.val + i) (a i)) (hout : out.val ≤ 2 ^ 32) :
    Program.evaluate_loop1 ⟨first, b⟩ s c.inputs c.lists c.kept c.values out len ⦃ s' =>
      (s' : alloc.vec.Vec field.Fp).val.length = (s : alloc.vec.Vec field.Fp).val.length ∧
      (∀ x, (x < out.val ∨ out.val + len.val ≤ x) → (s' : alloc.vec.Vec field.Fp).val[x]? = (s : alloc.vec.Vec field.Fp).val[x]?) ∧
      ∀ i < len.val, At (s' : alloc.vec.Vec field.Fp).val (out.val + i)
        (a i + (l.map fun z => z.2.lane (c.kept.val.map fpOf) ys i * val (z.1.get (c.lists.val.map (·.val)) i)).sum) ⦄ := by
  have hlen := hl.length_eq
  simp only [List.length_take, List.length_drop] at hlen
  unfold Program.evaluate_loop1
  refine Loop.range_loop _ b.val (fun t (u : secret.Secret (alloc.vec.Vec field.Fp)) => first.val ≤ t ∧
      (u : alloc.vec.Vec field.Fp).val.length = (s : alloc.vec.Vec field.Fp).val.length ∧
      (∀ x, (x < out.val ∨ out.val + len.val ≤ x) → (u : alloc.vec.Vec field.Fp).val[x]? = (s : alloc.vec.Vec field.Fp).val[x]?) ∧
      ∀ i < len.val, At (u : alloc.vec.Vec field.Fp).val (out.val + i)
        (a i + ((l.take (t - first.val)).map fun z => z.2.lane (c.kept.val.map fpOf) ys i * val (z.1.get (c.lists.val.map (·.val)) i)).sum))
    _ _ _ rfl hfb ⟨le_rfl, rfl, fun _ _ => rfl, fun i hi => by simpa using ha i hi⟩ ?_ ?_
  · intro t it it' u ht e ⟨u0, u1, u2, u3⟩
    unfold Program.evaluate_loop1.body
    simp only [e, bind_tc_ok]
    have hk' : t.val - first.val < l.length := by omega
    obtain ⟨zt, hzt⟩ : ∃ zt, c.inputs.val[t.val]? = some zt := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hpair := (List.forall₂_iff_get.1 hl).2 (t.val - first.val) (by simp; omega) hk'
    have hti : t.val < c.inputs.val.length := by omega
    have hget : (List.take (b.val - first.val) (List.drop first.val c.inputs.val)).get ⟨t.val - first.val, by simp; omega⟩ =
        c.inputs.val[t.val] := by
      simp only [List.get_eq_getElem, List.getElem_take, List.getElem_drop]; congr 1; omega
    rw [hget] at hpair
    step as ⟨wires, bb, ep⟩
    rw [← ep] at hpair
    obtain ⟨hw1, hb1⟩ := hpair
    have hzl : l.get ⟨t.val - first.val, hk'⟩ ∈ l := List.get_mem ..
    obtain ⟨z1, z2, z3, z4⟩ := hz _ hzl
    step with lanes_one_spec c u out len wires bb (l.get ⟨t.val - first.val, hk'⟩).1 (l.get ⟨t.val - first.val, hk'⟩).2 val ys
      (fun i => a i + ((l.take (t.val - first.val)).map fun z => z.2.lane (c.kept.val.map fpOf) ys i *
        val (z.1.get (c.lists.val.map (·.val)) i)).sum) hw1 hb1 z1 (by omega)
      (fun i hi => ⟨(z2 i hi).1, by
        obtain ⟨y, hy, h1, h2⟩ := (z2 i hi).2
        exact ⟨y, by rw [u2 _ (.inl (z2 i hi).1)]; exact hy, h1, h2⟩⟩) hk hs hys (z4 · · ·) z3 u3 hout as ⟨u', hu1, hu2, hu3⟩
    refine ⟨u', rfl, by omega, by rw [hu1, u1], fun x hx => by rw [hu2 x hx, u2 x hx], fun i hi => ?_⟩
    have := hu3 i hi
    rw [show t.val + 1 - first.val = (t.val - first.val) + 1 by omega, List.take_add_one,
      List.getElem?_eq_getElem hk', Option.toList_some, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ← add_assoc]
    exact this
  · intro it u e ⟨u0, u1, u2, u3⟩
    unfold Program.evaluate_loop1.body
    simp only [e, bind_tc_ok]
    refine ⟨u, rfl, u1, u2, fun i hi => ?_⟩
    have := u3 i hi
    rwa [List.take_of_length_le (by omega)] at this

theorem evaluate_lanes_spec (c : program.Program) (n : program.Node) (val : ℕ → Fp) (ys : Ys) (l : List (Wv × By))
    (hf : c.follows.val = 0) (hk : n.kind.val = 1) (hd : n.first.val + n.count.val ≤ c.inputs.val.length)
    (ho : n.out.val + n.len.val ≤ (pts c).length)
    (hl : List.Forall₂ (fun z y => IsW c z.1 y.1 ∧ IsBy z.2 y.2) (nodeInputs c n) l)
    (hys : ∀ j < c.values.val.length, ys j = fpOf c.values.val[j]!)
    (hz : ∀ z ∈ l, n.len.val ≤ z.1.len ∧ (∀ i < n.len.val, z.1.get (c.lists.val.map (·.val)) i < n.out.val ∧
      PointIs c (z.1.get (c.lists.val.map (·.val)) i) (val (z.1.get (c.lists.val.map (·.val)) i))) ∧
      (∀ e ∈ z.2.reads n.len.val, e < c.values.val.length) ∧ ∀ s f, z.2 = .kept s f → f + n.len.val ≤ c.kept.val.length)
    (hk' : ∀ x ∈ c.kept.val, FpOk x) (hv : ∀ x ∈ c.values.val, FpOk x) (hp : ∀ i < n.len.val, ∃ a, PointIs c (n.out.val + i) a) :
    c.evaluate n ⦃ c' => ∃ a : ℕ → Fp, (∀ i < n.len.val, PointIs c (n.out.val + i) (a i)) ∧ Fills c c' n.out.val n.len.val fun i =>
      a i + (l.map fun z => z.2.lane (c.kept.val.map fpOf) ys i * val (z.1.get (c.lists.val.map (·.val)) i)).sum ⦄ := by
  choose! a ha using hp
  unfold program.Program.evaluate
  have hf1 : ¬ c.follows = 1#usize := fun e => by rw [e] at hf; simp at hf
  rw [if_neg hf1]
  step as ⟨out, eo⟩
  have eo : out.val = n.out.val := by rw [eo, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
  step as ⟨len, el⟩
  have el : len.val = n.len.val := by rw [el, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
  have hk0 : ¬ n.kind = program.TERMS := fun e => by unfold program.TERMS at e; rw [e] at hk; simp at hk
  have hk1 : n.kind = program.LANES := by unfold program.LANES; exact UScalar.eq_of_val_eq (by simp [hk])
  rw [if_neg hk0, if_pos hk1]
  step as ⟨b, eb⟩
  have hout : out.val ≤ 2 ^ 32 := by rw [eo]; scalar_tac
  step with lanes_all_spec c c.points n.first b out len l val ys a (by omega) (by omega)
    (by rw [show b.val - n.first.val = n.count.val by omega]; exact hl)
    (fun z hz' => by rw [el, eo]; exact hz z hz') hk' hv hys (by rw [eo, el]; exact ho) (fun i hi => by rw [eo]; exact ha i (el ▸ hi))
    hout as ⟨s', h1, h2, h3⟩
  refine ⟨a, ha, s', rfl, h1, fun x hx => by rw [eo, el] at h2; exact h2 x hx, fun i hi => ?_⟩
  have := h3 i (el ▸ hi)
  rw [eo] at this
  exact this
end Refine.MoulinMajorityFull.Prog.Node

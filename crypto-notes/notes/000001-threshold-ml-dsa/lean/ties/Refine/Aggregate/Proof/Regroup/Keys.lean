import Refine.Aggregate.Proof.Regroup.Cells
import Refine.Aggregate.Proof.Regroup.Cover
open aggregate_verify.table aggregate_verify.table.regroup
namespace Refine.Aggregate.Load.Lanes
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow aggregate_verify Finset

attribute [-step] Array.index_usize_spec Slice.index_usize_spec alloc.vec.Vec.index_usize_spec
attribute [local step] word_spec slice_spec vec_spec
attribute [local irreducible] mSum rSum cw runW

attribute [local irreducible] sSum cSum oW

instance : Inhabited terms.Run := ⟨⟨0#u64, 0#u64, 0#u64, 0#u64, 0#u64⟩⟩
instance : Inhabited (terms.Term 4#usize) := ⟨⟨0#u32, 0#u32, default, (default : Std.Array U64 4#usize)⟩⟩

@[step] theorem pairs_of_spec (sh : Slice (Std.Array U64 6#usize)) (lo hi : Usize) (h1 : lo.val ≤ hi.val)
    (h2 : hi.val ≤ sh.val.length) (hs : Small 4 sh.val) :
    pairs_of sh lo hi ⦃ o => o.val.length ≤ hi.val ∧ Small 0 o.val ∧ ∀ F : ℕ → ℕ → V,
      (o.val.map fun k => F (g k 0) (g k 1)).sum = ∑ i ∈ Ico lo.val hi.val, F (g sh.val[i]! 4) (g sh.val[i]! 5) ⦄ := by
  unfold pairs_of pairs_of_loop
  refine range_loop _ (fun i o => o.val.length ≤ i ∧ Small 0 o.val ∧ ∀ F : ℕ → ℕ → V,
      (o.val.map fun k => F (g k 0) (g k 1)).sum = ∑ i ∈ Ico lo.val i, F (g sh.val[i]! 4) (g sh.val[i]! 5)) _ _ _ _
    ⟨by simp, by simp [Small], by simp⟩ ?_ ?_
  · rintro it it' o i e h0 hi ⟨q1, q2, q3⟩
    simp only [pairs_of_loop.body, e, bind_tc_ok]
    have hb := hs _ (mem_get (show i.val < _ by omega))
    step*
    subst a_post a1_post
    simp only [turn_cont, true_and, out1_post]
    refine ⟨by simp; omega, q2.push (by simpa [g_make, *] using hb.1) (by simpa [g_make, *] using hb.2), fun F => ?_⟩
    rw [List.map_append, List.sum_append, q3, sum_Ico_succ_top h0]
    simp [g_make, *]
  · rintro it o e h
    simp only [pairs_of_loop.body, e, bind_tc_ok]
    exact done_spec (by simpa [h1] using h)

def h10 (k : Std.Array U64 10#usize) : List ℕ := [g k 0, g k 1, g k 2, g k 3, g k 4]
def h11 (k : Std.Array U64 11#usize) : List ℕ := [g k 1, g k 7, g k 8, g k 9, g k 10]
noncomputable def tSum (W : List ℕ → ℕ → ℕ → ℕ → V) (l : List (Std.Array U64 11#usize)) : V :=
  (l.map fun k => rSum (fun r c => W (h11 k) r c (g k 0)) (g k 2) (g k 3) (g k 4) (g k 5) (g k 6)).sum
def Named (n : ℕ) (l : List (Std.Array U64 11#usize)) : Prop := ∀ k ∈ l, g k 0 < n * n ∧ g k 1 < 2 ^ 32
attribute [local irreducible] tSum

@[step] theorem add_terms_spec (m : Std.Array U64 4#usize) (n : Usize) (r : terms.Run) (hd : Std.Array U64 10#usize)
    (out : alloc.vec.Vec (Std.Array U64 11#usize)) (hn : n.val ≤ 16) (hl : out.val.length ≤ 2 ^ 20)
    (h0 : g hd 0 < 2 ^ 32) (hs : Named n.val out.val) :
    add_terms m n r hd out ⦃ o => Named n.val o.val ∧ ∀ W, tSum W o.val = tSum W out.val +
      runSum (fun r c => mSum n.val (g m) (W (h10 hd) r c)) r ⦄ := by
  have hnn : n.val * n.val ≤ 256 := Nat.mul_le_mul hn hn
  have := usize_max
  unfold add_terms add_terms_loop
  step as ⟨nn, hq⟩
  refine range_loop _ (fun i o => o.val.length ≤ out.val.length + i ∧ Named n.val o.val ∧ ∀ W, tSum W o.val =
    tSum W out.val + ∑ y ∈ range i, if bitW (g m) y then runSum (fun r c => W (h10 hd) r c y) r else 0) _ _ _ _
    ⟨by simp, hs, by simp⟩ ?_ ?_
  · rintro it it' o y e - hi ⟨q1, q2, q3⟩
    simp only [add_terms_loop.body, e, bind_tc_ok]
    step*
    · have hy : i.val = y.val := by rw [i_post, cast_u64]
      simp only [turn_cont, true_and, out1_post]
      refine ⟨by simp; omega, fun k hk => ?_, fun W => ?_⟩
      · rcases List.mem_append.1 hk with hk | hk
        · exact q2 k hk
        · rw [List.mem_singleton.1 hk]; simp only [g_make, List.getElem!_cons_zero, List.getElem!_cons_succ]; omega
      · rw [sum_range_succ, ← b_post, if_pos ‹b = true›, ← add_assoc, ← q3, tSum, tSum, List.map_append, List.sum_append]
        simp only [h11, h10, runSum, g_make, List.getElem!_cons_zero, List.getElem!_cons_succ, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, hy, i1_post, i2_post, i3_post, i4_post, i5_post]
    · refine ⟨rfl, by dsimp only; omega, q2, fun W => ?_⟩
      rw [q3, sum_range_succ, ← b_post, if_neg ‹¬ b = true›, add_zero]
  · rintro it o e ⟨_, q2, q3⟩
    simp only [add_terms_loop.body, e, bind_tc_ok]
    refine done_spec ⟨q2, fun W => ?_⟩
    rw [q3, runSum, ← mSum_rSum, mSum]
    simp [hq, runSum]

theorem most_spec : MOST_CELLS ⦃ x => x.val = 2 ^ 20 ⦄ := by
  unfold MOST_CELLS
  step as ⟨x, hx⟩
  · rcases System.Platform.numBits_eq with h | h <;> simp [h]
  have := usize_max
  rw [hx, Nat.mod_eq_of_lt] <;> scalar_tac
attribute [local step] most_spec

@[step] theorem add_runs_spec (m : Std.Array U64 4#usize) (n : Usize) (runs : Slice terms.Run) (hd : Std.Array U64 10#usize)
    (out : alloc.vec.Vec (Std.Array U64 11#usize)) (hn : n.val ≤ 16) (hl : out.val.length ≤ 2 ^ 20)
    (h0 : g hd 0 < 2 ^ 32) (hs : Named n.val out.val) :
    add_runs m n runs hd out ⦃ ok o => ok = true → o.val.length ≤ 2 ^ 20 ∧ Named n.val o.val ∧
      ∀ W, tSum W o.val = tSum W out.val + (runs.val.map (runSum fun r c => mSum n.val (g m) (W (h10 hd) r c))).sum ⦄ := by
  unfold add_runs add_runs_loop
  refine range_loop _ (fun i o => o.val.length ≤ 2 ^ 20 ∧ Named n.val o.val ∧ ∀ W, tSum W o.val = tSum W out.val +
    ∑ j ∈ range i, runSum (fun r c => mSum n.val (g m) (W (h10 hd) r c)) runs.val[j]!) _ _ _ _ ⟨hl, hs, by simp⟩ ?_ ?_
  · rintro it it' o i e - hi ⟨q1, q2, q3⟩
    simp only [add_runs_loop.body, e, bind_tc_ok]
    step as ⟨r, er⟩
    step as ⟨o1, u1, u2⟩
    step as ⟨x, ex⟩
    split
    · exact done_spec (by simp)
    · refine (spec_ok _).2 ⟨rfl, by scalar_tac, u1, fun W => ?_⟩
      rw [u2, q3, sum_range_succ, er, add_assoc]
  · rintro it o e ⟨q1, q2, q3⟩
    simp only [add_runs_loop.body, e, bind_tc_ok]
    refine done_spec fun _ => ⟨q1, q2, fun W => ?_⟩
    rw [q3, sum_list_range]; simp

@[step] theorem add_shared_spec (sh : Slice (Std.Array U64 6#usize)) (n : Usize) (hd : Std.Array U64 10#usize)
    (out : alloc.vec.Vec (Std.Array U64 11#usize)) (hn : n.val ≤ 16) (hl : out.val.length ≤ 2 ^ 20)
    (h0 : g hd 0 < 2 ^ 32) (hs : Named n.val out.val) (h1 : sh.val.length < 2 ^ 32) (h2 : Small 4 sh.val) :
    add_shared sh n hd out ⦃ ok o => ok = true → o.val.length ≤ 2 ^ 20 ∧ Named n.val o.val ∧
      ∀ W, tSum W o.val = tSum W out.val + sSum n.val (W (h10 hd)) sh.val ⦄ := by
  have hnn : n.val * n.val ≤ 256 := Nat.mul_le_mul hn hn
  unfold add_shared add_shared_loop
  refine loop.spec_decr_nat (fun x => sh.val.length - x.2.val) (fun x => x.2.val ≤ sh.val.length ∧
    x.1.val.length ≤ 2 ^ 20 ∧ Named n.val x.1.val ∧ ∀ W, tSum W x.1.val = tSum W out.val + ∑ i ∈ Ico 0 x.2.val,
      mSum n.val (g sh.val[i]!) (W (h10 hd) (g sh.val[i]! 4) (g sh.val[i]! 5))) _ _ _ ?_ ⟨by simp, hl, hs, by simp⟩
  rintro ⟨o, a⟩ ⟨q1, q2, q3, q4⟩
  dsimp only at q1 q2 q3 q4
  simp only [add_shared_loop.body]
  split
  · step as ⟨e, u1, u2, u3⟩
    step as ⟨k0, f0⟩
    step as ⟨i0, e0⟩
    step as ⟨k1, f1⟩
    step as ⟨i1, e1⟩
    step as ⟨k2, f2⟩
    step as ⟨i2, e2⟩
    step as ⟨k3, f3⟩
    step as ⟨i3, e3⟩
    step as ⟨p, p1, p2, p3⟩
    step with cover_spec p.deref (by simpa using p2) (by simp; omega) as ⟨runs, r1⟩
    generalize hm : Array.make 4#usize _ _ = m
    have hm4 : ∀ j < 4, g m j = g sh.val[a.val]! j := by
      intro j hj
      subst hm f0 f1 f2 f3
      interval_cases j <;> simp [g_make, *]
    step as ⟨b, o1, w⟩
    split
    · obtain ⟨w1, w2, w3⟩ := w ‹_›
      refine (spec_ok _).2 ⟨u2, w1, w2, fun W => ?_, by dsimp only; omega⟩
      dsimp only
      rw [w3, q4, deref_val, r1, deref_val, p3 fun r c => mSum n.val (g m) (W (h10 hd) r c),
        ← sum_Ico_consecutive _ (Nat.zero_le a.val) u1.le, add_assoc]
      congr 2
      exact sum_congr rfl fun i hi => mSum_congr hnn (fun j hj => by rw [hm4 j hj, u3 i hi j (by simpa using hj)]) _
    · exact (spec_ok _).2 (by simp)
  · refine (spec_ok _).2 fun _ => ⟨q2, q3, fun W => ?_⟩
    rw [q4, sSum, sum_list_range, range_eq_Ico, show a.val = sh.val.length by scalar_tac]

def hT (t : terms.Term 4#usize) : List ℕ := [t.tpl.val, g t.coef 0, g t.coef 1, g t.coef 2, g t.coef 3]
noncomputable def termW (n : ℕ) (W : List ℕ → ℕ → ℕ → ℕ → V) (t : terms.Term 4#usize) : V :=
  runW n (W (hT t)) t.run.r0.val t.run.sr.val t.run.c0.val t.run.sc.val t.run.len.val
def TermsOk (l : List (terms.Term 4#usize)) : Prop :=
  ∀ t ∈ l, RunOk t.run.r0.val t.run.sr.val t.run.c0.val t.run.sc.val t.run.len.val

@[step] theorem by_template_spec (t : terms.Terms 4#usize) (h : TermsOk t.terms.val) :
    by_template t ⦃ o => (∀ k ∈ o.val, KeyOk k) ∧ ∀ n W,
      (o.val.map fun k => oW n (W (h10 k)) k).sum = (t.terms.val.map (termW n W)).sum ⦄ := by
  have main : by_template_loop ⟨0#usize, t.terms.len⟩ t.terms (alloc.vec.Vec.new _) ⦃ o =>
      (∀ k ∈ o.val, KeyOk k) ∧ ∀ n W, (o.val.map fun k => oW n (W (h10 k)) k).sum = (t.terms.val.map (termW n W)).sum ⦄ := by
    unfold by_template_loop
    refine range_loop _ (fun i o => o.val.length ≤ i ∧ (∀ k ∈ o.val, KeyOk k) ∧ ∀ n W,
      (o.val.map fun k => oW n (W (h10 k)) k).sum = ∑ j ∈ range i, termW n W t.terms.val[j]!) _ _ _ _ (by simp) ?_ ?_
    · rintro it it' o i e - hi ⟨q1, q2, q3⟩
      simp only [by_template_loop.body, e, bind_tc_ok]
      have hb := h _ (mem_get (show i.val < _ by simpa using hi))
      step as ⟨t0, t0_post⟩
      step as ⟨t1, t1_post⟩
      step as ⟨t2, t2_post⟩
      step with from_u32_spec as ⟨i1, i1_post⟩
      step*
      subst t0_post t1_post t2_post
      simp only [turn_cont, true_and, out1_post]
      refine ⟨by simp; omega, fun k hk => ?_, fun n W => ?_⟩
      · rcases List.mem_append.1 hk with hk | hk
        · exact q2 k hk
        · rw [List.mem_singleton.1 hk]
          simp only [KeyOk, g_make, List.getElem!_cons_zero, List.getElem!_cons_succ]
          exact ⟨by scalar_tac, hb⟩
      · rw [List.map_append, List.sum_append, q3, sum_range_succ]
        simp only [oW, termW, h10, hT, g_make, List.getElem!_cons_zero, List.getElem!_cons_succ, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero, i1_post, i2_post, i3_post, i4_post, i5_post]
    · rintro it o e ⟨_, q2, q3⟩
      simp only [by_template_loop.body, e, bind_tc_ok]
      refine done_spec ⟨q2, fun n W => ?_⟩
      rw [q3, sum_list_range t.terms.val]; simp
  unfold by_template
  step with main as ⟨o, u1, u2⟩
  step as ⟨o1, p⟩
  exact ⟨fun k hk => u1 k (p.subset hk), fun n W => by rw [← u2, (p.map _).sum_eq]⟩

@[step] theorem regrouped_keys_spec (t : terms.Terms 4#usize) (b : U32) (hb : b.val ≤ 4) (h : TermsOk t.terms.val) :
    regrouped_keys t b ⦃ o => ∀ v, o = some v → Named (2 ^ b.val) v.val ∧
      ∀ W, tSum W v.val = (t.terms.val.map (termW (2 ^ b.val) W)).sum ⦄ := by
  unfold regrouped_keys regrouped_keys_loop
  have := usize_max
  have hn16 : 2 ^ b.val ≤ 16 := by interval_cases b.val <;> simp
  step as ⟨n, hn⟩
  · rcases System.Platform.numBits_eq with h | h <;> (rw [h]; omega)
  have hn : n.val = 2 ^ b.val := by rw [hn, Nat.one_shiftLeft, Nat.mod_eq_of_lt]; scalar_tac
  have : 0 < n.val := hn ▸ Nat.two_pow_pos _
  step as ⟨order, o1, o2⟩
  step as ⟨sh, s1, s2, s3⟩
  step as ⟨room, hr⟩
  refine loop.spec_decr_nat (fun x => order.val.length - x.2.1.val) (fun x => x.2.1.val ≤ order.val.length ∧
    x.2.2.val ≤ 2 ^ 20 ∧ x.1.val.length ≤ 2 ^ 20 ∧ Named n.val x.1.val ∧ ∀ W, tSum W x.1.val = ∑ i ∈ Ico 0 x.2.1.val,
      oW n.val (W (h10 order.val[i]!)) order.val[i]!) _ _ _ ?_ ⟨by simp, hr.le, by simp, by simp [Named], by simp [tSum]⟩
  rintro ⟨o, a, room⟩ ⟨q1, q2, q3, q4, q5⟩
  dsimp only at q1 q2 q3 q4 q5
  simp only [regrouped_keys_loop.body]
  split
  · have ha : a.val < order.val.length := by scalar_tac
    step with stretch_spec order.deref a 5#usize (by simp) (by simpa using ha) as ⟨e, u1, u2, u3⟩
    step with cells_spec order.deref a e b room hb u1.le u2 (by simpa using o1) q2 as ⟨oc, c1⟩
    simp only [deref_val] at u2 u3 c1
    cases oc with
    | none =>
      simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
    | some c =>
      obtain ⟨c1, c2, c3⟩ := c1 c rfl
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
      step with shared_spec c.deref n sh.deref (by omega) (by simpa using s1) (by simpa using s2) (by simpa using s3)
        (by simp; omega) (by simpa using c2) as ⟨v, v1, v2, v3⟩
      step as ⟨hd, ehd⟩
      step with add_shared_spec v.deref n hd o (by omega) q3 (o1 hd (ehd ▸ mem_get ha)).1 q4 (by simpa using v1)
        (by simpa using v2) as ⟨ok, o', w⟩
      split
      · obtain ⟨w1, w2, w3⟩ := w ‹_›
        step as ⟨room1, er⟩
        refine ⟨u2, by omega, w1, w2, fun W => ?_, by omega⟩
        rw [w3, q5, deref_val, v3, deref_val, hn, c3, ← sum_Ico_consecutive _ (Nat.zero_le a.val) u1.le]
        congr 1
        refine sum_congr rfl fun i hi => ?_
        rw [ehd, h10, h10, u3 i hi 0 (by simp), u3 i hi 1 (by simp), u3 i hi 2 (by simp), u3 i hi 3 (by simp),
          u3 i hi 4 (by simp)]
      · exact (spec_ok _).2 (by simp)
  · refine (spec_ok _).2 ?_
    rintro v ⟨rfl⟩
    refine ⟨hn ▸ q4, fun W => ?_⟩
    rw [q5, ← o2, sum_list_range, range_eq_Ico, show a.val = order.val.length by scalar_tac, hn]

@[step] theorem terms_of_spec (keys : Slice (Std.Array U64 11#usize)) (h : ∀ k ∈ keys.val, g k 0 < 2 ^ 32 ∧ g k 1 < 2 ^ 32) :
    terms_of keys ⦃ o => List.Forall₂ (fun k t => t.ty.val = g k 0 ∧ hT t = h11 k ∧ t.run.r0.val = g k 2 ∧
      t.run.sr.val = g k 3 ∧ t.run.c0.val = g k 4 ∧ t.run.sc.val = g k 5 ∧ t.run.len.val = g k 6) keys.val o.val ⦄ := by
  unfold terms_of terms_of_loop
  refine range_loop _ (fun i o => List.Forall₂ (fun k t => t.ty.val = g k 0 ∧ hT t = h11 k ∧ t.run.r0.val = g k 2 ∧
      t.run.sr.val = g k 3 ∧ t.run.c0.val = g k 4 ∧ t.run.sc.val = g k 5 ∧ t.run.len.val = g k 6) (keys.val.take i) o.val)
    _ _ _ _ (by simp) ?_ ?_
  · rintro it it' o i e - hi q
    simp only [terms_of_loop.body, e, bind_tc_ok]
    have hi' : i.val < keys.val.length := by simpa using hi
    have hb := h _ (mem_get hi')
    have := q.length_eq
    simp only [List.length_take] at this
    step*
    subst k_post
    simp only [turn_cont, true_and, out1_post]
    rw [List.take_add_one, List.getElem?_eq_getElem hi', ← getElem!_pos keys.val i.val hi']
    refine List.rel_append q (.cons ?_ .nil)
    simp only [hT, h11, g_make, List.getElem!_cons_zero, List.getElem!_cons_succ,
      cast_u32 i6 (by omega), cast_u32 i8 (by omega), *, and_self]
  · rintro it o e q
    simp only [terms_of_loop.body, e, bind_tc_ok]
    exact done_spec (by simpa using q)

end Refine.Aggregate.Load.Lanes

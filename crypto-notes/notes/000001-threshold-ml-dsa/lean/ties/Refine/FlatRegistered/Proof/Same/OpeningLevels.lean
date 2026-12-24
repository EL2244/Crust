-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.OpeningGroup
import Refine.FlatRegistered.Proof.Same.Merkle
/-! # The boundaries of the opening -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result ControlFlow Finset Rust Aggregate.Iop Refine.Aggregate Refine.Flat Refine.Flat.Tape aggregate_flat_verify_registered
open Aggregate.Iop.Inner.Open (Level)
variable [X : Ext] {c : Ctx} {a k : ℕ} {tr : Reader} {s : St c} {m : Prop}

omit X in
theorem words_to_vec (w : Slice U64) : alloc.slice.Slice.to_vec core.clone.CloneU64 w ⦃ v => v.val = w.val ⦄ := by
  step as ⟨v, hv⟩
  rw [hv]; rfl

theorem set_read_spec (h : Rep c a k tr s m) {x : opening.Commitment} {t : Flat203.Commit (F := c.F) L} (hx : CommitIs c x t)
    (qs : alloc.vec.Vec U32) {xs : List ℕ} (hq : qs.val.map (·.val) = xs) (hn : xs.length = x.queries.val)
    (hb : ∀ q ∈ xs, q < 2 ^ t.depth (F := c.F)) (g l : e.E) :
    opening.Set.read tr x qs g l ⦃ o => Agrees (Rep c a k) m
      (fun u z => AskedIs c u z ∧ z.on (F := c.F) = t) o.1 o.2 (Flat203.ask (F := c.F) (tape c) t xs (toL g) (toL l) s) ⦄ := by
  unfold opening.Set.read Flat203.ask
  have hwd := hx.width_le
  have hc := hx.code
  have hqs := hx.queries
  have := usize_big
  have hH := hw_range
  step with distinct_spec as ⟨d, hd⟩
  rw [deref_val, hq] at hd
  have hl : d.val.length = (Flat203.distinct xs).length := by rw [← hd, List.length_map]
  have hl' : d.val.length ≤ 128 := by have := distinct_length xs; have := hc.2.2.2; omega
  have : d.val.length * x.width.val ≤ 128 * 2 ^ 14 := Nat.mul_le_mul hl' hwd.2
  step as ⟨i1, hi1⟩
  have e1 : i1.val = (Flat203.distinct xs).length * t.width (F := c.F) (tape c) := by
    rw [hi1, ← hl, ← hx.width]; simp
  refine WP.spec_bind (hints_spec h i1) ?_
  rintro ⟨r, tr1⟩ hr
  rw [WP.uncurry', e1] at hr
  cases r with
  | Err err =>
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    exact Agrees.stop hr
  | Ok w =>
  obtain ⟨rows, s1, m1, e2, ⟨h1, h2⟩, hR⟩ := Agrees.ok.1 hr
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  step with words_to_vec as ⟨rv, hrv⟩
  step with depth_spec hx as ⟨i2, hi2⟩
  have hd31 : i2.val ≤ 31 := by rw [hi2]; exact hc.2.1
  step with siblings_spec as ⟨i3, hi3, hi3'⟩
  · rw [deref_val]; omega
  rw [deref_val] at hi3 hi3'
  have : i3.val ≤ 31 * 128 := hi3'.trans (Nat.mul_le_mul hd31 hl')
  have hD : transcript.whole.DIGEST.val = hw := by rw [DIGEST_eq, HW_val]
  have : i3.val * transcript.whole.DIGEST.val ≤ 31 * 128 * 6 := Nat.mul_le_mul this (by omega)
  step as ⟨i4, hi4⟩
  have e3 : i4.val = Flat203.siblings (t.depth (F := c.F)) (Flat203.distinct xs) * c.F.hw := by
    rw [hi4, hi3, hi2, hD, c.hw, ← hd]
  refine WP.spec_bind (hints_spec hR i4) ?_
  rintro ⟨r, tr2⟩ hr
  rw [WP.uncurry', e3] at hr
  cases r with
  | Err err =>
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    exact Agrees.after e2 (Agrees.stop hr)
  | Ok w' =>
  obtain ⟨sibs, s2, m2, e4, ⟨h3, -⟩, hR⟩ := Agrees.ok.1 hr
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  step with words_to_vec as ⟨sv, hsv⟩
  refine Agrees.after e2 (Agrees.after e4 (Agrees.pure ⟨⟨hx, hq, hd, hrv ▸ h1, hsv ▸ h3, rfl, rfl, ?_, ?_, hb⟩, rfl⟩ hR))
  · show rv.val.length = d.val.length * x.width.val
    rw [hrv, hl, hx.width]; exact h2
  · show qs.val.length = _
    rw [← hn, ← hq, List.length_map]

/-- The state of the boundaries, with at most j sets and outside points. -/
def OpenedWithin (c : Ctx) (total j : ℕ) (x : opening.Opened) (o : Flat203.Opened (F := c.F) L) : Prop :=
  OpenedIs c total x o ∧ x.sets.val.length ≤ j ∧ x.outside.val.length ≤ j
/-- A query leaves the size, the point and the outside points as they are. -/
def Kept (c : Ctx) (o o' : Flat203.Opened (F := c.F) L) : Prop :=
  o'.size (F := c.F) = o.size (F := c.F) ∧ o'.point (F := c.F) = o.point (F := c.F) ∧ o'.outside (F := c.F) = o.outside (F := c.F)

variable {total j : ℕ} {x : opening.Opened} {o : Flat203.Opened (F := c.F) L}

theorem OpenedIs.counted (h : OpenedIs c total x o) (h1 : o.sets (F := c.F) = []) (h2 : o.outside (F := c.F) = []) :
    OpenedWithin c total 0 x o := ⟨h, by rw [h.sets.length_eq, h1]; rfl, by rw [h.outside.length_eq, h2]; rfl⟩

theorem add_set_spec (h : Rep c a k tr s m) (ho : OpenedWithin c total j x o) (hj : j ≤ 8) {cm : opening.Commitment}
    {t : Flat203.Commit (F := c.F) L} (hx : CommitIs c cm t) (ht : t.size (F := c.F) ≤ total) (w : Slice U64) (first : Usize)
    (hw : first.val + cm.queries.val ≤ 2 * w.length ∧ w.length ≤ 128) (g l : e.E) :
    opening.Opened.add x tr cm w first (Array.make 2#usize [g, l]) ⦃ r => Agrees (Rep c a k) m
      (fun _ z => OpenedWithin c total (j + 1) r.2.1 z ∧ Kept c o z) r.1 r.2.2
      (o.add (F := c.F) (tape c) t (wds w.val) first.val (toL g) (toL l) s) ⦄ := by
  unfold opening.Opened.add Flat203.Opened.add
  have := usize_big
  step with depth_spec hx as ⟨i, hi⟩
  have hd31 : i.val ≤ 31 := by rw [hi]; exact hx.code.2.1
  step with positions_from_spec w first cm.queries i hd31 hw.1 (by omega) as ⟨qs, hqs⟩
  rw [hi, hx.queries] at hqs
  step as ⟨e1, he1⟩
  step as ⟨e2, he2⟩
  obtain rfl : e1 = g := by simpa using he1
  obtain rfl : e2 = l := by simpa using he2
  refine WP.spec_bind (set_read_spec h hx qs hqs (by rw [positions_length, hx.queries]) (fun _ => positions_lt) e1 e2) ?_
  rintro ⟨r, tr1⟩ hr
  cases r with
  | Err err =>
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    exact Agrees.stop hr
  | Ok u =>
  obtain ⟨z, s1, m1, e3, ⟨h1, h2⟩, hR⟩ := Agrees.ok.1 hr
  obtain ⟨hx', hs, hout⟩ := ho
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  step with value_spec h1 as ⟨v, hv⟩
  step as ⟨cl, hcl⟩
  step as ⟨sets, hsets⟩
  refine Agrees.after e3 (Agrees.pure ⟨⟨⟨?_, hx'.size, hx'.point, ?_, hx'.outside, hx'.within.1, ?_, hx'.within.2.2⟩, ?_, ?_⟩,
    rfl, rfl, rfl⟩ hR)
  · show toL cl = _
    rw [hcl, hv, hx'.claim]
  · show List.Forall₂ _ sets.val _
    rw [hsets]; exact List.rel_append hx'.sets (.cons h1 .nil)
  · intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact hx'.within.2.1 q hq
    · rw [List.mem_singleton.1 hq, h2]; exact ht
  · show sets.val.length ≤ _
    rw [hsets, List.length_append]; simpa using hs
  · exact hout.trans (Nat.le_succ _)

theorem query_spec (h : Rep c a cap tr s m) (ho : OpenedWithin c total j x o) (hj : j ≤ 6) (bits : U32) (hb : bits.val ≤ 56)
    {cm : opening.Commitment} {t : Flat203.Commit (F := c.F) L} (hx : CommitIs c cm t) (ht : t.size (F := c.F) ≤ total)
    {cm' : Option opening.Commitment} {t' : Option (Flat203.Commit (F := c.F) L)}
    (hx' : Option.Rel (fun u v => CommitIs c u v ∧ v.size (F := c.F) ≤ total) cm' t') :
    opening.Opened.query x tr bits cm cm' ⦃ r => Agrees (Rep c a 0) m
      (fun g z => IsL g z.2 ∧ OpenedWithin c total (j + 2) r.2.1 z.1 ∧ Kept c o z.1) r.1 r.2.2
      (o.query (F := c.F) (tape c) bits.val t t' s) ⦄ := by
  unfold opening.Opened.query Flat203.Opened.query
  have := usize_big
  have hq := hx.code.2.2.2
  have hq' := hx.queries
  refine WP.spec_bind (grind_spec h bits hb) ?_
  rintro ⟨r, tr1⟩ hr
  rw [WP.uncurry'] at hr
  cases r with
  | Err err =>
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    exact Agrees.stop hr
  | Ok u =>
  obtain ⟨_, s1, m1, e1, -, hR⟩ := Agrees.ok.1 hr
  have hR : Rep c a 207 tr1 s1 (m ∨ m1) := hR.mono le_rfl (by unfold afterGrind; split <;> decide)
  have hE : wE ≤ 4 := by decide
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  cases hx' with
  | none =>
    simp only [bind_tc_ok, uncurry_apply_pair, Option.elim_none]
    step as ⟨i, hi⟩
    step with index_words_spec as ⟨n, hn⟩
    have en : n.val = (t.queries (F := c.F) + 0 + 1) / 2 := by rw [hn, hi, hq']
    refine WP.spec_bind (drawn_words_spec (k := wE) n (hR.mono le_rfl (by omega))) ?_
    rintro ⟨w, tr2⟩ ⟨ws, s2, m2, e2, ⟨hw, hwl⟩, hR⟩
    rw [en] at e2
    simp only [uncurry_apply_pair]
    refine WP.spec_bind (draw_e_spec (k := 0) (hR.mono le_rfl (by omega))) ?_
    rintro ⟨g, tr3⟩ ⟨_, s3, m3, e3, rfl, hR⟩
    simp only [uncurry_apply_pair, lift, bind_tc_ok]
    step as ⟨sq, hsq⟩
    step as ⟨p, hp⟩
    step as ⟨l, hl⟩
    refine WP.spec_bind (add_set_spec hR ho (by omega) hx ht _ 0#usize (by simp only [Slice.length, deref_val] at *; scalar_tac) g l) ?_
    rintro ⟨r, x1, tr4⟩ hr
    rw [deref_val, hw, hl, hsq, hp, usize_cast_u64] at hr
    cases r with
    | Err err =>
      simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
      exact Agrees.after e1 (Agrees.after e2 (Agrees.after e3 (Agrees.stop hr)))
    | Ok u =>
      obtain ⟨z, s4, m4, e4, ⟨h1, h2⟩, hR⟩ := Agrees.ok.1 hr
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, WP.spec_ok, pure_bind]
      refine Agrees.after e1 (Agrees.after e2 (Agrees.after e3 (Agrees.after e4
        (Agrees.after (Soft.pure_apply z s4) (Agrees.pure ?_ ((or_false _).symm ▸ hR))))))
      exact ⟨rfl, ⟨h1.1, h1.2.1.trans (Nat.le_succ _), h1.2.2.trans (Nat.le_succ _)⟩, h2⟩
  | @some cm' t' hx' =>
    obtain ⟨hx', ht'⟩ := hx'
    have hp := hx'.code.2.2.2
    have hp' := hx'.queries
    simp only [bind_tc_ok, uncurry_apply_pair, Option.elim_some]
    step as ⟨i, hi⟩
    step with index_words_spec as ⟨n, hn⟩
    have en : n.val = (t.queries (F := c.F) + t'.queries (F := c.F) + 1) / 2 := by rw [hn, hi, hq', hp']
    refine WP.spec_bind (drawn_words_spec (k := wE) n (hR.mono le_rfl (by omega))) ?_
    rintro ⟨w, tr2⟩ ⟨ws, s2, m2, e2, ⟨hw, hwl⟩, hR⟩
    rw [en] at e2
    simp only [uncurry_apply_pair]
    refine WP.spec_bind (draw_e_spec (k := 0) (hR.mono le_rfl (by omega))) ?_
    rintro ⟨g, tr3⟩ ⟨_, s3, m3, e3, rfl, hR⟩
    simp only [uncurry_apply_pair, lift, bind_tc_ok]
    step as ⟨sq, hsq⟩
    step as ⟨p, hpw⟩
    step as ⟨l, hl⟩
    refine WP.spec_bind (add_set_spec hR ho (by omega) hx ht _ 0#usize (by simp only [Slice.length, deref_val] at *; scalar_tac) g l) ?_
    rintro ⟨r, x1, tr4⟩ hr
    rw [deref_val, hw, hl, hsq, hpw, usize_cast_u64, hp'] at hr
    cases r with
    | Err err =>
      simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
      exact Agrees.after e1 (Agrees.after e2 (Agrees.after e3 (Agrees.stop hr)))
    | Ok u =>
    obtain ⟨z, s4, m4, e4, ⟨h1, h2⟩, hR⟩ := Agrees.ok.1 hr
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine WP.spec_bind (add_set_spec hR h1 (by omega) hx' ht' _ cm.queries
      (by simp only [Slice.length, deref_val] at *; scalar_tac) g sq) ?_
    rintro ⟨r, x2, tr5⟩ hr
    rw [deref_val, hw, hsq, hq'] at hr
    cases r with
    | Err err =>
      simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, WP.spec_ok]
      exact Agrees.after e1 (Agrees.after e2 (Agrees.after e3 (Agrees.after e4 (Agrees.stop hr))))
    | Ok u =>
      obtain ⟨z', s5, m5, e5, ⟨h3, h4⟩, hR⟩ := Agrees.ok.1 hr
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, WP.spec_ok]
      exact Agrees.after e1 (Agrees.after e2 (Agrees.after e3 (Agrees.after e4 (Agrees.after e5
        (Agrees.pure ⟨rfl, h3, h4.1.trans h2.1, h4.2.1.trans h2.2.1, h4.2.2.trans h2.2.2⟩ hR)))))

end Refine.FlatRegistered.Code

import Refine.SeedEngine.Proof.Roots.Math
import Refine.SeedEngine.Proof.Roots.Base
/-! # The places that serve the digits -/
noncomputable section
namespace Refine.SeedEngine.Proof.Roots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine

/-- The conversion to 64 bits returns and keeps the number. -/
def Widens {ty} (inst : core.convert.Into (UScalar ty) U64) (w : UScalar ty → U64) : Prop := ∀ x, inst.into x = ok (w x) ∧ (w x).val = x.val
variable {ty : UScalarTy} {inst : core.convert.Into (UScalar ty) U64} {w : UScalar ty → U64}

theorem over_spec (hw : Widens inst w) (o : Slice (UScalar ty)) (m : U64) :
    roots.picks_loop0 inst ⟨0#usize, o.len⟩ o m false ⦃ r => (r = true ↔ ∃ y ∈ nats o.val, m.val ≤ y) ⦄ := by
  unfold roots.picks_loop0
  refine index_loop _ (fun k x => x = true ↔ ∃ j < k, m.val ≤ (o.val[j]!).val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e h
    have hi : i.val < o.val.length := by simpa using hi
    simp only [roots.picks_loop0.body, e, sget o i hi, (hw _).1, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [Bool.or_eq_true, h, decide_eq_true_iff, nums.2.1, (hw _).2, upto_succ]
  · intro it it' x e h
    simp only [roots.picks_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rw [h, mem_nats, Slice.len_val]⟩

/-- The search for the next spare. -/
theorem skip_spec (hw : Widens inst w) (o : Slice (UScalar ty)) (a : Usize) : roots.picks_loop1_loop0 inst o a ⦃ r =>
    r.val ≤ max a.val o.val.length ∧
    spareLanes (nats o.val) a.val = if o.val.length ≤ r.val then [] else r.val :: spareLanes (nats o.val) (r.val + 1) ⦄ := by
  unfold roots.picks_loop1_loop0
  refine loop.spec_decr_nat (fun x => o.val.length - x.val)
    (fun x => x.val ≤ max a.val o.val.length ∧ spareLanes (nats o.val) a.val = spareLanes (nats o.val) x.val) _ _ _ ?_ ⟨by omega, rfl⟩
  rintro x ⟨h1, h2⟩
  have := o.property
  simp only [roots.picks_loop1_loop0.body]
  split
  · rename_i l
    have l : x.val < o.val.length := by simpa using l
    have st := spares_step (l := nats o.val) (a := x.val) (by simpa using l)
    rw [nats_get l] at st
    simp only [sget o x l, (hw _).1, bind_tc_ok]
    split
    · rename_i z
      have z : (o.val[x.val]!).val = 0 := (hw _).2 ▸ (eq_val ..).1 z
      step as ⟨y, hy⟩
      rw [if_pos z] at st
      exact ⟨by omega, by rw [h2, st, hy], by omega⟩
    · rename_i z
      have z : ¬ (o.val[x.val]!).val = 0 := fun e => z ((eq_val ..).2 ((hw _).2.trans e))
      rw [if_neg z] at st
      rw [spec_ok]
      exact ⟨h1, by rw [if_neg (by omega), h2, st]⟩
  · rename_i l
    have l : o.val.length ≤ x.val := by simpa using l
    rw [spec_ok]
    exact ⟨h1, by rw [if_pos l, h2, spares_past (by simpa using l)]⟩

/-- The state after k digits. -/
def Picked (l : List ℕ) (n k : ℕ) (out : List Usize) (short : Bool) : Prop :=
  out.length = k ∧ (List.range k).mapM (pick l n) = (if short then none else some (nats out)) ∧ (short = false → ∀ x ∈ out, x.val < l.length)

theorem Picked.next {l : List ℕ} {n k : ℕ} {out : List Usize} {short : Bool} (h : Picked l n k out short) (x : Usize) (b : Bool)
    (e : pick l n k = if b then none else some x.val) (hx : b = false → x.val < l.length) :
    Picked l n (k + 1) (out ++ [x]) (short || b) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [h1], ?_, fun s y hy => ?_⟩
  · rw [List.range_succ, List.mapM_append, h2]
    cases short <;> cases b <;> simp [e, nats]
  · rw [Bool.or_eq_false_iff] at s
    rcases List.mem_append.1 hy with m | m
    · exact h3 s.1 y m
    · rw [List.mem_singleton.1 m]; exact hx s.2

theorem serve_spec (hw : Widens inst w) (o : Slice (UScalar ty)) (n : Usize) (hl : o.val.length < 2 ^ 30) (hn : n.val ≤ o.val.length) :
    roots.picks_loop1 inst ⟨0#usize, n⟩ o (alloc.vec.Vec.with_capacity Usize n) n false ⦃ r =>
      Picked (nats o.val) n.val n.val r.1.val r.2 ⦄ := by
  have := @usize_big
  unfold roots.picks_loop1
  refine index_loop _ (fun k s => Picked (nats o.val) n.val k s.1.val s.2.2 ∧ s.2.1.val ≤ o.val.length + k ∧
    spareLanes (nats o.val) s.2.1.val = (spareLanes (nats o.val) n.val).drop (((nats o.val).take k).count 0)) _ _ _ _ (by simp)
    ⟨⟨rfl, rfl, fun _ x hx => by simp at hx⟩, by simpa using hn, rfl⟩ ?_ ?_
  · rintro i it it' ⟨out, next, short⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hi' : i.val < o.val.length := by omega
    have ct := count_take (l := nats o.val) (i := i.val) (by simpa using hi')
    have len := h1.1
    simp only [roots.picks_loop1.body, e, sget o i hi', (hw _).1, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · rename_i z
      rw [bne_val, (hw _).2] at z
      have z : (nats o.val)[i.val]! ≠ 0 := by rw [nats_get hi']; exact z
      step as ⟨out', ho⟩
      refine ⟨_, rfl, ?_, by dsimp only; omega, by rw [ct, if_neg z]; exact h3⟩
      have := h1.next i false (by rw [pick, if_pos z]; rfl) fun _ => by simpa using hi'
      rwa [Bool.or_false, ← ho] at this
    · rename_i z
      rw [bne_val, not_not, (hw _).2] at z
      have z : (nats o.val)[i.val]! = 0 := by rw [nats_get hi']; exact z
      refine spec_bind (skip_spec hw o next) fun a ⟨a1, a2⟩ => ?_
      have : a.val + 1 ≤ Usize.max := by omega
      step as ⟨out', ho⟩
      step as ⟨b, hb⟩
      rw [h3] at a2
      rw [if_pos z] at ct
      refine ⟨_, rfl, ?_, by dsimp only; omega, ?_⟩
      · rw [ho]
        refine h1.next a _ ?_ fun s => by simpa using s
        rw [pick, if_neg (not_not.2 z), ← List.head?_drop, a2]
        by_cases c : o.val.length ≤ a.val <;> simp [c]
      · dsimp only
        rw [ct, ← List.tail_drop, a2, hb]
        split
        · exact spares_past (by simp; omega)
        · rfl
  · rintro it it' ⟨out, next, short⟩ e ⟨h1, -⟩
    simp only [roots.picks_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h1⟩

theorem picks_spec (hw : Widens inst w) (c : core.marker.Copy (UScalar ty)) (o : Slice (UScalar ty)) (n : Usize) (m : U64)
    (hl : o.val.length < 2 ^ 30) (hn : n.val ≤ o.val.length) : roots.picks c inst o n m ⦃ r => match r with
      | .Ok p => (¬ ∃ y ∈ nats o.val, m.val ≤ y) ∧ Picked (nats o.val) n.val n.val p.val false
      | .Err e => if ∃ y ∈ nats o.val, m.val ≤ y then e = .Malformed
        else e = .Test ∧ (List.range n.val).mapM (pick (nats o.val) n.val) = none ⦄ := by
  unfold roots.picks
  refine spec_bind (over_spec hw o m) fun b hb => ?_
  split
  · rw [spec_ok]; exact (if_pos (hb.1 ‹_›)).mpr rfl
  · rename_i c
    rw [hb] at c
    refine spec_bind (serve_spec hw o n hl hn) ?_
    rintro ⟨out, short⟩ h
    cases short
    · exact (spec_ok ..).2 ⟨c, h⟩
    · exact (spec_ok ..).2 ((if_neg c).mpr ⟨rfl, h.2.1⟩)

end Refine.SeedEngine.Proof.Roots

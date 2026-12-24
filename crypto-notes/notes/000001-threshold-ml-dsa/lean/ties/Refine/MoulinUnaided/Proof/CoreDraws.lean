import Refine.MoulinUnaided.Proof.Answers
import Refine.MoulinUnaided.Proof.CoreStream
import Refine.MoulinCore.Proof.Stream.Draws
/-! # draws_into of moulin-core, on up to four fresh streams that all start at place 0 -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust moulin_unaided moulin_mpc Classical

variable [X : Ext]
/-- Stream l adds its draw to the values, or takes it away. -/
def Draws {ty : UScalarTy} (I : moulin_core.field.Scalar (UScalar ty)) (m : ℕ) : Prop :=
  ∀ (streams : alloc.vec.Vec moulin_core.hash.Stream) (l : List (Stream × Bool)) (x : Slice (UScalar ty)) (v : List (ZMod m))
    (starts : Slice Usize) (adds : Slice Bool), streams.val = l.map (fun p => moulin_core.hash.opened 136#usize p.1) →
    adds.val = l.map (·.2) → nats starts.val = l.map (fun _ => 0) → l.length ≤ 4 → Holding x.val v → v.length ≤ 2 ^ 32 →
    moulin_core.hash.draws_into I streams x.len x starts adds ⦃ z => Holding z.val (List.ofFn fun i : Fin v.length =>
      v[i] + (l.map fun p => if p.2 then filled m v.length p.1 else -filled m v.length p.1).sum i) ⦄
omit X in
theorem filled_eq {m : ℕ} (hb : bitsOf m = m.log2 + 1) (n : ℕ) (s : Stream) (i : Fin n) :
    filled m n s i = (moulin_core.Xof.drawn s m n i : ℕ) := by
  have w : word (bitsOf m) s = moulin_core.Xof.word s (m.log2 + 1) ((m.log2 + 8) / 8) := funext fun i => by rw [word_eq, hb]
  rw [filled, kept, w, moulin_core.Xof.drawn, moulin_core.Xof.vals, moulin_core.Xof.kept, List.filter_map, List.filter_map,
    List.map_map]
  rfl
omit X in
theorem sum_range_getD {α M : Type} [AddCommMonoid M] (l : List α) (d : α) (g : α → M) :
    ∑ k ∈ Finset.range l.length, g (l.getD k d) = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ih, add_comm]; rfl
theorem draws_of {ty : UScalarTy} {I : moulin_core.field.Scalar (UScalar ty)} {m : ℕ} [NeZero m] (L : Refine.Moulin.Laws I m)
    (good : ∀ a, L.good a ↔ a.val < m) (val : ∀ a, L.val a = (a.val : ℕ)) (hb : bitsOf m = m.log2 + 1)
    (hw : (m.log2 + 8) / 8 = 3 ∨ (m.log2 + 8) / 8 = 6) (w : Wide) : Draws I m := by
  intro streams l x v starts adds hs ha ht hl hx hv
  have len : x.val.length = v.length := hx.size_eq
  have ls : streams.val.length = l.length := by rw [hs, List.length_map]
  have lt : starts.val.length = l.length := by simpa [nats] using congrArg List.length ht
  have zero (k) (hk : k < l.length) : starts.val[k]!.val = 0 := by
    have := congrArg (·[k]?) ht
    rw [getElem!_pos _ _ (lt ▸ hk)]; simpa [nats, hk, lt] using this
  have cnt : x.len.val = v.length := len
  refine spec_mono (Refine.Moulin.draws_into_xof L hw streams x.len x starts adds (fun k => (l.getD k (0, false)).1) (ls ▸ hl)
    (by rw [cnt]; unfold Wide at w; omega) (fun k hk => ?_) (fun a h => (good a).2 (hx.lt a h)) (by omega)
    (by rw [ha, List.length_map]; omega) fun k hk => by rw [zero k (ls ▸ hk)]; omega) fun r ⟨h1, h2, h3⟩ => ?_
  · have hk' : k < l.length := ls ▸ hk
    simp only [Refine.Moulin.Unread, hs, List.getElem_map, List.getD_eq_getElem _ _ hk']
  · refine List.ext_getElem (by simp [nats, h1, len]) fun i i1 i2 => ?_
    have hi : i < v.length := by simpa using i2
    have ir : i < r.val.length := by omega
    have e := h3 i (len ▸ hi)
    rw [List.getD_eq_getElem _ _ (by simpa using ir), List.getD_eq_getElem _ _ (by simpa [len] using hi), List.getElem_map,
      List.getElem_map, val, val] at e
    have xv : ((x.val[i]'(len ▸ hi)).val : ZMod m) = v[i] := by
      have := congrArg (·[i]?) hx
      simp only [nats, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (len ▸ hi : i < x.val.length),
        Option.map_some, Option.some.injEq] at this
      rw [this, ZMod.natCast_zmod_val]
    simp only [nats, List.getElem_map, List.getElem_ofFn]
    rw [← ZMod.val_cast_of_lt ((good _).1 (h2 _ (List.getElem_mem ir))), e, xv]
    refine congrArg (fun y => ZMod.val (v[i] + y)) ?_
    refine Eq.trans ?_ (congrFun (sum_range_getD l (0, false) fun p : Stream × Bool =>
      if p.2 then filled m v.length p.1 else -filled m v.length p.1) ⟨i, hi⟩)
    rw [Finset.sum_apply, Refine.Moulin.addedAt, ls]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    have ad : adds.val[k]! = (l.getD k (0, false)).2 := by
      rw [ha, getElem!_pos _ _ (by simpa using hk), List.getElem_map, List.getD_eq_getElem _ _ hk]
    rw [zero k hk, if_pos ⟨Nat.zero_le _, by omega⟩, ad, cnt, Nat.sub_zero, ← filled_eq hb _ _ ⟨i, hi⟩]
    split_ifs <;> simp
theorem draws_p (w : Wide) : Draws moulin_core.field.Fp.Insts.Moulin_coreFieldScalar P :=
  draws_of Refine.Moulin.fpLaws (fun _ => Iff.rfl) (fun _ => rfl) (by decide +kernel) (by decide +kernel) w
theorem draws_q (w : Wide) : Draws moulin_core.field.Fq.Insts.Moulin_coreFieldScalar q :=
  draws_of Refine.Moulin.fqLaws (fun _ => Iff.rfl) (fun _ => rfl) (by decide +kernel) (by decide +kernel) w
end Refine.MoulinUnaided.Wire

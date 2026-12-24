import Refine.MoulinSealed.Statement.Chain
import Refine.MoulinSealed.Proof.Close
/-! # The whole stream of a cover -/
noncomputable section
namespace Refine.MoulinSealed
open Rust hiding le span_loop slice_eq array_eq
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {R : Reading G}

abbrev veiled (s : ℕ → Fin 256) (y : Bytes) : Bytes := y.mapIdx fun k b => b ^^^ s k
theorem past_add (g : Xof) (a b : ℕ) : (g.past a).past b = g.past (a + b) := funext fun i => by simp [Xof.past, Nat.add_assoc]
theorem stream_whole (wide : Usize.max = 2 ^ 64 - 1) (X : Tables) {l : Str} {w : String} (h : Labels l w) (sum : Slice U8) (on number) (y : Slice U8) (hy : y.val.length < 2 ^ 63) :
    sealed.stream (X := X.ext) l sum on number y ⦃ r => bytes r.val =
      veiled (X.core.g (label w) (encode [bytes sum.val, bytes on.val, bytes number.val])) (bytes y.val) ⦄ := by
  unfold sealed.stream
  simp only [Std.lift, bind_tc_ok, secret_new]
  refine spec_bind (Moulin.g_under_spec (X := X.core) sum _) fun src o => ?_
  have o : StreamIs src (Xof.past (X.core.g (label w) (encode [bytes sum.val, bytes on.val, bytes number.val])) 0) := by simpa [parts, h.labelled] using o.is
  generalize X.core.g _ _ = g at o ⊢
  unfold sealed.stream_loop
  refine loop.spec_decr_nat (fun x => y.val.length - x.2.2.2.val) (fun x => x.2.2.2.val ≤ y.val.length ∧ StreamIs x.2.1 (Xof.past g x.2.2.2.val) ∧
    bytes x.1.val = (veiled g (bytes y.val)).take x.2.2.2.val ++ (bytes y.val).drop x.2.2.2.val) _ _ _ ?_ ⟨by simp, o, by simp⟩
  rintro ⟨z, src, block, p⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  have ul : (veiled g (bytes y.val)).length = y.val.length := by simp [veiled]
  have lz : z.val.length = y.val.length := by have := congrArg List.length h3; simp [ul] at this; omega
  simp only [sealed.stream_loop.body, secret_deref_mut, secret_deref, bind_tc_ok, uncurry_apply_pair]
  split
  · have hp : p.val < y.val.length := by scalar_tac
    step as ⟨q, hq⟩
    step as ⟨e, he⟩
    have ee : e.val = min y.val.length (p.val + 1088) := by scalar_tac
    step as ⟨n, hn⟩
    step as ⟨s, back, s1, s2, s3⟩
    refine spec_bind (fill_spec h2 s) ?_
    rintro ⟨src', s'⟩ ⟨f1, f2⟩
    have ls : s.val.length = n.val := by scalar_tac
    have ls' : s'.val.length = n.val := by have := congrArg List.length f1; simpa [ls] using this
    simp only [uncurry_apply_pair]
    step as ⟨t, back', t1, t2, t3⟩
    step as ⟨n', hn'⟩
    step as ⟨u, u1, u2⟩
    refine spec_bind (add_spec t u (by scalar_tac)) fun v hv => (spec_ok _).2 ?_
    dsimp only at f1 f2 ⊢
    refine ⟨by omega, by rw [show e.val = p.val + s.val.length by omega, ← past_add]; exact f2, ?_, by omega⟩
    have lv : v.val.length = n.val := by have := congrArg List.length hv; simp at this; scalar_tac
    have eu : u.val = s'.val := by
      rw [u1, Array.val_to_slice, s3, List.slice, List.setSlice!]; simp [hn', ← hn, ls']
      rw [min_eq_left (by omega), List.take_of_length_le ls'.le, List.take_left' ls']
    have ez : bytes (back' v).val = (bytes z.val).take p.val ++ bytes v.val ++ (bytes z.val).drop e.val := by
      rw [t3, Slice.setSlice!_val, List.setSlice!, bytes_append, bytes_append, bytes_take, bytes_drop, bytes_take,
        List.take_of_length_le (l := bytes v.val) (by simp; omega), show p.val + min v.val.length (z.val.length - p.val) = e.val by omega]
    have tp : ((veiled g (bytes y.val)).take p.val).length = p.val := by simp [ul]; omega
    rw [ez, hv, eu, f1, t1, bytes_slice, h3, List.take_left' tp, List.drop_left' tp, show e.val = p.val + n.val by omega, List.take_add, ← List.drop_drop, List.drop_left' tp,
      List.drop_drop]
    congr 2
    refine List.ext_getElem (by simp [ul]) fun k a b => ?_
    have : k < n.val := by simp at a; omega
    simp [veiled, Xof.first, Xof.past, ls, this]
  · refine (spec_ok _).2 ?_
    dsimp only
    rw [h3, show p.val = y.val.length by scalar_tac, List.take_of_length_le ul.le, List.drop_of_length_le (by simp), List.append_nil]
theorem veil_eq (l sum v j) (k : Fin (2 ^ 25)) : veil R l sum v j k = R.point (.cover l sum v j) k := by
  rw [cover_eq]; exact dif_pos k.isLt
/-- What the model seals, the whole stream opens. -/
theorem over_under (l sum v j) {y : Bytes} (h : y.length ≤ 2 ^ 25) : veiled (veil R l sum v j) (Sealed.under (R.point (.cover l sum v j)) y) = y :=
  List.ext_getElem (by simp [Sealed.under]) fun k _ b => by
    simp only [Sealed.under, List.getElem_mapIdx, nth, dif_pos (b.trans_le h), veil_eq l sum v j ⟨k, b.trans_le h⟩]
    exact Fin.ext (by simp only [Fin.xor_val_of_two_pow (w := 8), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])
end Refine.MoulinSealed

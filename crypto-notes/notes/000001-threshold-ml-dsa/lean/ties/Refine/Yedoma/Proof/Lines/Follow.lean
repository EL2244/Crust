import Refine.Yedoma.Proof.Lines.FollowRound
/-! # The code of lines.rs follows the steps -/
namespace Refine.Yedoma.Proof
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
namespace Follow
variable {C σ W S : Type} {I : gates.Gates C W S} {G : Gates σ W S} {R : C → σ → Prop} (T : Tracks I G R) {c : C} {s t : σ}
include T

theorem folded_f (h : R c s) {code k} (hc : IsCode code k) (hk : k.Known) (words : Slice (alloc.vec.Vec W))
    (len : ∀ x ∈ words.val, x.val.length ≤ 32) {y} (run : G.folded k (columnsOf words.val) s = some (y, t)) :
    lines.folded I c code words ⦃ r c' => r.1.val = y.1 ∧ r.2.val = y.2 ∧ y.1.length = 21 ∧ y.2.length ≤ 23 ∧ R c' t ⦄ := by
  unfold lines.folded
  cases code with
  | Leaders f =>
    have e : k = .leaders f.val := hc
    subst e
    simp only [Gates.folded, run_bind] at run
    obtain ⟨o, u, run, run'⟩ := run
    step with operands_f T h hc hk words len run as ⟨all, c1, ha, la, h1⟩
    exact ripple_f T h1 f _ (known_leaders hk).2 (by simpa using ha) la run'
  | Circulant x =>
    have e := hc.2
    subst e
    simp only [Gates.folded, run_bind, run_pure] at run
    obtain ⟨o, u, run, z, u', run', e⟩ := run
    cases e
    step as ⟨n, hn⟩
    step with line_f T h hc hk words len n (by simp [hn, empty_val]) (by simp [hn, empty_val]) run as ⟨w, c1, hw, _, h1⟩
    subst hw
    step with fold_long_f T h1 w 21#usize rfl (by simp) run' as ⟨v, c2, hv, lv, lw, h2⟩
    step as ⟨d, hd⟩
    step with to_vec_m T as ⟨o, ho⟩
    exact ⟨hv, by simp [ho, hd, wordOf, List.slice], lv, by simp, h2⟩

theorem above_f (h : R c s) {a p b y} (run : G.above a p b s = some (y, t)) : lines.above I c a p b ⦃ r c' => r = y ∧ R c' t ⦄ := by
  simp only [Gates.above, run_bind] at run
  obtain ⟨x1, u1, r1, x2, u2, r2, x3, u3, r3, r4⟩ := run
  unfold lines.above
  step with T.and _ _ _ _ h _ _ r1 as ⟨y1, c1, e, h1⟩
  subst e
  step with T.xor _ _ _ _ h1 _ _ r2 as ⟨y2, c2, e, h2⟩
  subst e
  step with T.xor _ _ _ _ h2 _ _ r3 as ⟨y3, c3, e, h3⟩
  subst e
  exact T.open _ _ _ 0#usize h3 _ _ r4

theorem nonce_f (h : R c s) {code k} (hc : IsCode code k) (hk : k.Known) (words : Slice (alloc.vec.Vec W))
    (len : ∀ x ∈ words.val, x.val.length ≤ 32) (J) :
    Follows (lines.nonce I J c code words) (G.nonce k (columnsOf words.val) s) (fun x y => x.digits.val = y.1 ∧ x.top.val = y.2) R := by
  intro y t run
  simp only [Gates.nonce, run_bind, run_pure, run_entry] at run
  obtain ⟨n, u0, r0, ⟨sum, up⟩, u1, r1, d, u2, r2, e, u3, r3, _, _, ⟨l1, e1⟩, p1, u4, r4, _, _, ⟨l2, e2⟩, _, _, ⟨l3, e3⟩, p2, u5, r5,
    _, _, ⟨_, e4⟩, _, _, ⟨l5, e5⟩, p3, u6, r6, e6⟩ := run
  cases e1; cases e2; cases e3; cases e4; cases e5; cases e6
  unfold lines.nonce
  refine lanes_f T h words r0 fun m hm hl e => ?_
  subst e
  step with folded_f T h hc hk words len r1 as ⟨a, b, c1, ha, hb, la, lb, h1⟩
  step with wires_f T h1 a.deref m (by simpa using ha) hm (by simp only; omega) r2 as ⟨d', c2, hd, h2⟩
  step with wires_f T h2 b.deref m (by simpa using hb) hm (by simp only; omega) r3 as ⟨e', c3, he, h3⟩
  subst hd he
  step as ⟨x1, hx1⟩
  step with T.open _ _ x1 0#usize h3 _ _ (hx1 ▸ r4) as ⟨q1, c4, e, h4⟩
  subst e
  step as ⟨x2, hx2⟩
  step as ⟨x3, hx3⟩
  step with above_f T h4 (show G.above x2 q1 x3 _ = _ from hx2 ▸ hx3 ▸ r5) as ⟨q2, c5, e, h5⟩
  subst e
  step as ⟨x4, hx4⟩
  step as ⟨x5, hx5⟩
  step with above_f T h5 (show G.above x4 q2 x5 _ = _ from hx4 ▸ hx5 ▸ r6) as ⟨q3, c6, e, h6⟩
  subst e
  step as ⟨z, hz⟩
  step with to_vec_f T as ⟨o, ho⟩
  exact ⟨by simp [ho, hz, List.slice], rfl, h6⟩

theorem flag_f (h : R c s) (digits : Slice W) :
    Follows (lines.flag I c digits) (G.flag digits.val s) (fun x y => x.1 = y.1 ∧ x.2.val = y.2) R := by
  intro y t run
  simp only [Gates.flag, run_bind, run_pure, run_entry] at run
  obtain ⟨_, _, ⟨l1, e1⟩, same, u1, r1, _, _, ⟨l2, e2⟩, n, u2, r2, w, u3, r3, e3⟩ := run
  cases e1; cases e2; cases e3
  unfold lines.flag
  step as ⟨x, hx⟩
  step as ⟨v, hv⟩
  step with equal_f T h v.digits.deref (by simpa [wordOf, hx, List.slice] using congrArg Word.digits hv) (by simp) r1 as ⟨a, c1, e, h1⟩
  subst e
  step as ⟨z, hz⟩
  step with to_vec_f T as ⟨o, ho⟩
  step as ⟨b, hb⟩
  have := usize_big
  have lo : o.val.length = 9 := by simp [ho, hz, List.slice]; omega
  step as ⟨o', ho'⟩
  step as ⟨b0, hb0⟩
  obtain ⟨rfl, hc⟩ := count_f T h1 r2
  step with (hb0 ▸ hc) as ⟨m, hm, _⟩
  step with wire_f T h1 m hm r3 as ⟨w', c2, e, h2⟩
  exact ⟨e, by simp [ho', ho, hz, hb, List.slice], h2⟩

theorem digit_f (h : R c s) {code k} (hc : IsCode code k) (hk : k.Known) (words : Slice (alloc.vec.Vec W))
    (len : ∀ x ∈ words.val, x.val.length ≤ 32) (further : Slice (alloc.vec.Vec W × U32)) (lf : further.val.length ≤ 32) :
    Follows (lines.digit I c code words further) (G.digit k (columnsOf words.val) (further.val.map fun x => (x.1.val, x.2.val)) s)
      (fun x y => x.digits.val = y.1 ∧ x.top.val = y.2) R := by
  intro y t run
  simp only [Gates.digit, run_bind, run_pure, run_need] at run
  obtain ⟨n, u0, r0, w, u1, r1, sum, u2, r2, all, u3, r3, _, _, ⟨l, e⟩, p, u4, r4, e'⟩ := run
  cases e; cases e'
  unfold lines.digit
  refine lanes_f T h words r0 fun m hm hl e => ?_
  subst e
  step with line_f T h hc hk words len further lf rfl r1 as ⟨w', c1, hw, _, h1⟩
  subst hw
  step with fold_short_f T h1 w' 10#usize rfl (by simp) r2 as ⟨v, c2, hv, lv, h2⟩
  step with wires_f T h2 v.deref m (by simpa using hv) hm (by omega) r3 as ⟨a, c3, ha, h3⟩
  subst ha
  rw [show a.val.drop 6 = [a.val[6], a.val[7], a.val[8], a.val[9]] by
    apply List.ext_getElem <;> simp [l]
    intro i hi; interval_cases i <;> rfl] at r4
  simp only [run_mapM_cons, List.mapM_nil, run_pure] at r4
  obtain ⟨p1, s1, o1, _, _, ⟨p2, s2, o2, _, _, ⟨p3, s3, o3, _, _, ⟨p4, s4, o4, _, _, e0, e1⟩, e2⟩, e3⟩, e4⟩ := r4
  cases e0; cases e1; cases e2; cases e3; cases e4
  step as ⟨x1, hx1⟩
  step with T.open _ _ x1 0#usize h3 _ _ (hx1 ▸ o1) as ⟨q1, c4, e1, h4⟩
  step as ⟨x2, hx2⟩
  step with T.open _ _ x2 0#usize h4 _ _ (hx2 ▸ o2) as ⟨q2, c5, e2, h5⟩
  step as ⟨x3, hx3⟩
  step with T.open _ _ x3 0#usize h5 _ _ (hx3 ▸ o3) as ⟨q3, c6, e3, h6⟩
  step as ⟨x4, hx4⟩
  step with T.open _ _ x4 0#usize h6 _ _ (hx4 ▸ o4) as ⟨q4, c7, e4, h7⟩
  step as ⟨z, hz⟩
  step with to_vec_f T as ⟨o, ho⟩
  exact ⟨by simp [ho, hz, List.slice], by simp [e1, e2, e3, e4], h7⟩

theorem mask_f (h : R c s) {code k} (hc : IsCode code k) (hk : k.Known) (words : Slice (alloc.vec.Vec W))
    (len : ∀ x ∈ words.val, x.val.length ≤ 32) (payload : Slice W) :
    Follows (lines.mask I c code words payload) (G.mask k (columnsOf words.val) payload.val s) Lists R := by
  intro y t run
  simp only [Gates.mask, run_bind, run_entry] at run
  obtain ⟨n, u0, r0, _, _, ⟨l1, e1⟩, a, u1, r1, _, _, ⟨l2, e2⟩, b, u2, r2, w, u3, r3, sum, u4, r4, r5⟩ := run
  cases e1; cases e2
  unfold lines.mask
  refine lanes_f T h words r0 fun m hm hl e => ?_
  subst e
  step as ⟨z, hz⟩
  step with to_vec_f T as ⟨o, ho⟩
  step as ⟨x1, hx1⟩
  step with T.not _ _ x1 h _ _ (hx1 ▸ r1) as ⟨a', c1, ea, h1⟩
  have := usize_big
  have lo : o.val.length = 9 := by simp [ho, hz, List.slice]; omega
  step as ⟨o', ho'⟩
  step as ⟨x2, hx2⟩
  step with T.not _ _ x2 h1 _ _ (hx2 ▸ r2) as ⟨b', c2, eb, h2⟩
  step as ⟨v, hv⟩
  step as ⟨f, hf⟩
  step with line_f T h2 hc hk words len f (by simp [hf, empty_val]) (by simp [hf, ho', ho, hz, List.slice, into_vec_val, hv, ea, eb]) r3 as ⟨w', c3, hw, _, h3⟩
  subst hw
  step with fold_short_f T h3 w' 11#usize rfl (by simp) r4 as ⟨v, c4, hv, lv, h4⟩
  exact wires_f T h4 v.deref m (by simpa using hv) hm (by omega) r5

theorem key_bits_f (h : R c s) {code k} (hc : IsCode code k) (hk : k.Known) (words : Slice (alloc.vec.Vec W))
    (len : ∀ x ∈ words.val, x.val.length ≤ 32) :
    Follows (lines.key_bits I c code words) (G.keyBits k (columnsOf words.val) s) Lists R := by
  intro y t run
  simp only [Gates.keyBits, run_bind] at run
  obtain ⟨n, u0, r0, w, u1, r1, sum, u2, r2, r3⟩ := run
  unfold lines.key_bits
  refine lanes_f T h words r0 fun m hm hl e => ?_
  subst e
  step as ⟨f, hf⟩
  step with line_f T h hc hk words len f (by simp [hf, empty_val]) (by simp [hf, empty_val]) r1 as ⟨w', c1, hw, _, h1⟩
  subst hw
  step with fold_long_f T h1 w' 20#usize rfl (by simp) r2 as ⟨v, c2, hv, lv, _, h2⟩
  exact wires_f T h2 v.deref m (by simpa using hv) hm (by omega) r3
end Follow

open Follow in
theorem linesFollow : LinesFollow := fun _ _ _ _ _ _ _ T _ _ h => ⟨flag_f T h, fun _ _ hc hk words len =>
  ⟨nonce_f T h hc hk words len, rounding_f T h hc hk words len, digit_f T h hc hk words len, mask_f T h hc hk words len,
    key_bits_f T h hc hk words len⟩⟩

end Refine.Yedoma.Proof

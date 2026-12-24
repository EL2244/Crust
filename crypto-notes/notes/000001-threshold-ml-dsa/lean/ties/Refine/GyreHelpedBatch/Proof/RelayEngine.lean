import Refine.GyreHelpedBatch.Proof.RelayBase
import Refine.GyreHelpedBatch.Proof.EngineRun
/-! # The coordinator of a batch -/
noncomputable section
namespace Refine.GyreHelpedBatch.Relay
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)

variable [Wide] {replies : Slice (alloc.vec.Vec U8)} (hs : ∀ r ∈ replies.val, r.val.length < 2 ^ 40)
omit [Wide] in
theorem small_tail {v : alloc.vec.Vec U8} {s : Slice U8} (h : v.val.length < 2 ^ 40) (l : s.val.length ≤ v.val.length) : s.val.length < 2 ^ 40 := lt_of_le_of_lt l h
abbrev IsList (v : alloc.vec.Vec U32) (x : List Fq) : Prop := Holds v.val x
include hs
theorem same_lists_spec (limit : Usize) (hl : limit.val < 2 ^ 32) (ne : ∀ i < replies.val.length, replyOf replies.val i ≠ [])
    (hn : replies.val.length ≤ 4096) : engine.same_lists replies limit ⦃ r => Gives (fun a L => Got IsList L replies.val.length a.val) r
      (orMalformed (sameLists replies.val.length limit.val fun i => (replyOf replies.val i).tail)) ⦄ := by
  have := Wide.max
  set f := fun i => readAs wire (·.length ≤ limit.val) (replyOf replies.val i).tail with hf
  have ap : Apart wire (·.length ≤ limit.val) := wire_apart fun x h => lt_of_le_of_lt h hl
  unfold engine.same_lists engine.same_lists_loop
  refine WP.spec_bind (flag_loop _ (·.2) (fun i => (f i).isSome ∧ ((f i).getD default).length = ((f 0).getD default).length)
    (fun k s => Got IsList (fun i => (f i).getD default) k s.1.val) (fun k s => s.1.val.length ≤ k) id _ _ rfl ⟨rfl, by simp⟩ (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨all, k⟩ hi e g1 g2
    have hi : i.val < replies.val.length := by simpa using hi
    simp only [engine.same_lists_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair] at *
    step with reply_at replies i hi as ⟨v, v1, v2⟩
    step with after_tag v (v2 ▸ ne _ hi) as ⟨s, s1, s2⟩
    step with new_long s (small_tail (hs v v1) s2) as ⟨r, hr⟩
    rw [s1, v2] at hr
    step with list_spec r limit hr hl as ⟨x, r2, hx⟩
    cases x with
    | Err _ =>
      have : f i.val = none := (refused hx).2
      exact (spec_ok _).2 ⟨_, rfl, by simp; omega, by simp [this], by simp⟩
    | Ok v1 =>
      simp only
      step with whole ap hx as ⟨z, hz⟩
      cases z with
      | Err _ =>
        have : f i.val = none := hz.2
        simp only [core.result.Result.is_err, bind_tc_ok, if_true, Std.uncurry_apply_pair]
        step as ⟨a1, h1⟩
        exact ⟨_, rfl, by simp [h1]; omega, by simp [this], by simp⟩
      | Ok _ =>
        obtain ⟨x, e1, e2⟩ := hz
        replace e1 : f i.val = some x := e1
        have flag : (if i > 0#usize then do
              let i2 ← engine.all_len all.deref
              let b1 ← if v1.len != i2 then ok false else ok k
              ok (b1, it')
            else ok (k, it') : Result (Bool × Span)) ⦃ b it2 => it2 = it' ∧
              (b = true ↔ k = true ∧ x.length = ((f 0).getD default).length) ⦄ := by
          split
          · unfold engine.all_len
            cases k
            · step as ⟨b, _⟩
              split
              · simp
              · step as ⟨u, _⟩
                simp
            · have G := g2 rfl
              have p : 0 < i.val := by scalar_tac
              step as ⟨b, hb⟩
              rw [if_neg (by rw [hb]; simp [deref_val, ← List.length_eq_zero_iff, G.1]; omega)]
              step with slice_get all.deref 0#usize (by rw [deref_val, G.1]; exact p) as ⟨u, hu⟩
              rw [deref_val] at hu
              have l0 : u.val.length = ((f 0).getD default).length := hu ▸ (G.2 0 p).length
              have l1 := e2.length
              split <;> simp only [bind_tc_ok, spec_ok, WP.uncurry', true_and] <;> rename_i c <;> simp at c ⊢ <;> omega
          · have : i.val = 0 := by scalar_tac
            rw [this] at e1
            simp [e1]
        simp only [core.result.Result.is_err, bind_tc_ok, Bool.false_eq_true, if_false]
        step with flag as ⟨b, it2, hit, hb⟩
        subst hit
        step as ⟨a1, h1⟩
        refine ⟨_, rfl, by simp [h1]; omega, by rw [hb, e1]; simp [hf], fun t => ?_⟩
        rw [h1]
        exact (g2 (hb.1 t).1).snoc (by rw [e1]; exact e2)
  · rintro it it' ⟨all, k⟩ e
    simp [engine.same_lists_loop.body, e]
  · rintro _ ⟨⟨all, k⟩, rfl, g1, g2⟩
    simp only [id, Std.uncurry_apply_pair, Slice.len_val, Slice.length] at *
    split
    · have := g1.1 ‹_›
      rw [sameLists, every_some fun i hi => (this i hi).1, Option.filter_some, if_pos (by simpa using fun i hi => (this i hi).2)]
      exact (spec_ok _).2 (g2 ‹_›)
    · have : sameLists replies.val.length limit.val (fun i => (replyOf replies.val i).tail) = none := by
        by_cases c : ∀ i < replies.val.length, (f i).isSome
        · rw [sameLists, every_some c, Option.filter_some, if_neg]
          exact fun t => ‹¬ _› (g1.2 fun i hi => ⟨c i hi, of_decide_eq_true t i hi⟩)
        · rw [sameLists, every_none c]; rfl
      rw [this]
      exact (spec_ok _).2 rfl
omit hs [Wide] in
theorem sameLists_some {n limit body L} (h : sameLists n limit body = some L) : ∀ i < n, (L i).length ≤ limit ∧ (L i).length = (L 0).length := by
  obtain ⟨e, t⟩ := Option.filter_eq_some_iff.1 h
  intro i hi
  refine ⟨?_, of_decide_eq_true t i hi⟩
  unfold every at e
  split_ifs at e with c
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (c i hi)
  rw [← Option.some.inj e]
  simpa [hx] using (readAs_some hx).1
omit hs in
theorem put_lists {L : ℕ → List Fq} (all : alloc.vec.Vec (alloc.vec.Vec U32)) (m : Usize) (w : wire.Writer) (hm : m.val ≤ 4096)
    (h : Got IsList L m.val all.val) (hL : ∀ i < m.val, Small (L i)) (hw : w.out.val.length ≤ 2 ^ 40) :
    engine.relay_open_loop ⟨0#usize, m⟩ all w ⦃ w' => bytes w'.out.val = bytes w.out.val ++ (List.range m.val).flatMap fun a => wire (L a) ⦄ := by
  unfold engine.relay_open_loop
  refine write_loop _ (fun w : wire.Writer => w.out.val) _ _ _ hm hw (fun i hi => (wire_le (hL i hi)).trans (by norm_num)) ?_ ?_
  · intro i it it' w hi e hw
    simp only [engine.relay_open_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with vec_get all i (h.1 ▸ hi) as ⟨v, hv⟩
    step with put_values_spec w v.deref (by omega) (by rw [deref_val, hv]; exact h.2 _ hi) (hL _ hi) as ⟨w1, h1⟩
    exact ⟨_, rfl, h1⟩
  · intro it it' w e
    simp [engine.relay_open_loop.body, e]
theorem relay_open_spec (m : Usize) (hm : replies.val.length = m.val) (hM : m.val ≤ 128) (ne : ∀ i < m.val, replyOf replies.val i ≠ []) :
    engine.relay_open m replies ⦃ r => Gives (Passes m.val) r (orMalformed ((sameLists m.val (2 ^ 20) fun i => (replyOf replies.val i).tail).map
      fun L => List.replicate m.val (le 4 m.val ++ (List.range m.val).flatMap fun a => wire (L a)))) ⦄ := by
  unfold engine.relay_open
  refine WP.spec_bind (shift_one 20#i32 20 rfl (by omega)) fun i hi => ?_
  step with same_lists_spec hs i (by omega) (hm ▸ ne) (by omega) as ⟨r, hr⟩
  rw [hm, hi] at hr
  cases e : sameLists m.val (2 ^ 20) fun i => (replyOf replies.val i).tail <;> rw [e] at hr <;> cases r <;> try exact hr.elim
  · simp only [branch_Err, bind_tc_ok, residual_Err]; exact (spec_ok _).2 hr
  · simp only [branch_Ok, bind_tc_ok]
    step as ⟨w, hw⟩
    step with put_number_spec w m (by simp [hw]) as ⟨w1, h1⟩
    have l1 : w1.out.val.length = 4 := by simpa [hw] using congrArg List.length h1
    step with put_lists _ m w1 (by omega) hr (fun i hi => lt_of_le_of_lt (sameLists_some e i hi).1 (by norm_num)) (by omega) as ⟨w2, h2⟩
    step as ⟨v, hv⟩
    show _ = List.replicate _ _
    rw [hv, h2, h1, hw]; rfl
theorem relay_show_spec (hR : Reads) {geo g} (hg : IsGeometry geo g) (hm : replies.val.length = g.M) (ne : ∀ i < g.M, replyOf replies.val i ≠ []) :
    engine.relay_show geo replies ⦃ r => Gives (Passes g.M) r (orMalformed ((sameLists g.M (2 ^ 26) fun i => (replyOf replies.val i).tail).map
      fun L => List.replicate g.M <| wire <|
        (List.range (L 0).length).flatMap fun t => ofFn (throughLanes g.κ univ fun a : Fin g.M => (L a).getD t 0))) ⦄ := by
  have := Wide.max
  obtain ⟨gm, -, gk, -⟩ := hg.sizes
  obtain ⟨-, -, m2, hM, -⟩ := hg.valid.bounds
  have hκ : g.κ ≤ 33 := by obtain ⟨⟨_, a, b, _⟩, _⟩ := hg.valid; unfold Geometry.D₀ at b; omega
  unfold engine.relay_show
  refine WP.spec_bind (shift_one 26#i32 26 rfl (by omega)) fun i hi => ?_
  step with same_lists_spec hs i (by omega) (hm ▸ ne) (by omega) as ⟨r, hr⟩
  rw [hm, hi] at hr
  cases e : sameLists g.M (2 ^ 26) fun i => (replyOf replies.val i).tail <;> rw [e] at hr <;> cases r <;> try exact hr.elim
  · simp only [branch_Err, bind_tc_ok, residual_Err]; exact (spec_ok _).2 hr
  rename_i L all
  replace hr : Got IsList L g.M all.val := hr
  have hL := sameLists_some e
  simp only [branch_Ok, bind_tc_ok]
  step with vec_get all 0#usize (by rw [hr.1]; simp; omega) as ⟨v, hv⟩
  have ln : v.val.length = (L 0).length := by rw [hv]; exact (hr.2 0 (by omega)).length
  have l0 := (hL 0 (by omega)).1
  have column (c : Usize) (hc : c.val < (L 0).length) (col : alloc.vec.Vec U32) (h : col.val.length = g.M) :
      engine.relay_show_loop0_loop0 ⟨0#usize, geo.m⟩ all col c ⦃ r => Holds r.val (ofFn fun a : Fin g.M => (L a).getD c.val 0) ⦄ := by
    unfold engine.relay_show_loop0_loop0
    refine index_loop _ (fun k (r : alloc.vec.Vec U32) => r.val.length = g.M ∧
      ∀ j < g.M, j < k → Is r.val[j]! ((L j).getD c.val 0)) _ _ _ _ (by simp) ⟨h, by simp⟩ ?_ ?_
    · rintro j it it' r hj e ⟨h1, h2⟩
      have hj' : j.val < g.M := by omega
      simp only [engine.relay_show_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step with vec_get all j (by rw [hr.1]; exact hj') as ⟨v, hv⟩
      have hv' : Holds v.val (L j) := hv ▸ hr.2 _ hj'
      have lv : v.val.length = (L 0).length := hv'.length.trans (hL _ hj').2
      step with vec_get v c (by omega) as ⟨u, hu⟩
      step as ⟨_, back, _, hb⟩
      refine ⟨_, rfl, by simp [hb, h1], fun i hi hi' => ?_⟩
      simp only [hb, alloc.vec.Vec.set_val_eq]
      rw [get_set (by omega)]
      split_ifs with c'
      · subst c'; exact hu ▸ hv'.getD (by omega)
      · exact h2 i hi (by omega)
    · rintro it it' r e ⟨h1, h2⟩
      simp only [engine.relay_show_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, holds_ofFn h1 fun i => h2 i i.2 (by omega)⟩
  have hn' : v.val.length * geo.k.val ≤ 2 ^ 26 * 33 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i1, _⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 geo.m rfl as ⟨col, _, lc⟩
  have loop : engine.relay_show_loop0 geo ⟨0#usize, v.len⟩ geo.m geo.h geo.k geo.d geo.to_lanes geo.to_points geo.seeded geo.fill geo.solved
      geo.cover geo.extract all (alloc.vec.Vec.with_capacity U32 i1) col ⦃ l => l.val.length ≤ 2 ^ 26 * 33 ∧
      Holds l.val ((List.range (L 0).length).flatMap fun t => ofFn (throughLanes g.κ univ fun a : Fin g.M => (L a).getD t 0)) ⦄ := by
    unfold engine.relay_show_loop0
    refine index_loop _ (fun k (s : alloc.vec.Vec U32 × alloc.vec.Vec U32) => s.2.val.length = g.M ∧ s.1.val.length ≤ k * 33 ∧
      Holds s.1.val ((List.range k).flatMap fun t => ofFn (throughLanes g.κ univ fun a : Fin g.M => (L a).getD t 0))) _ _ _ _ (by simp)
      ⟨by simpa [gm] using lc, by simp, by simp [Holds, nats]⟩ ?_ ?_
    · rintro c it it' ⟨lanes, cl⟩ hc e ⟨h1, h2, h3⟩
      have hc : c.val < (L 0).length := by simpa [ln] using hc
      simp only [engine.relay_show_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair] at *
      step with column c hc cl h1 as ⟨cl1, g1⟩
      step with ((hR geo g hg).1 cl1.deref _ (by rwa [deref_val])).1 as ⟨u, hu⟩
      have lu : u.val.length = g.κ := by simpa using hu.length
      step with extend_spec' core.clone.CloneU32 (fun _ => rfl) lanes u.deref (by rw [deref_val]; omega) as ⟨l1, hl1⟩
      refine ⟨_, rfl, by simpa using g1.length, by simp [hl1]; omega, ?_⟩
      simp only [hl1, deref_val, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      exact h3.append hu
    · rintro it it' ⟨lanes, cl⟩ e ⟨-, h2, h3⟩
      simp only [engine.relay_show_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, ln] at h2 h3
      exact (spec_ok _).2 ⟨_, rfl, by omega, h3⟩
  step with loop as ⟨l, l1, l2⟩
  step as ⟨w, hw⟩
  step with put_values_spec w l.deref (by simp [hw]) (by rwa [deref_val]) (by unfold GyreHelped.Small; rw [← l2.length]; omega) as ⟨w1, h1⟩
  step as ⟨u, hu⟩
  show _ = List.replicate _ _
  rw [hu, h1, hw]; rfl
theorem relay_nonces_spec (m : Usize) (hm : replies.val.length = m.val) (hM : m.val ≤ 128) :
    engine.relay_nonces m replies ⦃ r => Gives (Passes m.val) r (orMalformed (if ∀ i < m.val, (replyOf replies.val i).length = 65 then
      some (List.replicate m.val ((List.range m.val).flatMap fun i => (replyOf replies.val i).tail)) else none)) ⦄ := by
  have := Wide.max
  unfold engine.relay_nonces engine.relay_nonces_loop
  step as ⟨i, _⟩
  refine WP.spec_bind (flag_loop _ (·.2) (fun i => (replyOf replies.val i).length = 65)
    (fun k s => bytes s.1.val = (List.range k).flatMap fun i => (replyOf replies.val i).tail) (fun k s => s.1.val.length ≤ 65 * k) id _ _ rfl
    rfl (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨out, k⟩ hi e g1 g2
    simp only [engine.relay_nonces_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair] at *
    step with reply_at replies i (by omega) as ⟨v, _, v2⟩
    have lv : v.val.length = (replyOf replies.val i.val).length := by rw [← v2, bytes_length]
    split
    · have l : v.val.length = 65 := by scalar_tac
      step with reply_at replies i (by omega) as ⟨u, _, u2⟩
      have lu : u.val.length = 65 := by rw [← bytes_length, u2]; omega
      step with after_tag u (by rw [← List.length_pos_iff, bytes_length]; omega) as ⟨s, s1, s2⟩
      step with Rust.extend_spec out s (by omega) as ⟨o, ho⟩
      refine ⟨_, rfl, by simp [ho]; omega, by simp; omega, fun t => ?_⟩
      simp only [ho, bytes_append, g2 t, s1, u2, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    · exact (spec_ok _).2 ⟨_, rfl, by simp; omega, by simp; scalar_tac, by simp⟩
  · rintro it it' ⟨out, k⟩ e
    simp [engine.relay_nonces_loop.body, e]
  · rintro _ ⟨⟨out, k⟩, rfl, g1, g2⟩
    simp only [id, Std.uncurry_apply_pair] at *
    split
    · rw [if_pos (g1.1 ‹_›)]
      exact (spec_ok _).2 (by show _ = List.replicate _ _; rw [g2 ‹_›])
    · rw [if_neg fun t => ‹¬ _› (g1.2 t)]
      exact (spec_ok _).2 rfl
/-- A list with its MAC. -/
def IsPart (v : alloc.vec.Vec U32 × Array U8 32#usize) (x : Cell) : Prop := Holds v.1.val x.1 ∧ bytes v.2.val = x.2
def routeOk : ℕ → Cell → Prop := fun _ x => x.1.length ≤ 2 ^ 26 ∧ x.2.length = 32
omit hs [Wide] in
theorem routeOk_fixed : Fixed routeOk := fun _ _ _ hx hy => ⟨lt_of_le_of_lt hx.1 (by norm_num), hx.2.trans hy.2.symm⟩
omit hs in
/-- A read of the count before the cells. -/
theorem counted {S : ℕ → Cell → Prop} (hS : Fixed S) {b} (r : wire.Reader) (m : Usize) (hr : At r b) (hm : m.val < 2 ^ 32) :
    r.number m ⦃ x r2 => match x with
      | .Err e => e = .Malformed ∧ readAs (le 4 m.val ++ cells ·) (Laid m.val S) b = none
      | .Ok c => (c.val ≠ m.val → readAs (le 4 m.val ++ cells ·) (Laid m.val S) b = none) ∧ (c.val = m.val → ∃ l, At r2 l ∧
          readAs (le 4 m.val ++ cells ·) (Laid m.val S) b = readAs cells (Laid m.val S) l) ⦄ := by
  refine spec_mono (number_spec r m hr) ?_
  rintro ⟨_ | e, r2⟩ hx
  · obtain ⟨_, l, rfl, ⟨-, e2⟩, e3, e4⟩ := hx
    refine ⟨fun c => readAs_none fun y _ e => c (le4_append_inj e2 hm (e3.symm.trans e)).1, fun hc => ⟨l, e4, ?_⟩⟩
    rw [e3, hc]
    cases e : readAs cells (Laid m.val S) l with
    | none =>
      refine readAs_none fun y hy e' => ?_
      rw [List.append_cancel_left e', ← List.append_nil (cells y), readAs_rest (hS.apart _) hy] at e; simp at e
    | some y =>
      obtain ⟨hy, rfl⟩ := readAs_some e
      simpa using readAs_rest ((hS.apart m.val).pre (le 4 m.val)) hy []
  · exact ⟨hx.1, readAs_none fun y _ e => hx.2 m.val _ ⟨le_rfl, hm⟩ e⟩
omit hs in
theorem routed_spec (b : Slice U8) (m : Usize) (hb : b.val.length < 2 ^ 40) (hm : m.val ≤ 128) : engine.routed b m ⦃ z =>
    Gives (fun v x => List.Forall₂ IsPart v.val x) z (orMalformed (readAs (le 4 m.val ++ cells ·) (Laid m.val routeOk) (bytes b.val))) ⦄ := by
  have := Wide.max
  unfold engine.routed
  step with new_long b hb as ⟨r0, h0⟩
  step with counted routeOk_fixed r0 m h0 (by omega) as ⟨x, r, hx⟩
  cases x with
  | Err e => simp only [branch_Err, bind_tc_ok, residual_Err]; rw [hx.2]; exact (spec_ok _).2 hx.1
  | Ok c =>
  simp only [branch_Ok, bind_tc_ok]
  split
  · rw [hx.1 (by scalar_tac)]; exact (spec_ok _).2 rfl
  obtain ⟨l, hr, el⟩ := hx.2 (by scalar_tac)
  rw [el]
  unfold engine.routed_loop
  refine WP.spec_bind (cells_loop routeOk_fixed _ (·.1) (·.2.2) (fun s x => List.Forall₂ IsPart s.2.1.val x) (·.2.1.val.length)
    (fun s => (s.1.bytes, s.1.at, s.2.1, s.2.2)) m _ hr rfl .nil rfl ?_ ?_) ?_
  · rintro i it it' ⟨r, row, k⟩ hi e hin hz
    simp only [engine.routed_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair] at *
    refine WP.spec_bind (shift_one 26#i32 26 rfl (by omega)) fun j hj => ?_
    step with spec_pair (list_spec r j hin.at (by omega)) (list_inside r j hin) as ⟨x, r2, hx, h2⟩
    step with spec_pair (short_spec r2 h2.at) (short_inside r2 h2) as ⟨y, r4, hy, h4⟩
    cases x with
    | Err _ =>
      refine (spec_ok _).2 ⟨_, rfl, h4, by simp; omega, by simp, fun _ rest xs a _ => ?_⟩
      rw [if_neg (by simp)]
      exact fun x rest' c e => hx.2 x.1 _ (hj ▸ c.1) (a.2.2.trans (e.trans (List.append_assoc ..)))
    | Ok v =>
      obtain ⟨u, l2, u1, u2, u3, u4⟩ := hx
      rw [u4.2.2] at hy
      cases y with
      | Err _ =>
        refine (spec_ok _).2 ⟨_, rfl, h4, by simp; omega, by simp, fun _ rest xs a _ => ?_⟩
        rw [if_neg (by simp)]
        intro x rest' c e
        have := wire_append_inj (lt_of_le_of_lt u2 (by omega)) (routeOk_fixed 0 x x c c).1
          (u3.symm.trans (a.2.2.trans (e.trans (List.append_assoc ..))))
        exact hy.2 x.2 _ c.2 this.2
      | Ok d =>
        obtain ⟨t, l4, t1, t2, t3, t4⟩ := hy
        simp only
        step as ⟨row1, h1⟩
        refine ⟨_, rfl, h4, by simp [h1]; omega, id, fun c rest xs a acc => ?_⟩
        rw [if_pos c]
        exact ⟨(u, t), l4, ⟨hj ▸ u2, t2⟩, by rw [← a.2.2, u3, t3]; simp, t4, h1 ▸ List.rel_append acc (.cons ⟨u1, t1⟩ .nil)⟩
  · rintro it it' ⟨r, row, k⟩ e
    simp [engine.routed_loop.body, e]
  · rintro _ ⟨⟨r', row, k⟩, rfl, g⟩
    simp only [Std.uncurry_apply_pair] at g ⊢
    split_ifs at g ⊢
    · step with whole (routeOk_fixed.apart _) g as ⟨z, hz⟩
      cases z with
      | Err e => simp only [branch_Err, bind_tc_ok, residual_Err]; rw [hz.2]; exact (spec_ok _).2 hz.1
      | Ok _ =>
        obtain ⟨x, e1, e2⟩ := hz
        simp only [branch_Ok, bind_tc_ok]; rw [e1]; exact (spec_ok _).2 e2
    · rw [(refused g).2]; exact (spec_ok _).2 rfl
omit hs [Wide] in
theorem forall_get {T β : Type} [Inhabited T] [Inhabited β] {R : T → β → Prop} {l x} (h : List.Forall₂ R l x) {j} (hj : j < x.length) :
    j < l.length ∧ R l[j]! (x.getD j default) := by
  have lt : j < l.length := h.length_eq ▸ hj
  rw [getElem!_pos _ j lt, List.getD_eq_getElem _ _ hj]
  exact ⟨lt, List.Forall₂.get h lt hj⟩
omit hs [Wide] in
theorem every_at {α : Type} [Inhabited α] {n} {f : ℕ → Option α} (h : ∀ i < n, (f i).isSome) {i} (hi : i < n) : f i = some ((f i).getD default) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (h i hi); simp [hx]
omit hs [Wide] in
theorem cells_map (n : ℕ) (g : ℕ → Cell) : cells ((List.range n).map g) = (List.range n).flatMap fun i => wire (g i).1 ++ (g i).2 := by
  simp [cells, List.flatMap_map]
theorem relay_route_spec (m : Usize) (hm : replies.val.length = m.val) (hM : m.val ≤ 128) (ne : ∀ i < m.val, replyOf replies.val i ≠ []) :
    engine.relay_route m replies ⦃ r => Gives (Passes m.val) r (orMalformed ((every m.val fun i =>
      readAs (le 4 m.val ++ cells ·) (Laid m.val routeOk) (replyOf replies.val i).tail).map (crossed m.val m.val))) ⦄ := by
  have := Wide.max
  set f := fun i => readAs (le 4 m.val ++ cells ·) (Laid m.val routeOk) (replyOf replies.val i).tail with hf
  unfold engine.relay_route engine.relay_route_loop0
  refine WP.spec_bind (flag_loop _ (·.2) (fun i => (f i).isSome)
    (fun k s => Got (fun v x => List.Forall₂ IsPart v.val x) (fun i => (f i).getD default) k s.1.val) (fun k s => s.1.val.length ≤ k) id _ _ rfl
    ⟨rfl, by simp⟩ (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨all, k⟩ hi e g1 g2
    simp only [engine.relay_route_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair] at *
    step with reply_at replies i (by omega) as ⟨v, v1, v2⟩
    step with after_tag v (v2 ▸ ne _ hi) as ⟨s, s1, s2⟩
    step with routed_spec s m (small_tail (hs v v1) s2) hM as ⟨x, hx⟩
    rw [s1, v2] at hx
    replace hx : Gives _ x (orMalformed (f i.val)) := hx
    cases c : f i.val <;> rw [c] at hx <;> cases x <;> try exact hx.elim
    · exact (spec_ok _).2 ⟨_, rfl, by simp; omega, by simp, by simp⟩
    · simp only
      step as ⟨a1, h1⟩
      exact ⟨_, rfl, by simp [h1]; omega, by simp, fun t => h1 ▸ (g2 t).snoc (by rw [c]; exact hx)⟩
  · rintro it it' ⟨all, k⟩ e
    simp [engine.relay_route_loop0.body, e]
  rintro _ ⟨⟨all, k⟩, rfl, g1, g2⟩
  simp only [id, Std.uncurry_apply_pair] at *
  split
  swap
  · rw [every_none fun t => ‹¬ _› (g1.2 t)]; exact (spec_ok _).2 rfl
  have P := g1.1 ‹_›
  have G := g2 ‹_›
  have laid (i) (hi : i < m.val) := (readAs_some (every_at P hi)).1
  rw [every_some P]
  unfold engine.relay_route_loop1
  refine WP.spec_bind (map_loop _ (bytes ·.val) (fun j => cells ((List.range m.val).map fun i => ((f i).getD default).getD j default)) 0#usize m _
    (by simp) (by omega) (by simp) ?_ ?_) fun o ho => (spec_ok _).2 (by simpa [Gives, orMalformed, Passes, owned, crossed, List.range_eq_range'] using ho)
  · intro j it it' o hj e ho
    simp only [engine.relay_route_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    have cell (i) (hi : i < m.val) := forall_get (G.2 i hi) (j := j.val) ((laid i hi).1 ▸ hj)
    have good (i) (hi : i < m.val) : routeOk j.val (((f i).getD default).getD j.val default) := by
      rw [List.getD_eq_getElem _ _ ((laid i hi).1 ▸ hj)]; exact (laid i hi).2 _ _
    step as ⟨w, hw⟩
    unfold engine.relay_route_loop1_loop0
    refine WP.spec_bind (write_loop _ (fun w : wire.Writer => w.out.val) (fun i => wire (((f i).getD default).getD j.val default).1 ++
      (((f i).getD default).getD j.val default).2) m w (by omega) (by simp [hw]) (fun i hi => ?_) ?_ ?_) fun w1 h1 => ?_
    · have := wire_le (routeOk_fixed 0 _ _ (good i hi) (good i hi)).1
      rw [List.length_append, (good i hi).2]; omega
    · intro i it it' w hi e hw
      simp only [engine.relay_route_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      have sm := (routeOk_fixed 0 _ _ (good _ hi) (good _ hi)).1
      step with vec_get all i (G.1 ▸ hi) as ⟨v, hv⟩
      step with vec_get v j (hv ▸ (cell _ hi).1) as ⟨p1, p2, hp⟩
      have q := (cell _ hi).2
      rw [← hv, ← hp] at q
      step with put_values_spec w p1.deref (by omega) (by rw [deref_val]; exact q.1) sm as ⟨w1, g1⟩
      have l1 : w1.out.val.length ≤ w.out.val.length + 2 ^ 35 := by
        rw [← bytes_length, g1, List.length_append, bytes_length]; exact Nat.add_le_add_left (wire_le sm) _
      step with vec_get all i (G.1 ▸ hi) as ⟨v', hv'⟩
      step with vec_get v' j (hv' ▸ (cell _ hi).1) as ⟨p3, p4, hp'⟩
      have q' := (cell _ hi).2
      rw [← hv', ← hp'] at q'
      simp only [Std.lift, bind_tc_ok]
      step with put_bytes_spec w1 p4.to_slice (by omega) (by simp) as ⟨w2, g2⟩
      exact ⟨_, rfl, by rw [g2, g1, to_slice_val, q'.2, List.append_assoc]⟩
    · intro it it' w e
      simp [engine.relay_route_loop1_loop0.body, e]
    · step as ⟨v, hv⟩
      step as ⟨o1, ho1⟩
      exact ⟨v, o1, rfl, ho1, by rw [hv, h1, hw, cells_map]; rfl⟩
  · intro it it' o e
    simp [engine.relay_route_loop1.body, e]
/-- The number of a tag. -/
def tagNo : engine.Tag → ℕ | .Nonce => 1 | .Route => 2 | .Show => 3 | .Open => 4
omit hs [Wide] in
theorem tag_of_spec (s : Slice U8) : engine.tag_of s ⦃ r => match r with
    | .Ok t => (bytes s.val).head?.map (·.val) = some (tagNo t)
    | .Err e => e = .Malformed ∧ ∀ t, (bytes s.val).head?.map (·.val) ≠ some (tagNo t) ⦄ := by
  unfold engine.tag_of
  step as ⟨b, hb⟩
  split
  · have : s.val = [] := List.eq_nil_of_length_eq_zero (by simpa [‹b = true›] using hb)
    exact (spec_ok _).2 ⟨rfl, by simp [this, bytes]⟩
  · have p : 0 < s.val.length := by simp [‹¬ b = true›] at hb; exact List.length_pos_iff.2 hb
    step as ⟨u, hu⟩
    have e : (bytes s.val).head?.map (·.val) = some u.val := by
      obtain ⟨a, l, e⟩ := List.exists_cons_of_length_pos p
      simp only [e, List.getElem_cons_zero] at hu
      rw [e, hu]; simp [bytes]
    rw [e]
    split <;> refine (spec_ok _).2 ?_
    iterate 4 rfl
    refine ⟨rfl, fun t c => ?_⟩
    rename_i h1 h2 h3 h4
    have c := Option.some.inj c
    cases t
    · exact h1 (UScalar.eq_of_val_eq c)
    · exact h2 (UScalar.eq_of_val_eq c)
    · exact h3 (UScalar.eq_of_val_eq c)
    · exact h4 (UScalar.eq_of_val_eq c)
omit hs [Wide] in
theorem tag_eq (a b : engine.Tag) : engine.Tag.Insts.CoreCmpPartialEqTag.eq a b = ok (decide (tagNo a = tagNo b)) := by
  cases a <;> cases b <;> simp [engine.Tag.Insts.CoreCmpPartialEqTag.eq, read_discriminant, engine.Tag.read_discriminant, tagNo]
omit hs [Wide] in
theorem head_iff {a b : Bytes} {n} (h : b.head?.map (·.val) = some n) : a.head? = b.head? ↔ a.head?.map (·.val) = some n :=
  ⟨fun e => e ▸ h, fun e => Option.map_injective Fin.val_injective (e.trans h.symm)⟩
theorem relay_spec (hR : Reads) {geo g} (hg : IsGeometry geo g) : engine.relay geo replies ⦃ r =>
    Gives (Passes g.M) r (orMalformed (if replies.val.length = g.M then relayBatch (replyOf replies.val) g else none)) ⦄ := by
  obtain ⟨gm, -⟩ := hg.sizes
  obtain ⟨-, -, m2, hM, -⟩ := hg.valid.bounds
  unfold engine.relay
  dsimp only
  split
  · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
  have hm : replies.val.length = g.M := by scalar_tac
  rw [if_pos hm]
  step with reply_at replies 0#usize (by simp; omega) as ⟨v, _, v2⟩
  step with tag_of_spec v.deref as ⟨r, hr⟩
  rw [deref_val, v2] at hr
  cases r with
  | Err e =>
    replace hr : e = .Malformed ∧ ∀ t, (replyOf replies.val 0).head?.map (·.val) ≠ some (tagNo t) := hr
    simp only [branch_Err, bind_tc_ok, residual_Err]
    have : relayBatch (replyOf replies.val) g = none := by
      unfold relayBatch
      dsimp only
      split
      · rfl
      split <;> first | rfl | (rename_i c; first | exact absurd c (hr.2 .Nonce) | exact absurd c (hr.2 .Route) | exact absurd c (hr.2 .Show) |
        exact absurd c (hr.2 .Open))
    rw [this]; exact (spec_ok _).2 hr.1
  | Ok t =>
    replace hr : (replyOf replies.val 0).head?.map (·.val) = some (tagNo t) := hr
    simp only [branch_Ok, bind_tc_ok]
    unfold engine.relay_loop
    refine WP.spec_bind (test_loop _ (fun i => (replyOf replies.val i).head? = (replyOf replies.val 0).head?) geo.m ?_ ?_) ?_
    · intro i it it' k hi e
      simp only [engine.relay_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step with reply_at replies i (by omega) as ⟨u, _, u2⟩
      step with tag_of_spec u.deref as ⟨x, hx⟩
      rw [deref_val, u2] at hx
      rw [head_iff hr]
      cases x with
      | Err _ =>
        simp only [bind_tc_ok, Bool.false_eq_true, if_false]
        exact (spec_ok _).2 ⟨_, rfl, by simp [hx.2 t]⟩
      | Ok t' =>
        simp only [tag_eq, bind_tc_ok]
        replace hx : _ = some (tagNo t') := hx
        split <;> rename_i c <;> exact (spec_ok _).2 ⟨_, rfl, by simp at c; simp [hx, c]⟩
    · intro it it' k e
      simp [engine.relay_loop.body, e]
    intro k g1
    rw [gm] at g1
    unfold relayBatch
    dsimp only
    split
    swap
    · rw [if_pos fun t => ‹¬ _› (g1.2 t)]; exact (spec_ok _).2 rfl
    have P := g1.1 ‹_›
    have ne (i) (hi : i < g.M) : replyOf replies.val i ≠ [] := fun c => by have := P i hi; rw [c, head_iff hr] at this; simp at this
    rw [if_neg (not_not.2 P), hr]
    cases t
    · have := relay_nonces_spec hs geo.m (by omega) (by omega)
      rw [gm] at this; exact this
    · have := relay_route_spec hs geo.m (by omega) (by omega) (gm ▸ ne)
      rw [gm] at this; exact this
    · exact relay_show_spec hs hR hg hm ne
    · have := relay_open_spec hs geo.m (by omega) (by omega) (gm ▸ ne)
      rw [gm] at this; exact this
end Refine.GyreHelpedBatch.Relay

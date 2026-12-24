import Refine.GyreHelpedBatch.Proof.KeygenParts
/-! # Reading lists, sealed lists and echoes in key generation -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)

/-- A string of parts with an injective encoding is read exactly when nothing follows the parts. -/
theorem read_flat {β T : Type} {M : ℕ} (enc : β → Bytes) (S : β → Prop)
    (inj : ∀ x y a b, S x → S y → enc x ++ a = enc y ++ b → x = y ∧ a = b) (E : T → Bytes) (f : T → Fin M → β) (pre : Bytes)
    (hE : ∀ t, E t = pre ++ (ofFn (f t)).flatMap enc) (hf : Function.Injective f) (hS : ∀ t a, S (f t a)) (t : T) (rest : Bytes) :
    read E (pre ++ ((ofFn (f t)).flatMap enc ++ rest)) = if rest = [] then some t else none := by
  have all (u : T) : ∀ z ∈ ofFn (f u), S z := fun z hz => by obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hz; exact hS u a
  split_ifs with h
  · subst h
    rw [List.append_nil, ← hE]
    refine read_enc fun u e => ?_
    rw [hE, hE, List.append_cancel_left_eq] at e
    have := (flat_inj enc S inj _ _ [] [] (all u) (all t) (by simp) (by simpa using e)).1
    rw [List.take_of_length_le (by simp)] at this
    exact hf (List.ofFn_injective this)
  · refine read_none fun u e => h ?_
    rw [hE, List.append_cancel_left_eq] at e
    have := (flat_inj enc S inj _ _ rest [] (all t) (all u) (by simp) (by simpa using e.symm)).2
    rwa [List.drop_of_length_le (by simp)] at this
theorem empty_val (T : Type) : (Std.Array.empty T).to_slice.val = [] := List.eq_nil_of_length_eq_zero (by simp)
theorem vec_eq_holds {u v} (a b : alloc.vec.Vec U32) (ha : Holds a.val u) (hb : Holds b.val v) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU32 a b ⦃ r => r = true ↔ u = v ⦄ := by
  have key : ∀ l l' : List U32, l.length = l'.length →
      List.allM (fun x : U32 × U32 => match x with | (a, b) => core.cmp.PartialEqU32.eq a b) (l.zip l') = ok (decide (l = l')) := by
    intro l
    induction l with
    | nil => rintro (_ | _) h <;> simp_all <;> rfl
    | cons a l ih =>
      rintro (_ | ⟨b, l'⟩) h
      · simp at h
      have ih := ih l' (by simpa using h)
      by_cases c : a = b <;> simp_all [List.allM] <;> rfl
  have iff : a.val = b.val ↔ u = v := ⟨fun e => ha.right_unique (e ▸ hb), fun e => ha.left_unique (e ▸ hb)⟩
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  split
  · exact (key _ _ ‹_›) ▸ (spec_ok _).2 (decide_eq_true_iff.trans iff)
  · exact (spec_ok _).2 ⟨fun h => by simp at h, fun h => absurd (by simpa using congrArg List.length (iff.2 h)) ‹¬ _›⟩

variable [Wide] [X : Streams] {O : Oracles} {w : Member} {y : Party w.c} {x : keygen.Party}
theorem read_lists_spec {M : ℕ} (b : Slice U8) (m n : Usize) (hm : m.val = M) (hM : M ≤ 128) (hn : n.val ≤ 64) (hb : Small b.val) :
    keygen.read_lists b m n ⦃ r => Gives (fun a L => Rows a.val (ofFn L) ∧ ∀ j, (L j).length = n.val) r
      ((readLists M n.val (bytes b.val)).elim (.error .Malformed) .ok) ⦄ := by
  have same (r o) : keygen.read_lists_loop ⟨0#usize, m⟩ n r o true = engine.lists_loop ⟨0#usize, m⟩ r n o true := rfl
  unfold keygen.read_lists
  step as ⟨r, hr⟩
  step with number_spec r m hr as ⟨z, r1, hx⟩
  cases z with
  | Err e =>
    simp only [branch_Err, bind_tc_ok, residual_Err]
    rw [readLists_none fun ys _ _ e => hx.2 M _ ⟨by omega, by omega⟩ e]
    exact (spec_ok _).2 hx.1
  | Ok c =>
    obtain ⟨_, rest1, rfl, ⟨e1, e2⟩, e3, e4⟩ := hx
    simp only [branch_Ok, bind_tc_ok, same]
    split
    · rw [readLists_none fun ys _ _ e => ?_]
      · exact (spec_ok _).2 rfl
      · have := (le4_append_inj e2 (by omega) (e3.symm.trans e)).1
        scalar_tac
    · have hc : c.val = M := by scalar_tac
      rw [hc] at e3
      step with lists_loop_spec r1 m n (alloc.vec.Vec.with_capacity _ m) e4 (by omega) hn rfl as ⟨s, i, o, k, ht, hf⟩
      cases k with
      | false =>
        rw [readLists_none fun ys g1 g2 e => hf rfl ys [] (by omega) g2 ?_]
        · exact (spec_ok _).2 rfl
        · simpa using (le4_append_inj (by omega) (by omega) (e3.symm.trans e)).2
      | true =>
        obtain ⟨xs, rest, g1, g2, g3, rfl, g5⟩ := ht rfl
        have e0 := ofFn_getD xs [] (g1.trans hm)
        have len (j : Fin M) : (xs.getD j []).length = n.val := by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact g2 _ (List.getElem_mem _)
        have := read_flat wire Small wire_inj' (fun x : {x : Fin M → List Fq // ∀ a, (x a).length = n.val} =>
          le 4 M ++ (ofFn fun a => wire (x.1 a)).flatten) (·.1) (le 4 M) (fun t => by rw [lists_eq]) Subtype.val_injective
          (fun t a => by rw [GyreHelped.Small, t.2]; omega) ⟨fun a => xs.getD a [], len⟩ rest
        simp only [e0] at this
        simp only [if_true]
        step with end_spec _ g5 as ⟨z, hz⟩
        rw [readLists, e3, this, hz]
        split_ifs
        · simp only [branch_Ok, bind_tc_ok]
          exact (spec_ok _).2 ⟨by rwa [← e0] at g3, len⟩
        · simp only [branch_Err, bind_tc_ok, residual_Err]
          exact (spec_ok _).2 rfl
theorem interpolate_spec {L : Fin w.c.M → List Fq} (lists : Slice (alloc.vec.Vec U32)) (n : Usize) (hs : Unmoved O w x)
    (hl : Rows lists.val (ofFn L)) (hL : ∀ a, (L a).length = n.val) (hn : n.val ≤ 2000) : x.interpolate lists n ⦃ r =>
      Gives (fun v z => Holds v.val z) r (if ∀ i < n.val, FitsOn univ w.c.h fun a => (L a).getD i 0 then
        .ok ((polysOf w.c.M n.val L).map (·.eval 0)) else .error .Fit) ⦄ := by
  have := Wide.max
  have bd := w.bounds
  have sz := hs.sizes
  have hh : x.geo.h.val = w.c.h := hs.geo.sizes.2.1
  have ll : lists.val.length = w.c.M := by simpa using hl.length
  have column (c : Usize) (hc : c.val < n.val) (col : alloc.vec.Vec U32) (h : col.val.length = w.c.M) :
      keygen.Party.interpolate_loop0_loop0 ⟨0#usize, x.committee.helpers⟩ lists col c ⦃ r => Holds r.val (ofFn fun a => (L a).getD c.val 0) ⦄ := by
    unfold keygen.Party.interpolate_loop0_loop0
    refine index_loop _ (fun k (r : alloc.vec.Vec U32) => r.val.length = w.c.M ∧
      ∀ j (hj : j < w.c.M), j < k → Is r.val[j]! ((L ⟨j, hj⟩).getD c.val 0)) _ _ _ _ (by simp) ⟨h, by simp⟩ ?_ ?_
    · rintro j it it' r hj e ⟨h1, h2⟩
      have hj' : j.val < w.c.M := by omega
      simp only [keygen.Party.interpolate_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step with slice_get lists j (by omega) as ⟨v, hv⟩
      have hv' : Holds v.val (L ⟨j, hj'⟩) := hv ▸ hl.ofFn_get ⟨j, hj'⟩
      have lv : v.val.length = n.val := hv'.length.trans (hL _)
      step with vec_get v c (by omega) as ⟨u, hu⟩
      step as ⟨_, back, _, hb⟩
      refine ⟨_, rfl, by simp [hb, h1], fun i hi hi' => ?_⟩
      simp only [hb, alloc.vec.Vec.set_val_eq]
      rw [get_set (by omega)]
      split_ifs with c'
      · subst c'; exact hu ▸ hv'.getD (by omega)
      · exact h2 i hi (by omega)
    · rintro it it' r e ⟨h1, h2⟩
      simp only [keygen.Party.interpolate_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, holds_ofFn h1 fun i => h2 i i.2 (by omega)⟩
  have row := hs.geo.toLanes.ofFn_get (0 : Fin 1)
  have rl : 0 < x.geo.to_lanes.val.length := by rw [hs.geo.toLanes.length]; simp
  have loop (o col : alloc.vec.Vec U32) (ho : o.val = []) (hc : col.val.length = w.c.M) :
      keygen.Party.interpolate_loop0 x ⟨0#usize, n⟩ x.geo lists o col true ⦃ v fit =>
        Holds v.val ((polysOf w.c.M n.val L).map (·.eval 0)) ∧ (fit = true ↔ ∀ i < n.val, FitsOn univ w.c.h fun a => (L a).getD i 0) ⦄ := by
    unfold keygen.Party.interpolate_loop0
    refine index_loop _ (fun k (s : pack.Geometry × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool) => s.1 = x.geo ∧ s.2.2.1.val.length = w.c.M ∧
      Holds s.2.1.val ((polysOf w.c.M k L).map (·.eval 0)) ∧ (s.2.2.2 = true ↔ ∀ i < k, FitsOn univ w.c.h fun a => (L a).getD i 0))
      _ _ _ _ (by simp) ⟨rfl, hc, by rw [ho]; rfl, by simp⟩ ?_ ?_
    · rintro c it it' ⟨g, v, cl, fit⟩ hc e ⟨h0, h1, h2, h4⟩
      obtain rfl : x.geo = g := h0.symm
      have vl : v.val.length = c.val := by simpa [polysOf] using h2.length
      simp only [keygen.Party.interpolate_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
      step with column c hc cl h1 as ⟨cl', hcl⟩
      have ft : (if fit then do
          let fit2 ← pack.Geometry.fits x.geo cl'.deref x.geo.h
          ok (x.geo, fit2) else ok (x.geo, false)) ⦃ g f => g = x.geo ∧ (f = true ↔ fit = true ∧ FitsOn univ w.c.h fun a => (L a).getD c.val 0) ⦄ := by
        split
        · step with fits_spec hs.geo cl'.deref _ (by rwa [deref_val]) x.geo.h (by omega) as ⟨f, hf⟩
          simp [hf, hh, *]
        · exact (spec_ok _).2 ⟨rfl, by simp [*]⟩
      step with ft as ⟨g, f, hg, hf⟩
      subst hg
      step with vec_get x.geo.to_lanes 0#usize rl as ⟨u, hu⟩
      step with dot_ofFn u.deref cl'.deref (by rw [deref_val, hu]; exact row) (by rwa [deref_val]) as ⟨d, hd⟩
      step as ⟨v', hv'⟩
      refine ⟨_, rfl, rfl, hcl.len, ?_, ?_⟩
      · rw [hv', polysOf, List.range_succ, List.map_append, List.map_append]
        refine h2.push ?_
        have := congrFun (lanes_through (κ := 1) fun a => (L a).getD c.val 0) 0
        simp only [toLanes, LinearMap.pi_apply, GyreHelped.Engine.evalAt, Polynomial.leval_apply, throughLanes, LinearMap.sum_apply,
          LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul] at this
        rw [← this, show lanePt (0 : Fin 1) = 0 by simp [lanePt]] at hd
        exact hd
      · rw [hf, h4, Nat.forall_lt_succ_right]
    · rintro it it' ⟨g, v, cl, fit⟩ e ⟨h0, h1, h2, h4⟩
      simp only [keygen.Party.interpolate_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h2, h4⟩
  unfold keygen.Party.interpolate
  step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 x.committee.helpers rfl as ⟨col, _, lc⟩
  step with loop _ col (with_capacity_val _) (lc.trans sz.2.2.1) as ⟨v, fit, h1, h2⟩
  split
  · rw [if_pos (h2.1 ‹_›)]; exact (spec_ok _).2 h1
  · rw [if_neg fun c => ‹¬ _› (h2.2 c)]; exact (spec_ok _).2 rfl

theorem unseal_read {b} (r : wire.Reader) (m n : Usize) (vs ts) (h : At r b) (hM : m.val ≤ 128) (hn : n.val < 2 ^ 32)
    (hv : vs.val = []) (ht : ts.val = []) : keygen.Party.unseal_loop0 ⟨0#usize, m⟩ n r vs ts true ⦃ s i vs' ts' ok' =>
      (ok' = true → ∃ (xs : List _) (rest : Bytes), xs.length = m.val ∧ Due (fun _ => n.val) xs ∧ Rows vs'.val (xs.map (·.1)) ∧
        Strings ts'.val (xs.map (·.2)) ∧ b = xs.flatMap part ++ rest ∧ At ⟨s, i⟩ rest) ∧
      (ok' = false → ∀ (ys : List _) rest, ys.length = m.val → Due (fun _ => n.val) ys → b ≠ ys.flatMap part ++ rest) ⦄ := by
  have := Wide.max
  unfold keygen.Party.unseal_loop0
  refine index_loop _ (fun k (s : wire.Reader × alloc.vec.Vec (alloc.vec.Vec U32) × alloc.vec.Vec (Array U8 32#usize) × Bool) =>
      Inside s.1 ∧ s.2.1.val.length ≤ k ∧ s.2.2.1.val.length ≤ k ∧
      (s.2.2.2 = true → ∃ (xs : List _) (rest : Bytes), xs.length = k ∧ Due (fun _ => n.val) xs ∧ Rows s.2.1.val (xs.map (·.1)) ∧
        Strings s.2.2.1.val (xs.map (·.2)) ∧ b = xs.flatMap part ++ rest ∧ At s.1 rest) ∧
      (s.2.2.2 = false → ∀ (ys : List _) rest, ys.length = m.val → Due (fun _ => n.val) ys → b ≠ ys.flatMap part ++ rest)) _ _ _ _ (by simp)
    ⟨inside_of h, by simp [hv], by simp [ht], fun _ => ⟨[], b, rfl, fun i hi => by simp at hi, by rw [hv]; exact List.Forall₂.nil,
      by rw [ht]; rfl, rfl, h⟩, by simp⟩ ?_ ?_
  · rintro j it it' ⟨r1, v1, t1, k1⟩ hj e ⟨hi, hl, hl', hT, hF⟩
    simp only [keygen.Party.unseal_loop0.body, e, bind_tc_ok] at *
    cases k1 with
    | false =>
      step with values_inside r1 n hi hn as ⟨z, r2, hx⟩
      step with short_inside r2 hx as ⟨u, r4, hu⟩
      cases z <;> cases u <;> simp only
      · step as ⟨v2, h2⟩
        step as ⟨t2, h3⟩
        exact ⟨_, rfl, hu, by simp [h2]; omega, by simp [h3]; omega, by simp, fun _ => hF rfl⟩
      all_goals exact (spec_ok _).2 ⟨_, rfl, hu, by simp; omega, by simp; omega, by simp, fun _ => hF rfl⟩
    | true =>
      obtain ⟨xs, rest, e1, e2, e3, e4, rfl, e6⟩ := hT rfl
      have cut (ys : List (List Fq × Bytes)) rest' (g1 : ys.length = m.val) (g2 : Due (fun _ => n.val) ys)
          (g3 : xs.flatMap part ++ rest = ys.flatMap part ++ rest') : ∃ (y : List Fq × Bytes) (tail : Bytes), y.1.length = n.val ∧
            y.2.length = 32 ∧ rest = wire y.1 ++ (y.2 ++ tail) := by
        obtain ⟨-, z⟩ := flat_inj part _ part_inj xs ys _ _ (e2.small fun _ _ => hn) (g2.small fun _ _ => hn) (by omega) g3
        rw [List.drop_eq_getElem_cons (by omega), List.flatMap_cons, part, List.append_assoc, List.append_assoc] at z
        exact ⟨_, _, (g2 xs.length (by omega)).1, (g2 xs.length (by omega)).2, z⟩
      step with spec_pair (values_spec r1 n e6 hn) (values_inside r1 n hi hn) as ⟨z, r2, hx, hi2⟩
      cases z with
      | Err _ =>
        step with short_inside r2 hi2 as ⟨u, r4, hu⟩
        refine ⟨_, rfl, hu, by simp; omega, by simp; omega, by simp, fun _ ys rest' g1 g2 g3 => ?_⟩
        obtain ⟨y, tail, y1, -, y3⟩ := cut ys rest' g1 g2 g3
        exact hx.2 _ _ y1 y3
      | Ok v =>
        obtain ⟨y, rest2, f1, f2, rfl, f4⟩ := hx
        step with spec_pair (short_spec r2 f4) (short_inside r2 hi2) as ⟨u, r4, hx, hi4⟩
        cases u with
        | Err _ =>
          refine (spec_ok _).2 ⟨_, rfl, hi4, by simp; omega, by simp; omega, by simp, fun _ ys rest' g1 g2 g3 => ?_⟩
          obtain ⟨y', tail, y1, y2, y3⟩ := cut ys rest' g1 g2 g3
          exact hx.2 _ tail y2 (wire_append_inj (by rw [GyreHelped.Small]; omega) (by rw [GyreHelped.Small]; omega) y3).2
        | Ok d =>
          obtain ⟨t, rest3, d1, d2, rfl, d4⟩ := hx
          simp only
          step as ⟨v2, h2⟩
          step as ⟨t2, h3⟩
          refine ⟨_, rfl, hi4, by simp [h2]; omega, by simp [h3]; omega, fun _ => ⟨xs ++ [(y, t)], rest3, by simp [e1], ?_,
            by rw [h2, List.map_append]; exact e3.snoc f1, by rw [h3]; simp only [Strings, List.map_append] at *; rw [e4]; simp [d1],
            by simp [part], d4⟩, by simp⟩
          intro i hi
          by_cases c' : i < xs.length
          · rw [List.getElem_append_left c']; exact e2 i c'
          · obtain rfl : i = xs.length := by simp at hi; omega
            rw [List.getElem_concat_length rfl]
            exact ⟨f2, d2⟩
  · rintro it it' ⟨r1, v1, t1, k1⟩ e ⟨hi, hl, hl', hT, hF⟩
    simp only [keygen.Party.unseal_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hT, hF⟩
theorem macs_read {b} (r : wire.Reader) (m : Usize) (h : At r b) (hM : m.val ≤ 128) : keygen.read_macs r m ⦃ z r' => match z with
    | .Ok v => 32 * m.val ≤ b.length ∧ Strings v.val ((List.range m.val).map fun a => (b.drop (32 * a)).take 32) ∧ At r' (b.drop (32 * m.val))
    | .Err e => e = .Malformed ∧ b.length < 32 * m.val ⦄ := by
  have := Wide.max
  have loop (o : alloc.vec.Vec _) (ho : o.val = []) : keygen.read_macs_loop ⟨0#usize, m⟩ r o true ⦃ s i v ok' =>
      (ok' = true → 32 * m.val ≤ b.length ∧ Strings v.val ((List.range m.val).map fun a => (b.drop (32 * a)).take 32) ∧
        At ⟨s, i⟩ (b.drop (32 * m.val))) ∧ (ok' = false → b.length < 32 * m.val) ⦄ := by
    unfold keygen.read_macs_loop
    refine index_loop _ (fun k (s : wire.Reader × alloc.vec.Vec (Array U8 32#usize) × Bool) => Inside s.1 ∧ s.2.1.val.length ≤ k ∧
      (s.2.2 = true → 32 * k ≤ b.length ∧ Strings s.2.1.val ((List.range k).map fun a => (b.drop (32 * a)).take 32) ∧
        At s.1 (b.drop (32 * k))) ∧ (s.2.2 = false → b.length < 32 * m.val)) _ _ _ _ (by simp)
      ⟨inside_of h, by simp [ho], fun _ => ⟨by simp, by rw [ho]; rfl, h⟩, by simp⟩ ?_ ?_
    · rintro j it it' ⟨r1, v1, k1⟩ hj e ⟨hi, hl, hT, hF⟩
      simp only [keygen.read_macs_loop.body, e, bind_tc_ok] at *
      cases k1 with
      | false =>
        step with short_inside r1 hi as ⟨u, r2, hu⟩
        cases u <;> simp only
        · step as ⟨v2, h2⟩
          exact ⟨_, rfl, hu, by simp [h2]; omega, by simp, fun _ => hF rfl⟩
        · exact (spec_ok _).2 ⟨_, rfl, hu, by simp; omega, by simp, fun _ => hF rfl⟩
      | true =>
        obtain ⟨g1, g2, g3⟩ := hT rfl
        step with spec_pair (short_spec r1 g3) (short_inside r1 hi) as ⟨u, r2, hx, hu⟩
        cases u with
        | Err _ =>
          refine (spec_ok _).2 ⟨_, rfl, hu, by simp; omega, by simp, fun _ => ?_⟩
          by_contra c
          exact hx.2 ((b.drop (32 * j.val)).take 32) _ (by simp; omega) (List.take_append_drop 32 _).symm
        | Ok d =>
          obtain ⟨t, rest, d1, d2, d3, d4⟩ := hx
          have l3 := congrArg List.length d3
          simp only [List.length_drop, List.length_append, id, d2] at l3
          simp only
          step as ⟨v2, h2⟩
          refine ⟨_, rfl, hu, by simp [h2]; omega, fun _ => ⟨by omega, ?_, ?_⟩, by simp⟩
          · rw [Strings, h2, List.map_append, g2, List.range_succ, List.map_append]
            simp only [List.map_cons, List.map_nil, d1, d3, id, List.take_left' d2]
          · rw [Nat.mul_succ, ← List.drop_drop, d3, show id t = t from rfl, List.drop_left' d2]
            exact d4
    · rintro it it' ⟨r1, v1, k1⟩ e ⟨hi, hl, hT, hF⟩
      simp only [keygen.read_macs_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hT, hF⟩
  unfold keygen.read_macs
  step with loop _ (with_capacity_val _) as ⟨s, i, v, k, hT, hF⟩
  cases k
  · exact (spec_ok _).2 ⟨rfl, hF rfl⟩
  · exact (spec_ok _).2 (hT rfl)
variable (hX : Draws X O)
include hX
/-- The MAC that helper a owes this party. -/
theorem owed_mac {l : links.Links} (hs : Unmoved O w x) (hl : Strings l.lasting.val ((List.range w.c.parties).map y.lasting)) (a : Usize)
    (ha : a.val < w.c.parties) (ne : a.val ≠ w.me) (stage : U32) (d : Array U8 64#usize) (body : Slice U8) (hb : Small body.val) :
    keygen.seal_mac l.lasting.val[a.val]! x.run (a, x.me) stage d body ⦃ r =>
      bytes r.val = y.mac O w a.val w.me stage.val (bytes d.val) (bytes body.val) ⦄ := by
  have bd := w.bounds
  have := hs.me
  refine spec_mono (seal_mac_spec hX _ _ a x.me stage d body (by omega) (by omega) hb) fun r h => ?_
  rw [h, cells_get hl ha, hs.run, hs.me, Party.mac, if_neg ne]
theorem echoed_spec (j : Fin w.c.M) (b : Slice U8) (hs : Unmoved O w x) (hj : j.val = w.me) (hl : Lasts w y x)
    (hk : bytes x.kid.val = ofFn y.kid) {p} (ep : x.public = some p) (hp : IsPublic p (y.setting w)) (hb : Small b.val) : x.echoed b ⦃ r x' => x' = x ∧ r =
      if b.val.length ≠ 32 * w.c.M then .Err .Malformed
      else if ∀ a : Fin w.c.M, a ≠ j → ((bytes b.val).drop (32 * a)).take 32 = y.mac O w a w.me 2 (ofFn y.kid) (keyImage y.rho y.t) then .Ok ()
      else .Err .Echo ⦄ := by
  obtain ⟨l, el, hl⟩ := hl
  have bd := w.bounds
  have sz := hs.sizes
  have me := hs.me
  have ll := cells_len hl
  obtain ⟨_, ei, im, rfl, hi⟩ := WP.spec_imp_exists (party_image (y := y) ep hp)
  unfold keygen.Party.echoed
  step as ⟨r, hr⟩
  step with macs_read r x.committee.helpers hr (by omega) as ⟨z, r1, hz⟩
  cases z with
  | Err e =>
    simp only [branch_Err, bind_tc_ok, residual_Err, bytes_length] at hz ⊢
    exact (spec_ok _).2 ⟨rfl, by rw [if_pos (by omega), hz.1]⟩
  | Ok v =>
  obtain ⟨g1, g2, g3⟩ := hz
  rw [bytes_length] at g1
  simp only [branch_Ok, bind_tc_ok]
  step with end_spec _ g3 as ⟨e, he⟩
  simp only [List.drop_eq_nil_iff, bytes_length] at he
  split_ifs at he with c
  swap
  · simp only [he, branch_Err, bind_tc_ok, residual_Err]
    exact (spec_ok _).2 ⟨rfl, by rw [if_pos (by omega)]⟩
  simp only [he, ei, branch_Ok, bind_tc_ok, links_eq el]
  rw [if_neg (by omega)]
  have vl := cells_len g2
  have loop : keygen.Party.echoed_loop ⟨0#usize, x.committee.helpers⟩ x.me x.run x.kid v im l true ⦃ z => z = true ↔
      ∀ a : Fin w.c.M, a ≠ j → ((bytes b.val).drop (32 * a)).take 32 = y.mac O w a w.me 2 (ofFn y.kid) (keyImage y.rho y.t) ⦄ := by
    unfold keygen.Party.echoed_loop
    refine spec_mono (all_loop _ (fun a => a ≠ w.me → ((bytes b.val).drop (32 * a)).take 32 = y.mac O w a w.me 2 (ofFn y.kid) (keyImage y.rho y.t))
      _ _ _ (by simp) ?_ ?_) ?_
    · intro a it it' z _ ha e
      simp only [keygen.Party.echoed_loop.body, e, bind_tc_ok, Std.lift, alloc.vec.Vec.index_slice_index, Std.uncurry_apply_pair]
      by_cases ne : a.val = w.me
      swap
      · rw [if_pos (by simp; scalar_tac)]
        step with vec_get l.lasting a (by omega) as ⟨k, hk'⟩
        subst hk'
        step with owed_mac (y := y) hX hs hl a (by omega) ne _ x.kid im.deref
          (by rw [GyreHelped.Small, deref_val, ← bytes_length, hi, keyImage_length]; decide) as ⟨u, hu⟩
        rw [hk, show keygen.KID_STAGE.val = 2 by simp [keygen.KID_STAGE], deref_val, hi] at hu
        split
        · step with vec_get v a (by omega) as ⟨d, hd⟩
          step with same_spec d.to_slice u.to_slice as ⟨s, hs'⟩
          rw [to_slice_val, to_slice_val, ← bytes_inj, hd, cells_get g2 ha, hu] at hs'
          exact ⟨_, rfl, by simp [hs', ne, *]⟩
        · exact (spec_ok _).2 ⟨_, rfl, by simp [*]⟩
      · rw [if_neg (by simp; scalar_tac)]
        exact (spec_ok _).2 ⟨_, rfl, by simp [ne]⟩
    · intro it it' o e
      simp [keygen.Party.echoed_loop.body, e]
    · intro z hz
      rw [hz]
      exact ⟨fun h a ne => h.2 a (by simp) (by have := a.2; omega) fun c => ne (Fin.ext (c.trans hj.symm)),
        fun h => ⟨rfl, fun a _ ha ne => h ⟨a, by omega⟩ fun c => ne ((congrArg Fin.val c).trans hj)⟩⟩
  step with loop as ⟨z, hz⟩
  split
  · exact (spec_ok _).2 ⟨rfl, by rw [if_pos (hz.1 ‹_›)]⟩
  · exact (spec_ok _).2 ⟨rfl, by rw [if_neg fun c => ‹¬ _› (hz.2 c)]⟩
theorem unseal_spec {own} (j : Fin w.c.M) (b : Slice U8) (stage : U32) (n : Usize) (hs : Unmoved O w x) (hj : j.val = w.me) (hl : Lasts w y x)
    (hd : bytes x.dg.val = y.dg) (ho : Holds x.sealed.val own) (hn : n.val = own.length) (hn' : n.val ≤ 2000) (hb : Small b.val) :
    x.unseal b stage n ⦃ r x' => Gives (fun a z => Rows a.val (ofFn z.1) ∧ (∀ i, (z.1 i).length = n.val) ∧
      ∃ d, x' = { x with dg := d } ∧ bytes d.val = z.2.dg) r (y.unsealed O w j stage.val own (bytes b.val)) ⦄ := by
  have := Wide.max
  obtain ⟨l, el, hl⟩ := hl
  have bd := w.bounds
  have sz := hs.sizes
  have me := hs.me
  have ll := cells_len hl
  unfold keygen.Party.unseal Party.unsealed
  rw [← hn]
  step as ⟨r, hr⟩
  step with unseal_read r x.committee.helpers n _ _ hr (by omega) (by omega) (with_capacity_val _) (with_capacity_val _) as ⟨s, i, vs, ts, k, hT, hF⟩
  cases k with
  | false =>
    rw [readDelivery, read_none fun z e => hF rfl (ofFn fun a => (z.1.1 a, z.1.2 a)) [] (by simp; omega)
      (fun i hi => by simpa using z.2 ⟨i, by simpa using hi⟩) (by rw [← e, routed_eq, List.append_nil])]
    exact (spec_ok _).2 rfl
  | true =>
  obtain ⟨xs, rest, e1, e2, e3, e4, e5, e6⟩ := hT rfl
  have e0 := ofFn_getD xs ([], []) (e1.trans sz.2.2.1)
  have len (a : Fin w.c.M) : ((xs.getD a ([], [])).1).length = n.val ∧ ((xs.getD a ([], [])).2).length = 32 := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact e2 a (by omega)
  have rd := read_flat part _ part_inj (fun z : {x : (Fin w.c.M → List Fq) × (Fin w.c.M → Bytes) //
      ∀ a, (x.1 a).length = (fun _ => n.val) a ∧ (x.2 a).length = 32} => routed z.1.1 z.1.2) (fun z a => (z.1.1 a, z.1.2 a)) []
    (fun z => routed_eq _ _) (fun u v e => Subtype.ext (Prod.ext (funext fun a => congrArg Prod.fst (congrFun e a))
      (funext fun a => congrArg Prod.snd (congrFun e a)))) (fun z a => ⟨lt_of_eq_of_lt (z.2 a).1 (show n.val < _ by omega), (z.2 a).2⟩)
    ⟨(fun a => (xs.getD a ([], [])).1, fun a => (xs.getD a ([], [])).2), len⟩ rest
  simp only [Prod.mk.eta, e0, List.nil_append] at rd
  rw [← e0, List.map_ofFn] at e3 e4
  simp only [if_true]
  step with end_spec _ e6 as ⟨e, he⟩
  rw [readDelivery, e5, rd, he]
  split_ifs with c
  swap
  · simp only [branch_Err, bind_tc_ok, residual_Err]
    exact (spec_ok _).2 rfl
  obtain ⟨L, eL⟩ : ∃ L : Fin w.c.M → List Fq, L = fun a => (xs.getD a.val ([], [])).1 := ⟨_, rfl⟩
  obtain ⟨τ, eτ⟩ : ∃ τ : Fin w.c.M → Bytes, τ = fun a => (xs.getD a.val ([], [])).2 := ⟨_, rfl⟩
  replace e3 : Rows vs.val (ofFn L) := eL ▸ e3
  replace e4 : Strings ts.val (ofFn τ) := eτ ▸ e4
  have lL (a) : (L a).length = n.val := eL ▸ (len a).1
  simp only [branch_Ok, bind_tc_ok, links_eq el, Option.map_some, ← eL, ← eτ]
  have vl : vs.val.length = w.c.M := by simpa using e3.length
  step as ⟨i1, h1⟩
  have : i1.val * x.committee.helpers.val ≤ 6000 * 128 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i2, h2⟩
  obtain ⟨good, hg⟩ : ∃ good : Fin w.c.M → Prop, ∀ a, good a =
    if a = j then L j = own else τ a = y.mac O w a w.me stage.val y.dg (three (L a)) := ⟨_, fun _ => rfl⟩
  have loop (o : alloc.vec.Vec U8) (h0 : o.val = []) : keygen.Party.unseal_loop1 ⟨0#usize, x.committee.helpers⟩ x.me x.run x.dg x.sealed stage
      vs ts l true o ⦃ z all => (z = true ↔ ∀ a, good a) ∧ bytes all.val = (ofFn L).flatMap three ∧ Small all.val ⦄ := by
    unfold keygen.Party.unseal_loop1
    refine index_loop _ (fun k (s : links.Links × Bool × alloc.vec.Vec U8) => s.1 = l ∧ (s.2.1 = true ↔ ∀ a : Fin w.c.M, a.val < k → good a) ∧
      bytes s.2.2.val = ((ofFn L).take k).flatMap three ∧ s.2.2.val.length ≤ k * 6000) _ _ _ _ (by simp) ⟨rfl, by simp, by simp [h0], by simp [h0]⟩ ?_ ?_
    · rintro a it it' ⟨l', z, all⟩ ha e ⟨f0, f1, f2, f3⟩
      obtain rfl : l = l' := f0.symm
      have ha' : a.val < w.c.M := by omega
      have hv := e3.ofFn_get ⟨a.val, ha'⟩
      simp only [keygen.Party.unseal_loop1.body, e, bind_tc_ok, Std.lift, alloc.vec.Vec.index_slice_index, Std.uncurry_apply_pair]
      step with vec_get vs a (by omega) as ⟨v, ev⟩
      have hv1 : Holds v.deref.val (L ⟨a.val, ha'⟩) := by rw [deref_val, ev]; exact hv
      have hv2 : Small (L ⟨a.val, ha'⟩) := by rw [GyreHelped.Small, lL]; omega
      refine WP.spec_bind (bytes_of_spec v.deref hv1 hv2) fun body eb => ?_
      have bl : body.val.length = 3 * n.val := by rw [← bytes_length, eb, three_length, lL]
      have test : (if a = x.me then do
            let b : Bool ← if z then do
              let v2 ← vs.index_usize a
              alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU32 v2 x.sealed
            else ok false
            ok (l, b, it')
          else do
            let a3 ← l.lasting.index_usize a
            let expected ← keygen.seal_mac a3 x.run (a, x.me) stage x.dg body.deref
            let b : Bool ← if z then do
              let a4 ← ts.index_usize a
              wire.same a4.to_slice expected.to_slice
            else ok false
            ok (l, b, it')) ⦃ l2 z2 it2 => l2 = l ∧ it2 = it' ∧ (z2 = true ↔ z = true ∧ good ⟨a.val, ha'⟩) ⦄ := by
        by_cases ne : a.val = w.me
        · have ej : (⟨a.val, ha'⟩ : Fin w.c.M) = j := Fin.ext (ne.trans hj.symm)
          rw [if_pos (show a = x.me by scalar_tac)]
          simp only [hg, ej, if_true]
          split
          · simp only [bind_assoc_eq]
            step with vec_get vs a (by omega) as ⟨v2, e2'⟩
            refine WP.spec_bind (vec_eq_holds v2 x.sealed (e2' ▸ hv) ho) fun u hu => (spec_ok _).2 ⟨rfl, rfl, ?_⟩
            rw [hu, ej]; simp [*]
          · simp [*]
        · rw [if_neg (show ¬ a = x.me by scalar_tac)]
          have nj : (⟨a.val, ha'⟩ : Fin w.c.M) ≠ j := fun c => ne ((congrArg Fin.val c).trans hj)
          simp only [hg, if_neg nj]
          step with vec_get l.lasting a (by omega) as ⟨k, hk⟩
          subst hk
          step with owed_mac (y := y) hX hs hl a (by omega) ne stage x.dg body.deref (by rw [deref_val, GyreHelped.Small]; omega) as ⟨u, hu⟩
          rw [hd, deref_val, eb] at hu
          split
          · obtain ⟨c1, c2⟩ := strings_get e4 ⟨a.val, ha'⟩
            simp only [bind_assoc_eq]
            step with vec_get ts a c1 as ⟨d, ed⟩
            step with same_spec d.to_slice u.to_slice as ⟨s', hs'⟩
            rw [to_slice_val, to_slice_val, ← bytes_inj, ed, c2, hu] at hs'
            simp [hs', *]
          · simp [*]
      refine WP.spec_bind test ?_
      rintro ⟨l2, z2, it2⟩ ⟨t1, t2, t3⟩
      subst t1 t2
      simp only [Std.uncurry_apply_pair]
      clear test
      step with extend_spec' core.clone.CloneU8 (fun _ => rfl) all body.deref (by rw [deref_val]; dsimp only at f3; omega) as ⟨all', ea⟩
      refine ⟨_, rfl, rfl, ?_, ?_, by dsimp only at f3; simp [ea, bl]; omega⟩
      · rw [t3, f1]
        exact ⟨fun h b hb => if c : b.val < a.val then h.1 b c else (show b = ⟨a.val, ha'⟩ from Fin.ext (by simp only; omega)) ▸ h.2,
          fun h => ⟨fun b hb => h b (by omega), h _ (by simp)⟩⟩
      · rw [ea, bytes_append, f2, deref_val, eb, List.take_succ_eq_append_getElem (by simpa using ha'), List.flatMap_append]
        simp
    · rintro it it' ⟨l', z, all⟩ e ⟨f0, f1, f2, f3⟩
      simp only [keygen.Party.unseal_loop1.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, f1.trans ⟨fun h a => h a (by have := a.2; omega), fun h a _ => h a⟩, ?_, ?_⟩
      · rwa [List.take_of_length_le (by simp; omega)] at f2
      · unfold GyreHelped.Small; dsimp only at f3 ⊢; omega
  step with loop _ (with_capacity_val _) as ⟨z, all, g1, g2, g3⟩
  have iff : (∀ a, good a) ↔ L j = own ∧ ∀ a, a ≠ j → τ a = y.mac O w a w.me stage.val y.dg (three (L a)) :=
    ⟨fun h => ⟨by simpa [hg] using h j, fun a ne => by simpa [hg, ne] using h a⟩,
      fun h a => by rw [hg]; split_ifs with c; exacts [h.1, h.2 a c]⟩
  split
  · rw [if_pos (iff.1 (g1.1 ‹_›))]
    step with party_absorb (y := y) hX x all.deref (by rwa [deref_val]) hd as ⟨d, x', k1, k2⟩
    exact ⟨e3, lL, d, k1, by rw [k2, deref_val, g2]⟩
  · rw [if_neg fun c => ‹¬ _› (g1.2 (iff.2 c))]
    exact (spec_ok _).2 rfl
end Refine.GyreHelpedBatch

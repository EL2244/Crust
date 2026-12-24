import Refine.RimeWider.Proof.Keygen.Split
import Refine.RimeWider.Proof.Keygen.Second.Tools
/-! # Pair keys, and the body of round 2 -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (vec_index slice_index vec_range slice_range)
open Early

variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ)
include hX
/-- The key of the pair of the party and j. -/
theorem Early.pair_with_spec {y : keygen.KeyGen} {w : Run} (h : Core φ y w 1) (hf : bytes y.first.val = w.view φ 1) (j : U16)
    (hj : j.val ∈ w.d.ρ.parties) (body : Slice U8) (hb : bytes body.val = w.body φ 1 j.val)
    (hl : body.val.length = 64 + 1568 * (w.d.ρ.N - 1)) :
    keygen.KeyGen.pair_with y j body ⦃ k => j.val ≠ w.i → bytes k.val = (w.second φ).1.pair j.val ⦄ := by
  have ⟨ei, hi⟩ := h.party
  have ⟨a1, a2⟩ := mem_parties.1 hi
  have ⟨b1, b2⟩ := mem_parties.1 hj
  have hN := (tame h.setup.row.listed).sizes
  have big := usize_big
  unfold keygen.KeyGen.pair_with
  by_cases c : j = y.i
  · rw [if_pos c]
    exact spec_mono (wiped_new_spec _ _) fun _ _ c' => absurd (by rw [c, ei]) c'
  have ne : j.val ≠ w.i := fun e => c (UScalar.eq_of_val_eq (by rw [e, ei]))
  rw [if_neg c, KEM_val]
  have lt (a b : U16) : a < b ↔ a.val < b.val := Iff.rfl
  have down (a b : U16) (ha : 1 ≤ a.val) : (if a < b then ok a else a - 1#u16 : Result U16)
      ⦃ z => z.val = if a.val < b.val then a.val else a.val - 1 ⦄ := by
    split_ifs with c1 c2 c2
    · exact (spec_ok _).2 rfl
    · exact absurd c1 c2
    · exact absurd c2 c1
    · exact spec_mono (U16.sub_spec (by simpa using ha)) fun z hz => by simpa using hz.1
  refine spec_bind (down y.i j (by omega)) fun i1 e1 => ?_
  refine less_one i1 (by rw [e1]; split_ifs <;> omega) fun place ep => ?_
  have ep' : place.val = (w.d.ρ.parties.erase j.val).idxOf w.i := by rw [idxOf_others hi hj ne.symm, ep, e1, ei]
  have pl : place.val + 1 ≤ w.d.ρ.N - 1 := by rw [ep, e1]; split_ifs <;> omega
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  refine spec_bind (slice_range body i3 i6 (by omega) (by omega)) fun s es => ?_
  have sl : i6.val - i3.val = 1568 := by omega
  rw [sl] at es
  refine spec_bind (hX.dec y.kem s (by rw [Slice.length, es, List.length_take, List.length_drop]; omega)) fun got eg => ?_
  rw [es, bytes_part, hb, h.kem, show i3.val = 64 + 1568 * (w.d.ρ.parties.erase j.val).idxOf w.i by omega] at eg
  refine spec_bind (down j y.i b1) fun j1 f1 => ?_
  refine less_one j1 (by rw [f1]; split_ifs <;> omega) fun mine em => ?_
  have em' : mine.val = w.others.idxOf j.val := by rw [Run.others, idxOf_others hj hi ne, em, f1, ei]
  have ⟨m1, m2⟩ := map_idxOf (h.sent rfl) (mem_others.2 ⟨hj, ne⟩)
  rw [← em'] at m1 m2
  split_ifs with c1
  · have c1' : w.i < j.val := ei ▸ c1
    refine spec_bind (vec_index y.sent mine m1) fun k ek => spec_mono (hX.pair _ _ _ _ _ _) fun r er _ => ?_
    rw [er, ek, m2, eg, h.setup.did, hf, ei]
    simp only [Run.second, if_pos c1', min_eq_left c1'.le, max_eq_right c1'.le]
    rfl
  · have c1' : ¬ w.i < j.val := fun k => c1 (by rw [lt, ei]; exact k)
    refine spec_bind (vec_index y.sent mine m1) fun k ek => spec_mono (hX.pair _ _ _ _ _ _) fun r er _ => ?_
    rw [er, ek, m2, eg, h.setup.did, hf, ei]
    simp only [Run.second, if_neg c1', min_eq_right (not_lt.1 c1'), max_eq_left (not_lt.1 c1')]
    rfl

/-- The seeds that the party deals to l, each under the key of the pair. -/
theorem Early.seal_for_spec {y : keygen.KeyGen} {u : Run} (h : Core φ y u 2) (l : U16) (hl : l.val ∈ u.d.ρ.parties)
    (body : alloc.vec.Vec U8) (hb : body.val.length + 32 * (u.d.ρ.dealt φ u.i l.val).length < 2 ^ 31) :
    keygen.KeyGen.seal_for y l body ⦃ b => b.val.length = body.val.length + 32 * (u.d.ρ.dealt φ u.i l.val).length ∧
      bytes b.val = bytes body.val ++ (u.d.ρ.dealt φ u.i l.val).flatMap fun m => u.sealed φ l.val m (u.seeds m) ⦄ := by
  have ⟨ei, hi⟩ := h.party
  have ⟨a1, a2⟩ := mem_parties.1 hi
  have ⟨b1, b2⟩ := mem_parties.1 hl
  have few := held_few (φ := φ) h.setup.row.listed u.i
  have big := usize_big
  unfold keygen.KeyGen.seal_for
  refine spec_bind (setup_deal_spec h.setup y.i l) fun places ep => ?_
  rw [ei] at ep
  generalize hD : u.d.ρ.dealt φ u.i l.val = D at ep hb ⊢
  have pl : places.val.length = D.length := by rw [← ep, nats_length]
  unfold keygen.KeyGen.seal_for_loop
  refine index_loop _ (fun a (z : alloc.vec.Vec U8 × alloc.vec.Vec U8) => z.1 = y.seeds ∧ z.2.val.length = body.val.length + 32 * a ∧
    bytes z.2.val = bytes body.val ++ (D.take a).flatMap fun m => u.sealed φ l.val m (u.seeds m)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro a it it' ⟨s, b⟩ ha e ⟨rfl, g1, g2⟩
    have ha : a.val < D.length := by simpa [pl] using ha
    have ⟨d1, d2, d3⟩ := mem_dealt.1 (hD ▸ List.getElem_mem ha : D[a.val] ∈ u.d.ρ.dealt φ u.i l.val)
    have ⟨p1, p2, p3, p4⟩ := place_at h.setup hi d3.held
    have ea := nats_get ep ha
    simp only [keygen.KeyGen.seal_for_loop.body, e, bind_tc_ok]
    refine less_one y.i (by omega) fun i2 e2 => ?_
    rw [ei] at e2
    refine spec_bind (vec_index _ i2 (by omega)) fun v1 ev => spec_bind (vec_index _ a (by omega)) fun i3 e3 => ?_
    rw [← e3] at ea
    refine spec_bind (vec_index _ i3 (by rw [ev, e2, ea]; exact p2)) fun i4 e4 => ?_
    rw [ev, e2, ea] at e4
    refine cast_then i4 fun m em => ?_
    replace em : m.val = (u.held φ).idxOf D[a.val] := by rw [em, e4, p3]; rfl
    refine less_one l b1 fun i6 e6 => ?_
    have ⟨q1, q2⟩ := h.pairs le_rfl
    refine spec_bind (vec_index _ i6 (by omega)) fun k ek => spec_bind (vec_index _ a (by omega)) fun i7 e7 => ?_
    refine spec_bind (hX.sealing k i7) fun pad epad => ?_
    rw [ek, e6, q2 l.val (mem_others.2 ⟨hl, d2⟩), e7, ← e3, ea] at epad
    have p4' : m.val < (u.held φ).length := em ▸ p4
    have few' : (u.held φ).length ≤ 735471 := few
    rw [array_full_mut, bind_tc_ok]
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    have sl := h.seeds.1
    refine spec_bind (vec_range _ i8 i10 (by omega) (by omega)) fun s2 es => ?_
    rw [show i10.val - i8.val = 32 by omega] at es
    have l2 : s2.val.length = 32 := by rw [es, List.length_take, List.length_drop]; omega
    refine spec_bind (xor_spec _ s2 (by simp [l2])) fun s3 ⟨x1, x2⟩ => ?_
    have l3 : s3.val.length = 32 := by simpa using x1
    rw [array_full, bind_tc_ok]
    have v3 : (pad.from_slice s3).to_slice.val = s3.val := by rw [to_slice_val, from_slice_val _ _ (by simpa using l3)]
    refine spec_bind (extend_spec b _ (by rw [v3]; dsimp only at g1; omega)) fun b' eb => (spec_ok _).2 ⟨_, rfl, rfl, ?_, ?_⟩
    · dsimp only at g1 ⊢; rw [eb, v3, List.length_append]; omega
    · dsimp only at g2 ⊢
      rw [eb, v3, bytes_append, g2, x2, flatMap_take_succ _ _ ha, List.append_assoc, to_slice_val, epad, es, bytes_part, e8, em,
        h.seeds.2 _ d3.held (.inr d3)]
      rfl
  · rintro it it' ⟨s, b⟩ e ⟨-, g1, g2⟩
    simp only [keygen.KeyGen.seal_for_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [vec_len_val, pl] at g1 g2
    exact ⟨g1, by rw [g2, List.take_length]⟩

variable {x : keygen.KeyGen} {w : Run} (v : Values)
theorem pair_keys_spec (h : Ready φ x w 1 v.val) : keygen.KeyGen.pair_keys x v ⦃ b x' => Made φ x w 2 x' b (w.second φ) ⦄ := by
  have hc := h.core
  have ⟨ei, hi⟩ := hc.party
  have hN := (tame hc.setup.row.listed).sizes
  have en : x.s.row.n.val = w.d.ρ.N := hc.setup.row.sizes.2.2.1
  have vl := h.closed.length
  have long : ∀ b ∈ v.val, 64 ≤ b.val.length := fun b hb => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    have := (h.closed.get (j := k + 1) (mem_parties.2 ⟨by omega, by omega⟩)).2
    rw [Nat.add_sub_cancel, getElem!_pos v.val k hk] at this
    rw [this]; simp [Row.bodyLen]
  unfold keygen.KeyGen.pair_keys
  refine spec_bind (digests_of_spec v long) fun coins ec => spec_bind (tails_of_spec v long) fun cts et => ?_
  rw [h.closed.1, List.map_map] at ec et
  refine spec_bind (U16.add_spec (by scalar_tac)) fun n1 e1 => ?_
  have e1 : n1.val = w.d.ρ.N + 1 := by rw [e1, en]; rfl
  have hy : Core φ { x with first := x.view, coins := coins, cts_of := cts } w 1 :=
    ⟨hc.setup, hc.party, hc.run, hc.kem, hc.id, hc.held, hc.coin, hc.seeds, hc.sent, fun c => by omega, fun c => by omega,
      fun c => by omega, fun c => by omega, fun c => by omega, fun c => by omega⟩
  refine spec_bind (Pₘ := fun (p : alloc.vec.Vec (Array U8 32#usize)) => p.val.length = w.d.ρ.N ∧
    ∀ j ∈ w.others, bytes (p.val[j - 1]!).val = (w.second φ).1.pair j) ?_ fun pairs ⟨p1, p2⟩ => ?_
  · unfold keygen.KeyGen.pair_keys_loop0
    refine span_loop steps16 _ (fun k (p : alloc.vec.Vec (Array U8 32#usize)) => p.val.length = k - 1 ∧
      ∀ j ∈ w.others, j < k → bytes (p.val[j - 1]!).val = (w.second φ).1.pair j) _ _ _ _
      ⟨by simp, fun j hj c => by have := mem_parties.1 (mem_others.1 hj).1; simp at c; omega⟩ ?_ ?_
    · rintro j it it' p j1 j2 e ⟨g1, g2⟩
      have j1 : 1 ≤ j.val := j1
      have hj : j.val ∈ w.d.ρ.parties := mem_parties.2 ⟨j1, by omega⟩
      have ⟨c1, c2⟩ := h.closed.get hj
      simp only [keygen.KeyGen.pair_keys_loop0.body, e, bind_tc_ok]
      refine less_one j j1 fun a ea => spec_bind (slice_index v a (by omega)) fun b eb => ?_
      rw [ea] at eb
      refine spec_bind (pair_with_spec hX hy h.view j hj _ (by rw [deref_val, eb, c1]) (by rw [deref_val, eb, c2]; rfl)) fun k ek => ?_
      have big := usize_big
      refine spec_bind (alloc.vec.Vec.push_spec p k (by omega)) fun p' ep => (spec_ok _).2 (.inl ⟨_, rfl, ?_, fun l hl c => ?_⟩)
      · rw [ep, List.length_append, g1]; simp; omega
      · have ⟨l1, l2⟩ := mem_others.1 hl
        have := mem_parties.1 l1
        rw [ep]
        by_cases q : l = j.val
        · subst q
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), g1, Nat.sub_self]
          exact ek l2
        · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
          exact g2 l hl (by omega)
    · rintro it it' p e ⟨g1, g2⟩
      simp only [keygen.KeyGen.pair_keys_loop0.body, e, bind_tc_ok]
      rw [show max (1#u16).val n1.val = w.d.ρ.N + 1 by rw [e1]; simp] at g1 g2
      exact (spec_ok _).2 ⟨_, rfl, g1, fun j hj => g2 j hj (by have := mem_parties.1 (mem_others.1 hj).1; omega)⟩
  have hz : Core φ { x with first := x.view, pairs := pairs, coins := coins, cts_of := cts } (w.second φ).1 2 :=
    ⟨hc.setup, hc.party, hc.run, hc.kem, hc.id, hc.held, hc.coin, ⟨hc.seeds.1, fun m hm c => hc.seeds.2 m hm (c.imp (by omega) id)⟩,
      fun c => by omega, fun _ => ⟨p1, p2⟩, fun _ => h.view.trans (view_same (u := w) (u' := (w.second φ).1) rfl rfl 1).symm,
      fun _ => ⟨ec, et⟩, fun c => by omega, fun c => by omega, fun c => by omega⟩
  refine spec_bind (Lengths.body_len_spec hc.setup _ x.i (ei ▸ hi)) fun room _ => ?_
  refine spec_bind (U16.add_spec (by scalar_tac)) fun n2 e2 => ?_
  have e2 : n2.val = w.d.ρ.N + 1 := by rw [e2, en]; rfl
  have most : 32 * w.d.ρ.sent φ w.i (w.d.ρ.N + 1) + 4627 < 2 ^ 31 := bodyLen_lt hc.setup.row.listed 2 hi
  refine spec_bind (Pₘ := fun (b : alloc.vec.Vec U8) => b.val.length < 2 ^ 31 ∧ bytes b.val = (w.second φ).2) ?_
    fun b ⟨b1, b2⟩ => (spec_ok _).2 ⟨b2, b1, hz, rfl, rfl⟩
  unfold keygen.KeyGen.pair_keys_loop1
  refine span_loop steps16 _ (fun k (b : alloc.vec.Vec U8) => b.val.length = 32 * w.d.ρ.sent φ w.i k ∧ bytes b.val =
    (List.range' 1 (k - 1)).flatMap fun l => (w.d.ρ.dealt φ w.i l).flatMap fun m => (w.second φ).1.sealed φ l m (w.seeds m))
    _ _ _ _ ⟨rfl, rfl⟩ ?_ ?_
  · rintro l it it' b l1 l2 e ⟨g1, g2⟩
    have l1 : 1 ≤ l.val := l1
    have s1 := sent_succ (φ := φ) (ρ := w.d.ρ) w.i l1
    have s2 := sent_mono (φ := φ) (ρ := w.d.ρ) w.i (show l.val + 1 ≤ w.d.ρ.N + 1 by omega)
    simp only [keygen.KeyGen.pair_keys_loop1.body, e, bind_tc_ok]
    refine spec_bind (seal_for_spec hX hz l (mem_parties.2 ⟨l1, by show l.val ≤ w.d.ρ.N; omega⟩) b
      (by show _ + 32 * (w.d.ρ.dealt φ w.i l.val).length < _; omega)) fun b' ⟨r1, r2⟩ => (spec_ok _).2 (.inl ⟨_, rfl, ?_, ?_⟩)
    · rw [r1, g1, s1]; show _ + 32 * (w.d.ρ.dealt φ w.i l.val).length = _; omega
    · rw [r2, g2, show l.val + 1 - 1 = l.val - 1 + 1 by omega, List.range'_concat, List.flatMap_append, List.flatMap_singleton,
        show 1 + 1 * (l.val - 1) = l.val by omega]
      rfl
  · rintro it it' b e ⟨g1, g2⟩
    simp only [keygen.KeyGen.pair_keys_loop1.body, e, bind_tc_ok]
    rw [show max (1#u16).val n2.val = w.d.ρ.N + 1 by rw [e2]; simp] at g1 g2
    refine (spec_ok _).2 ⟨_, rfl, by omega, g2.trans (flatMap_erase _ (a := w.i) ?_ w.d.ρ.parties).symm⟩
    rw [List.eq_nil_iff_forall_not_mem.2 fun m hm => (mem_dealt.1 hm).2.1 rfl]; rfl
end Refine.RimeWider

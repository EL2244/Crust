import Refine.RimeWider.Proof.Keygen.Second.Tools
/-! # The seeds that one dealer sent -/
noncomputable section
namespace Refine.RimeWider.Early
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (vec_index slice_index vec_range slice_range vec_range_mut)

/-- A write of 32 entries at place k of a list of runs of 32. -/
theorem part_splice {α : Type} (l z : List α) (k k' : ℕ) (hz : z.length = 32) (hk : 32 * k + 32 ≤ l.length) :
    part (l.take (32 * k) ++ z ++ l.drop (32 * k + 32)) (32 * k') 32 = if k' = k then z else part l (32 * k') 32 := by
  have la : (l.take (32 * k)).length = 32 * k := by rw [List.length_take]; omega
  refine List.ext_getElem? fun j => ?_
  split_ifs with c
  · subst c
    simp only [part, List.getElem?_take, List.getElem?_drop, List.getElem?_append, List.length_append, la, hz]
    split_ifs <;> first | omega | (congr 1; omega) | (rw [List.getElem?_eq_none (by omega)])
  · simp only [part, List.getElem?_take, List.getElem?_drop, List.getElem?_append, List.length_append, la, hz]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
theorem dealt_nodup {φ : Fns} {ρ : Row} (i l : ℕ) : (ρ.dealt φ i l).Nodup := (held_nodup l).filter _

theorem unseal_spec [rime_wider.Ext] {φ : Fns} (hX : Computes φ) {x : keygen.KeyGen} {u : Run} (h : Core φ x u 2)
    (s : alloc.vec.Vec U8) (hs : s.val.length = 32 * (u.held φ).length) (j : U16) (hj : j.val ∈ u.others) (body : Slice U8)
    (hl : body.val.length = 32 * u.d.ρ.sent φ j.val (u.d.ρ.N + 1)) :
    keygen.KeyGen.unseal { x with seeds := s } j body ⦃ y => ∃ s' : alloc.vec.Vec U8, y = { x with seeds := s' } ∧
      s'.val.length = s.val.length ∧ ∀ m ∈ u.held φ, part (bytes s'.val) (32 * (u.held φ).idxOf m) 32 =
        if m ∈ u.d.ρ.dealt φ j.val u.i then u.sealed φ j.val m
          (part (bytes body.val) (32 * (u.d.ρ.sent φ j.val u.i + (u.d.ρ.dealt φ j.val u.i).idxOf m)) 32)
        else part (bytes s.val) (32 * (u.held φ).idxOf m) 32 ⦄ := by
  have ⟨ei, hi⟩ := h.party
  have ⟨a1, a2⟩ := mem_parties.1 hi
  have hj' := (mem_others.1 hj).1
  have ⟨b1, b2⟩ := mem_parties.1 hj'
  have few : (u.held φ).length ≤ 735471 := held_few (φ := φ) h.setup.row.listed u.i
  have big := usize_big
  have s1 := sent_succ (φ := φ) (ρ := u.d.ρ) j.val a1
  have s2 := sent_mono (φ := φ) (ρ := u.d.ρ) j.val (show u.i + 1 ≤ u.d.ρ.N + 1 by omega)
  have most : 32 * u.d.ρ.sent φ j.val (u.d.ρ.N + 1) + 4627 < 2 ^ 31 := bodyLen_lt h.setup.row.listed 2 hj'
  unfold keygen.KeyGen.unseal
  refine spec_bind (dealt_below_spec h.setup j x.i hj' (by omega)) fun n en => ?_
  rw [ei] at en
  step as ⟨a0, e0⟩
  refine spec_bind (setup_deal_spec h.setup j x.i) fun places ep => ?_
  rw [ei] at ep
  have nd := dealt_nodup (φ := φ) (ρ := u.d.ρ) j.val u.i
  generalize hD : u.d.ρ.dealt φ j.val u.i = D at ep s1 nd ⊢
  have pl : places.val.length = D.length := by rw [← ep, nats_length]
  refine spec_bind (Pₘ := fun (z : keygen.Setup × alloc.vec.Vec U8) => z.1 = x.s ∧ z.2.val.length = s.val.length ∧
    ∀ m ∈ u.held φ, part (bytes z.2.val) (32 * (u.held φ).idxOf m) 32 = if m ∈ D then u.sealed φ j.val m
      (part (bytes body.val) (32 * (u.d.ρ.sent φ j.val u.i + D.idxOf m)) 32) else part (bytes s.val) (32 * (u.held φ).idxOf m) 32) ?_
    fun ⟨_, s'⟩ ⟨r1, r2, r3⟩ => by cases r1; exact (spec_ok _).2 ⟨s', rfl, r2, r3⟩
  unfold keygen.KeyGen.unseal_loop
  refine index_loop _ (fun a (z : alloc.vec.Vec U8) => z.val.length = s.val.length ∧
    ∀ m ∈ u.held φ, part (bytes z.val) (32 * (u.held φ).idxOf m) 32 = if m ∈ D.take a then u.sealed φ j.val m
      (part (bytes body.val) (32 * (u.d.ρ.sent φ j.val u.i + D.idxOf m)) 32) else part (bytes s.val) (32 * (u.held φ).idxOf m) 32)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro a it it' z ha e ⟨g1, g2⟩
    have ha : a.val < D.length := by simpa [pl] using ha
    have d1 : D[a.val] ∈ u.held φ := (mem_dealt.1 (show D[a.val] ∈ u.d.ρ.dealt φ j.val u.i by rw [hD]; exact List.getElem_mem ha)).1
    have ⟨p1, p2, p3, p4⟩ := place_at h.setup hi d1
    have ea := nats_get ep ha
    simp only [keygen.KeyGen.unseal_loop.body, e, bind_tc_ok]
    refine less_one x.i (by omega) fun i2 e2 => ?_
    rw [ei] at e2
    refine spec_bind (vec_index _ i2 (by omega)) fun v1 ev => spec_bind (vec_index _ a (by omega)) fun i3 e3 => ?_
    rw [← e3] at ea
    refine spec_bind (vec_index _ i3 (by rw [ev, e2, ea]; exact p2)) fun i4 e4 => ?_
    rw [ev, e2, ea] at e4
    refine cast_then i4 fun m em => ?_
    replace em : m.val = (u.held φ).idxOf D[a.val] := by rw [em, e4, p3]; rfl
    refine less_one j b1 fun i6 e6 => ?_
    have ⟨q1, q2⟩ := h.pairs le_rfl
    refine spec_bind (vec_index _ i6 (by omega)) fun k ek => spec_bind (vec_index _ a (by omega)) fun i7 e7 => ?_
    refine spec_bind (hX.sealing k i7) fun pad epad => ?_
    rw [ek, e6, q2 j.val hj, e7, ← e3, ea] at epad
    have p4' : m.val < (u.held φ).length := em ▸ p4
    rw [array_full_mut, bind_tc_ok]
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    step as ⟨i11, e11⟩
    step as ⟨i12, e12⟩
    refine spec_bind (slice_range body i9 i12 (by omega) (by omega)) fun s2 es => ?_
    rw [show i12.val - i9.val = 32 by omega] at es
    have l2 : s2.val.length = 32 := by rw [es, List.length_take, List.length_drop]; omega
    refine spec_bind (xor_spec _ s2 (by simp [l2])) fun s3 ⟨x1, x2⟩ => ?_
    have l3 : s3.val.length = 32 := by simpa using x1
    step as ⟨i13, e13⟩
    step as ⟨i14, e14⟩
    step as ⟨i15, e15⟩
    refine spec_bind (vec_range_mut z i13 i15 (by omega) (by omega)) ?_
    rintro ⟨s4, back⟩ ⟨t1, t2⟩
    have l4 : s4.val.length = 32 := by rw [t1, List.length_take, List.length_drop]; omega
    simp only [array_full, bind_tc_ok]
    have v3 : (pad.from_slice s3).to_slice.val = s3.val := by rw [to_slice_val, from_slice_val _ _ (by simpa using l3)]
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s4 _ (by rw [Slice.length, Slice.length, v3, l3, l4])) fun s6 e6' => ?_
    have nz := t2 s6 (by rw [e6', v3]; omega)
    rw [e6', v3, e13, show i15.val = 32 * m.val + 32 by omega] at nz
    rw [← e6'] at nz
    refine (spec_ok _).2 ⟨_, rfl, ?_, fun m' hm' => ?_⟩
    · rw [nz, List.length_append, List.length_append, List.length_take, List.length_drop]; omega
    · rw [nz, bytes_append, bytes_append, bytes_take, bytes_drop,
        part_splice _ _ _ _ (by rw [bytes_length, l3]) (by rw [bytes_length]; omega), List.take_succ_eq_append_getElem ha]
      by_cases c : m' = D[a.val]
      · rw [if_pos (by rw [em, c]), if_pos (List.mem_append_right _ (List.mem_singleton.2 c)), x2, to_slice_val, epad, es, bytes_part, c, nd.idxOf_getElem _ ha,
          show i9.val = 32 * (u.d.ρ.sent φ j.val u.i + a.val) by omega]
        rfl
      · rw [if_neg fun q => c ((List.idxOf_inj hm').1 (q.trans em)), g2 m' hm']
        exact if_congr (by rw [List.mem_append, List.mem_singleton]; exact ⟨.inl, fun q => q.resolve_right c⟩) rfl rfl
  · rintro it it' z e ⟨g1, g2⟩
    simp only [keygen.KeyGen.unseal_loop.body, e, bind_tc_ok]
    rw [vec_len_val, pl, List.take_length] at g2
    exact (spec_ok _).2 ⟨_, rfl, rfl, g1, g2⟩
end Refine.RimeWider.Early

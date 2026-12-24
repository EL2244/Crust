import Refine.RimeWider.Proof.Keygen.Second.Tools
/-! # The digests that the holders of one piece list -/
noncomputable section
namespace Refine.RimeWider.Early
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (vec_index slice_index vec_range slice_range)
open Finset (Icc)

/-- The digest that party l lists for the piece at place m. -/
def listed (φ : Fns) (u : Run) (l m : ℕ) : Bytes := part (u.body φ 3 l) (64 * (u.d.ρ.held φ l).idxOf m) 64

theorem agreed_spec [rime_wider.Ext] {φ : Fns} {x : keygen.KeyGen} {w : Run} (v : Values) (h : Ready φ x w 3 v.val)
    (m : Usize) (hm : m.val < (w.held φ).length) : keygen.KeyGen.agreed x v m ⦃ b => b = true ↔
      ∀ l ∈ (w.d.ρ.holders φ)[(w.held φ)[m.val]]!, listed φ w l (w.held φ)[m.val] = listed φ w w.i (w.held φ)[m.val] ⦄ := by
  have hc := h.core
  have hρ := hc.setup.row.listed
  have ⟨ei, hi⟩ := hc.party
  have ⟨a1, a2⟩ := mem_parties.1 hi
  have hN := (tame hρ).sizes
  have few := held_few (φ := φ) hρ
  have few' : (w.held φ).length ≤ 735471 := few w.i
  have big := usize_big
  have vl := h.closed.length
  have hl : x.held.val.length = (w.held φ).length := by rw [← hc.held, nats_length]
  have ix : (w.d.ρ.held φ w.i).idxOf (w.held φ)[m.val] = m.val := (held_nodup w.i).idxOf_getElem _ hm
  have ep := nats_get hc.held hm
  have mem : (w.held φ)[m.val] ∈ w.d.ρ.held φ w.i := List.getElem_mem hm
  generalize (w.held φ)[m.val] = p at ix ep mem ⊢
  have pl : p < (w.d.ρ.holders φ).length := (mem_holding.1 mem).1
  have sub : ∀ S ∈ w.d.ρ.holders φ, S ⊆ Icc 1 w.d.ρ.N := fun S hS => (holders_mem hc.setup.fills hρ hS).2
  have ⟨u1, u2⟩ := hc.setup.holders.get (fun S hS => (sub S hS).trans (Finset.Icc_subset_Icc_right (by omega))) pl
  have uN : (w.d.ρ.holders φ)[p]! ⊆ Icc 1 w.d.ρ.N := sub _ (by rw [getElem!_pos _ p pl]; exact List.getElem_mem pl)
  unfold keygen.KeyGen.agreed
  rw [SEED_DIGEST_val]
  refine spec_bind (vec_index _ m (by omega)) fun place e0 => ?_
  rw [← e0] at ep
  refine less_one x.i (by omega) fun i1 e1 => spec_bind (slice_index v i1 (by omega)) fun mine em => ?_
  have ⟨c1, c2⟩ := h.closed.get hi
  rw [e1, ei] at em
  rw [← em] at c1 c2
  have c2 : mine.val.length = 64 * (w.held φ).length := c2
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  refine spec_bind (vec_range mine i2 i4 (by omega) (by omega)) fun own eo => ?_
  have bo : bytes own.val = listed φ w w.i p := by
    rw [eo, bytes_part, c1, listed, ix, show i4.val - i2.val = 64 by omega, e2]
  refine spec_bind (vec_index _ place (by omega)) fun U eU => spec_bind (members_spec U) fun hs eh => ?_
  rw [eU, ep, u2] at eh
  generalize hS : (w.d.ρ.holders φ)[p]! = S at eh uN ⊢
  have hsl : hs.val.length = (members S).length := by rw [← eh, nats_length]
  unfold keygen.KeyGen.agreed_loop
  refine spec_mono (all_loop _ (fun a => listed φ w (members S)[a]! p = listed φ w w.i p) _ _ _ (by simp) ?_ ?_) fun b hb => ?_
  · rintro a it it' same - ha e
    have ha : a.val < (members S).length := by simpa [hsl] using ha
    have el := nats_get eh ha
    have lS : (members S)[a.val] ∈ S := mem_members.1 (List.getElem_mem ha)
    rw [getElem!_pos _ a.val ha]
    generalize (members S)[a.val] = l at el lS
    have ⟨l1, l2⟩ := Finset.mem_Icc.1 (uN lS)
    have hl' : l ∈ w.d.ρ.parties := mem_parties.2 ⟨l1, l2⟩
    have lm : p ∈ w.d.ρ.held φ l := mem_holding.2 ⟨pl, by rw [hS]; exact Finset.singleton_subset_iff.2 lS⟩
    simp only [keygen.KeyGen.agreed_loop.body, e, bind_tc_ok]
    refine spec_bind (vec_index _ a (by omega)) fun y ey => ?_
    rw [← ey] at el
    split_ifs with c
    · have ⟨p1, p2, p3, p4⟩ := place_at hc.setup hl' lm
      have fl := few l
      rw [SEED_DIGEST_val]
      refine less_one y (by omega) fun j2 f2 => spec_bind (vec_index _ j2 (by omega)) fun v1 ev => ?_
      rw [f2, el] at ev
      refine spec_bind (vec_index _ place (by rw [ev, ep]; exact p2)) fun j3 f3 => cast_then j3 fun at' ea => ?_
      rw [f3, ev, ep, p3] at ea
      refine less_one y (by omega) fun j5 f5 => spec_bind (slice_index v j5 (by omega)) fun theirs et => ?_
      have ⟨d1, d2⟩ := h.closed.get hl'
      rw [f5, el] at et
      rw [← et] at d1 d2
      have d2 : theirs.val.length = 64 * (w.d.ρ.held φ l).length := d2
      step as ⟨j6, f6⟩
      step as ⟨j7, f7⟩
      step as ⟨j8, f8⟩
      refine spec_bind (vec_range theirs j6 j8 (by omega) (by omega)) fun s es => ?_
      have bs : bytes s.val = listed φ w l p := by
        rw [es, bytes_part, d1, listed, show j8.val - j6.val = 64 by omega, f6, ea]
      rw [slice_eq, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [Bool.and_eq_true, decide_eq_true_iff, ← bs, ← bo, bytes_inj]
    · have : l = w.i := by
        have : y.val = x.i.val := by simpa using c
        rw [← el, this, ei]
      exact (spec_ok _).2 ⟨_, rfl, by simp [this]⟩
  · intro it it' same e
    simp only [keygen.KeyGen.agreed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rw [hb, vec_len_val, hsl]
    refine ⟨fun k l hl => ?_, fun k => ⟨rfl, fun a _ ha => k _ (mem_members.1 (by rw [getElem!_pos _ a ha]; exact List.getElem_mem ha))⟩⟩
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem (mem_members.2 hl)
    have := k.2 a (by simp) ha
    rwa [getElem!_pos _ a ha] at this
end Refine.RimeWider.Early

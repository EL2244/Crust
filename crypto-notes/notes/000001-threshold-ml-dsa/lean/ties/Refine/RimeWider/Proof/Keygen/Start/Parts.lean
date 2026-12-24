import Refine.RimeWider.Proof.Keygen.Split
import Refine.RimeWider.Proof.Keygen.Tools
/-! # Encapsulations, and the seeds that a party deals -/
noncomputable section
namespace Refine.RimeWider.Starting
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)

/-- The parties other than i among the first n. -/
def below (i n : ℕ) : List ℕ := (List.range' 1 n).filter (· ≠ i)
theorem below_succ (i n : ℕ) : below i (n + 1) = below i n ++ if n + 1 = i then [] else [n + 1] := by
  unfold below
  rw [List.range'_concat, List.filter_append, Nat.one_mul, Nat.add_comm 1]
  split_ifs with c <;> simp [c]
theorem below_length (i n : ℕ) : (below i n).length ≤ n := (List.length_filter_le _ _).trans (by simp)
theorem others_eq (u : Run) : u.others = below u.i u.d.ρ.N := by
  rw [Run.others, Row.parties, (List.nodup_range' (s := 1) (n := u.d.ρ.N)).erase_eq_filter, below]
  exact List.filter_congr fun _ _ => by simp [bne, Bool.beq_eq_decide_eq]
theorem cut_whole {v : alloc.vec.Vec U8} {a : Array U8 32#usize} (h : v.val.length = 32) (e : a.val = part v.deref.val (0#usize).val (32#usize).val) :
    bytes a.val = bytes v.val := by
  rw [e, deref_val, part]; exact congrArg _ (List.take_of_length_le (by simp [h]))
theorem part_splice {α : Type} (l z : List α) (a b : ℕ) (hz : z.length = 32) (hb : 32 * b + 32 ≤ l.length) :
    part (l.take (32 * b) ++ z ++ l.drop (32 * b + 32)) (32 * a) 32 = if a = b then z else part l (32 * a) 32 := by
  have la : (l.take (32 * b)).length = 32 * b := by rw [List.length_take]; omega
  refine List.ext_getElem? fun j => ?_
  split_ifs with c
  · subst c
    simp only [part, List.getElem?_take, List.getElem?_drop, List.getElem?_append, List.length_append, la, hz]
    split_ifs <;> first | omega | (congr 1; omega) | exact (List.getElem?_eq_none (by omega)).symm
  · simp only [part, List.getElem?_take, List.getElem?_drop, List.getElem?_append, List.length_append, la, hz]
    split_ifs <;> first | rfl | omega | (congr 1; omega)

variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ) {x : keygen.KeyGen} {u : Run} (hs : IsSetup φ x.s u.d)
  (hr : bytes x.run.val = u.run) (hi : x.i.val = u.i)
include hX hs hr hi
theorem encapsulate_spec (h0 : x.sent.val = []) : let sent (j : ℕ) := φ.enc ((u.d.enrolment j).drop 2592) (u.draw φ "kem-coins" j)
    keygen.KeyGen.encapsulate x ⦃ cts x' => x' = { x with sent := x'.sent } ∧
      x'.sent.val.map (bytes ·.val) = u.others.map (sent · |>.2) ∧ bytes cts.val = u.others.flatMap (sent · |>.1) ∧
      cts.val.length ≤ 1568 * 64 ⦄ := by
  intro sent
  have big := usize_big
  have ⟨_, _, hN, _⟩ := (tame hs.row.listed).sizes
  have en := hs.row.sizes.2.2.1
  unfold keygen.KeyGen.encapsulate keygen.KeyGen.encapsulate_loop
  refine spec_bind (parties_spec hs.row) fun all _ => ?_
  rw [KEM_val]
  step as ⟨room, _⟩
  simp only [wipe.Wiped.new, bind_tc_ok]
  step as ⟨n, hn⟩
  refine spec_bind (Pₘ := fun y => y.1.val.map (bytes ·.val) = u.others.map (sent · |>.2) ∧
    bytes y.2.val = u.others.flatMap (sent · |>.1) ∧ y.2.val.length ≤ 1568 * 64) ?_ fun y hy => (spec_ok _).2 ⟨rfl, hy⟩
  refine span_loop steps16 _ (fun k (y : alloc.vec.Vec (Array U8 32#usize) × alloc.vec.Vec U8) =>
    y.1.val.map (bytes ·.val) = (below u.i (k - 1)).map (sent · |>.2) ∧ bytes y.2.val = (below u.i (k - 1)).flatMap (sent · |>.1) ∧
      y.2.val.length ≤ 1568 * (k - 1)) _ _ _ _ ⟨by simp [h0, below], rfl, Nat.zero_le _⟩ ?_ ?_
  · rintro j it it' ⟨v, cts⟩ j1 j2 e ⟨k1, k2, k3⟩
    have j1 : 1 ≤ j.val := j1
    have hj : j.val ∈ u.d.ρ.parties := mem_parties.2 ⟨j1, by omega⟩
    have ej : j.val + 1 - 1 = j.val - 1 + 1 := by omega
    have ej' : j.val - 1 + 1 = j.val := by omega
    simp only [keygen.KeyGen.encapsulate_loop.body, e, bind_tc_ok, lift, wipe.Wiped.new]
    show (ite _ _ _) ⦃ _ ⦄
    split_ifs with c
    · have c : j.val ≠ u.i := fun k => by simp [UScalar.eq_of_val_eq (k.trans hi.symm)] at c
      refine spec_bind (draw_of hX _ (u := u) hr _ "kem-coins" (by simp; rfl) _) fun w ⟨w1, w2⟩ => ?_
      refine spec_bind (cut_spec _ _ _ (by simp [w1])) fun coins hc => spec_bind (kem_spec hs.toIsKeys j hj) fun ek ⟨l1, l2⟩ => ?_
      refine spec_bind (hX.enc ek coins l1 (l2 ▸ ((described hs.read).2.2.2 _ hj).2)) ?_
      rintro ⟨ct, key⟩ ⟨m1, m2⟩
      have m2 : (bytes ct.val, bytes key.val) = sent j.val := by rw [m2, l2, cut_whole w1 hc, w2]; simp [sent]
      have m1 : ct.val.length = 1568 := m1
      have lv : v.val.length ≤ 64 := by
        have := congrArg List.length k1; have := below_length u.i (j.val - 1); simp only [List.length_map] at *; omega
      dsimp only at k3 ⊢
      refine spec_bind (extend_spec cts _ (by rw [deref_val]; omega)) fun c1 h1 => ?_
      step as ⟨v1, h2⟩
      refine .inl ⟨_, rfl, ?_, ?_, ?_⟩
      · rw [ej, below_succ, ej', if_neg c, List.map_append, ← k1, h2]; simp [← m2]
      · rw [ej, below_succ, ej', if_neg c, List.flatMap_append, ← k2, h1]; simp [← m2]
      · rw [h1]; simp only [List.length_append, deref_val]; omega
    · have c : j.val = u.i := by rw [← hi]; simpa [UScalar.eq_equiv] using c
      refine (spec_ok _).2 (.inl ⟨_, rfl, ?_, ?_, by dsimp only at k3 ⊢; omega⟩) <;> rw [ej, below_succ, ej', if_pos c, List.append_nil]
      exacts [k1, k2]
  · rintro it it' ⟨v, cts⟩ e ⟨k1, k2, k3⟩
    have m : max (1#u16).val n.val - 1 = u.d.ρ.N := by simp; omega
    rw [m] at k1 k2 k3
    simp only [keygen.KeyGen.encapsulate_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, others_eq u ▸ k1, others_eq u ▸ k2, by dsimp only at k3 ⊢; omega⟩

theorem draw_seeds_spec (hh : nats x.held.val = u.held φ) (hl : x.seeds.val.length = 32 * (u.held φ).length) :
    keygen.KeyGen.draw_seeds x ⦃ x' => x' = { x with seeds := x'.seeds } ∧ x'.seeds.val.length = 32 * (u.held φ).length ∧
      ∀ m ∈ u.held φ, u.d.ρ.Deals φ u.i m → part (bytes x'.seeds.val) (32 * (u.held φ).idxOf m) 32 = u.draw φ "seed" m ⦄ := by
  have big := usize_big
  have few : (u.held φ).length ≤ 735471 := (held_length hs.row.listed _).trans (tame hs.row.listed).counts.1
  have lh : x.held.val.length = (u.held φ).length := by rw [← hh, nats_length]
  have lo : x.s.holders.val.length = (u.d.ρ.holders φ).length := by simpa [nats] using congrArg List.length hs.holders
  unfold keygen.KeyGen.draw_seeds keygen.KeyGen.draw_seeds_loop
  refine spec_bind (Pₘ := fun y => y.1 = x.s ∧ y.2.val.length = 32 * (u.held φ).length ∧ ∀ a < (u.held φ).length,
    u.d.ρ.Deals φ u.i (u.held φ)[a]! → part (bytes y.2.val) (32 * a) 32 = u.draw φ "seed" (u.held φ)[a]!) ?_ ?_
  swap
  · rintro ⟨s, w⟩ ⟨rfl, k1, k2⟩
    refine (spec_ok _).2 ⟨rfl, k1, fun m hm hd => ?_⟩
    have ha := List.idxOf_lt_length_of_mem hm
    have e : (u.held φ)[(u.held φ).idxOf m]! = m := by rw [getElem!_pos (u.held φ) _ ha, List.getElem_idxOf]
    have := k2 _ ha; rw [e] at this; exact this hd
  refine index_loop _ (fun k (w : alloc.vec.Vec U8) => w.val.length = 32 * (u.held φ).length ∧ ∀ a < k,
    u.d.ρ.Deals φ u.i (u.held φ)[a]! → part (bytes w.val) (32 * a) 32 = u.draw φ "seed" (u.held φ)[a]!) _ _ _ _ (by simp)
    ⟨hl, fun a h => by simp at h⟩ ?_ ?_
  · rintro a it it' w ha e ⟨k1, k2⟩
    have ha : a.val < (u.held φ).length := by simpa [lh] using ha
    unfold nextOf at e
    simp only [keygen.KeyGen.draw_seeds_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (AllLive.Tie.vec_index _ a (by omega)) fun m hm => ?_
    have em : m.val = (u.held φ)[a.val]! := by
      rw [← hh, hm, nats, getElem!_pos x.held.val _ (by omega), getElem!_pos (List.map _ _) _ (by simp; omega), List.getElem_map]
    have mm : m.val < (u.d.ρ.holders φ).length := by
      have : m.val ∈ u.held φ := by rw [em, getElem!_pos (u.held φ) _ ha]; exact List.getElem_mem ha
      exact (mem_holding.1 this).1
    refine spec_bind (AllLive.Tie.vec_index _ m (by omega)) fun s es => es ▸ spec_bind (deals_spec hs m mm) fun j hj => ?_
    split_ifs with c
    · refine spec_bind (draw_of hX _ (u := u) hr _ "seed" (by simp; rfl) _) fun z ⟨z1, z2⟩ => ?_
      step as ⟨i5, e5⟩
      step as ⟨i6, e6⟩
      step as ⟨i7, e7⟩
      refine spec_bind (AllLive.Tie.vec_range_mut w i5 i7 (by omega) (by omega)) ?_
      rintro ⟨s2, back⟩ ⟨b1, b2⟩
      have l2 : s2.val.length = 32 := by rw [b1]; simp; omega
      refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s2 z.deref (by simp [l2, z1])) fun s4 e4 => ?_
      have := b2 s4 (by rw [e4]; simp [z1]; omega)
      refine (spec_ok _).2 ⟨_, rfl, by rw [this, e4]; simp [z1]; omega, fun b hb hd => ?_⟩
      rw [this, e4, bytes_append, bytes_append, bytes_take, bytes_drop, e7, e6, e5, deref_val,
        part_splice _ _ b a.val (by simp [z1]) (by simp; omega)]
      split_ifs with c'
      · rw [z2, c', ← em, usize_cast_u64]
      · exact k2 b (by omega) hd
    · refine (spec_ok _).2 ⟨_, rfl, k1, fun b hb hd => ?_⟩
      by_cases c' : b = a.val
      · exact absurd (UScalar.eq_of_val_eq (((hj _).1 (em ▸ c' ▸ hd)).trans hi.symm)) c
      · exact k2 b (by omega) hd
  · rintro it it' w e ⟨k1, k2⟩
    unfold nextOf at e
    simp only [keygen.KeyGen.draw_seeds_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, k1, fun a ha => k2 a (by simpa [lh] using ha)⟩
end Refine.RimeWider.Starting

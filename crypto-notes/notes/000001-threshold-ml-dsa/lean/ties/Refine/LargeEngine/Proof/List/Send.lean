import Refine.LargeEngine.Statement.List
import Refine.LargeEngine.Proof.Macs.Pads
/-! # Sizes of lists, the bytes of points and the message -/
noncomputable section
namespace Refine.LargeEngine.Proof.Pairs
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.list (Part)
open seed_engine (Abort)
open Common (Bytes)
open Calls
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

theorem bits_le (ρ : Ring) : 1 ≤ bitsOf ρ ∧ bitsOf ρ ≤ 104 ∧ 1 ≤ coords ρ ∧ coords ρ ≤ 8 := by cases ρ <;> simp [bitsOf, coords]
theorem partBytes_le {p : Part} (h : p.count.val < 2 ^ 35) : partBytes p ≤ 2 ^ 42 := by
  obtain ⟨-, a, -, b⟩ := bits_le p.ring
  have := Nat.mul_le_mul_left p.count.val a
  exact (Nat.mul_le_mul_right _ b).trans (by omega)
theorem handed_le {p : Part} (h : p.count.val < 2 ^ 35 ∧ p.degree.val < 2 ^ 10) : (p.degree.val + 1) * partBytes p ≤ 2 ^ 52 :=
  (Nat.mul_le_mul (show _ ≤ 2 ^ 10 from h.2) (partBytes_le h.1)).trans (by norm_num)
theorem sum_take {α : Type} (f : α → ℕ) (l : List α) {i : ℕ} (h : i < l.length) : ((l.take (i + 1)).map f).sum = ((l.take i).map f).sum + f l[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.map_append, List.sum_append]; simp
theorem flat_take {α β : Type} (f : α → List β) (l : List α) {i : ℕ} (h : i < l.length) :
    (l.take (i + 1)).flatMap f = (l.take i).flatMap f ++ f l[i] := by
  rw [List.take_add_one, List.flatMap_append, List.getElem?_eq_getElem h]; simp
theorem take_le {α : Type} (f : α → ℕ) (l : List α) (i : ℕ) : ((l.take i).map f).sum ≤ (l.map f).sum := by
  conv_rhs => rw [← List.take_append_drop i l, List.map_append, List.sum_append]
  omega
theorem sum_le {α : Type} {f : α → ℕ} {l : List α} {c : ℕ} (h : ∀ x ∈ l, f x ≤ c) : (l.map f).sum ≤ c * l.length := by
  simpa [Nat.mul_comm] using List.sum_le_card_nsmul (l.map f) c (by simpa using h)
theorem sizes_le {l : List Part} (h : PartsOk l) : ownBytes l ≤ 2 ^ 48 ∧ handedBytes l ≤ 2 ^ 58 := by
  have := h.1
  have := sum_le (f := partBytes) fun p hp => partBytes_le (h.2 p hp).1
  have := sum_le fun p hp => handed_le (h.2 p hp)
  unfold ownBytes handedBytes; omega
theorem grid_length (ρ : Ring) (bits : ℕ) (g : Grid) : (g.bytes ρ bits).length = g.planes * ((g.count * bits + 7) / 8) := by
  rw [Grid.bytes, flat_length (n := (g.count * bits + 7) / 8) fun c _ => by simp [pack, Grid.shown]]; simp [Nat.mul_comm]
theorem light_bytes {v : List Vector} (h : Light v) {x : Vector} (hx : x ∈ v) : x.bytes.length ≤ 2 ^ 50 := by
  rcases x with _ | ⟨ρ, g⟩
  · simp [Vector.bytes]
  · have := (h.2 _ hx).2
    have := Nat.mul_le_mul_left g.count (bits_le ρ).2.1
    simp only [Vector.grid, Option.map_some, Option.getD_some] at *
    rw [Vector.bytes, grid_length]
    exact (Nat.mul_le_mul_left _ (show _ ≤ g.count * 13 by omega)).trans (by rw [← Nat.mul_assoc]; omega)
theorem light_one {v : List Vector} (h : Light v) {x : Vector} (hx : x ∈ v) : Light [x] := ⟨by simp, by simpa using h.2 x hx⟩

variable [W : Fact Words64]
theorem part_bytes_spec (p : Part) (h : p.count.val < 2 ^ 35) : list.Part.bytes p ⦃ r => r.val = partBytes p ⦄ := by
  have := bits_le p.ring
  unfold list.Part.bytes
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  rw [hc, ha, hb, partBytes]
theorem sizes_spec (l : Slice Part) (h : PartsOk l.val) : list.sizes l ⦃ a b => a.val = ownBytes l.val ∧ b.val = handedBytes l.val ⦄ := by
  have := umax; have := sizes_le h
  unfold list.sizes list.sizes_loop
  refine index_loop _ (fun i (x : Usize × Usize) => x.1.val = ownBytes (l.val.take i) ∧ x.2.val = handedBytes (l.val.take i)) _ _ _ _ (by simp)
    ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi e ⟨h1, h2⟩
    have hi : i.val < l.val.length := by simpa using hi
    have ok := h.2 _ (List.getElem_mem hi)
    have e1 := sum_take partBytes l.val hi
    have e2 := sum_take (fun p => (p.degree.val + 1) * partBytes p) l.val hi
    have b1 := take_le partBytes l.val (i.val + 1)
    have b2 := take_le (fun p => (p.degree.val + 1) * partBytes p) l.val (i.val + 1)
    unfold ownBytes handedBytes at *
    dsimp only at h1 h2
    simp only [list.sizes_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨p, hp⟩
    subst hp
    step with part_bytes_spec _ ok.1 as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨p, hp⟩
    subst hp
    step as ⟨z, hz⟩
    step as ⟨p, hp⟩
    subst hp
    step with part_bytes_spec _ ok.1 as ⟨u, hu⟩
    step with Usize.mul_spec (x := z) (y := u) (by rw [hz, hu]; scalar_tac) as ⟨v, hv⟩
    rw [hz, hu] at hv
    step as ⟨w, hw⟩
    exact ⟨_, rfl, by simp only; omega, by simp only; omega⟩
  · rintro it it' ⟨a, b⟩ e h
    simp only [list.sizes_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
theorem bytes_spec (t : Terms) (l : Slice Part) (ht : Valid t) (h : PartsOk l.val) :
    list.bytes t l ⦃ a b => a.val = ownBytes l.val + 32 * (t.n.val - 1) ∧ b.val = handedBytes l.val + 32 ⦄ := by
  have := umax; have := sizes_le h; have := ht.small
  unfold list.bytes
  step with sizes_spec l h as ⟨a, b, ha, hb⟩
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  step with sizes_spec l h as ⟨c, d, hc, hd⟩
  step as ⟨m, hm⟩
  omega
theorem named_spec (b : Slice U8) : list.named b ⦃ r => bytes r.val = digest "large-engine/points" (bytes b.val) ⦄ := by
  simp only [list.named, lift, bind_tc_ok]
  refine spec_mono (digest_spec _ _ ⟨by decide +kernel, by decide +kernel⟩) fun d h => ?_
  rw [h]; simp [joined, parts, Array.make]
theorem list_mac_spec (k : Keys) (ν : Digest) (a b : Usize) (d : Digest) (x : Bytes) (w : U64) (hk : Fit k) (ha : a.val < k.terms.n.val)
    (hb : b.val < k.terms.n.val) (h : a = k.me ∨ b = k.me) (hd : bytes d.val = digest "large-engine/points" x) :
    list.mac k ν (a, b) d w ⦃ r => bytes r.val = listMac k (bytes ν.val) a.val b.val x ⦄ := by
  have := umax; have := hk.terms.small; have := hk.pairs
  have h' : a.val = k.me.val ∨ b.val = k.me.val := h.imp (congrArg _) (congrArg _)
  have : k.me.val ≤ a.val + b.val ∧ a.val + b.val - k.me.val < k.terms.n.val := by omega
  unfold list.mac
  step as ⟨r⟩
  step as ⟨o, ho⟩
  subst ho
  simp only [lift, bind_tc_ok, Bool.false_eq_true, if_false, bind_assoc_eq, uncurry_apply_pair]
  step as ⟨e, he⟩
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨p, hp⟩
  refine spec_mono (short_spec _ _ _ ⟨by decide +kernel, by decide +kernel⟩) fun r hr => ?_
  rw [hr, listMac, hp, pair_at, hj, hi, ← he, ← hd]
  simp [joined, parts, Array.make]
theorem list_put_spec (x : base.Data) (v : Vector) (out : alloc.vec.Vec U8) (hx : IsData x v) (hv : Light [v]) (h : out.val.length < 2 ^ 59) :
    list.put x out ⦃ r => bytes r.val = bytes out.val ++ v.bytes ⦄ := by
  have small := hv.2 v (by simp)
  rcases isData_cases hx with ⟨rfl, rfl⟩ | ⟨z, g, rfl, rfl, hz⟩ | ⟨z, g, rfl, rfl, hz⟩ | ⟨z, g, rfl, rfl, hz⟩ | ⟨z, g, rfl, rfl, hz⟩ | ⟨z, g, rfl, rfl, hz⟩
  · simp [list.put, Vector.bytes]
  all_goals
    simp only [list.put]
    exact Calls.Planes.encode_spec _ z g hz out _ (by simp [Width, bitsOf]) small.1 h (lt_trans small.2 (by norm_num))
theorem room_spec (x : base.Data) (v : Vector) (hx : IsData x v) (hv : Light [v]) : list.room x ⦃ _ => True ⦄ := by
  have := umax
  have small := (hv.2 v (by simp)).2
  rcases isData_cases hx with ⟨rfl, rfl⟩ | ⟨z, g, rfl, rfl, hz⟩ | ⟨z, g, rfl, rfl, hz⟩ | ⟨z, g, rfl, rfl, hz⟩ | ⟨z, g, rfl, rfl, hz⟩ | ⟨z, g, rfl, rfl, hz⟩
  · simp [list.room]
  all_goals
    have : z.data.val.length < 2 ^ 46 := hz.length ▸ (Nat.mul_le_mul_left _ (words_le _ _)).trans_lt small
    simp only [list.room]
    step
theorem shown_spec (own : Slice base.Data) (v : List Vector) (hx : AreData own.val v) (hv : Light v) :
    list.shown own ⦃ r => r.val.length ≤ 2 ^ 56 ∧ bytes r.val = v.flatMap Vector.bytes ⦄ := by
  obtain ⟨lx, hx⟩ := List.forall₂_iff_get.1 hx
  have := umax; have := hv.1
  unfold list.shown list.shown_loop
  refine index_loop _ (fun i (y : alloc.vec.Vec U8) => y.val.length ≤ 2 ^ 50 * i ∧ bytes y.val = (v.take i).flatMap Vector.bytes) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro i it it' y hi e ⟨h1, h2⟩
    have hi : i.val < own.val.length := by simpa using hi
    have hi' : i.val < v.length := by omega
    have lt := light_bytes hv (List.getElem_mem hi')
    have one := light_one hv (List.getElem_mem hi')
    have isd : IsData own.val[i.val] v[i.val] := hx i.val hi hi'
    simp only [list.shown_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨d, hd⟩
    subst hd
    step with room_spec _ _ isd one as ⟨n⟩
    step as ⟨d, hd⟩
    subst hd
    step with list_put_spec _ _ (alloc.vec.Vec.with_capacity U8 n) isd one (by simp) as ⟨p, hp⟩
    rw [with_capacity_val, bytes_nil, List.nil_append] at hp
    have lp : p.val.length ≤ 2 ^ 50 := by rw [← bytes_length, hp]; exact lt
    step
    step with extend_spec y p.deref (by simp; omega) as ⟨z, hz⟩
    exact ⟨_, rfl, by simp [hz]; omega, by rw [hz, bytes_append, h2, flat_take _ _ hi', deref_val, hp]⟩
  · rintro it it' y e ⟨h1, h2⟩
    simp only [list.shown_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    have : own.len.val = v.length := by simp [lx]
    rw [this] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, by omega, by rwa [List.take_length] at h2⟩
theorem send_spec (k : Keys) (ν : Digest) (own : Slice base.Data) (v : List Vector) (w : U64) (hk : Fit k) (hx : AreData own.val v)
    (hv : Light v) : list.send k ν own w ⦃ r => bytes r.val = listSent k (bytes ν.val) v ⦄ := by
  have := umax; have := hk.terms.small; have := hk.me
  unfold list.send
  step with shown_spec own v hx hv as ⟨out, lo, ho⟩
  step with named_spec as ⟨d, hd⟩
  rw [deref_val, ho] at hd
  unfold list.send_loop
  refine index_loop _ (fun i (x : alloc.vec.Vec U8) => x.val.length ≤ out.val.length + 32 * i ∧ bytes x.val = v.flatMap Vector.bytes ++
    (others i k.me.val).flatMap fun u => listMac k (bytes ν.val) k.me.val u (v.flatMap Vector.bytes)) _ _ _ _ (by simp) (by simp [ho]) ?_ ?_
  · rintro l it it' x hl e ⟨h2, h3⟩
    simp only [list.send_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift, ct.open]
    split <;> rename_i c
    · have c : l.val ≠ k.me.val := by scalar_tac
      step with list_mac_spec k ν k.me l d _ w hk hk.me hl (.inl rfl) hd as ⟨m, hm⟩
      step with extend_spec x m.to_slice (by simp; omega) as ⟨y, hy⟩
      refine ⟨_, rfl, by simp [hy]; omega, ?_⟩
      rw [hy, bytes_append, h3, others_succ, if_neg c, to_slice_val, hm]; simp
    · have c : l.val = k.me.val := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, by omega, by rw [h3, others_succ, if_pos c, List.append_nil]⟩
  · rintro it it' x e ⟨-, h3⟩
    simp only [list.send_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h3⟩

end Refine.LargeEngine.Proof.Pairs

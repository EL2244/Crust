import Refine.RimeEarned.Proof.FixedSet.Group.New
/-! # Check and Recover -/
noncomputable section
namespace Refine.RimeEarned.FixedSet
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped rime_earned.fixed_set RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}

variable {u : describe.Description} {d : Description}
theorem public_len_spec (h : IsRow x ρ) : record.public_len x ⦃ r => r.val = publicLen ρ ∧ r.val ≤ 2 ^ 17 ⦄ := by
  have := usize_big
  have hT := h.sizes.T
  have ht := h.t
  have hl := imageLen_range h.sizes
  have b : ρ.T * (ρ.T + 1) ≤ 17 * 18 := Nat.mul_le_mul hT.2 (by omega)
  unfold record.public_len record.all_ids_len
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  have m : i.val * i1.val = 32 * (ρ.T * (ρ.T + 1)) := by rw [hi, h1, ht]; ring
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  refine spec_bind (image_len_spec h) fun i4 h4 => ?_
  have m' : i4.val * x.t.val ≤ 5888 * 17 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  exact ⟨by rw [h6, h5, h4, ht, h3, h2, m, publicLen]; ring, by omega⟩
omit [rime_earned.Ext] in
theorem ok_then {α β : Type} (a : α) (g : α → Except Why β) : (Except.ok a >>= g) = g a := rfl
omit [rime_earned.Ext] in
theorem slice_bytes (l : List U8) {a e n : ℕ} (h : e = a + n) : bytes (List.slice a e l) = part (bytes l) a n := by
  rw [List.slice, bytes_take, bytes_drop, part, h, Nat.add_sub_cancel_left]
theorem read_boxes_spec (C : Computes φ) (h : IsDescription φ u d) (gid) (b : Slice U8) (hb : b.length = d.ρ.T * (boxLen d.ρ.T + 4627)) :
    record.read_boxes u gid b ⦃ boxes fine => let len := boxLen d.ρ.T
      owned boxes.val = (List.range d.ρ.T).map (fun a => part (bytes b.val) (a * (len + 4627)) len) ∧
      (fine = true ↔ ∀ a < d.ρ.T, d.Signed φ (a + 1) "certify" (certified φ (bytes gid.val) (a + 1) (part (bytes b.val) (a * (len + 4627)) len))
        (part (bytes b.val) (a * (len + 4627) + len) 4627)) ⦄ := by
  have hT := h.row.sizes.T
  have ht := h.row.t
  have := usize_big
  have := b.property
  have hb : b.val.length = d.ρ.T * (boxLen d.ρ.T + 4627) := hb
  have c : ext.SIGNATURE.val = 4627 := by simp [ext.SIGNATURE]
  unfold record.read_boxes
  refine spec_bind (box_len_spec _ (by omega)) fun len hl => ?_
  rw [ht] at hl
  have small : len.val ≤ 1000 := by rw [hl, boxLen]; omega
  rw [← hl] at hb ⊢
  unfold record.read_boxes_loop
  refine index_loop _ (fun k (z : alloc.vec.Vec (alloc.vec.Vec U8) × Bool) =>
    owned z.1.val = (List.range k).map (fun a => part (bytes b.val) (a * (len.val + 4627)) len.val) ∧
    (z.2 = true ↔ ∀ a < k, d.Signed φ (a + 1) "certify" (certified φ (bytes gid.val) (a + 1) (part (bytes b.val) (a * (len.val + 4627)) len.val))
      (part (bytes b.val) (a * (len.val + 4627) + len.val) 4627))) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro a it it' ⟨boxes, fine⟩ ha e ⟨hk, hd⟩
    dsimp only at hk hd
    have lk : boxes.val.length = a.val := by simpa using congrArg List.length hk
    have room : a.val * (len.val + 4627) + (len.val + 4627) ≤ b.val.length := by
      rw [hb, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have ca : (UScalar.cast .U16 a).val = a.val := by simp only [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    unfold record.read_boxes_loop.body
    simp only [e, bind_tc_ok, lift]
    step as ⟨j, hj⟩
    step as ⟨i39, h39⟩
    step as ⟨p, hp⟩
    rw [h39, c] at hp
    step as ⟨i40, h40⟩
    step as ⟨boxed, eb, lb⟩
    step as ⟨i41, h41⟩
    step as ⟨i42, h42⟩
    step as ⟨i43, h43⟩
    step as ⟨sig, es, ls⟩
    have eb : bytes boxed.val = part (bytes b.val) (a.val * (len.val + 4627)) len.val := by rw [eb, slice_bytes _ h40, hp]
    have es : bytes sig.val = part (bytes b.val) (a.val * (len.val + 4627) + len.val) 4627 := by
      rw [es, slice_bytes _ (n := 4627) (by omega), h41, hp]
    refine spec_bind (Pₘ := fun f : Bool => f = true ↔ fine = true ∧ d.Signed φ (a.val + 1) "certify"
      (certified φ (bytes gid.val) (a.val + 1) (bytes boxed.val)) (bytes sig.val)) ?_ fun f hf => ?_
    · split
      · next y =>
        refine spec_bind (key_spec h j (by omega)) fun s hs => ?_
        refine spec_bind (certified_spec C gid j boxed (by have : boxed.val.length = _ := lb; simp only [Slice.length]; omega)) fun a2 h2 => ?_
        refine spec_mono (identity_verify_spec C s _ "certify" ⟨by decide, by simp⟩ _ sig) fun r hr => ?_
        rw [hr, hs, to_slice_val, h2, hj, ca, Description.Signed]; simp [y]
      · next y => exact (spec_ok _).2 (by simp [y])
    step as ⟨v3, h3⟩
    step as ⟨boxes1, h1⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [List.range_succ, List.map_append, ← hk, List.map_singleton, ← eb, ← h3]; simp [owned, h1]
    · rw [hf, hd, eb, es]
      refine ⟨fun ⟨p, q⟩ k hk => ?_, fun p => ⟨fun k hk => p k (by omega), p _ (by omega)⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | rfl
      exacts [p k c, q]
  · rintro it it' ⟨boxes, fine⟩ e hk
    unfold record.read_boxes_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ht ▸ hk⟩
def IsChecked (φ : Fns) (x : record.Checked) (z : Description × Made × (ℕ → Bytes)) : Prop :=
  IsDescription φ x.description z.1 ∧ IsMade x.made z.2.1 ∧ z.2.1.g.ρ = z.1.ρ ∧ x.boxes.val.length = z.1.ρ.T ∧
  ∀ a (h : a < x.boxes.val.length), bytes x.boxes.val[a].val = z.2.2 (a + 1) ∧ x.boxes.val[a].val.length = boxLen z.1.ρ.T
theorem check_spec (C : Computes φ) (desc data : Slice U8) :
    record.check desc data ⦃ (Gives (IsChecked φ) · (check φ (bytes desc.val) (bytes data.val))) ⦄ := by
  have := usize_big
  have := data.property
  have c : ext.SIGNATURE.val = 4627 := by simp [ext.SIGNATURE]
  unfold record.check check
  refine spec_bind (read_spec' C desc) fun r hr => try_gives hr (fun e => leave e) fun u d ⟨hu, ed⟩ _ => ?_
  have hT := hu.row.sizes.T
  have ht := hu.row.t
  have ld : desc.val.length ≤ 2 ^ 16 := by have := hu.short; rwa [ed, bytes_length] at this
  simp only [lift, bind_tc_ok]
  refine spec_bind (join_spec _ desc (by simp [Slice.length]; omega)) fun head hh => ?_
  have lh : head.val.length = 4 + desc.val.length := by simp [hh]
  have eh : bytes head.val = le 4 (bytes desc.val).length ++ bytes desc.val := by
    rw [hh, bytes_append, to_slice_val, u32_to_le, bytes_length, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp; omega)]; simp
  rw [← eh]
  have refuse (n : ¬ bytes head.val <+: bytes data.val) {g : Unit → Except Why _} :
      (ok (.Err .Refused) : Result (Res record.Checked)) ⦃ (Gives (IsChecked φ) · (need (bytes head.val <+: bytes data.val) .refused >>= g)) ⦄ :=
    (spec_ok _).2 (by rw [need_neg n]; rfl)
  split
  · next l => exact refuse fun p => by have := p.length_le; simp only [bytes_length] at this; scalar_tac
  next l =>
  have l : head.val.length ≤ data.val.length := by scalar_tac
  step as ⟨s1, e1, l1⟩
  step as ⟨b, hb⟩
  have pre : b = true ↔ bytes head.val <+: bytes data.val := by
    rw [hb, e1, deref_val, List.prefix_iff_eq_take, bytes_length, ← bytes_take, bytes_inj, eq_comm]; simp
  split
  swap
  · next n => exact refuse fun p => n (pre.2 p)
  next y =>
  rw [need_pos (pre.1 y), ok_then]
  step as ⟨a, ha⟩
  have ha : a.val = head.val.length + 64 := by simpa using ha
  refine spec_bind (public_len_spec hu.row) fun i6 ⟨h6, b6⟩ => ?_
  step as ⟨stop, hs⟩
  refine spec_bind (box_len_spec _ (by omega)) fun i8 h8 => ?_
  have small : i8.val ≤ 1000 := by rw [h8, boxLen]; omega
  step as ⟨i9, h9⟩
  have m : u.row.t.val * i9.val ≤ 17 * 6000 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i10, h10⟩
  step as ⟨i11, h11⟩
  rw [ht] at h8
  have e11 : i11.val = head.val.length + 64 + publicLen d.ρ + d.ρ.T * (boxLen d.ρ.T + 4627) := by
    rw [h11, h10, h9, hs, ha, h6, h8, c, ht]
  simp only [bytes_length]
  split
  · next z =>
    rw [need_neg (by rw [← e11]; scalar_tac)]
    exact (spec_ok _).2 rfl
  next z =>
  have len : data.val.length = i11.val := by scalar_tac
  rw [need_pos (by rw [← e11, len]), ok_then]
  step as ⟨i12, h12⟩
  refine spec_bind (digest_at_spec data i12 (by simp only [Slice.length]; omega)) fun s5 e5 => ?_
  step as ⟨s6, e6, l6⟩
  have ev : bytes s5.val = part (bytes data.val) head.val.length 64 := by rw [e5, Basics.bytes_part, h12, ha]; rfl
  have e6 : bytes s6.val = part (bytes data.val) (head.val.length + 64) (publicLen d.ρ) := by rw [e6, slice_bytes _ hs, ha, h6]
  refine spec_bind (made_new_spec C hu _ s6 (by have : s6.val.length = _ := l6; simp only [Slice.length]; omega)) fun r hr => ?_
  rw [ev, e6] at hr
  refine try_gives hr (fun e => leave e) fun y m ⟨hg, hρ⟩ _ => ?_
  dsimp only
  step as ⟨s7, e7, l7⟩
  have l7 : s7.val.length = d.ρ.T * (boxLen d.ρ.T + 4627) := by
    have : s7.val.length = data.val.length - stop.val := l7
    omega
  refine spec_bind (read_boxes_spec C hu y.g.gid s7 l7) fun ⟨boxes, fine⟩ ⟨hk, hf⟩ => ?_
  have cut (i n : ℕ) : part (bytes s7.val) i n = part (bytes data.val) (head.val.length + 64 + publicLen d.ρ + i) n := by
    rw [e7, bytes_drop, part, part, List.drop_drop, hs, ha, h6]
  simp only [uncurry_apply_pair, cut, hg.group.names.2.1, ← Nat.add_assoc] at hk hf ⊢
  have all := hf.trans (⟨fun p j hj => by
      obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by have := (mem_Icc.1 hj).1; omega⟩
      exact p j (mem_Icc.1 hj).2, fun p a ha => p (a + 1) (mem_Icc.2 ⟨by omega, ha⟩)⟩ : _ ↔ ∀ j ∈ Icc 1 d.ρ.T, d.Signed φ j "certify"
    (certified φ m.g.gid j (part (bytes data.val) (head.val.length + 64 + publicLen d.ρ + (j - 1) * (boxLen d.ρ.T + 4627)) (boxLen d.ρ.T)))
    (part (bytes data.val) (head.val.length + 64 + publicLen d.ρ + (j - 1) * (boxLen d.ρ.T + 4627) + boxLen d.ρ.T) 4627))
  split
  swap
  · next n => exact (spec_ok _).2 (by rw [need_neg fun p => n (all.2 p)]; rfl)
  next n =>
  rw [need_pos (all.1 n), ok_then]
  have lk : boxes.val.length = d.ρ.T := by simpa using congrArg List.length hk
  refine (spec_ok _).2 ⟨hu, hg, hρ, lk, fun a h => ?_⟩
  have h : a < boxes.val.length := h
  have e : bytes boxes.val[a].val = part (bytes data.val) (head.val.length + 64 + publicLen d.ρ + a * (boxLen d.ρ.T + 4627))
      (boxLen d.ρ.T) := (owned_at h).symm.trans (by
    rw [hk, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (lk ▸ h)]; rfl)
  refine ⟨e, ?_⟩
  have room : a * (boxLen d.ρ.T + 4627) + (boxLen d.ρ.T + 4627) ≤ d.ρ.T * (boxLen d.ρ.T + 4627) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (lk ▸ h)
  rw [← bytes_length, e]
  simp only [part, List.length_take, List.length_drop, bytes_length]
  omega
theorem group_spec (C : Computes φ) (desc data : Slice U8) :
    record.group desc data ⦃ (Gives IsGroup · ((·.2.1.g) <$> check φ (bytes desc.val) (bytes data.val))) ⦄ := by
  unfold record.group
  rw [map_eq_pure_bind]
  exact spec_bind (check_spec C desc data) fun r hr => try_gives hr (fun e => leave e) fun x z h _ => (spec_ok _).2 h.2.1.group
theorem from_bind {α β : Type} {s : Except Why α} {f : α → Except Why β} {z} (h : (s >>= f) = .ok z) : ∃ a, s = .ok a ∧ f a = .ok z := by
  cases s with
  | error w => cases h
  | ok a => exact ⟨a, rfl, h⟩
theorem digest_read {desc d} (h : describe φ desc = .ok d) : 70 ≤ desc.length ∧ part desc 6 64 = d.ρ.digest φ := by
  obtain ⟨_, l, h1⟩ := from_bind h
  obtain ⟨ρ, -, h2⟩ := from_bind h1
  obtain ⟨_, -, h3⟩ := from_bind h2
  obtain ⟨_, n, h4⟩ := from_bind h3
  obtain ⟨_, -, h5⟩ := from_bind h4
  obtain ⟨_, -, h6⟩ := from_bind h5
  cases h6
  constructor <;> by_contra c
  · rw [need_neg c] at l; cases l
  · rw [need_neg c] at n; cases n
theorem digest_in {desc data d m box} (h : check φ desc data = .ok (d, m, box)) : 70 ≤ desc.length ∧ part desc 6 64 = d.ρ.digest φ := by
  obtain ⟨d', e, k⟩ := from_bind h
  iterate 4 obtain ⟨_, -, k⟩ := from_bind k
  cases k
  exact digest_read e
theorem unboxed_group {seed d m box w} (h : unboxed φ seed d m box = .ok w) : w.g = m.g := by
  iterate 6 obtain ⟨_, -, h⟩ := from_bind h
  cases h; rfl
theorem named_ok (C : Computes φ) {s w} (h : IsSigner s w) (desc : Slice U8) (l : 70 ≤ desc.length) (e : part (bytes desc.val) 6 64 = w.g.ρ.digest φ) :
    recover.named s desc ⦃ (· = .Ok s) ⦄ := by
  unfold recover.named
  refine spec_bind (digest_spec C h.group.row) fun a ha => ?_
  simp only [lift, bind_tc_ok]
  step as ⟨u, eu, _⟩
  step as ⟨b, hb⟩
  rw [eu, to_slice_val, ← bytes_inj, ha, List.slice, bytes_take, bytes_drop] at hb
  rw [if_pos (hb.2 e.symm)]
  exact (spec_ok _).2 rfl
theorem recover_spec (C : Computes φ) (s) (desc data : Slice U8) :
    recover.recover s desc data ⦃ (Gives IsSigner · (recover φ (bytes s.val) (bytes desc.val) (bytes data.val))) ⦄ := by
  unfold recover.recover recover
  refine spec_bind (check_spec C desc data) fun r hr => try_gives hr (fun e => leave e) fun x ⟨d, g, box⟩ ⟨hd, hg, hρ, lk, hb⟩ ec => ?_
  dsimp only at hd hg hρ lk hb ⊢
  refine spec_bind (Pₘ := (Gives IsSigner · (unboxed φ (bytes s.val) d g box))) ?_ fun r hr => ?_; swap
  · obtain ⟨l, ed⟩ := digest_in ec
    generalize eu : unboxed φ (bytes s.val) d g box = z at hr ⊢
    rcases r with a | e <;> rcases z with w | b
    · exact hr.elim
    · exact spec_mono (named_ok C hr desc (by simpa using l) (by rw [unboxed_group eu, hρ]; exact ed)) fun r e => e ▸ hr
    · exact (spec_ok _).2 rfl
    · exact hr.elim
  unfold recover.opened unboxed
  have hT := hd.row.sizes.T
  refine spec_bind (party_of_spec C hd s) fun r hr => try_gives hr (fun e => leave e) fun i j ⟨hi, h1, h2⟩ _ => ?_
  subst hi
  simp only [lift, bind_tc_ok]
  have v : (core.convert.num.FromUsizeU16.from i).val = i.val := by simp
  step as ⟨i1, e1⟩
  step as ⟨b, eb⟩
  obtain ⟨p, l⟩ := hb i1.val (by omega)
  rw [← eb, show i1.val + 1 = i.val by omega] at p
  rw [← eb, boxLen] at l
  refine spec_bind (open_box_spec C s x.made.g.gid i b.deref (by simp only [Slice.length, deref_val]; omega)) fun r hr => ?_
  rw [deref_val, p, hg.group.names.2.1] at hr
  refine try_gives hr (fun e => leave e) fun w z ⟨hw, lw⟩ _ => ?_
  refine spec_mono (load_spec C hg i (by rw [hρ]; omega) w.deref ?_) fun r hr => by rwa [deref_val, show bytes w.val = z from hw] at hr
  have lw : w.val.length = b.val.length - 64 := by simpa using lw
  simp only [Slice.length, deref_val, hρ]; omega
end Refine.RimeEarned.FixedSet

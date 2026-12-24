import Refine.RimeEarned.Proof.Session.Late.Tools
import Refine.RimeEarned.Proof.Session.Late.Replies
/-! # The list of attempts, its flags, its picks and its erasure -/
noncomputable section
namespace Refine.RimeEarned.Late
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {sx : signer.Signer} {a : Signer} {y : process.Process} {p : Process}

/-- The n numbers of two bytes with which b starts. -/
def halves (b : Bytes) (n : ℕ) : List ℕ := (List.range n).map fun i => num b (2 * i) 2
theorem halves_succ (u v : Fin 256) (b : Bytes) (n : ℕ) : halves (u :: v :: b) (n + 1) = number [u, v] :: halves b n := by
  simp only [halves, List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl
theorem le_two_number (u v : Fin 256) : le 2 (number [u, v]) = [u, v] := by
  have := u.isLt
  have := v.isLt
  simp only [le_succ, number_cons, show number [] = 0 from rfl, show ∀ k, le 0 k = [] from fun _ => rfl, List.cons.injEq, and_true]
  exact ⟨Fin.ext (by simp only [Fin.val_ofNat]; omega), Fin.ext (by simp only [Fin.val_ofNat]; omega)⟩
theorem halves_enc : ∀ (n : ℕ) (b : Bytes), b.length = 2 * n → (halves b n).flatMap (le 2) = b
  | 0, b, h => by rw [List.length_eq_zero_iff.1 h]; rfl
  | n + 1, u :: v :: b, h => by
    rw [halves_succ, List.flatMap_cons, le_two_number, halves_enc n b (by simp at h; omega)]; rfl
  | _ + 1, [], h | _ + 1, [_], h => by simp at h; try omega
theorem enc_halves (l : List ℕ) (h : ∀ j ∈ l, j < 65536) : halves (l.flatMap (le 2)) l.length = l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have e : number (le 2 j) = j := by rw [number_le]; exact Nat.mod_eq_of_lt (h j (by simp))
    rw [List.flatMap_cons, List.length_cons]
    rw [le_succ, le_succ] at e ⊢
    exact (halves_succ _ _ _ _).trans (congrArg₂ List.cons e (ih fun i hi => h i (by simp [hi])))
theorem Rising.length {K l} (h : Rising K l) : l.length ≤ K := by
  have := (List.subperm_of_subset (l₂ := List.range K) (h.2.1.imp ne_of_lt) fun j hj => List.mem_range.2 (h.2.2 j hj)).length_le
  simpa using this
theorem rising_of {K l b} (hK : K ≤ 337) (h : Rising K l) (e : l.flatMap (le 2) = b) : b.length = 2 * l.length ∧ l = halves b (b.length / 2) := by
  have := enc_length l
  rw [e] at this
  refine ⟨this, ?_⟩
  rw [show b.length / 2 = l.length by omega, ← e, enc_halves l fun j hj => by have := h.2.2 j hj; omega]
theorem take_list_loop (b : Slice U8) (k n : Usize) (fine : Bool) (hn : 2 * n.val ≤ b.val.length) :
    session.take_list_loop ⟨0#usize, n⟩ b k (alloc.vec.Vec.new Usize) fine 0#usize ⦃ r => nats r.1.val = halves (bytes b.val) n.val ∧
      (r.2 = true ↔ fine = true ∧ (halves (bytes b.val) n.val).Pairwise (· < ·) ∧ ∀ j ∈ halves (bytes b.val) n.val, j < k.val) ⦄ := by
  have big := usize_big
  have lb := b.property
  unfold session.take_list_loop
  refine index_loop _ (fun m (s : alloc.vec.Vec Usize × Bool × Usize) => nats s.1.val = halves (bytes b.val) m ∧
    (s.2.1 = true ↔ fine = true ∧ (halves (bytes b.val) m).Pairwise (· < ·) ∧ ∀ j ∈ halves (bytes b.val) m, j < k.val) ∧
    ((halves (bytes b.val) m).Pairwise (· < ·) → ∀ j, s.2.2.val ≤ j ↔ ∀ i ∈ halves (bytes b.val) m, i < j)) _ _ _ _ (by simp)
    ⟨rfl, by simp [halves], by simp [halves]⟩ ?_ ?_
  · rintro m it it' ⟨out, f, least⟩ hm e ⟨a1, a2, a3⟩
    dsimp only at a1 a2 a3
    unfold session.take_list_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    simp only [lift, bind_tc_ok]
    generalize ej : core.convert.num.FromUsizeU16.from (core.num.U16.from_le_bytes (Array.make 2#usize [i1, i4])) = j
    have e1 : j.val = number (bytes [i1, i4]) := by
      rw [← ej]; exact (core.convert.num.FromUsizeU16.from_val_eq _).trans (u16_from_le _)
    have bj : j.val < 65536 := by have := number_lt (bytes [i1, i4]); rw [e1]; simpa using this
    have e2 : j.val = num (bytes b.val) (2 * m.val) 2 := by
      rw [e1, num, ← late_bytes_part, part, List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega), h1, h4]
      simp only [hi, h3, h2]; rfl
    have hs : halves (bytes b.val) (m.val + 1) = halves (bytes b.val) m.val ++ [j.val] := by
      rw [halves, List.range_succ, List.map_append, e2]; rfl
    have lo : out.val.length = m.val := by rw [← nats_length, a1]; simp [halves]
    refine spec_bind (Pₘ := fun r => r = true ↔ least.val ≤ j.val ∧ j.val < k.val) ?_ fun b1 hb1 => ?_
    · split
      · next h => simp only [spec_ok, decide_eq_true_iff]; exact ⟨fun g => ⟨h, g⟩, fun g => g.2⟩
      · next h => simp only [spec_ok]; exact ⟨fun g => (by cases g), fun g => absurd g.1 h⟩
    step as ⟨least1, hl⟩
    step as ⟨out1, ho⟩
    rw [hs]
    refine ⟨_, rfl, by rw [ho, nats_append, a1]; rfl, ?_, fun p t => ?_⟩
    · simp only [Bool.and_eq_true, a2, hb1, List.pairwise_append, List.mem_append, List.mem_singleton, List.pairwise_singleton,
        forall_eq, true_and, or_imp, forall_and]
      exact ⟨fun ⟨⟨g1, g2, g3⟩, g4, g5⟩ => ⟨g1, ⟨g2, (a3 g2 _).1 g4⟩, g3, g5⟩,
        fun ⟨g1, ⟨g2, g4⟩, g3, g5⟩ => ⟨⟨g1, g2, g3⟩, (a3 g2 _).2 g4, g5⟩⟩
    · simp only [List.pairwise_append, List.mem_singleton, forall_eq] at p
      simp only [hl, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
      exact ⟨fun g => ⟨fun i hi => (p.2.2 i hi).trans g, g⟩, fun g => g.2⟩
  · rintro it it' ⟨out, f, least⟩ e ⟨a1, a2, -⟩
    unfold session.take_list_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a1, a2⟩
theorem take_list_spec (b : Slice U8) (k : Usize) (hk : k.val ≤ 337) : session.take_list b k
    ⦃ (Gives (nats ·.val = ·) · (must .malformed (decode (Rising k.val) (·.flatMap (le 2)) (bytes b.val)))) ⦄ := by
  have big := usize_big
  unfold session.take_list
  step as ⟨i1, h1⟩
  split
  · next h =>
    rw [decode_none fun l hl e => by
      have := (rising_of hk hl e).1; have := hl.length; rw [bytes_length] at *; scalar_tac]
    exact (spec_ok _).2 rfl
  step as ⟨i3, h3⟩
  refine spec_bind (Pₘ := fun r => r = true ↔ b.val.length % 2 = 0 ∧ b.val ≠ []) ?_ fun fine hf => ?_
  · split
    · next h =>
      step as ⟨b1, hb1⟩
      have : b.val.length % 2 = 0 := by scalar_tac
      simp [this, hb1]
    · next h =>
      have : ¬ b.val.length % 2 = 0 := by scalar_tac
      simp [this]
  step as ⟨i5, h5⟩
  have h5 : i5.val = (bytes b.val).length / 2 := by rw [h5]; simp
  refine spec_bind (take_list_loop b k i5 fine (by rw [h5, bytes_length]; omega)) fun ⟨out, f⟩ ⟨g1, g2⟩ => ?_
  dsimp only at g1 g2
  rw [h5, hf] at g2
  rw [h5] at g1
  simp only [uncurry_apply_pair]
  split
  · next h =>
    obtain ⟨⟨p1, p2⟩, p3, p4⟩ := g2.1 h
    have l : (bytes b.val).length = 2 * ((bytes b.val).length / 2) := by rw [bytes_length]; omega
    have ne : halves (bytes b.val) ((bytes b.val).length / 2) ≠ [] := fun e => p2 (by
      have := halves_enc _ _ l; rw [e] at this; exact bytes_injective this.symm)
    rw [decode_some (v := halves _ _) ⟨ne, p3, p4⟩ (halves_enc _ _ l) fun u hu e => (rising_of hk hu e).2]
    exact (spec_ok _).2 g1
  · next h =>
    rw [decode_none fun l hl e => h (by
      obtain ⟨p1, p2⟩ := rising_of hk hl e
      rw [g2, ← p2]
      have := List.length_pos_iff.2 hl.1
      rw [bytes_length] at p1
      exact ⟨⟨by omega, List.length_pos_iff.1 (by omega)⟩, hl.2⟩)]
    exact (spec_ok _).2 rfl

theorem flagged_spec (ready : Slice (Option session.Ready)) (list : Slice Usize) {f : ℕ → Option Ready}
    (hl : ∀ j ∈ nats list.val, j < ready.val.length) (hr : ∀ j < ready.val.length, Option.Rel (IsReady ρ) ready.val[j]! (f j)) :
    session.flagged ready list ⦃ r => r.val = (nats list.val).countP (f · |>.isSome) ⦄ := by
  have big := list.property
  unfold session.flagged session.flagged_loop
  refine index_loop _ (fun m (s : Usize) => s.val ≤ m ∧ s.val = ((nats list.val).take m).countP (f · |>.isSome)) _ _ _ _ (by simp)
    ⟨le_rfl, by simp⟩ ?_ ?_
  · rintro m it it' s hm e ⟨a1, a2⟩
    have hm : m.val < list.val.length := by simpa using hm
    have hm' : m.val < (nats list.val).length := by simpa using hm
    unfold session.flagged_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    have ei : (nats list.val)[m.val] = i.val := by simp [nats, hi]
    have li : i.val < ready.val.length := hl _ (ei ▸ List.getElem_mem hm')
    refine spec_bind (late_slice_index ready i li) fun o ho => ?_
    have h := hr _ li
    rw [← ho] at h
    rw [List.take_succ_eq_append_getElem hm', ei, List.countP_append, List.countP_singleton, ← a2]
    simp only [lift, bind_tc_ok]
    have hc : (core.convert.num.FromUsizeBool.from o.isSome).val = if (f i.val).isSome then 1 else 0 := by
      generalize f i.val = z at h; cases h <;> rfl
    have : (core.convert.num.FromUsizeBool.from o.isSome).val ≤ 1 := by rw [hc]; split <;> omega
    refine spec_bind (Usize.add_spec (x := s) (y := core.convert.num.FromUsizeBool.from o.isSome) (by omega)) fun s1 hs1 => ?_
    exact (spec_ok _).2 ⟨_, rfl, by omega, by rw [hs1, hc]⟩
  · rintro it it' s e ⟨-, a2⟩
    unfold session.flagged_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at a2⟩
theorem picks_spec (ready : Slice (Option session.Ready)) (list : Slice Usize) {f : ℕ → Option Ready} (h4 : list.val.length ≤ 16)
    (hl : ∀ j ∈ nats list.val, j < ready.val.length ∧ (f j).isSome)
    (hr : ∀ j < ready.val.length, Option.Rel (IsReady ρ) ready.val[j]! (f j)) : session.picks ready list ⦃ r => r.val.length ≤ 2 ^ 13 ∧
      bytes r.val = (nats list.val).flatMap fun j => picked ((f j).getD default).ctilde ((f j).getD default).c ⦄ := by
  unfold session.picks session.picks_loop
  refine index_loop _ (fun m (s : alloc.vec.Vec U8) => s.val.length ≤ 320 * m ∧
    bytes s.val = ((nats list.val).take m).flatMap fun j => picked ((f j).getD default).ctilde ((f j).getD default).c) _ _ _ _ (by simp)
    ⟨le_rfl, by simp⟩ ?_ ?_
  · rintro m it it' s hm e ⟨a1, a2⟩
    have hm : m.val < list.val.length := by simpa using hm
    have hm' : m.val < (nats list.val).length := by simpa using hm
    unfold session.picks_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    have ei : (nats list.val)[m.val] = i.val := by simp [nats, hi]
    have ⟨li, fi⟩ := hl _ (ei ▸ List.getElem_mem hm')
    refine spec_bind (late_slice_index ready i li) fun o ho => ?_
    have h := hr _ li
    rw [← ho] at h
    rw [List.take_succ_eq_append_getElem hm', ei, List.flatMap_append, List.flatMap_singleton]
    generalize f i.val = z at h fi
    cases h with
    | none => cases fi
    | @some u z h =>
      simp only
      have lc : (alloc.vec.Vec.deref u.ctilde).val.length ≤ 64 := by rw [deref_val, ← bytes_length, h.ctilde.1]; exact h.ctilde.2
      refine spec_bind (put_pick_spec _ lc h.c s (by show s.val.length ≤ _; omega)) fun s1 ⟨b1, b2⟩ => ?_
      have b2 : s1.val.length = s.val.length + (alloc.vec.Vec.deref u.ctilde).val.length + 256 := b2
      exact (spec_ok _).2 ⟨_, rfl, by omega, by rw [b1, a2, deref_val, h.ctilde.1]; rfl⟩
  · rintro it it' s e ⟨a1, a2⟩
    unfold session.picks_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simp at a1; omega, by rwa [List.take_of_length_le (by simp)] at a2⟩
theorem erase_all (ready : alloc.vec.Vec (Option session.Ready)) (list : alloc.vec.Vec Usize) (hl : ∀ j ∈ nats list.val, j < ready.val.length) :
    session.respond_step_loop ⟨0#usize, alloc.vec.Vec.len list⟩ ready list ⦃ r => r.val.length = ready.val.length ∧
      ∀ j, r.val[j]! = if j ∈ nats list.val then none else ready.val[j]! ⦄ := by
  unfold session.respond_step_loop
  refine index_loop _ (fun m (s : alloc.vec.Vec (Option session.Ready)) => s.val.length = ready.val.length ∧
    ∀ j, s.val[j]! = if j ∈ (nats list.val).take m then none else ready.val[j]!) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro m it it' v hm e ⟨a1, a2⟩
    have hm : m.val < list.val.length := by simpa using hm
    have hm' : m.val < (nats list.val).length := by simpa using hm
    unfold session.respond_step_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    have ei : (nats list.val)[m.val] = i.val := by simp [nats, hi]
    have li : i.val < ready.val.length := hl _ (ei ▸ List.getElem_mem hm')
    rw [List.take_succ_eq_append_getElem hm', ei]
    step as ⟨o, back, _, hb⟩
    refine ⟨_, rfl, by simp [hb, a1], fun j => ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq, late_get_set _ _ _ _ (by omega), a2]
    by_cases c : j = i.val
    · rw [if_pos c, if_pos (by simp [c])]
    · rw [if_neg c]; exact if_congr (by simp [c]) rfl rfl
  · rintro it it' v e ⟨a1, a2⟩
    unfold session.respond_step_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at a2
    exact (spec_ok _).2 ⟨_, rfl, a1, a2⟩
theorem asked_spec (b : Slice U8) : session.asked b ⦃ r => r.val = ((bytes b.val).length - 73) / 2 ⦄ := by
  unfold session.asked
  simp only [head_val, bind_tc_ok, bytes_length]
  split
  · step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    scalar_tac
  · refine (spec_ok _).2 ?_
    scalar_tac
end Refine.RimeEarned.Late

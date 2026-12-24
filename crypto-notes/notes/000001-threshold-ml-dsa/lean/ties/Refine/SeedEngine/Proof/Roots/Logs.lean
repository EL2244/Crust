import Refine.SeedEngine.Proof.Roots.Math
import Refine.SeedEngine.Proof.Roots.Base
/-! # The table of logarithms -/
noncomputable section
namespace Refine.SeedEngine.Proof.Roots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine

/-- The slot at which the search for x starts. -/
def hashed (x : ℕ) : ℕ := x * 2654435761 % 2 ^ 32 / 2 ^ 17
/-- From slot h on, d slots are taken and the next one holds v. -/
def Finds (s : List U16) (v h d : ℕ) : Prop := (s[(h + d) % 32768]!).val = v ∧ ∀ c < d, (s[(h + c) % 32768]!).val ≠ 0
/-- The table holds the first k powers, and the search for each ends at its slot or before. -/
structure Table (k : ℕ) (powers : List U32) (slots : List U16) : Prop where
  (len : powers.length = k) (pow : ∀ j < k, IsQ powers[j]! (T ^ j)) (size : slots.length = 32768)
  (le : ∀ i : ℕ, (slots[i]!).val ≤ k) (taken : slots.countP (fun s => s.val != 0) ≤ k)
  (finds : ∀ j < k, ∃ d, Finds slots (j + 1) (hashed (T ^ j).val) d)

theorem slot_spec (x : U32) : roots.Logs.slot x ⦃ r => r.val = hashed x.val ∧ r.val < 32768 ⦄ := by
  unfold roots.Logs.slot
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  have e : i.val = hashed x.val := by
    rw [hi, core.num.U32.wrapping_mul_val_eq, Refine.Mldsa.size32, Nat.shiftRight_eq_div_pow]; rfl
  have l : hashed x.val < 32768 := by unfold hashed; omega
  have c : (UScalar.cast .Usize i).val = i.val := by scalar_tac
  omega
theorem next_spec {β : Type} (a : Usize) (h : a.val < 32768) (f : Usize → Result β) (post : β → Prop)
    (hf : ∀ b : Usize, b.val = (a.val + 1) % 32768 → f b ⦃ post ⦄) :
    (do let i ← a + 1#usize; let n ← 1#usize <<< 15#i32; let b ← i % n; f b) ⦃ post ⦄ := by
  have := @usize_big
  step as ⟨i, hi⟩
  step as ⟨n, hn⟩
  · rcases System.Platform.numBits_eq with e | e <;> simp [e]
  have hn' : n.val = 32768 := by
    rw [hn]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.size, Usize.numBits, e]
  step as ⟨b, hb⟩
  exact hf b (by rw [hb, hi, hn'])

/-- The search for a free slot. -/
theorem free_spec (slots : alloc.vec.Vec U16) (a : Usize) (hl : slots.val.length = 32768) (ha : a.val < 32768)
    (hc : slots.val.countP (fun s => s.val != 0) < 32768) :
    roots.Logs.new_loop0_loop0 slots a ⦃ r => ∃ c, r.val = (a.val + c) % 32768 ∧ Finds slots.val 0 a.val c ⦄ := by
  obtain ⟨z, hz, z0⟩ : ∃ z < 32768, (slots.val[z]!).val = 0 := by
    by_contra n
    have : slots.val.countP (fun s => s.val != 0) = slots.val.length := List.countP_eq_length.2 fun s hs => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
      have := fun z => n ⟨i, by omega, z⟩
      rw [getElem!_pos slots.val i hi] at this
      simpa using this
    omega
  unfold roots.Logs.new_loop0_loop0
  refine probe_loop _ (fun d x => ∃ c, x.val = (a.val + c) % 32768 ∧ (∀ c' < c, (slots.val[(a.val + c') % 32768]!).val ≠ 0) ∧
    (slots.val[(x.val + d) % 32768]!).val = 0) _ ?_ (z + 32768 - a.val) a ⟨0, by omega, by simp, ?_⟩
  · rintro d x ⟨c, e, h1, h2⟩
    have hx : x.val < 32768 := by omega
    simp only [roots.Logs.new_loop0_loop0.body, vget slots x (by omega), bind_tc_ok]
    split
    · rename_i t
      rw [bne_val] at t
      have t' : (slots.val[x.val]!).val ≠ 0 := t
      refine next_spec x hx _ _ fun b hb => ?_
      have d0 : d ≠ 0 := by rintro rfl; rw [Nat.add_zero, Nat.mod_eq_of_lt hx] at h2; exact t' h2
      rw [spec_ok]
      refine .inl ⟨b, d - 1, rfl, by omega, c + 1, by omega, fun c' hc' => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with l | rfl
        · exact h1 _ l
        · rwa [← e]
      · rwa [show (b.val + (d - 1)) % 32768 = (x.val + d) % 32768 by omega]
    · rename_i t
      rw [bne_val, not_not] at t
      rw [spec_ok]
      exact .inr ⟨x, rfl, c, e, by rw [← e]; exact t, h1⟩
  · rwa [show (a.val + (z + 32768 - a.val)) % 32768 = z by omega]

theorem Table.insert {k : ℕ} {p : List U32} {s : List U16} (h : Table k p s) {x : U32} (hx : IsQ x (T ^ k)) {v : U16}
    (hv : v.val = k + 1) {c : ℕ} (hc : Finds s 0 (hashed x.val) c) : Table (k + 1) (p ++ [x]) (s.set ((hashed x.val + c) % 32768) v) := by
  have hs := h.size
  have hp : (hashed x.val + c) % 32768 < s.length := by omega
  have keep : ∀ i : ℕ, (s[i]!).val ≠ 0 → (s.set ((hashed x.val + c) % 32768) v)[i]! = s[i]! := fun i hi =>
    set_other _ (fun e => hi (by rw [← e]; exact hc.1)) _
  refine ⟨by simp [h.len], fun j hj => ?_, by simpa using hs, fun i => ?_, ?_, fun j hj => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with l | rfl
    · rw [push_before (h.len ▸ l)]; exact h.pow j l
    · have := push_last p x
      rw [h.len] at this
      rwa [this]
  · by_cases e : (hashed x.val + c) % 32768 = i
    · rw [← e, set_same hp]; omega
    · rw [set_other _ e]; exact (h.le i).trans (Nat.le_succ _)
  · have := h.taken
    rw [List.countP_set hp]
    split_ifs <;> omega
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with l | rfl
    · obtain ⟨d, f1, f2⟩ := h.finds j l
      exact ⟨d, by rw [keep _ (by omega), f1], fun c' hc' => by rw [keep _ (f2 c' hc')]; exact f2 c' hc'⟩
    · rw [← isQ_val hx]
      exact ⟨c, by rw [set_same hp, hv], fun c' hc' => by rw [keep _ (hc.2 c' hc')]; exact hc.2 c' hc'⟩

theorem twos : IsQ roots.TWOS T := by
  have : roots.TWOS.val = 1938117 := by unfold roots.TWOS; rfl
  exact ⟨by rw [this]; norm_num, by rw [res, this]; rfl⟩

theorem new_spec : roots.Logs.new ⦃ r => Table 8192 r.powers.val r.slots.val ⦄ := by
  have := @usize_big
  unfold roots.Logs.new
  step as ⟨n, hn⟩
  · rcases System.Platform.numBits_eq with e | e <;> simp [e]
  have hn' : n.val = 32768 := by
    rw [hn]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.size, Usize.numBits, e]
  refine spec_bind (alloc.vec.from_elem_spec core.clone.CloneU16 0#u16 n rfl) fun slots hs => ?_
  have L : roots.Logs.new_loop0 ⟨0#usize, 8192#usize⟩ (alloc.vec.Vec.with_capacity U32 8192#usize) slots 1#u32 ⦃ r =>
      Table 8192 r.1.val r.2.val ⦄ := by
    unfold roots.Logs.new_loop0
    refine index_loop _ (fun k s => Table k s.1.val s.2.1.val ∧ IsQ s.2.2 (T ^ k)) _ _ _ _ (by simp) ⟨?_, ?_⟩ ?_ ?_
    · refine ⟨rfl, fun j hj => by simp at hj, by show slots.val.length = _; rw [hs.1, List.length_replicate, hn'], fun i => ?_, ?_, fun j hj => by simp at hj⟩
      · show (slots.val[i]!).val ≤ 0
        rw [hs.1, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
        split <;> rfl
      · show slots.val.countP _ ≤ 0
        rw [hs.1, List.countP_replicate]; simp
    · exact ⟨by simp, by simp [res]⟩
    · rintro i it it' ⟨p, s, x⟩ hi e ⟨h, hx⟩
      dsimp only at h hx
      have hi : i.val < 8192 := hi
      have h1 := h.len
      have h2 := h.size
      have h3 := h.taken
      simp only [roots.Logs.new_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (slot_spec x) fun a ha => ?_
      refine spec_bind (free_spec s a h2 ha.2 (by omega)) ?_
      rintro b ⟨c, eb, hc⟩
      step as ⟨j, hj⟩
      simp only [vmut' s b (by omega), lift, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨p', hp'⟩
      refine spec_bind (mulq hx twos) fun y hy => ?_
      rw [spec_ok]
      refine ⟨_, rfl, ?_, by rw [pow_succ]; exact hy⟩
      dsimp only
      rw [hp', alloc.vec.Vec.set_val_eq, eb, ha.1]
      exact h.insert hx (by rw [UScalar.cast_val_eq, hj]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 16; omega)) (ha.1 ▸ hc)
    · rintro it it' ⟨p, s, x⟩ e ⟨h, -⟩
      simp only [roots.Logs.new_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, h⟩
  refine spec_bind L ?_
  rintro ⟨p, s⟩ h
  exact (spec_ok ..).2 h

/-- The search for a member of the group ends at its logarithm. -/
theorem of_spec (t : roots.Logs) (x : U32) (h : Table 8192 t.powers.val t.slots.val) {j : ℕ} (hj : j < 8192) (hx : IsQ x (T ^ j)) :
    roots.Logs.of t x ⦃ r => r.val < 8192 ∧ T ^ r.val = T ^ j ⦄ := by
  have h1 := h.len
  have h2 := h.size
  have cast : ∀ s : U16, (UScalar.cast .Usize s).val = s.val := fun s => by scalar_tac
  unfold roots.Logs.of
  refine spec_bind (slot_spec x) fun a ha => ?_
  obtain ⟨d, hd⟩ := h.finds j hj
  rw [← isQ_val hx, ← ha.1] at hd
  have L : roots.Logs.of_loop t x a ⦃ r => r.1 = t.slots ∧ r.2.val < 32768 ∧ (t.slots.val[r.2.val]!).val ≠ 0 ∧
      t.powers.val[(t.slots.val[r.2.val]!).val - 1]! = x ⦄ := by
    unfold roots.Logs.of_loop
    refine probe_loop _ (fun d b => b.val < 32768 ∧ Finds t.slots.val (j + 1) b.val d) _ ?_ d a ⟨ha.2, hd⟩
    rintro d b ⟨hb, f1, f2⟩
    have nz : (t.slots.val[b.val]!).val ≠ 0 := by
      rcases Nat.eq_zero_or_pos d with rfl | p
      · rw [Nat.add_zero, Nat.mod_eq_of_lt hb] at f1; omega
      · have := f2 0 p
        rwa [Nat.add_zero, Nat.mod_eq_of_lt hb] at this
    have le := h.le b.val
    have c := cast t.slots.val[b.val]!
    simp only [roots.Logs.of_loop.body, vget t.slots b (by omega), lift, bind_tc_ok]
    step as ⟨i, hi⟩
    have hi' : i.val = (t.slots.val[b.val]!).val - 1 := by omega
    simp only [vget' t.powers i (by omega), bind_tc_ok]
    split
    · rename_i m
      rw [bne_val] at m
      refine next_spec b hb _ _ fun b' hb' => ?_
      have d0 : d ≠ 0 := by
        rintro rfl
        rw [Nat.add_zero, Nat.mod_eq_of_lt hb] at f1
        exact m (by rw [show i.val = j by omega, isQ_val (h.pow j hj), isQ_val hx])
      rw [spec_ok]
      refine .inl ⟨b', d - 1, rfl, by omega, by omega, ?_, fun c hc => ?_⟩
      · rwa [show (b'.val + (d - 1)) % 32768 = (b.val + d) % 32768 by omega]
      · rw [show (b'.val + c) % 32768 = (b.val + (c + 1)) % 32768 by omega]; exact f2 _ (by omega)
    · rename_i m
      rw [bne_val, not_not, ← eq_val] at m
      rw [spec_ok]
      exact .inr ⟨_, rfl, rfl, hb, nz, hi' ▸ m⟩
  refine spec_bind L ?_
  rintro ⟨v, b⟩ ⟨rfl, hb, nz, m⟩
  dsimp only at hb nz m
  have le := h.le b.val
  have c := cast t.slots.val[b.val]!
  simp only [Std.uncurry_apply_pair, vget t.slots b (by omega), lift, bind_tc_ok]
  step as ⟨i, hi⟩
  have hi' : i.val = (t.slots.val[b.val]!).val - 1 := by omega
  have := h.pow i.val (by omega)
  rw [hi', m] at this
  exact ⟨by omega, by rw [hi', ← this.2, hx.2]⟩

end Refine.SeedEngine.Proof.Roots

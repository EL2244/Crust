import FaestRefine.Proof.Basic
import FaestRefine.Proof.WiresSpec
/-! quicksilver.rs: the functions on bytes and states -/
namespace FaestRefine.Wires
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Enc TfCore faest tf_core
variable {Δ : K}

abbrev Arr (n : Usize) := Std.Array K n
abbrev State := Std.Array (Arr 8#usize) 16#usize
/-- The byte that eight elements stand for. -/
def up (a : Arr 8#usize) : B := U (a.val[·]!)
/-- The bytes of `s` are `f 0 … f 15`. -/
def St (s : State) (f : Nat → B) : Prop := ∀ i < 16, up s.val[i]! = f i
def Bases (b : Std.Array (Arr 8#usize) 8#usize) : Prop := ∀ j < 8, ∀ i < 8, b.val[j]!.val[i]! = root j ^ i
/-- Byte `i` of the witness. -/
def wit (s : Slice K) (i : Nat) : B := U fun j => s.val[8 * i + j]!

section arrays
variable {T : Type} [Inhabited T] {N : Usize}
@[scoped step] theorem index_spec (a : Std.Array T N) (i : Usize) (h : i.val < N.val) :
    a.index_usize i ⦃ x => x = a.val[i.val]! ⦄ := by
  step with Array.index_usize_spec; simp [*]
@[scoped step] theorem index_mut_spec (a : Std.Array T N) (i : Usize) (h : i.val < N.val) :
    a.index_mut_usize i ⦃ x back => x = a.val[i.val]! ∧ back = a.set i ⦄ := by
  step with Array.index_mut_usize_spec; simp [*]
@[scoped step] theorem vec_index_spec (a : alloc.vec.Vec T) (i : Usize) (h : i.val < a.val.length) :
    a.index_usize i ⦃ x => x = a.val[i.val]! ⦄ := by
  step with alloc.vec.Vec.index_usize_spec; simp [*]
theorem get_set (a : Std.Array T N) (i : Usize) (v : T) (j : Nat) (h : i.val < N.val) :
    (a.set i v).val[j]! = if j = i.val then v else a.val[j]! := by
  split
  · simp [*]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ‹_›)]

/-- `fill_loop` over a whole array. -/
theorem fill_all (body : Span × Std.Array T N → Result (ControlFlow (Span × Std.Array T N) (Std.Array T N)))
    (P : ℕ → T → Prop) (s : Std.Array T N)
    (hs : ∀ (i : Usize) it it' (x : Std.Array T N), i.val < N.val → nextOf it = ok (some i, it') →
      (∀ j < i.val, P j x.val[j]!) → x.val[i.val]! = s.val[i.val]! →
      body (it, x) ⦃ r => ∃ v, P i.val v ∧ r = .cont (it', x.set i v) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, N⟩, s) ⦃ r => ∀ j < N.val, P j r.val[j]! ⦄ :=
  spec_mono (fill_loop body P _ N s (by simp) le_rfl
    (fun i it it' x _ hi e h h' => hs i it it' x hi e (fun j => h j (by simp)) (h' _ (.inr le_rfl))) hd)
    fun _ h j => h.1 j (by simp)
end arrays
attribute [-step] Array.index_usize_spec Array.index_mut_usize_spec alloc.vec.Vec.index_usize_spec

theorem dot_comb {a b : Arr 8#usize} {β : K} (h : ∀ i < 8, a.val[i]! = β ^ i) :
    (List.zipWith (· * ·) a.val b.val).sum = comb β (b.val[·]!) := by
  rw [← tab_eq (l := a.val) (n := 8) (f := (β ^ ·)) default (by simp) (by simpa using fun i hi => (h i hi).symm),
    ← tab_eq (l := b.val) (n := 8) (f := (b.val[·]!)) default (by simp) (by simp), zipWith_tab]
  simp only [tab, List.range_succ, comb]
  simp [GF.add_assoc, GF.add_zero]

@[scoped step] theorem alpha_spec : quicksilver.ALPHA ⦃ r => r = alpha8 128 ⦄ := by
  unfold quicksilver.ALPHA; step*; subst_vars; rfl

@[scoped step] theorem powers_spec (x : K) : quicksilver.powers x ⦃ r => ∀ i < 8, r.val[i]! = x ^ i ⦄ := by
  unfold quicksilver.powers quicksilver.powers_loop; step
  refine index_loop _ (fun k a => 0 < k ∧ ∀ i < k, a.val[i]! = x ^ i) _ _ _ _ (by simp) (by simp [*, GF.pow_zero]) ?_ ?_
  · intro i it it' a hi e ⟨h0, h⟩
    simp only [quicksilver.powers_loop.body, e]; step*
    refine ⟨_, rfl, by omega, fun j hj => ?_⟩
    simp only [*, get_set]
    split
    · rw [h _ (by omega), ← GF.pow_succ]; congr 1; omega
    · exact h j (by omega)
  · intro it it' a e h; simpa [quicksilver.powers_loop.body, e] using h.2

@[scoped step] theorem below_spec (i r : Usize) (hi : i.val < 16) (hr : r.val < 4) :
    quicksilver.below i r ⦃ t => t.val = below i.val r.val ∧ t.val < 16 ⦄ := by
  unfold quicksilver.below below; step*; omega

@[scoped step] theorem add_spec (a b : Arr 8#usize) :
    quicksilver.add a b ⦃ r => ∀ Δ, up r = (vz Δ).addByte (up a) (up b) ⦄ := by
  unfold quicksilver.add quicksilver.add_loop
  refine spec_mono (fill_all _ (fun i v => v = a.val[i]! + b.val[i]!) _ ?_ ?_) fun r h Δ => ?_
  · intro i it it' x hi e _ h
    simp only [quicksilver.add_loop.body, e]; step*
    simp only [*]
  · intro it it' a e; simp [quicksilver.add_loop.body, e]
  · rw [up, up, up, addByte_U]; exact U_congr h

@[scoped step] theorem constant_spec (c : U8) (Δ : K) :
    quicksilver.constant c Δ ⦃ r => up r = (vz Δ).cbyte ⟨c.bv⟩ ⦄ := by
  unfold quicksilver.constant quicksilver.constant_loop; step
  refine spec_mono (fill_all _ (fun i v => v = if c.bv.getLsbD i then Δ else 0) _ ?_ ?_) fun r h => ?_
  · intro i it it' x hi e _ _
    have (y : BitVec 8) : (y &&& 1#8 = 1#8) = (y.getLsbD 0 = true) := by revert y; decide
    simp only [quicksilver.constant_loop.body, e]; step*
    simp [*, UScalar.eq_equiv_bv_eq, -BitVec.getLsbD_eq_getElem]
  · intro it it' a e; simp [quicksilver.constant_loop.body, e]
  · rw [up, cbyte_U]; exact U_congr h

@[scoped step] theorem inverse_affine_spec (x : Arr 8#usize) (Δ : K) :
    quicksilver.inverse_affine x Δ ⦃ r => up r = (vz Δ).inverseAffine (up x) ⦄ := by
  unfold quicksilver.inverse_affine quicksilver.inverse_affine_loop
  have := fill_all (fun (it, y) => quicksilver.inverse_affine_loop.body x it y)
    (fun i v => v = x.val[(i + 7) % 8]! + x.val[(i + 5) % 8]! + x.val[(i + 2) % 8]!) x ?_ ?_
  · step with this as ⟨y, hy⟩; step*
    rw [up, up, inverseAffine_U]
    refine U_congr fun i hi => ?_
    simp (disch := simp) only [*, get_set]
    split <;> [skip; split] <;> simp_all [GF.add_zero]
  · intro i it it' y hi e _ _
    simp only [quicksilver.inverse_affine_loop.body, e]; step*
  · intro it it' a e; simp [quicksilver.inverse_affine_loop.body, e]

@[scoped step] theorem read_byte_spec (s : Slice K) (i : Usize) (h : 8 * i.val + 8 ≤ s.length) :
    quicksilver.read_byte s i ⦃ r => up r = wit s i.val ⦄ := by
  unfold quicksilver.read_byte; step*
  subst_vars
  rw [up, Array.from_slice_val _ _ (by scalar_tac)]
  exact U_congr fun j hj => by simp [*, List.slice, List.getElem!_eq_getElem?_getD]

@[scoped step] theorem bases_spec : quicksilver.bases ⦃ r => Bases r ⦄ := by
  unfold quicksilver.bases quicksilver.bases_loop; step; step as ⟨β, hβ⟩
  refine index_loop _ (fun k (b, β) => β = root k ∧ ∀ j < k, ∀ i < 8, b.val[j]!.val[i]! = root j ^ i) _ _ _ _ (by simp)
    ⟨by simp [*, root], by simp⟩ ?_ ?_
  · rintro i it it' ⟨b, β⟩ hi e ⟨rfl, h⟩
    simp only [quicksilver.bases_loop.body, e]; step*
    refine ⟨_, rfl, by simp only [*, root], fun j hj => ?_⟩
    simp only [*, get_set]
    split
    · simp +contextual only [*, implies_true]
    · exact h j (by omega)
  · rintro it it' ⟨b, β⟩ e ⟨-, h⟩
    simpa [quicksilver.bases_loop.body, e, Bases] using h

@[scoped step] theorem conjugates_spec (N : Usize) (b) (x : Arr 8#usize) (hb : Bases b) (hN : N.val ≤ 8) :
    quicksilver.conjugates N b x ⦃ r => ∀ j < N.val, r.val[j]! = comb (root j) (x.val[·]!) ⦄ := by
  unfold quicksilver.conjugates quicksilver.conjugates_loop; step
  refine fill_all _ (fun j v => v = comb (root j) (x.val[·]!)) _ ?_ ?_
  · intro i it it' y hi e _ _
    simp only [quicksilver.conjugates_loop.body, e]; step*
    simp only [*, dot_comb (hb i.val (by omega))]
  · intro it it' a e; simp [quicksilver.conjugates_loop.body, e]

theorem add_states_spec {a b : State} {f g} (ha : St a f) (hb : St b g) :
    quicksilver.add_states a b ⦃ r => St r fun i => (vz Δ).addByte (f i) (g i) ⦄ := by
  unfold quicksilver.add_states quicksilver.add_states_loop
  refine fill_all _ (fun i v => up v = (vz Δ).addByte (f i) (g i)) _ ?_ ?_
  · intro i it it' y hi e _ _
    simp only [quicksilver.add_states_loop.body, e]; step*
    exact ⟨a3, by simp only [*, ← ha _ hi, ← hb _ hi, a3_post Δ], by simp only [*]⟩
  · intro it it' a e; simp [quicksilver.add_states_loop.body, e]

theorem mix_bits_spec {s : State} {f} (h : St s f) : quicksilver.mix_bits s ⦃ r => St r (mix Δ f) ⦄ := by
  unfold quicksilver.mix_bits quicksilver.mix_bits_loop
  refine fill_all _ (fun i v => up v = mix Δ f i) _ ?_ ?_
  · intro i it it' y hi e _ _
    simp only [quicksilver.mix_bits_loop.body, e]; step*
    refine ⟨a7, ?_, by simp only [*]⟩
    have d : up (Array.make 8#usize [g, g2, g3, g5, g7, g8, g9, g10]) = (vz Δ).xtimeBits (up b) := by
      simp only [*, up, U, ZK.xtimeBits, Faest.Byte.ofFn, add_same]; rfl
    rw [mix, ← i1_post, ← i2_post, ← i3_post, ← h _ hi, ← h _ i1_post1, ← h _ i2_post1, ← h _ i3_post1, a7_post Δ, a3_post Δ,
      a6_post Δ, d, b_post Δ]
    subst_vars; exact (mixByte_U ..).symm
  · intro it it' a e; simp [quicksilver.mix_bits_loop.body, e]

@[scoped step] theorem read_state_spec (s : Slice K) (a : Usize) (h : 8 * a.val + 128 ≤ s.length) :
    quicksilver.read_state s a ⦃ r => St r fun i => wit s (a.val + i) ⦄ := by
  unfold quicksilver.read_state quicksilver.read_state_loop; step
  refine fill_all _ (fun i v => up v = wit s (a.val + i)) _ ?_ ?_
  · intro i it it' y hi e _ _
    simp only [quicksilver.read_state_loop.body, e]; step*
  · intro it it' a e; simp [quicksilver.read_state_loop.body, e]

theorem enc_eq {a : List U8} {x : BitVec 128} (h : Enc a x) : ofBits 128 (bits a) = x := by
  rw [h, Faest.ofBits_toBits]
theorem enc_byte {a : Bytes 16#usize} {x : BitVec 128} (h : Enc a.val x) {i : Nat} (hi : i < 16) :
    (bytesOf x).getD i 0 = ⟨a.val[i]!.bv⟩ := by
  rw [bytesOf, getD_tab _ _ _ hi, ← enc_eq h, extract_ofBits _ (by omega), ← bits_drop,
    List.drop_eq_getElem_cons (by simpa using hi), bits_cons, TfCore.ofBits_toBits, getElem!_pos]

theorem constant_state_spec {a : Bytes 16#usize} {x : BitVec 128} (h : Enc a.val x) (Δ : K) :
    quicksilver.constant_state a Δ ⦃ r => St r (const Δ (bytesOf x)) ⦄ := by
  unfold quicksilver.constant_state quicksilver.constant_state_loop; step
  refine fill_all _ (fun i v => up v = const Δ (bytesOf x) i) _ ?_ ?_
  · intro i it it' y hi e _ _
    simp only [quicksilver.constant_state_loop.body, e]; step*
    exact ⟨a, by rw [const, enc_byte h hi, ← i1_post, a_post], by simp only [*]⟩
  · intro it it' a e; simp [quicksilver.constant_state_loop.body, e]

theorem public_round_keys_spec {a : Bytes 16#usize} {x : BitVec 128} (h : Enc a.val x) (Δ : K) :
    quicksilver.public_round_keys a Δ ⦃ r =>
      ∀ j < 11, St r.val[j]! fun i => const Δ (keyExpansion 4 4 10 (bytesOf x)) (16 * j + i) ⦄ := by
  unfold quicksilver.public_round_keys quicksilver.public_round_keys_loop
  simp only [aes.Aes128.new]; step*
  refine fill_all _ (fun j v => St v fun i => const Δ (keyExpansion 4 4 10 (bytesOf x)) (16 * j + i)) _ ?_ ?_
  · intro i it it' y hi e _ _
    simp only [quicksilver.public_round_keys_loop.body, e, aes.Aes128.round_keys]; step*
    step with constant_state_spec a1_post as ⟨v, hv⟩; step*
    refine ⟨v, fun j hj => ?_, by simp only [*]⟩
    have := length_expansion (bytesOf x) (by simp)
    rw [hv j hj]
    simp only [const, *, Faest.ofBits_toBits, Array.from_val, List.getElem!_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
    rw [getD_tab 11 _ _ hi, bytesOf_ofBytes (by rw [roundKey_length (m := 11) this hi])]
    simp [roundKey, hj]
  · intro it it' a e; simp [quicksilver.public_round_keys_loop.body, e]

end FaestRefine.Wires

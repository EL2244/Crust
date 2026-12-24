import Refine.Ogive.Proof.Circuit.Chains
/-! # Monomials -/
noncomputable section
namespace Refine.Ogive.Circ
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed
open Program
variable {x : circuit.Program} {c : Program}

/-- The sum of the lowest k set bits of s. -/
def lows (s k : ℕ) : ℕ := (((Make.setBits s).take k).map (2 ^ ·)).sum
theorem small_facts : ∀ n ∈ [32, 64], ∀ s < 16, ((List.range n).filter s.testBit).length = (Make.setBits s).length ∧
    (0 < s → (List.range n).findIdx s.testBit = (Make.setBits s).head!) ∧ ∀ k < (Make.setBits s).length / 2, 0 < s - lows s k ∧
      lows s k ||| ((s - lows s k) &&& ((2 ^ n - (s - lows s k)) % 2 ^ n)) = lows s (k + 1) ∧
      (s - lows s k) &&& (s - lows s k - 1) = s - lows s (k + 1) := by decide +kernel
theorem mono_facts : ∀ n ≤ 4, ∀ s < 2 ^ n, 0 < s → (Make.setBits s).length ≤ 4 ∧ (Make.setBits s).head! < n ∧
    (lows s ((Make.setBits s).length / 2) ≠ 0 → lows s ((Make.setBits s).length / 2) < s ∧
      s ^^^ lows s ((Make.setBits s).length / 2) = s - lows s ((Make.setBits s).length / 2)) := by
  intro n hn
  interval_cases n <;> decide +kernel
theorem bits_mem : System.Platform.numBits ∈ [32, 64] := by rcases System.Platform.numBits_eq with e | e <;> simp [e]
theorem lowest_spec (m : Usize) (hm : m.val < 16) (k : U32) (hk : k.val = (Make.setBits m.val).length / 2) :
    circuit.lowest m k ⦃ r => r.val = lows m.val k.val ⦄ := by
  unfold circuit.lowest circuit.lowest_loop
  refine span_loop steps32 _ (fun j (s : Usize × Usize) => s.1.val = m.val - lows m.val j ∧ s.2.val = lows m.val j) _ _ _ _ ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨rest, out⟩ - hi e ⟨h1, h2⟩
    dsimp only at h1 h2
    obtain ⟨f1, f2, f3⟩ := (small_facts _ bits_mem m.val hm).2.2 i.val (by omega)
    simp only [circuit.lowest_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (core.num.Usize.wrapping_neg_spec rest) fun u hu => spec_bind (usub rest 1#usize (by simp; omega)) fun w hw =>
      (spec_ok _).2 (.inl ⟨(_, _), rfl, ?_, ?_⟩)
    · rw [UScalar.val_and, hw, h1]; exact f3
    · rw [UScalar.val_or, UScalar.val_and, hu, h1, h2]; exact f2
  · rintro it it' ⟨rest, out⟩ e ⟨-, h2⟩
    simp only [circuit.lowest_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h2⟩
theorem monomials_spec (h : IsBuilt x c) (hs : c.ops.length + 16 ≤ 2048) (h0 : 0 < c.ops.length) (s : Slice Usize) {l : List ℕ}
    (el : nats s.val = l) (hl : c.Has l) (h4 : l.length ≤ 4) :
    circuit.Program.monomials x s ⦃ Ran (Make.mono l) c 16 (AreWires (2 ^ l.length)) ⦄ := by
  have len : (Slice.len s).val = l.length := by rw [← el]; simp
  have p16 : 2 ^ l.length ≤ 16 := Nat.pow_le_pow_right (by decide) h4
  unfold circuit.Program.monomials circuit.Program.monomials_loop
  simp only [lift, bind_tc_ok]
  refine spec_bind (upow _ (by omega)) fun n hn => ?_
  rw [len] at hn
  refine make_loop _ (fun m s => do
      let u := (((Make.setBits s).take ((Make.setBits s).length / 2)).map (2 ^ ·)).sum
      pure (m ++ [← if u = 0 then pure l[(Make.setBits s).head!]! else Make.dot [(m[u]!, m[s - u]!)]])) [0] c
    (fun k (z : circuit.Program × alloc.vec.Vec Usize) t c' => IsBuilt z.1 c' ∧ c.Grows c' k ∧ AreWires k z.2 t c') _ _ _ _
    (by rw [hn]; exact Nat.one_le_two_pow) ⟨h, (Grows.refl c).mono (by simp), rfl, rfl, by simpa [Has] using h0⟩ ?_ ?_
  · rintro i it it' ⟨y, out⟩ t c1 h1i hi e ⟨h1, g1, a1, a2, a3⟩
    have h1i : 0 < i.val := h1i
    have := g1.size
    obtain ⟨f1, f2, -⟩ := small_facts _ bits_mem i.val (by omega)
    obtain ⟨m1, m2, m3⟩ := mono_facts _ h4 i.val (by omega) h1i
    simp only [circuit.Program.monomials_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (Pₘ := fun k : U32 => k.val = (Make.setBits i.val).length) ((spec_ok _).2 (by rw [f1, u32_mk_val _ (by omega)]))
      fun k₀ hk₀ => spec_bind (Pₘ := fun k : U32 => k.val = (Make.setBits i.val).length / 2) ?_ fun k hk => ?_
    · step as ⟨k, hk⟩
      rw [hk, hk₀]
    refine spec_bind (lowest_spec i (by omega) k hk) fun u hu => ?_
    rw [hk] at hu
    rw [← hu] at m3
    unfold lows at hu
    rw [← hu]
    refine spec_bind (Pₘ := fun z : circuit.Program × Usize => ∃ b c2, (if u.val = 0 then pure l[(Make.setBits i.val).head!]!
      else Make.dot [(t[u.val]!, t[i.val - u.val]!)] : Make ℕ) c1 = (b, c2) ∧ IsBuilt z.1 c2 ∧ c1.Grows c2 1 ∧ IsWire z.2 b c2) ?_ ?_
    · split
      · rename_i z
        have z : u.val = 0 := by rw [z]; rfl
        refine spec_bind (Pₘ := fun k : U32 => k.val = (Make.setBits i.val).head!)
          ((spec_ok _).2 (by rw [f2 h1i, u32_mk_val _ (by omega)])) fun j hj => ?_
        have ec : (UScalar.cast .Usize j).val = (Make.setBits i.val).head! := by
          rw [UScalar.cast_val_eq, hj]
          exact Nat.mod_eq_of_lt (by have := usize_big; have := Usize.bounds_eq; scalar_tac)
        exact spec_bind (word_slice s el _ ec m2) fun w hw => (spec_ok _).2 ⟨_, c1, by rw [if_pos z]; rfl, h1,
          (Grows.refl _).mono (by simp), hw, (hl.grow g1).get m2⟩
      · rename_i z
        have z : u.val ≠ 0 := fun k => z (UScalar.eq_of_val_eq k)
        obtain ⟨u1, u2⟩ := m3 z
        refine spec_bind (word_read out a1 u rfl (by omega)) fun p hp =>
          spec_bind (word_read out a1 (i ^^^ u) (k := i.val - u.val) (by rw [UScalar.val_xor, u2]) (by omega)) fun q hq => ?_
        exact ran_bind (dot1 h1 (by omega) p q hp hq (a3.get (by omega)) (a3.get (by omega))) fun w y2 d c2 e2 h2 g2 ⟨d1, _⟩ =>
          (spec_ok _).2 ⟨d, c2, by rw [if_neg z]; exact e2, h2, g2, d1⟩
    rintro ⟨y2, w⟩ ⟨d, c2, e2, h2, g2, d1, d2⟩
    refine spec_bind (word_push out a1 w d1 (by omega)) fun o ho => (spec_ok _).2 ⟨(y2, o), t ++ [d], c2, rfl, ?_, h2, g1.trans g2, ho,
      by simp [a2], (a3.grow g2).snoc d2⟩
    split_ifs at e2 ⊢ <;> rw [Make.bind_eq e2] <;> rfl
  · rintro it it' ⟨y, out⟩ t c1 e e1 ⟨h1, g1, a⟩
    simp only [circuit.Program.monomials_loop.body, e, bind_tc_ok]
    rw [hn] at e1 g1 a
    exact (spec_ok _).2 ⟨_, rfl, t, c1, e1, h1, g1.mono p16, a⟩
end Refine.Ogive.Circ

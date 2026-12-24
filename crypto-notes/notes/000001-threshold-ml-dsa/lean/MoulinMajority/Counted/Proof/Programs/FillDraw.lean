import MoulinMajority.Counted.Proof.Programs.ByteDraw
import MoulinMajority.Counted.Proof.Programs.FillWord
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
set_option maxRecDepth 100000
namespace MoulinMajority.Counted.Programs.Byte.Fill
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
variable {E : Library} {v : Val}
attribute [local irreducible] dig blk window bytesAt List.range

theorem wordAt_eq (s : Stream) (h : Bool) (i : ℕ) :
    wordAt s (bits h) ((bits h + 7) / 8) 0 i = lo (wordOf (wide h) (group (wide h) s) i) (bits h) := by
  have l : bits h ≤ 8 * ((bits h + 7) / 8) ∧ (bits h + 7) / 8 ≤ 64 := by cases h <;> decide
  rw [← wide_eq, wordOf_group, ← lo_window _ _ l.2, wordAt, zero_add, lo, lo, lo, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ l.1)]
theorem drawn_eq (s : Stream) (h : Bool) (i : Fin (2 ^ 21)) : draws s h i = ((List.range (2 ^ 22 + 1024)).filterMap fun i =>
    sieve (modulus h) (lo (wordOf (wide h) (group (wide h) s) i) (bits h))).getD i 0 := by
  rw [draws, draw_eq s (by cases h <;> decide +kernel), show (modulus h).log2 + 8 = bits h + 7 by rw [← bits_eq], bits_eq]
  simp only [wordAt_eq]
theorem drawsAt_made (h : Bool) : Made 1000 fun g => ∀ E (s : Stream) u, stream s u → Ev E u (draws s h) drawn g 9430000000 := by
  have := fixed_size (bits_le h); have := fixed_size (modulus_le h)
  apply Exists.intro; refine ⟨fun E s u p => ?_, ?_⟩
  · have := fixed (E := E) (bits_le h); have := fixed (E := E) (modulus_le h)
    apply Ev.le
    · apply ((groups_made (wide_le h)).spec E s u p).comp
      intro z q
      have : Has _ (group (wide h) s) z := ⟨q⟩
      have hn := ev_words E z
      have e := drawn_eq s h
      generalize 2 ^ 22 + 1024 = n at hn e
      generalize group (wide h) s = Z at *
      have B : ∀ (i : Held (upto 4195328)) (x : Held (sized 45)), Ev E (pair (pair z i.w) x.w) (sieve (modulus h) x.a) (maybe (sized 45)) _ _ :=
        fun i x => by unfold sieve; infer_instance
      have K := ev_kept (x₀ := 0) (g := fun i => sieve (modulus h) (lo (wordOf (wide h) Z i) (bits h))) ⟨rfl, by decide⟩ hn fun i =>
        have := ev_word (wide_le h) (E := E) (v := pair z i.w) (Z := Z) (i := i.a) inferInstance inferInstance
        ev_let inferInstance (B i)
      exact K.as fun _ q => ⟨fun i => e i ▸ q.1 i, q.2.trans (by decide)⟩
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Programs.Byte.Fill
namespace MoulinMajority.Counted.Programs
open MoulinMajority Cost.Val
open Cost.Data (code)
theorem drawn_made : Made 2100 fun g => ∀ E (s : Stream) (h : Bool) u w, stream s u → sized 2 h w →
    Ev E (pair u w) (draws s h) drawn g 9430000100 :=
  ⟨Cost.pick .snd [.comp (Byte.Fill.drawsAt_made false).code .fst, .comp (Byte.Fill.drawsAt_made true).code .fst] 0, fun E s h u w p q => by
    obtain ⟨rfl, -⟩ := q
    cases h
    · exact (Ev.pick (k := 0) rfl rfl (evAfter ((Byte.Fill.drawsAt_made false).spec E s u p) (k := 1) rfl)).le (by decide)
    · exact (Ev.pick (k := 1) rfl rfl (evAfter ((Byte.Fill.drawsAt_made true).spec E s u p) (k := 1) rfl)).le (by decide),
    Sized.out.trans (by decide +kernel)⟩
theorem ev_drawn {E v c c' m m' a} {s : Stream} {h : Bool} (p : Ev E v s stream c m) (q : Ev E v h (sized a) c' m') :
    Ev E v (draws s h) drawn (.comp drawn_made.code (.pair c c')) (m + m' + 1 + 9430000100 + 1) :=
  p.via q fun u w g g' => drawn_made.spec E s h u w g ⟨g'.1, g'.1 ▸ Small.out h⟩
end MoulinMajority.Counted.Programs

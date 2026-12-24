import TicketKem.SubtractiveDither

/-! Lemma 2 for the tree of Pack. -/
open Finset BigOperators FiniteLaw

namespace TicketKem

variable {L : ℕ} {G : ℕ → Type*} [∀ j, AddCommGroup (G j)]

/-- The value that level j of the tree dithers in group g. At the bottom it is the group's tickets. Higher up it is
made by step from the dithered values of two groups of the level below. All groups of a level share one dither. -/
def pack (u : ℕ → G 0) (step : ∀ j, G j → G j → G (j + 1)) (z : (i : Fin (L + 1)) → G i) :
    (j : ℕ) → j < L + 1 → ℕ → G j
  | 0, _, g => u g
  | j + 1, h, g => step j (pack u step z j (by omega) (2 * g) + z ⟨j, by omega⟩)
      (pack u step z j (by omega) (2 * g + 1) + z ⟨j, by omega⟩)

theorem pack_congr (u : ℕ → G 0) (step : ∀ j, G j → G j → G (j + 1)) (z z' : (i : Fin (L + 1)) → G i) :
    ∀ j (h : j < L + 1), (∀ i : Fin (L + 1), i.1 < j → z i = z' i) → ∀ g, pack u step z j h g = pack u step z' j h g
  | 0, _, _, _ => rfl
  | j + 1, h, e, g => by
    have ih := pack_congr u step z z' j (by omega) fun i hi => e i (by omega)
    simp only [pack, ih, e ⟨j, by omega⟩ (Nat.lt_succ_self j)]

/-- Each value on a path through the tree depends only on the dithers below it. -/
theorem pack_causal (u : ℕ → G 0) (step : ∀ j, G j → G j → G (j + 1)) (path : ℕ → ℕ) :
    Causal (G := fun i : Fin (L + 1) => G i) fun j z => pack u step z j j.2 (path j) :=
  fun j z z' e => pack_congr u step z z' j j.2 (fun i hi => e i hi) _

/-- **Lemma 2.** For all tickets and every path, the dithered values are jointly uniform, and so are the pieces into
which bijections split them. -/
theorem pack_uniform [∀ j, Fintype (G j)] (u : ℕ → G 0) (step : ∀ j, G j → G j → G (j + 1)) (path : ℕ → ℕ)
    {A : Fin (L + 1) → Type*} [∀ j, Fintype (A j)] (e : ∀ j : Fin (L + 1), G j → A j)
    (he : ∀ j, Function.Bijective (e j)) :
    IsUnif fun (z : (i : Fin (L + 1)) → G i) (j : Fin (L + 1)) => e j (pack u step z j j.2 (path j) + z j) :=
  dither_chain_split (pack_causal u step path) e he

/-- The two digits of a value modulo 2^14, each shifted from [-64, 63] to [0, 127]. -/
def dig (a : ZMod (128 * 128)) : Fin 128 × Fin 128 := (quoRem 128 128 (a + (64 + 128 * 64))).swap

theorem dig_bijective : Function.Bijective dig :=
  Prod.swap_bijective.comp ((quoRem_bijective 128 128).comp (Equiv.addRight _).bijective)

theorem dig_recombine (a : ZMod (128 * 128)) :
    a = (((dig a).1 : ℕ) - 64 : ZMod (128 * 128)) + 128 * (((dig a).2 : ℕ) - 64) := by
  have h := ZMod.natCast_zmod_val (a + (64 + 128 * 64))
  rw [← Nat.div_add_mod (a + (64 + 128 * 64)).val 128] at h
  simp only [dig, quoRem, Prod.fst_swap, Prod.snd_swap]
  push_cast at h
  linear_combination -h

/-- A coefficient modulo p * k, with p = 2^14, splits into two digits and a rounding remainder. -/
def split (k : ℕ) [NeZero k] (y : ZMod (128 * 128 * k)) : (Fin 128 × Fin 128) × Fin k :=
  (dig ((quoRem (128 * 128) k y).1 : ℕ), (quoRem (128 * 128) k y).2)

theorem split_bijective (k : ℕ) [NeZero k] : Function.Bijective (split k) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b h => (quoRem_bijective (128 * 128) k).1 ?_, by simp⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have h3 := congrArg ZMod.val (dig_bijective.1 h1)
  rw [ZMod.val_cast_of_lt (Fin.is_lt _), ZMod.val_cast_of_lt (Fin.is_lt _)] at h3
  exact Prod.ext (Fin.ext h3) h2

#print axioms pack_uniform
#print axioms dig_recombine
#print axioms split_bijective
end TicketKem

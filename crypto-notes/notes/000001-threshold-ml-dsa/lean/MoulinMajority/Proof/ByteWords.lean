import MoulinMajority.Proof.ByteGa
open Common
noncomputable section
namespace MoulinMajority.Byte
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open Moulin.Engine (nth)
open scoped ENNReal

abbrev nWords : ℕ := 2 ^ 22 + 1024
def wordOf (bits w : ℕ) (B : Fin w → Fin 256) : ℕ := (∑ b, (B b).val * 256 ^ b.val) % 2 ^ bits
def words (w : ℕ) (hw : w * nWords ≤ 2 ^ 25) (s : Stream) : Fin nWords → Fin w → Fin 256 :=
  fun i b => s ⟨w * i + b, by have := i.2; have := b.2; nlinarith⟩
def keptOf (m bits w : ℕ) (U : Fin nWords → Fin w → Fin 256) : List (ℕ × ℕ) :=
  ((List.finRange nWords).map fun i => (wordOf bits w (U i), i.val)).filter (·.1 < m)

theorem words_law (w : ℕ) (hw : w * nWords ≤ 2 ^ 25) :
    (unif Stream).map (words w hw) = unif (Fin nWords → Fin w → Fin 256) := by
  let e : Fin nWords × Fin w → Fin (2 ^ 25) := fun x => ⟨w * x.1 + x.2, by have := x.1.2; have := x.2.2; nlinarith⟩
  have he : e.Injective := by
    rintro ⟨i, b⟩ ⟨i', b'⟩ h
    have h' : w * (i : ℕ) + b = w * i' + b' := congrArg Fin.val h
    have hw0 : 0 < w := Nat.pos_of_ne_zero fun h0 => by subst h0; exact b.elim0
    have e1 : (b : ℕ) = b' := by
      have := congrArg (· % w) h'; simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt b.2, Nat.mod_eq_of_lt b'.2] at this; exact this
    have e2 : (i : ℕ) = i' := by
      rw [e1] at h'; exact Nat.eq_of_mul_eq_mul_left hw0 (by omega)
    rw [Fin.ext e2, Fin.ext e1]
  let C : (Fin nWords × Fin w → Fin 256) ≃ (Fin nWords → Fin w → Fin 256) := Equiv.curry _ _ _
  have key : words w hw = C ∘ fun s x => s (e x) := rfl
  rw [key, ← PMF.map_comp, marginal e he, Shared.Circuit.Base.uniform_map_equiv]

theorem kept_eq (m : ℕ) (w : ℕ) (hw : w * nWords ≤ 2 ^ 25) (hb : w = (m.log2 + 1 + 7) / 8) (s : Stream) :
    s.kept m 0 = keptOf m (m.log2 + 1) w (words w hw s) := by
  subst hb
  unfold Stream.kept keptOf
  dsimp only
  refine congrArg (List.filter _) ?_
  have hr : (List.finRange nWords).map Fin.val = List.range (2 ^ 22 + 1024) :=
    List.ext_getElem (by simp [nWords]) (fun i h1 h2 => by simp)
  rw [← hr, List.map_map]
  refine List.map_congr_left fun i _ => Prod.ext ?_ rfl
  show integer (s.read (0 + (m.log2 + 1 + 7) / 8 * i) ((m.log2 + 1 + 7) / 8)) % 2 ^ (m.log2 + 1) = wordOf _ _ _
  rw [zero_add]
  refine congrArg (· % 2 ^ (m.log2 + 1)) ?_
  rw [Stream.read, integer_range, Finset.sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [nth_of_lt s (by have := i.2; have := j.2; nlinarith)]
  rfl
end MoulinMajority.Byte

import MoulinMajority.Model.Bytes.Encoding
open Moulin.Sampler
noncomputable section
namespace MoulinMajority
open Finset Shared.Games

def gaussWith (tab : ℕ → ℕ) (s : Stream) (i : ℕ) : ℤ := let x := integer (s.read (16 * i) 16)
  (if x % 2 = 1 then -1 else 1) * #{k ∈ Icc 1 155 | x / 2 < tab k}
def drawGaWith (tab : ℕ → ℕ) (s : ℕ → Stream) (d : ℕ × ℕ) (i : ℕ) : ℤ := let w := weights d.1 d.2
  (w.zipIdx.map fun x => (x.1 : ℤ) * gaussWith tab (s (i % 4)) (i / 4 * w.length + x.2)).sum

theorem gaussAt_with (tab : ℕ → ℕ) (h : ∀ k ∈ Icc 1 155, c 13.2 155 16 k = tab k) (s : Stream) (i : ℕ) :
    gaussAt s i = gaussWith tab s i := by
  have e : ∀ x : ℕ, ({k ∈ Icc 1 155 | x / 2 < c 13.2 155 16 k} : Finset ℕ) = {k ∈ Icc 1 155 | x / 2 < tab k} :=
    fun x => Finset.filter_congr fun k hk => by rw [h k hk]
  unfold gaussAt gaussWith
  simp only [e]

theorem drawGa_with (tab : ℕ → ℕ) (h : ∀ k ∈ Icc 1 155, c 13.2 155 16 k = tab k) (s : ℕ → Stream)
    (d : ℕ × ℕ) (i : ℕ) : drawGa s d i = drawGaWith tab s d i := by
  unfold drawGa drawGaWith
  simp only [gaussAt_with tab h]
end MoulinMajority
end

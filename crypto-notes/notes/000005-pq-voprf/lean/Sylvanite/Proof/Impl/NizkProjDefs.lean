import Sylvanite.Proof.Impl.NizkWf
/-! The norm test on `z` (`ZOk`), and the shifted values of `z` that are sent (`IsShift`). -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk
variable {q : ℕ}

/-- The centred entries fit in `zb` bits and the squared norm is at most `T2`. -/
def ZOk (zb T2 n : ℕ) (f : ℕ → ZMod q) : Prop :=
  (∀ i < n, -2 ^ (zb - 1) ≤ (f i).valMinAbs ∧ (f i).valMinAbs < 2 ^ (zb - 1)) ∧
    ∑ i ∈ range n, (f i).valMinAbs ^ 2 ≤ (T2 : ℤ)

theorem zok_iff {St : Type} {m k J c : ℕ} (P : Nizk.Proj q St m k J c) (f : ℕ → ZMod q) :
    P.zok (fun i : Fin J => f i) = true ↔ ZOk P.zb P.T2 J f := by
  simp only [Nizk.Proj.zok, decide_eq_true_eq, ZOk, Fin.sum_univ_eq_sum_range fun i => (f i).valMinAbs ^ 2]
  exact and_congr_left' ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.2⟩

theorem ZOk.fits {zb T2 n : ℕ} {f : ℕ → ZMod q} (h : ZOk zb T2 n f) : Fits zb fun i : Fin n => f i :=
  fun i => h.1 i i.2

/-- `u` holds the values `f i + 2^(zb-1)` that are sent. -/
structure IsShift (zb n : ℕ) (u : List U64) (f : ℕ → ZMod q) : Prop where
  len : u.length = n
  bd : Bd (2 ^ zb) u
  val : ∀ i < n, (u[i]!.val : ℤ) = (f i).valMinAbs + 2 ^ (zb - 1)

theorem IsShift.packZ {zb n : ℕ} {u : List U64} {f : ℕ → ZMod q} (h : IsShift zb n u f) :
    words (pack zb (u.map (·.val))) = packZ zb fun i : Fin n => f i := by
  unfold Nizk.packZ
  congr 2
  apply List.ext_getElem (by simp [h.len])
  intro i h1 h2
  have hi : i < n := by simpa using h2
  have := h.val i hi
  rw [getElem!_pos u i (h.len ▸ hi)] at this
  simp [← this]

end Sylvanite.Impl

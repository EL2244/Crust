import MoulinMajority.Witness.OnBytes.Kit
import MoulinMajority.Witness.OnBytes.UniOn
noncomputable section
namespace MoulinMajority.ByteMove.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Witness
variable {m r : ℕ}

theorem fit_host {x : Shape m} (h : x.Fit) : ∃ i, (x.places.filterMap id).head? = some i := by
  cases hl : x.places.filterMap id with
  | cons i _ => exact ⟨i, rfl⟩
  | nil =>
    exfalso
    have hall : ∀ y ∈ x.places, none = y := by
      intro y hy
      have := (List.filterMap_eq_nil_iff.1 hl) y hy
      simp only [id] at this
      exact this.symm
    have hc : x.places.count none = x.places.length := List.count_eq_length.2 hall
    have := h.2.2.2.2.2
    have := h.1
    have := h.2.1
    omega

theorem shape_block {b : ℕ} (h1 : m ≤ b) (h2 : b < m + shapes m r) : (shapeOf m r b).Fit :=
  shapeOf_fit ⟨h1, by omega⟩

theorem firstHost_lt {b : ℕ} (h1 : m ≤ b) (h2 : b < m + shapes m r) : firstHost m r b < m := by
  obtain ⟨i, hi⟩ := fit_host (shape_block h1 h2)
  simp only [firstHost, hi, Option.map_some, Option.getD_some]
  exact i.2

theorem hostNat_of (s : ℕ) (hs : s / 256 < m + shapes m r) : ∃ i < m, hostNat m r s = 256 * i := by
  unfold hostNat
  split_ifs with h
  · exact ⟨s / 256, h, rfl⟩
  · split
    · rename_i i _
      exact ⟨i.val, i.2, rfl⟩
    · exact ⟨_, firstHost_lt (by omega) hs, rfl⟩

theorem hostNat_host (i : ℕ) (hi : i < m) : hostNat m r (256 * i) = 256 * i := by
  unfold hostNat
  rw [if_pos (by omega)]
  congr 1
  omega

def uniKit (m r : ℕ) : Kit (uniSetup m r) :=
  ⟨plainKem, fun j => ⟨hostNat m r j.val, by
    obtain ⟨i, hi, he⟩ := hostNat_of (m := m) (r := r) j.val (block_lt j)
    rw [he]; show _ < 256 * (m + shapes m r); omega⟩, 2 ^ 39⟩

def hostSeat (m r : ℕ) (i : Fin m) : Party (uniSetup m r) := ⟨256 * i.val, by have := i.2; show _ < 256 * (m + shapes m r); omega⟩

theorem hostSeat_inj : Injective (hostSeat m r) := by
  intro a b h; have := congrArg Fin.val h; simp only [hostSeat] at this; exact Fin.ext (by omega)

theorem uni_host_val (j : Party (uniSetup m r)) : ((uniKit m r).host j).val = hostNat m r j.val := rfl

theorem uni_host_idem (j : Party (uniSetup m r)) : (uniKit m r).host ((uniKit m r).host j) = (uniKit m r).host j := by
  apply Fin.ext
  rw [uni_host_val, uni_host_val]
  obtain ⟨i, hi, he⟩ := hostNat_of (m := m) (r := r) j.val (block_lt j)
  rw [he, hostNat_host i hi]

theorem uni_host_fixed (h : Party (uniSetup m r)) : (uniKit m r).host h = h ↔ h ∈ Set.range (hostSeat m r) := by
  constructor
  · intro e
    have := congrArg Fin.val e
    rw [uni_host_val] at this
    obtain ⟨i, hi, he⟩ := hostNat_of (m := m) (r := r) h.val (block_lt h)
    exact ⟨⟨i, hi⟩, Fin.ext (by simp only [hostSeat]; omega)⟩
  · rintro ⟨i, rfl⟩
    apply Fin.ext
    rw [uni_host_val]
    exact hostNat_host i.val i.2
end MoulinMajority.ByteMove.Wit

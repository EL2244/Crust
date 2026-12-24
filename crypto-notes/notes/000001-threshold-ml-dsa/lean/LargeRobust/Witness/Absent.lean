import LargeRobust.Statement.Wire.Game
import LargeRobust.Witness.Rows

/-! # Absent holders: which pairs of panels serve each set of preparers -/
noncomputable section
namespace LargeRobust.Witness
open Common SeedEngine Finset Function Classical LargeRobust.Wire
open LargeTables (Profile)
open LargeFew.Witness (field_points card_field)

/-- The first k of the holders whose bits are set in the name a, or the first k holders if fewer bits are set. -/
def panelOf (N k a : ℕ) : Finset (Fin N) :=
  let L : Finset (Fin N) := {j | a.testBit j}
  ((if k ≤ #L then L else univ).sort.take k).toFinset
theorem card_panelOf {N k : ℕ} (h : k ≤ N) (a : ℕ) : #(panelOf N k a) = k := by
  unfold panelOf
  simp only
  rw [List.toFinset_card_of_nodup ((sort_nodup _ _).sublist (List.take_sublist _ _)), List.length_take, length_sort, min_eq_left]
  split_ifs with e
  · exact e
  · simpa using h
/-- Each set of holders is named by names of any size. -/
theorem names_of {N : ℕ} (L : Finset (Fin N)) (n : ℕ) : ∃ a, n ≤ a ∧ ∀ k ≤ #L, panelOf N k a ⊆ L := by
  have lt := Nat.ofBits_lt_two_pow fun j : Fin N => decide (j ∈ L)
  have e : ({j | (2 ^ N * n + Nat.ofBits fun j : Fin N => decide (j ∈ L)).testBit j} : Finset (Fin N)) = L := by
    ext j
    simp [Nat.testBit_two_pow_mul_add _ lt, j.2]
  refine ⟨2 ^ N * n + Nat.ofBits fun j : Fin N => decide (j ∈ L), (Nat.le_mul_of_pos_left n (by positivity)).trans (Nat.le_add_right ..), fun k hk j hj => ?_⟩
  simp only [panelOf, e, if_pos hk, List.mem_toFinset] at hj
  exact (mem_sort _).1 (List.mem_of_mem_take hj)
/-- The profile of row, with one panel of each size for all places, read from the name of the attempt. -/
abbrev spread (s : Size) : Profile := { row s with wide a _ := panelOf s.N s.T₁ a, narrow a _ := panelOf s.N s.T₂ a }
/-- 5 of 7 and 9 of 13 with the specified sizes of panels, 17 of 25, 34 of 50 and 67 of 100 with the second panel cut to T, and 134 of 200. -/
def fitting : List Size := [⟨7, 2, 5, 4, 5⟩, ⟨13, 4, 9, 7, 9⟩, ⟨25, 8, 17, 13, 17⟩, ⟨50, 16, 34, 25, 34⟩, ⟨100, 33, 67, 50, 67⟩, ⟨200, 66, 134, 111, 133⟩]
/-- **One pair of panels serves absent holders** at these sizes. The premises on steps and on messages hold, and each set of T or more preparers has names of
any size whose panels lie in this set. -/
theorem absent_met : ∀ s ∈ fitting, ∀ z ≤ 16, ∃ (W : Wires (spread s)) (_ : Fintype W.E) (R : Rings W), Fintype.card W.E = 2 ^ 256 ∧ R.κz = z ∧
    Injective (Sum.elim R.slotsQ R.ptsQ.x) ∧ (∀ C C' : Finset (spread s).Party, C ⊆ C' → #C' = s.f → Bounded W C C') ∧
    ∀ L : Finset (spread s).Party, s.T ≤ #L → ∀ n, ∃ a, n ≤ a ∧ (∀ i, (spread s).wide a i ⊆ L) ∧ ∀ i, (spread s).narrow a i ⊆ L := by
  intro s hs κ hκ
  have b : s.N + s.f < 2 * s.T ∧ s.N ≤ 200 ∧ s.f < s.T₁ ∧ s.f < s.T₂ ∧ s.T₁ ≤ s.T ∧ s.T₂ ≤ s.T ∧ 3 * s.f < s.N ∧ 2 * s.f < s.T ∧ s.T ≤ s.N - s.f := by
    simp only [fitting, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := b
  have r := row_ok b₁ (by omega) b₃ b₄ (by omega) (by omega)
  have ok : (spread s).Ok := ⟨r.overlap, r.sizes, fun a => ⟨fun _ => card_panelOf (show s.T₁ ≤ s.N by omega) a, fun _ => card_panelOf (show s.T₂ ≤ s.N by omega) a⟩,
    r.widths, r.ranks⟩
  obtain ⟨W, slot, one, -, -⟩ := exists_wires (spread s) (show s.N ≤ 255 by omega)
  let _ := Fintype.ofFinite (GaloisField 2 256)
  have cK := card_field (n := 256) (by norm_num)
  obtain ⟨y, hy⟩ := field_points (Option (spread s).Party) (GaloisField 2 256) (by
    rw [cK]; simp only [Fintype.card_option, Fintype.card_fin]; exact (show s.N + 1 ≤ 2 ^ 8 by omega).trans (Nat.pow_le_pow_right two_pos (by norm_num)))
  obtain ⟨z, hz⟩ := field_points (Fin κ ⊕ (spread s).Party) Fq (by rw [ZMod.card]; simp only [Fintype.card_sum, Fintype.card_fin, Common.q]; omega)
  have enc : ZMod (2 ^ 256) ≃ GaloisField 2 256 := Fintype.equivOfCardEq (by rw [cK, ZMod.card])
  refine ⟨⟨W.F, W.pts, W.slot, W.tr, W.one, GaloisField 2 256, ⟨fun j => y (some j), fun _ _ e => hy _ _ (by simpa using e)⟩, y none⟩, Fintype.ofFinite _,
    ⟨enc, ⟨fun j => z (.inr j), fun _ _ e => hz _ _ (by simpa using e)⟩, κ, fun i => z (.inl i)⟩, cK, rfl, fun u v e => ?_,
    fun C C' a e => ⟨⟨ok, rfl, b₇, ⟨slot.1, fun _ => hy _ _ nofun⟩, one⟩, a, e⟩, fun L hL n => ?_⟩
  · by_contra ne
    have := hz u v ne
    rw [show z u = z v by rcases u with u | u <;> rcases v with v | v <;> exact e, sub_self] at this
    exact not_isUnit_zero this
  · obtain ⟨a, ha, h⟩ := names_of L n
    exact ⟨a, ha, fun _ => h _ (b₅.trans hL), fun _ => h _ (b₆.trans hL)⟩
/-- **The second panels specified when all prepare do not.** With 19, 36 or 68 members in the second panel, no panel of a profile in bounds lies among 17, 34 or 67 preparers. -/
theorem absent_needs_fit : ∀ t ∈ [(17, 19), (34, 36), (67, 68)], ∀ p : Profile, p.Ok → p.T₂ = t.2 → ∀ L : Finset p.Party, #L = t.1 → ∀ a i, ¬ p.narrow a i ⊆ L := by
  intro t ht p ok e L hL a i h
  have := card_le_card h
  rw [(ok.panels a).2 i, e, hL] at this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> omega

end LargeRobust.Witness

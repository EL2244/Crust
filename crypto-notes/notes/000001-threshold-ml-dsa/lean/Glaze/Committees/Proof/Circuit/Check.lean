import Glaze.Committees.Statement.Circuit
import Glaze.Committees.Proof.Number
import Ogive.Proof.Circuit.Check
/-! # Counts and forms of the four circuits -/
namespace Glaze.Committees.Pool
open Ogive hiding Form
open Ogive.Wires hiding Number Outputs made outputs circuit drawn mask pieces Shaped Shapes Counts Computes Needs Moves Form good good_spec early

/-- Whether the wire holds an odd number of the gates that D marks. -/
def hit (D : ℕ → Bool) : Wire → Bool | .gate t => D t | .add x y => hit D x ^^ hit D y | _ => false
/-- The gates whose change moves bit j of e alone. -/
def moving (lo first nb j t : ℕ) : Bool := if j = 0 then t == lo else t == first + j - 1 || (j + 1 < nb && t == first + j)
/-- The number of gates of steps 1 to 4. -/
noncomputable def early (ρ : Row) (τ : Test) : ℕ := let t := Alias.of (lowMasses ρ.g); ((Number ρ.g ρ.bits τ.chain t.thr t.alias).run ⟨0, []⟩).2.size
structure Form (ρ : Row) (τ : Test) : Prop where
  rands : (circuit ρ τ).rands = ρ.g + 80 + τ.chain + ρ.bits
  masks : (outputs ρ τ).r = List.range' (ρ.g + 80 + τ.chain) ρ.bits
  carry : ∀ j < ρ.bits - 1, ∃ t < (circuit ρ τ).size, let o := Wire.only (ρ.g + 80 + τ.chain + j); (circuit ρ τ).gates.getD t [] = [(o 0 + o 2, o 1 + o 2)]
  flip : ∃ t, t + 1 = early ρ τ ∧ t < (circuit ρ τ).size ∧ (∀ j, j ≠ 4 → (At (outputs ρ τ).number j).most (· + 1) ≤ t) ∧
    ∃ w : Wire, w.most (· + 1) ≤ t ∧ At (outputs ρ τ).number 4 = w + .gate t
  spans : ∃ D : ℕ → ℕ → Bool, ∀ j < ρ.bits, ∀ k < ρ.bits, hit (D j) (At (outputs ρ τ).e k) = (j == k)
/-- All that the kernel tests on one circuit, where the digits of N in base 32 are the layers. -/
def good (nb nc : ℕ) (x : Outputs × Circuit) (N n depth products t lo first : ℕ) : Bool := let k := 5 + 80 + nc
  (x.2.gates.map List.length).sum == products && x.2.size == n && x.2.rands == k + nb && x.1.r == List.range' k nb && ((List.range n).map (look N)).foldr max 0 == depth &&
  (x.1.number ++ x.1.e).all (·.most (· + 1) ≤ n) && (x.2.gates.zipIdx.all fun p => p.1.most (· + 1) ≤ p.2 && look N p.2 == p.1.most (look N) + 1) &&
  t < n && (x.1.number.zipIdx.all fun p => if p.2 = 4 then tail t 0 p.1 else p.1.most (· + 1) ≤ t) && 4 < x.1.number.length &&
  ((List.range (nb - 1)).all fun j => x.2.gates.contains [(.only (k + j) 0 + .only (k + j) 2, .only (k + j) 1 + .only (k + j) 2)]) &&
  (List.range nb).all fun j => (List.range nb).all fun k => hit (moving lo first nb j) (At x.1.e k) == (j == k)
theorem good_12 : good 9 12 ((Number 5 9 12 thr5 alias5 >>= Masked 9).run ⟨0, []⟩)
    0x338bdab49c9073148310421084210c6318c56a4a0e6290620c1ee6b16a4a1073148310507314831050731483105073148310507314831050731483105073148310507314831050731483105073148310462108421044210441088420882110421
    154 25 232 130 126 146 := by decide +kernel
theorem early_12 : 130 + 1 = ((Number 5 9 12 thr5 alias5).run ⟨0, []⟩).2.size := by decide +kernel
theorem good_13 : good 9 13 ((Number 5 9 13 thr5 alias5 >>= Masked 9).run ⟨0, []⟩)
    0x6717b5693920e62906208421084218c6318b16a4a0e6290620c1ee6b16a4a1073148310507314831050731483105073148310507314831050731483105073148310507314831050731483105073148310462108421044210441088420882110421
    155 25 233 131 127 147 := by decide +kernel
theorem early_13 : 131 + 1 = ((Number 5 9 13 thr5 alias5).run ⟨0, []⟩).2.size := by decide +kernel
theorem good_16 : good 10 16 ((Number 5 10 16 thr5 alias5 >>= Masked 10).run ⟨0, []⟩)
    0x1ace2f6ad2724a0e62906208421084210c6318c5ee6b16a4a0e6290620c1ee6b16a4a1073148310507314831050731483105073148310507314831050731483105073148310507314831050731483105073148310462108421044210441088420882110421
    161 26 239 134 130 152 := by decide +kernel
theorem early_16 : 134 + 1 = ((Number 5 10 16 thr5 alias5).run ⟨0, []⟩).2.size := by decide +kernel
theorem good_17 : good 10 17 ((Number 5 10 17 thr5 alias5 >>= Masked 10).run ⟨0, []⟩)
    0x359c5ed5a4e4941cc520c4108421084218c6318c1ee6b16a4a0e6290620c1ee6b16a4a1073148310507314831050731483105073148310507314831050731483105073148310507314831050731483105073148310462108421044210441088420882110421
    162 26 240 135 131 153 := by decide +kernel
theorem early_17 : 135 + 1 = ((Number 5 10 17 thr5 alias5).run ⟨0, []⟩).2.size := by decide +kernel
attribute [local irreducible] made
theorem good_spec {ρ : Row} {τ : Test} (g5 : ρ.g = 5) {N n depth products t₀ lo first : ℕ} (h : good ρ.bits τ.chain (made ρ τ) N n depth products t₀ lo first) (h₀ : t₀ + 1 = early ρ τ) :
    let C := circuit ρ τ; Form ρ τ ∧ C.Ordered ∧ (∀ w ∈ (outputs ρ τ).number ++ (outputs ρ τ).e, C.Has w) ∧ C.size = n ∧ C.depth = depth ∧ (C.gates.map List.length).sum = products := by
  simp only [good, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨prods, rfl⟩, rands⟩, masks⟩, deep⟩, has⟩, gates⟩, lt⟩, low⟩, long⟩, carry⟩, spans⟩ := h
  have gate {t} (ht : t < (circuit ρ τ).size) := all_zipIdx gates [] ht
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at gate
  have ord : (circuit ρ τ).Ordered := fun t => by simpa [List.getD_eq_getElem _ _ t.2] using (gate t.2).1
  refine ⟨⟨g5 ▸ rands, g5 ▸ masks, fun j hj => ?_, ⟨t₀, h₀, lt, fun j hj => ?_, tail_spec (by simpa using all_zipIdx low 0 long)⟩, moving lo first ρ.bits, fun j hj k hk => ?_⟩, ord,
    fun w hw => by simpa only [decide_eq_true_eq, Circuit.Has] using List.all_eq_true.1 has w hw, rfl, ?_, prods⟩
  · obtain ⟨t, ht, e⟩ := List.getElem_of_mem (List.mem_of_elem_eq_true (List.all_eq_true.1 carry j (List.mem_range.2 hj)))
    exact ⟨t, ht, g5 ▸ (List.getD_eq_getElem _ _ ht).trans e⟩
  · by_cases hl : j < (outputs ρ τ).number.length
    · simpa only [if_neg hj, decide_eq_true_eq, At] using all_zipIdx low 0 hl
    · rw [At, List.getD_eq_default _ _ (not_lt.1 hl)]; exact Nat.zero_le _
  · exact beq_iff_eq.1 (List.all_eq_true.1 (List.all_eq_true.1 spans j (List.mem_range.2 hj)) k (List.mem_range.2 hk))
  · rw [Circuit.depth, ord.layers_eq fun t ht => (gate ht).2]; exact deep
variable {ρ : Row} {τ : Test}
theorem Shaped.cases (h : Shaped ρ τ) : ρ.g = 5 ∧ ((ρ.bits = 9 ∧ τ.chain = 12) ∨ (ρ.bits = 9 ∧ τ.chain = 13) ∨ (ρ.bits = 10 ∧ τ.chain = 16) ∨ (ρ.bits = 10 ∧ τ.chain = 17)) := by
  simp only [Shaped, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h; tauto
theorem Shaped.good (h : Shaped ρ τ) : ∃ N n depth products t lo first, good ρ.bits τ.chain (made ρ τ) N n depth products t lo first ∧ t + 1 = early ρ τ ∧
    [n, depth, products] = if τ.chain = 12 then [154, 25, 232] else if τ.chain = 13 then [155, 25, 233] else if τ.chain = 16 then [161, 26, 239] else [162, 26, 240] := by
  unfold made early
  obtain ⟨g, ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩⟩ := h.cases <;> simp only [g, a, b, table_five.1, table_five.2]
  exacts [⟨_, _, _, _, _, _, _, good_12, early_12, rfl⟩, ⟨_, _, _, _, _, _, _, good_13, early_13, rfl⟩, ⟨_, _, _, _, _, _, _, good_16, early_16, rfl⟩,
    ⟨_, _, _, _, _, _, _, good_17, early_17, rfl⟩]
theorem Shaped.form (h : Shaped ρ τ) : Form ρ τ := let ⟨_, _, _, _, _, _, _, a, b, _⟩ := h.good; (good_spec h.cases.1 a b).1
theorem Shaped.ordered (h : Shaped ρ τ) : (circuit ρ τ).Ordered := let ⟨_, _, _, _, _, _, _, a, b, _⟩ := h.good; (good_spec h.cases.1 a b).2.1
theorem counts : Counts := ⟨by unfold Shaped; decide +kernel, fun _ _ h => by
  obtain ⟨_, _, _, _, _, _, _, a, a', b⟩ := h.good
  obtain ⟨f, o, has, c, d, e⟩ := good_spec h.cases.1 a a'
  exact ⟨o, has, by rw [f.rands, h.cases.1], by rw [c, d, e, b]⟩⟩
end Glaze.Committees.Pool

import Ogive.Proof.Circuit.Base
/-! # A test of counts and forms that the kernel can run -/
namespace Ogive.Wires
deriving instance DecidableEq for Wire

def tail (first v : ℕ) : Wire → Bool
  | .add w (.gate t) => w.most (· + 1) ≤ first && t == first + v
  | _ => false
theorem tail_spec {first v : ℕ} {x : Wire} (h : tail first v x) : ∃ w : Wire, w.most (· + 1) ≤ first ∧ x = w + .gate (first + v) := by
  unfold tail at h; split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h; exact ⟨_, h.1, h.2 ▸ rfl⟩
  · cases h
def look (N t : ℕ) : ℕ := N >>> (5 * t) % 32
/-- All that the kernel tests on one circuit, where the digits of N in base 32 are the layers. -/
def good (g nb a : ℕ) (x : Outputs × Circuit) (N n depth products t : ℕ) : Bool := let k := g + 80 + (2 ^ (nb - g) - a); let first := n - 2 ^ nb
  x.2.size == n && x.2.rands == k + nb && x.1.r == List.range' k nb && 2 ^ nb ≤ n && (x.2.gates.map List.length).sum == products &&
  ((List.range n).map (look N)).foldr max 0 == depth && x.1.e.all (·.most (· + 1) ≤ first) && x.1.b.length == 2 ^ nb &&
  (x.2.gates.zipIdx.all fun p => p.1.most (· + 1) ≤ min p.2 first && look N p.2 == p.1.most (look N) + 1) && (x.1.b.zipIdx.all fun p => tail first p.2 p.1) &&
  t < n && (x.1.e.zipIdx.all fun p => if p.2 = g - 1 then tail t 0 p.1 else p.1.most (· + 1) ≤ t) && g - 1 < x.1.e.length &&
  (List.range (nb - 1)).all fun j => x.2.gates.contains [(.only (k + j) 0 + .only (k + j) 2, .only (k + j) 1 + .only (k + j) 2)]
theorem all_zipIdx {α : Type} {l : List α} {p : α × ℕ → Bool} (h : l.zipIdx.all p) (d : α) {t : ℕ} (ht : t < l.length) : p (l.getD t d, t) :=
  List.all_eq_true.1 h _ (List.mem_zipIdx_iff_getElem?.2 (by rw [List.getD_eq_getElem _ _ ht]; exact List.getElem?_eq_getElem ht))
attribute [local irreducible] made
theorem good_spec {ρ : Row} {N n depth products t₀ : ℕ} (h : good ρ.g ρ.bits ρ.a (made ρ) N n depth products t₀) (h₀ : t₀ + 1 = early ρ) : let C := circuit ρ
    Form ρ ∧ C.Ordered ∧ (∀ w ∈ (outputs ρ).e ++ (outputs ρ).b, C.Has w) ∧ C.size = n ∧ C.depth = depth ∧ (C.gates.map List.length).sum = products := by
  simp only [good, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rands⟩, masks⟩, room⟩, prods⟩, deep⟩, e⟩, len⟩, gates⟩, tails⟩, lt⟩, low⟩, long⟩, carry⟩ := h
  have gate {t} (ht : t < (circuit ρ).size) := all_zipIdx gates [] ht
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, le_min_iff] at gate
  have ord : (circuit ρ).Ordered := fun t => by simpa [List.getD_eq_getElem _ _ t.2] using (gate t.2).1.1
  have last (v) (hv : v < ρ.G) := tail_spec (all_zipIdx tails 0 (hv.trans_eq len.symm))
  refine ⟨⟨rands, masks, room, fun G hG => ?_, last, fun j hj => ?_, t₀, h₀, lt, fun j hj => ?_, tail_spec (by simpa using all_zipIdx low 0 long)⟩, ord, fun w hw => ?_, rfl, ?_, prods⟩
  · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hG
    exact List.getD_eq_getElem _ [] ht ▸ (gate ht).1.2
  · obtain ⟨t, ht, e⟩ := List.getElem_of_mem (List.mem_of_elem_eq_true (List.all_eq_true.1 carry j (List.mem_range.2 hj)))
    exact ⟨t, ht, (List.getD_eq_getElem _ _ ht).trans e⟩
  · by_cases hl : j < (outputs ρ).e.length
    · simpa only [if_neg hj, decide_eq_true_eq, At] using all_zipIdx low 0 hl
    · rw [At, List.getD_eq_default _ _ (not_lt.1 hl)]; exact Nat.zero_le _
  · rcases List.mem_append.1 hw with hw | hw
    · exact (of_decide_eq_true (List.all_eq_true.1 e w hw)).trans (Nat.sub_le _ _)
    · obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hw
      obtain ⟨w, a, b⟩ := last v (hv.trans_eq len)
      rw [← List.getD_eq_getElem _ 0, show (outputs ρ).b.getD v 0 = _ from b]
      exact max_le (a.trans (Nat.sub_le _ _)) (by have : v < 2 ^ ρ.bits := hv.trans_eq len; show _ + 1 ≤ (made ρ).2.size; omega)
  · rw [Circuit.depth, ord.layers_eq fun t ht => (gate ht).2]; exact deep
end Ogive.Wires

import Refine.MoulinMajorityFull.Proof.CircuitAt
import Refine.MoulinMajorityFull.Proof.PackedProgFrame
open Common
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms mw' : Prog} {c : packed.program.Packed} {k : ℕ}

theorem cw_length (lists : List ℕ) (r : program.Claims) : (cw lists r).length = r.len.val := by simp [cw]
theorem flatMap_cw_length (lists : List ℕ) (l : List program.Claims) :
    (l.flatMap (cw lists)).length = (l.map (·.len.val)).sum := by
  simp [List.length_flatMap, cw_length]
theorem take_sum_lt {l : List program.Claims} (hp : ∀ r ∈ l, 0 < r.len.val) {a b : ℕ}
    (hab : a < b) (hb : b ≤ l.length) : ((l.take a).map (·.len.val)).sum < ((l.take b).map (·.len.val)).sum := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
  rw [List.take_add, List.map_append, List.sum_append]
  have hne : a < l.length := by omega
  rw [List.drop_eq_getElem_cons hne, List.take_succ_cons, List.map_cons, List.sum_cons]
  have := hp _ (List.getElem_mem hne)
  omega

theorem landed_of {c0 c1 : program.Program} {m0 m1 : Prog} (h0 : Prog.Is c0 m0) (h1 : Prog.Is c1 m1)
    (hp : c0.claims.val <+: c1.claims.val) (hpos : ∀ r ∈ c1.claims.val, 0 < r.len.val) (hl : m1.landed = m0.landed) :
    c1.received = c0.received := by
  obtain ⟨l0, hl0⟩ := h0.landed
  obtain ⟨l1, hl1⟩ := h1.landed
  rw [flatMap_cw_length] at hl0 hl1
  obtain ⟨e, he⟩ := hp
  have hlen : c0.claims.val.length ≤ c1.claims.val.length := by rw [← he]; simp
  have h0' : ((c1.claims.val.take c0.received.val).map (·.len.val)).sum = m0.landed := by
    rw [← he, List.take_append_of_le_length l0]; exact hl0
  apply UScalar.eq_of_val_eq
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := take_sum_lt hpos hlt (by omega)
    omega
  · have := take_sum_lt hpos hgt l1
    omega

theorem Is.went (h : Is c t seat keeps V vq cov γ n mw ms) {c' : program.Program}
    (hw : Circ.Went (ptsW t V) c.wide mw c' mw' k) : Is { c with wide := c' } t seat keeps V vq cov γ n mw' ms := by
  have hpos : ∀ r ∈ c'.claims.val, 0 < r.len.val := hw.ext.2.2.2 h.records.1
  have hl : c'.received = c.wide.received :=
    landed_of h.wide.1 hw.is hw.ext.2.2.1 hpos hw.grows.same.2.2.2.1
  exact h.withWide hw.is hw.grows hw.fine hw.grows.claims ⟨hw.ext.2.2.1, hl, hpos⟩ hw.ext
end Refine.MoulinMajorityFull.Packed

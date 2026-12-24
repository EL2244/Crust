import Refine.GlazeSamples.Proof.Values.Loops
/-! # The witness of the text, in parts -/
noncomputable section
namespace Refine.GlazeSamples.Score.Val
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical Finset
open Glaze (F fp fourOf ip Canon roundedUp)
open GlazeJoined (Words adjoined residues low high)
open GlazeJoined.Prover hiding equal_spec
open GlazeLasting.Relation (leafOf LeafOk)
open MoulinUnaided.Wire (Holding)
open _root_.Refine.MoulinUnaided (Word fp_add fp_sub fp_mul fp_reduce fp_centred fp_zero secret_new secret_deref)
open Rust.Scalar
open GlazeLasting.Merged (Leaf)
open Mldsa (intProduct)

theorem adjoined_le {κ : List ℤ} (h : ∀ v ∈ κ, |v| ≤ 2 ^ 13) : ∀ v ∈ adjoined κ, |v| ≤ 2 ^ 13 := by
  have g (t : ℕ) : |κ[t]!| ≤ 2 ^ 13 := by
    by_cases c : t < κ.length
    · rw [getElem!_pos κ t c]; exact h _ (List.getElem_mem c)
    · rw [getElem!_neg κ t c]; simp
  intro v m
  obtain ⟨t, rfl⟩ := Vector.mem_ofFn.1 m
  split_ifs
  · exact g _
  · simp
  · rw [abs_neg]; exact g _
theorem product_le {a b : Fips204.R} (ha : ∀ v ∈ a, |v| ≤ 2 ^ 13) (hc : ∀ v ∈ b, |v| ≤ 1) : ∀ v ∈ (intProduct a b).toList, |v| ≤ 2 ^ 21 := by
  have h3 (i j : Fin 256) : |a[i.val]'i.2| * |b[j.val]'j.2| ≤ 2 ^ 13 :=
    (mul_le_mul (ha _ (Vector.getElem_mem i.2)) (hc _ (Vector.getElem_mem j.2)) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  intro v m
  obtain ⟨k, rfl⟩ := Vector.mem_ofFn.1 (Vector.mem_toList_iff.1 m)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 ^ 13) fun e _ => ?_).trans (by simp))
  rw [abs_mul]
  split
  · exact h3 _ _
  · rw [abs_neg]; exact h3 _ _
theorem sqrt_sq (v : ℤ) : v.sqrt ^ 2 ≤ max v 0 := by
  have := Nat.sqrt_le' v.toNat
  show ((Nat.sqrt v.toNat : ℕ) : ℤ) ^ 2 ≤ _
  rw [← Nat.cast_pow]; omega
theorem sqrt_le {v : ℤ} (h : v ≤ 2 ^ 40) : 0 ≤ v.sqrt ∧ v.sqrt ≤ 2 ^ 21 := by
  have := sqrt_sq v; have := Int.sqrt_nonneg v; have := max_le h (show (0 : ℤ) ≤ 2 ^ 40 by norm_num)
  exact ⟨by omega, by nlinarith⟩
theorem roots_facts : ∀ (n : ℕ) (v : ℤ), (roots n v).1.length = n ∧ Glaze.sq (roots n v).1 + (roots n v).2 = v ∧ min v 0 ≤ (roots n v).2 ∧ (roots n v).2 ≤ v
  | 0, v => ⟨rfl, by simp [roots, Glaze.sq], min_le_left _ _, le_rfl⟩
  | n + 1, v => by
    obtain ⟨a, b, c, d⟩ := roots_facts n (v - v.sqrt ^ 2)
    have := sqrt_sq v; have := sq_nonneg v.sqrt
    simp only [roots, Glaze.sq, List.map_cons, List.sum_cons, List.length_cons] at *
    by_cases k : v < 0
    · have z : v.sqrt = 0 := by show ((Nat.sqrt v.toNat : ℕ) : ℤ) = 0; rw [Int.toNat_of_nonpos k.le]; rfl
      simp only [z] at *; omega
    · omega
theorem sq_append (a b : List ℤ) : Glaze.sq (a ++ b) = Glaze.sq a + Glaze.sq b := by simp [Glaze.sq]

section
variable (s : Input) (O : List ℤ × List ℤ) (κ : List ℤ) (x : Leaf) (r : ℤ)
def leftA : ℤ := 4101 ^ 2 - Glaze.sq x.a
def leftK : ℤ := s.row.b ^ 2 / s.row.tau - (2 * Glaze.sq κ - κ[0]! ^ 2)
def leftR : ℤ := high[shellOf s x]! - r
def gs : List ℤ := (roots 2 (leftA x)).1 ++ (roots 3 (leftK s κ)).1 ++ (roots 1 (leftR s x r)).1
def kcT : List ℤ := (intProduct (adjoined κ) s.c).toList
def room : ℤ := s.row.b ^ 2 - Glaze.sq (kcT s κ)
def rest : ℤ := room s κ - (room s κ).sqrt ^ 2
def f1 : ℤ := form O.1 (kcT s κ ++ [(room s κ).sqrt]) x.a
def both : ℤ := 16 * f1 s O κ x + form O.2 (kcT s κ ++ [(room s κ).sqrt]) x.a
def slackT : ℤ := (s.score - x.e - (s.row.C - r * (s.row.m0 * roundedUp (both s O κ x) 20 + s.row.m1 * r) : ℤ)).valMinAbs
def vals : List ℤ := [(roots 2 (leftA x)).2, (roots 3 (leftK s κ)).2, r - low[shellOf s x]!, (roots 1 (leftR s x r)).2, rest s κ / 2,
  (room s κ).sqrt - rest s κ / 2 - rest s κ % 2, roundedUp (f1 s O κ x) 16, f1 s O κ x - 2 ^ 16 * roundedUp (f1 s O κ x) 16,
  roundedUp (both s O κ x) 20 - roundedUp (f1 s O κ x) 16, both s O κ x - 2 ^ 20 * roundedUp (both s O κ x) 20, slackT s O κ x r]
def Base : Prop := (x.j.1 < 32 ∧ x.j.2 < 32) ∧ (0 ≤ r ∧ r < 2 ^ 15) ∧ Within (x.a ++ κ)
def Meets : Prop := Base κ x r ∧ (∀ p ∈ (ranges s.row.slack).zip (vals s O κ x r), p.1.Holds p.2) ∧ ∀ i, x.mu i + s.lambda i * x.e = s.link i
def front : List F := leafValues κ x ++ .replicate 60 0 ++ residues (gs s κ x r) ++ [if firstOf s x = 31 then (1 : F) else 0] ++
  [385, 390, 392].map (fun b => (leafValues κ x)[b]! * (leafValues κ x)[b + 1]!) ++ residues [r, rest s κ % 2]
theorem witness_eq : witness s O κ x r = if Meets s O κ x r then
    some (front s κ x r ++ residues (((ranges s.row.slack).zip (vals s O κ x r)).flatMap fun p => p.1.limbs p.2), x.a ++ κ ++ gs s κ x r) else none := by
  unfold witness
  refine if_congr ?_ ?_ rfl
  · unfold Meets Base; simp only [and_assoc]; rfl
  · simp only [front, residues, List.map_append, List.append_assoc]; rfl
theorem short_of (hs : s.row.Taken) (h : Meets s O κ x r) : Glaze.sq (x.a ++ κ ++ gs s κ x r) ≤ 2 ^ 26 := by
  obtain ⟨-, -, -, -, b0, b1, tau, -, sl⟩ := hs
  obtain ⟨⟨-, r0, -⟩, h, -⟩ := h
  have a := holds_least (fine sl _ (List.getElem_mem (n := 0) (by simp [ranges_len]))) (h (_, (roots 2 (leftA x)).2) (by simp [ranges, vals]))
  have k := holds_least (fine sl _ (List.getElem_mem (n := 1) (by simp [ranges_len]))) (h (_, (roots 3 (leftK s κ)).2) (by simp [ranges, vals]))
  have a1 := (roots_facts 2 (leftA x)).2.1; have k1 := (roots_facts 3 (leftK s κ)).2.1
  obtain ⟨-, q1, q2, -⟩ := roots_facts 1 (leftR s x r)
  have t := table_le.2 _ (shell_lt s x)
  have z : κ[0]! ^ 2 ≤ Glaze.sq κ := by
    cases κ with
    | nil => simp [Glaze.sq]
    | cons y l => have := List.sum_nonneg (l := l.map (· ^ 2)) fun v m => by obtain ⟨w, -, rfl⟩ := List.mem_map.1 m; positivity
                  simpa [Glaze.sq] using this
  have bb : s.row.b ^ 2 ≤ 45200 ^ 2 := by nlinarith
  change 0 ≤ _ at a k
  simp only [gs, sq_append]
  have ta : s.row.b ^ 2 / s.row.tau ≤ 45200 ^ 2 / 49 := by rcases tau with e | e <;> rw [e] <;> omega
  have e1 : leftA x = _ := rfl
  have e2 : leftK s κ = s.row.b ^ 2 / s.row.tau - (2 * Glaze.sq κ - κ[0]! ^ 2) := rfl
  have e3 : leftR s x r = high[shellOf s x]! - r := rfl
  conv at e1 => rhs; unfold leftA
  omega
end

end Refine.GlazeSamples.Score.Val

import Pingo.Game.Inner.Locks.Defs

/-! # Pingo: an honest folding of a true claim has the check value zero -/
noncomputable section
namespace Pingo.Game.Locks
open Classical Finset Function
open Common Coin Relation Folding
variable {Γ : Family}

/-- The check value is zero if the claim is true and each sent value is that of the prover's vectors `V`. -/
theorem point_zero {K : Type} [Field K] (two : (2 : K) ≠ 0) : ∀ (n : ℕ) (c : Triple K) (v : Fin n → K × K) (s : Fin n → K) (x γ : K)
    (μ : Fin n → K × K) (V : ℕ → (ℕ → K) × (ℕ → K)), c.Holds (2 ^ n) → V 0 = (c.X, c.Y) →
    (∀ i : Fin n, V (i + 1) = (halve (2 ^ (n - 1 - i)) (s i) (V i).1, halve (2 ^ (n - 1 - i)) (s i) (V i).2)) →
    (∀ i : Fin n, v i = sent (2 ^ (n - 1 - i)) (V i).1 (V i).2 (μ i)) → x = (V n).1 0 → point n v s x γ μ c = 0
  | 0, c, _, _, x, γ, _, V, h, e, _, _, hx => by
    have := holds_one.1 h
    rw [hx, e]
    show γ * (c.X 0 - c.X 0) + c.X 0 * c.Y 0 - c.Z = 0
    rw [this]; ring
  | n + 1, c, v, s, x, γ, μ, V, h, e, hV, hv, hx => by
    have e₀ : v 0 = sent (2 ^ n) c.X c.Y (μ 0) := by simpa [e] using hv 0
    have k : ∀ i : Fin n, n + 1 - 1 - (i.succ : ℕ) = n - 1 - i := fun i => by simp only [Fin.val_succ]; omega
    refine point_zero two n _ _ _ x γ _ (fun i => V (i + 1)) ?_ ?_ (fun i => ?_) (fun i => ?_) hx
    · rw [e₀]; exact step_holds two (by rwa [← pow_succ']) _ _
    · simpa [e, Folding.step] using hV 0
    · have := hV i.succ; rw [k] at this; exact this
    · have := hv i.succ; rw [k] at this; exact this

theorem two_ne : (2 : F) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff 2 prime).1 (by exact_mod_cast h)
  exact absurd (Nat.le_of_dvd two_pos this) (by norm_num [prime])

/-- The claim on values that meet all equations is true. -/
theorem claim_holds {P : Relation.Public} {val : Shared ℤ} (h : Holds Γ.row P val) (x : F) (w : Fin 37 → F) :
    (claim (Γ := Γ) P (val.map Int.cast) x w).Holds (2 ^ 9) := by
  have b := batch.2 F Γ.row P (val.map Int.cast) (fun ρ => w (.ofNat _ ρ.index)) x
  have z : ∀ ρ, residue Γ.row P (val.map (Int.cast : ℤ → F)) ρ = 0 := fun ρ => by
    have m := (maps ℤ F (Int.castRingHom F) Γ.row P val 0 0).1 ρ
    rw [Int.coe_castRingHom] at m
    rw [residue, m.1, m.2, h ρ, sub_self]
  simp only [z, mul_zero, sum_const_zero, sub_eq_zero] at b
  simp only [Triple.Holds, claim, dot]
  rw [← b, show 2 ^ 9 = 512 from rfl, ← Fin.sum_univ_eq_sum_range fun i => seq _ i * seq _ i]
  exact sum_congr rfl fun i _ => by simp only [seq, dif_pos i.2]

/-- The vectors of a prover after `n` coins. -/
def vecsAt (g : Triple F) (s : ℕ → F) : ℕ → (ℕ → F) × (ℕ → F)
  | 0 => (g.X, g.Y)
  | n + 1 => (halve (2 ^ (8 - n)) (s n) (vecsAt g s n).1, halve (2 ^ (8 - n)) (s n) (vecsAt g s n).2)
/-- Its answer to coin `n`. -/
def answerAt (g : Triple F) (μ : Fin 9 → F × F) (s : ℕ → F) (n : ℕ) : F × F ⊕ F :=
  if h : n + 1 < 9 then .inl (sent (2 ^ (7 - n)) (vecsAt g s (n + 1)).1 (vecsAt g s (n + 1)).2 (μ ⟨_, h⟩)) else .inr ((vecsAt g s (n + 1)).1 0)
/-- The coins and answers `fs` and the vectors `V` are those of the prover on the claim `g`. -/
def Follows (g : Triple F) (μ : Fin 9 → F × F) (fs : List (F × (F × F ⊕ F))) (V : (ℕ → F) × (ℕ → F)) : Prop :=
  ∀ s : ℕ → F, (∀ n (h : n < fs.length), fs[n].1 = s n) → V = vecsAt g s fs.length ∧ ∀ n (h : n < fs.length), fs[n].2 = answerAt g μ s n
theorem Follows.nil (g : Triple F) (μ) : Follows g μ [] (g.X, g.Y) := fun _ _ => ⟨rfl, nofun⟩
theorem Follows.snoc {g : Triple F} {μ fs V} (h : Follows g μ fs V) (x : F) :
    let X := halve (2 ^ (8 - fs.length)) x V.1; let Y := halve (2 ^ (8 - fs.length)) x V.2
    Follows g μ (fs ++ [(x, if h : fs.length + 1 < 9 then .inl (sent (2 ^ (7 - fs.length)) X Y (μ ⟨_, h⟩)) else .inr (X 0))]) (X, Y) := by
  intro X Y s hs
  have e : x = s fs.length := by simpa using hs fs.length (by simp)
  obtain ⟨a, b⟩ := h s fun n hn => by
    have := hs n (by simp; omega)
    rwa [List.getElem_append_left hn] at this
  have c : (X, Y) = vecsAt g s (fs.length + 1) := by simp only [X, Y, vecsAt, ← a, ← e]
  refine ⟨by simpa using c, fun n hn => ?_⟩
  by_cases q : n < fs.length
  · rw [List.getElem_append_left q]; exact b n q
  · obtain rfl : n = fs.length := by simp at hn; omega
    simp only [List.getElem_concat_length, answerAt, ← c]

theorem Follows.zero {g : Triple F} {μ V} {v : Fin 9 → F × F} {s : Fin 9 → F} {x : F} (t : g.Holds (2 ^ 9))
    (first : v 0 = sent (2 ^ 8) g.X g.Y (μ 0))
    (h : Follows g μ (List.ofFn fun n : Fin 9 => (s n, if h : n.val + 1 < 9 then .inl (v ⟨_, h⟩) else .inr x)) V) (γ : F) :
    point 9 v s x γ μ g = 0 := by
  let s' (n : ℕ) : F := if h : n < 9 then s ⟨n, h⟩ else 0
  have a := (h s' fun n hn => by simp only [List.getElem_ofFn, s', dif_pos (show n < 9 by simpa using hn)]).2
  simp only [List.length_ofFn, List.getElem_ofFn, answerAt] at a
  refine point_zero two_ne 9 g v s x γ μ (vecsAt g s') t rfl (fun i => ?_) (fun i => ?_) ?_
  · simp only [vecsAt, s', dif_pos i.2]
  · obtain ⟨_ | i, hi⟩ := i
    · exact first
    · have := a i (by omega)
      rw [dif_pos hi, dif_pos hi] at this
      rw [Sum.inl.inj this, show 9 - 1 - (i + 1) = 7 - i by omega]
  · simpa using a 8 (by norm_num)
end Pingo.Game.Locks

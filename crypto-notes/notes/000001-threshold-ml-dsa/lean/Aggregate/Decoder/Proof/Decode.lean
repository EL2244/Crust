import Aggregate.Decoder.Proof.Routine
import Aggregate.Decoder.Statement.Decode
open Aggregate.Iop.Decoder Aggregate.Iop.Fields Aggregate.Iop.Inner

/-! # The list decoder returns a witness whenever its list holds one -/

noncomputable section
namespace Aggregate.Decode
open Classical Finset Aggregate.Iop
open Aggregate.Iop.Fields (K)

/-- The radius and depth that the analysis of the decoder asks for. -/
def Fits (mu : ℕ) (l : Lv) : Prop := l.k ≤ mu ∧ l.k ≤ 2 ^ (mu - l.k) ∧ mu - l.k + l.rate ≤ 27 ∧
  rowsOf mu l * degOf mu l < (l.A - 1) ^ 2 ∧ l.A - 1 ≤ rowsOf mu l

theorem decode_ok {mu : ℕ} {l : Lv} {gates : ℕ} {c : Counts} (hs : Serves mu l gates c) (_ : Fits mu l)
    {ok : (ℕ → K) → Prop} {f : ℕ → ℕ → K} (h : ∃ W ∈ Candidates cm mu l f, ok W) : ok (decode mu l gates c ok f) :=
  listDecode_ok hs h

theorem columns_flat {n : ℕ} {a : ℕ → ℕ → K} (h : ∀ c k, 2 ^ n ≤ k → a c k = 0) :
    columns n (fun i => a (i / 2 ^ n) (i % 2 ^ n)) = a := funext₂ fun c j => by
  have pos : 0 < 2 ^ n := by positivity
  unfold columns
  split_ifs with hj
  · simp only [mul_comm c, Nat.mul_add_div pos, Nat.div_eq_of_lt hj, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, add_zero]
  · exact (h c j (not_lt.1 hj)).symm

theorem flat_at (a : ℕ → ℕ → K) {lo b n i : ℕ} (e : n = lo + b) (hi : i < 2 ^ b) (c j : ℕ) :
    a ((c * 2 ^ n + (j % 2 ^ lo + 2 ^ lo * i)) / 2 ^ n) ((c * 2 ^ n + (j % 2 ^ lo + 2 ^ lo * i)) % 2 ^ n) =
      a c (j % 2 ^ lo + 2 ^ lo * i) := by
  have : j % 2 ^ lo + 2 ^ lo * i < 2 ^ n := by
    have := Nat.mod_lt j (show 0 < 2 ^ lo by positivity)
    calc _ < 2 ^ lo * (i + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ 2 ^ lo * 2 ^ b := Nat.mul_le_mul_left _ hi
      _ = _ := by rw [e, pow_add]
  rw [mul_comm c, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt this, Nat.mul_add_mod, Nat.mod_eq_of_lt this, add_zero]

/-- A table near the word, laid out in one column after another, is in the decoder's list. -/
theorem near_lam {g : Inner.Group} {ids : Finset ℕ} (sub : ids ⊆ range (2 ^ g.kappa)) {f a : Tab K}
    (ha : a ∈ Inner.listAt cm g ids f) : (fun i => a (i / 2 ^ g.logMsg) (i % 2 ^ g.logMsg)) ∈
      Candidates cm (g.kappa + g.logMsg) (level g) fun r c => if c ∈ ids then f r c else 0 := by
  obtain ⟨on, near⟩ := ha
  have pos : 0 < 2 ^ g.logMsg := by positivity
  have e0 : g.kappa + g.logMsg - (level g).k = g.logMsg := Nat.add_sub_cancel_left _ _
  unfold Candidates
  dsimp only
  generalize g.kappa + g.logMsg - (level g).k = n at e0
  subst e0
  refine ⟨fun i hi => on _ _ (.inl fun h => ?_), 0, le_trans near
    (Set.ncard_le_ncard (α := Fin (2 ^ (g.logMsg + g.rate))) ?_ (Set.toFinite _))⟩
  · have := mem_range.1 (sub h)
    rw [Nat.div_lt_iff_lt_mul pos, ← pow_add] at this
    omega
  · intro r hr t _
    have e : enc g.logMsg (fun j => a ((t * 2 ^ g.logMsg + j) / 2 ^ g.logMsg) ((t * 2 ^ g.logMsg + j) % 2 ^ g.logMsg))
        (cm r) = enc g.logMsg (a t) (cm r) := sum_congr rfl fun j hj => by
      have := mem_range.1 hj
      simp only [mul_comm t, Nat.mul_add_div pos, Nat.div_eq_of_lt this, Nat.mul_add_mod, Nat.mod_eq_of_lt this, add_zero]
    rw [e, show above g.logMsg (level g).k ((0 : ℕ → ℕ → K) t) (cm r) = 0 by simp [above], add_zero]
    split_ifs with ht
    · exact hr t ht
    · exact sum_eq_zero fun j _ => by rw [on t j (.inl ht), zero_mul]

/-- So the decoder returns a table that meets `ok`, where a table of the list does. -/
theorem decode_list {g : Inner.Group} {ids : Finset ℕ} (sub : ids ⊆ range (2 ^ g.kappa)) {gates : ℕ}
    {c : Counts} (hs : Serves (g.kappa + g.logMsg) (level g) gates c) (hf : Fits (g.kappa + g.logMsg) (level g))
    {ok : Tab K → Prop} {f a : Tab K} (ha : a ∈ Inner.listAt cm g ids f) (h : ok a) :
    ok (columns g.logMsg (decode (g.kappa + g.logMsg) (level g) gates c (fun W => ok (columns g.logMsg W))
      fun r c => if c ∈ ids then f r c else 0)) :=
  decode_ok (ok := fun W => ok (columns g.logMsg W)) hs hf
    ⟨_, near_lam sub ha, show ok (columns g.logMsg _) by rw [columns_flat fun c k hk => ha.1 c k (.inr hk)]; exact h⟩

end Aggregate.Decode

import Faest.Proof.AvgReg
import Faest.Proof.GF
/-! Isolation of one key by a pairwise independent hash. -/
namespace Faest
open Enum

def hsel {n : Nat} (s : Nat) (a b k : BitVec n) : Bool := ((⟨a⟩ : GF n) * ⟨k⟩ + ⟨b⟩).val.setWidth s == 0

theorem hsel_reg {n : Nat} [hf : GF.IsField n] {k k' : BitVec n} (hne : k ≠ k') :
    Reg fun p : BitVec n × BitVec n =>
      (((⟨p.1⟩ : GF n) * ⟨k⟩ + ⟨p.2⟩).val, ((⟨p.1⟩ : GF n) * ⟨k'⟩ + ⟨p.2⟩).val) := by
  refine Reg.of_inj fun ⟨a, b⟩ ⟨a', b'⟩ h => ?_
  have h1 : (⟨a⟩ : GF n) * ⟨k⟩ + ⟨b⟩ = (⟨a'⟩ : GF n) * ⟨k⟩ + ⟨b'⟩ := GF.ext (congrArg Prod.fst h)
  have h2 : (⟨a⟩ : GF n) * ⟨k'⟩ + ⟨b⟩ = (⟨a'⟩ : GF n) * ⟨k'⟩ + ⟨b'⟩ := GF.ext (congrArg Prod.snd h)
  have h3 : ((⟨a⟩ : GF n) + ⟨a'⟩) * (⟨k⟩ + ⟨k'⟩) = 0 := by grind
  rcases hf.noZeroDiv _ _ h3 with e | e
  · have ea := GF.add_eq_zero_iff.1 e
    rw [← ea] at h1
    have eb : (⟨b⟩ : GF n) = ⟨b'⟩ := by grind
    cases ea; cases eb; rfl
  · have := GF.add_eq_zero_iff.1 e
    cases this; exact absurd rfl hne

theorem hsel_one {n s : Nat} (hs : s ≤ n) (k : BitVec n) :
    avg (fun p : BitVec n × BitVec n => ind (hsel s p.1 p.2 k = true)) = 1 / 2 ^ s := by
  rw [avg_prod, ← avg_const (α := BitVec n) (1 / 2 ^ s)]
  refine avg_congr fun a => ?_
  rw [← avg_ind_setWidth_eq hs 0]
  have := (Reg.gf_val.comp ((Reg.gf_add_left ((⟨a⟩ : GF n) * ⟨k⟩)).comp Reg.gf_mk))
    fun x : BitVec n => ind (x.setWidth s = 0)
  rw [← this]
  exact avg_congr fun b => ind_congr (by simp [hsel])

theorem hsel_two {n s : Nat} [GF.IsField n] (hs : s ≤ n) {k k' : BitVec n} (hne : k ≠ k') :
    avg (fun p : BitVec n × BitVec n => ind (hsel s p.1 p.2 k = true ∧ hsel s p.1 p.2 k' = true))
      = 1 / 2 ^ s * (1 / 2 ^ s) := by
  have := hsel_reg hne fun x : BitVec n × BitVec n => ind (x.1.setWidth s = 0) * ind (x.2.setWidth s = 0)
  rw [avg_prod (f := fun x : BitVec n × BitVec n => ind (x.1.setWidth s = 0) * ind (x.2.setWidth s = 0))] at this
  simp only [avg_mul_left, avg_mul_right, avg_ind_setWidth_eq hs] at this
  rw [← this]
  exact avg_congr fun p => by rw [← ind_and]; exact ind_congr (by simp [hsel])

theorem exists_level {m : Nat} (hm : 1 ≤ m) : ∀ n, 4 * m ≤ 3 * 2 ^ n →
    ∃ s, s ≤ n ∧ 4 * m ≤ 3 * 2 ^ s ∧ 3 * 2 ^ s < 8 * m
  | 0, h => by omega
  | n + 1, h => by
    by_cases h' : 4 * m ≤ 3 * 2 ^ n
    · obtain ⟨s, a, b⟩ := exists_level hm n h'; exact ⟨s, by omega, b⟩
    · exact ⟨n + 1, Nat.le_refl _, h, by rw [Nat.pow_succ]; omega⟩

/-- Exactly `k` is selected among `V`. -/
def Only {n : Nat} (V : List (BitVec n)) (s : Nat) (a b k : BitVec n) : Prop :=
  hsel s a b k = true ∧ ∀ k' ∈ V, hsel s a b k' = true → k' = k

theorem only_ge {n s : Nat} [GF.IsField n] (hs : s ≤ n) {V : List (BitVec n)} {k : BitVec n}
    (h1 : 4 * V.length ≤ 3 * 2 ^ s) (h2 : 3 * 2 ^ s < 8 * V.length) :
    3 / 16 ≤ V.length * avg fun p : BitVec n × BitVec n => ind (Only V s p.1 p.2 k) := by
  have hp : ∀ p : BitVec n × BitVec n, ind (hsel s p.1 p.2 k = true) ≤ ind (Only V s p.1 p.2 k) +
      ind (∃ k' ∈ V, k ≠ k' ∧ hsel s p.1 p.2 k = true ∧ hsel s p.1 p.2 k' = true) := fun p =>
    Rat.le_trans (ind_mono fun h => by
      by_cases e : ∀ k' ∈ V, hsel s p.1 p.2 k' = true → k' = k
      · exact Or.inl ⟨h, e⟩
      · refine Or.inr (Classical.byContradiction fun c => e fun k' hk' hh => Classical.byContradiction fun ne => ?_)
        exact c ⟨k', hk', fun x => ne x.symm, h, hh⟩) (ind_or_le _ _)
  have ht : (0 : Rat) < 2 ^ s := Rat.pow_pos (by decide)
  have hu : (0 : Rat) < 1 / 2 ^ s := by rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.2 ht
  have a1 := avg_mono hp
  rw [avg_add, hsel_one hs] at a1
  have a2 := avg_ind_exists_le_mul V (fun k' (p : BitVec n × BitVec n) =>
      k ≠ k' ∧ hsel s p.1 p.2 k = true ∧ hsel s p.1 p.2 k' = true) (ε := 1 / 2 ^ s * (1 / 2 ^ s))
    fun k' _ => by
      by_cases e : k = k'
      · rw [avg_congr (g := fun _ => 0) fun p => ind_false fun h => h.1 e, avg_zero]
        exact Rat.mul_nonneg (Rat.le_of_lt hu) (Rat.le_of_lt hu)
      · rw [← hsel_two hs e]; exact avg_mono fun p => ind_mono fun h => h.2
  have c1 : (4 : Rat) * V.length ≤ 3 * 2 ^ s := by exact_mod_cast h1
  have c2 : (3 : Rat) * 2 ^ s ≤ 8 * V.length := by exact_mod_cast Nat.le_of_lt h2
  have hm : (0 : Rat) ≤ V.length := Rat.natCast_nonneg
  have e : (2 : Rat) ^ s * (1 / 2 ^ s) = 1 := by grind
  generalize (1 : Rat) / 2 ^ s = u at *
  generalize (2 : Rat) ^ s = T at *
  generalize (V.length : Rat) = m at *
  generalize (avg fun p : BitVec n × BitVec n => ind (Only V s p.1 p.2 k)) = x at *
  have b1 := Rat.mul_le_mul_of_nonneg_right c1 (Rat.le_of_lt hu)
  have b2 := Rat.mul_le_mul_of_nonneg_right c2 (Rat.le_of_lt hu)
  have b3 : m * (u - m * (u * u)) ≤ m * x := Rat.mul_le_mul_of_nonneg_left (by grind) hm
  have b4 : 0 ≤ (3 / 4 - m * u) * (m * u - 1 / 4) := Rat.mul_nonneg (by grind) (by grind)
  grind

/-- Isolation: the run with hashed selection simulates the run for each valid key. -/
theorem isolate {n : Nat} [GF.IsField n] (valid : BitVec n → Bool) (p : (BitVec n → Bool) → Rat)
    (hp : ∀ f, 0 ≤ p f) (hm : 4 * (elems.filter valid).length ≤ 3 * 2 ^ n) :
    lsum (elems.filter valid) (fun k => p (· == k)) ≤ 16 * (n + 1) / 3 * lsum (elems.filter valid) fun _ =>
      avg fun s : Fin (n + 1) => avg fun a => avg fun b => p fun k' => valid k' && hsel s.val a b k' := by
  generalize hV : elems.filter valid = V at *
  have hmem : ∀ k, k ∈ V ↔ valid k = true := fun k => by rw [← hV]; simp [complete]
  have hnd : V.Nodup := hV ▸ nodup.filter _
  by_cases h0 : V = []
  · subst h0; simp [lsum]
  obtain ⟨s, hs, h1, h2⟩ := exists_level (List.length_pos_iff.2 h0) n hm
  have hB : ∀ (s : Nat) (x : BitVec n × BitVec n), lsum V (fun k => ind (Only V s x.1 x.2 k) * p (· == k)) ≤
      p fun k' => valid k' && hsel s x.1 x.2 k' := fun s x => by
    by_cases e : ∃ k ∈ V, Only V s x.1 x.2 k
    · obtain ⟨k, hk, ho⟩ := e
      have : (fun k' => valid k' && hsel s x.1 x.2 k') = (· == k) := funext fun k' => by
        by_cases c : k' = k
        · subst c; simp [(hmem _).1 hk, ho.1]
        · have : ¬ (valid k' = true ∧ hsel s x.1 x.2 k' = true) := fun h => c (ho.2 k' ((hmem _).2 h.1) h.2)
          rw [beq_false_of_ne c]; simpa using this
      rw [this, lsum_congr (g := fun k' => ind (k' = k) * p (· == k)) fun k' hk' => by
        by_cases c : k' = k
        · subst c; rw [ind_true ho, ind_true rfl]
        · rw [ind_false c, ind_false fun h : Only V s x.1 x.2 k' => c (h.2 k hk ho.1).symm]; simp]
      rw [lsum_mul_right, lsum_ind_eq_of_nodup hnd, ind_true hk, Rat.one_mul]; exact Rat.le_refl
    · rw [lsum_congr (g := fun _ => 0) fun k hk => by rw [ind_false fun h => e ⟨k, hk, h⟩]; simp, lsum_zero]
      exact hp _
  have b1 := avg_mono (hB s)
  rw [avg_lsum, avg_prod] at b1
  simp only [avg_mul_right] at b1
  have b2 : lsum V (fun k => 3 / 16 * p (· == k)) ≤ V.length * lsum V fun k =>
      (avg fun x : BitVec n × BitVec n => ind (Only V s x.1 x.2 k)) * p (· == k) := by
    rw [← lsum_mul_left]
    refine lsum_mono fun k _ => ?_
    rw [← Rat.mul_assoc]; exact Rat.mul_le_mul_of_nonneg_right (only_ge hs h1 h2) (hp _)
  rw [lsum_mul_left] at b2
  have b3 := le_lsum_of_mem (l := (elems : List (Fin (n + 1))))
    (f := fun s => avg fun a => avg fun b => p fun k' => valid k' && hsel s.val a b k')
    (fun _ _ => avg_nonneg fun _ => avg_nonneg fun _ => hp _) (complete ⟨s, by omega⟩)
  rw [lsum_const]
  have hm0 : (0 : Rat) ≤ V.length := Rat.natCast_nonneg
  have b4 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans b1 b3) hm0
  have hn : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have e : ∀ f : Fin (n + 1) → Rat, avg f * (n + 1) = lsum elems f := fun f => by
    simp only [avg, card_fin]; push_cast; grind
  rw [← e] at b4
  grind

end Faest

import Graupel.Proof.RowsLimbs
import Graupel.Statement.Circuit.Steps
open Graupel.Proof.Rows
noncomputable section
namespace Graupel.Proof.Noise.Moves
open Classical Finset Graupel.Proof.Rows

theorem primes_zero (l : ℕ) : primes l 0 = chainPrimes.take l := by simp [primes, specials]
theorem specials_zero : (specials 0).prod = 1 := by simp [specials]
theorem take_mono {l l' : ℕ} (h : l ≤ l') {c : List ℕ} {p : ℕ} (hp : p ∈ c.take l) : p ∈ c.take l' :=
  (List.take_prefix_take_left h).subset hp
theorem primes_mono {l l' s s' p : ℕ} (hl : l ≤ l') (hs : s ≤ s') (hp : p ∈ primes l s) : p ∈ primes l' s' :=
  List.mem_append.2 ((List.mem_append.1 hp).imp (take_mono hl) (take_mono hs))
theorem low_mem {l s p : ℕ} (hp : p ∈ chainPrimes.take l) : p ∈ primes l s := List.mem_append_left _ hp
theorem primes_sublist {l : ℕ} (hl : l ≤ 29) (s : ℕ) : (primes l s).Sublist chainPrimes := by
  have := (List.take_prefix_take_left (l := chainPrimes) hl).sublist.append (List.take_sublist s (chainPrimes.drop 29))
  rwa [List.take_append_drop] at this
theorem primes_nodup {l : ℕ} (hl : l ≤ 29) (s : ℕ) : (primes l s).Nodup := primes_held.2.1.sublist (primes_sublist hl s)
theorem primes_prime {l s p : ℕ} (hp : p ∈ primes l s) : p.Prime := chain_prime p ((List.mem_append.1 hp).elim
  List.mem_of_mem_take fun h => List.mem_of_mem_drop (List.mem_of_mem_take h))
theorem special_dvd {s p : ℕ} (hp : p ∈ specials s) : (p : RingSk) ∣ ((specials s).prod : ℕ) :=
  Nat.cast_dvd_cast (List.dvd_prod hp)
theorem specials_split {s n : ℕ} (h : s ≤ n) : (specials n).prod = (specials s).prod * ((specials n).drop s).prod := by
  rw [← List.prod_append, show specials s = (specials n).take s by rw [specials, specials, List.take_take, min_eq_left h],
    List.take_append_drop]
theorem primes_split (l d s : ℕ) : primes l s = chainPrimes.take (l - d) ++ (dropped l d ++ specials s) := by
  rw [← List.append_assoc, dropped, show chainPrimes.take (l - d) = (chainPrimes.take l).take (l - d) by
    rw [List.take_take, min_eq_left (Nat.sub_le ..)], List.take_append_drop, primes]

variable {ps qs : List ℕ} {x y z x' y' : RingSk} {c d : RingSk × RingSk}
theorem cong_mono (h : Cong ps x y) (sub : ∀ p ∈ qs, p ∈ ps) : Cong qs x y := fun p hp => h p (sub p hp)
theorem cong_refl (ps : List ℕ) (x : RingSk) : Cong ps x x := fun _ _ => by simp
theorem cong_of_eq (e : x = y) : Cong ps x y := e ▸ cong_refl ps x
theorem cong_trans (h : Cong ps x y) (k : Cong ps y z) : Cong ps x z := fun p hp => by
  simpa using dvd_add (h p hp) (k p hp)
theorem cong_add (h : Cong ps x y) (k : Cong ps x' y') : Cong ps (x + x') (y + y') := fun p hp => by
  rw [add_sub_add_comm]; exact dvd_add (h p hp) (k p hp)
theorem cong_left (a : RingSk) (h : Cong ps x y) : Cong ps (a * x) (a * y) := fun p hp => by
  rw [← mul_sub]; exact (h p hp).mul_left a
theorem cong_mul (h : Cong ps x y) (k : Cong ps x' y') : Cong ps (x * x') (y * y') :=
  cong_trans (cong_left x k) (by rw [mul_comm x, mul_comm y]; exact cong_left y' h)
theorem cong_map (m : Auto) (h : Cong ps x y) : Cong ps (m x) (m y) := fun p hp => by
  simpa using map_dvd m (h p hp)
theorem cong_append : Cong (ps ++ qs) x y ↔ Cong ps x y ∧ Cong qs x y := List.forall_mem_append
theorem cong_special (s : ℕ) (x y : RingSk) : Cong (specials s) ((specials s).prod * x) ((specials s).prod * y) := fun p hp => by
  rw [← mul_sub]; exact (special_dvd hp).mul_right _

variable (h : Hidden) (b : Bool)
def under : RingSk := if b then RingSk.ofOk h.S2 else h.S
theorem phase_eq (c : RingSk × RingSk) : h.phase b c = c.1 + c.2 * under h b := rfl
theorem phase_add (c d : RingSk × RingSk) : h.phase b (c + d) = h.phase b c + h.phase b d := by
  simp only [phase_eq, Prod.fst_add, Prod.snd_add]; ring
theorem phase_sub (c d : RingSk × RingSk) : h.phase b (c - d) = h.phase b c - h.phase b d := by
  simp only [phase_eq, Prod.fst_sub, Prod.snd_sub]; ring
theorem phase_smul (a : RingSk) (c : RingSk × RingSk) : h.phase b (a • c) = a * h.phase b c := by
  simp only [phase_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
theorem phase_nsmul (a : ℕ) (c : RingSk × RingSk) : h.phase b (a • c) = a * h.phase b c := by
  rw [← phase_smul, Nat.cast_smul_eq_nsmul]
theorem phase_zero : h.phase b 0 = 0 := by simp [phase_eq]
theorem phase_left (y : RingSk) : h.phase b (y, 0) = y := by simp [phase_eq]
theorem phase_sum {ι : Type} (s : Finset ι) (f : ι → RingSk × RingSk) : h.phase b (∑ i ∈ s, f i) = ∑ i ∈ s, h.phase b (f i) := by
  simp only [phase_eq, Prod.fst_sum, Prod.snd_sum, sum_add_distrib, sum_mul]
theorem phase_cong (k : Congs ps c d) : Cong ps (h.phase b c) (h.phase b d) := cong_add k.1 (cong_mul k.2 (cong_refl _ _))

theorem zero_of_norm {K : RingSk} (k : ∀ σ : Emb, ‖σ K‖ ≤ 0) : K = 0 :=
  Subtype.ext (norm_le_zero_iff.1 (k RingSk.val.toRingHom))
variable {h} {w : Wire} {v : RingSk}
theorem settled (g : w.Good h v) (s : w.Settled) : Cong (chainPrimes.take w.level) (Rows.tp ^ w.e * h.phase w.sub w.c) v := by
  obtain ⟨-, -, K, c, k, -⟩ := g
  rw [s.2] at k
  rwa [zero_of_norm k, s.1, primes_zero, specials_zero, Nat.cast_one, one_mul, mul_zero, add_zero] at c
theorem meets (g : w.Good h v) : Meets h.S h.rows w.claim fun σ => σ v := g.2.2.choose_spec.2.2
theorem meets_congr {S : RingSk} {u : Seeds} {k : Claim} {f f' : Emb → ℂ} (m : Meets S u k f) (e : ∀ σ, f' σ = f σ) :
    Meets S u k f' := funext e ▸ m
theorem good (s : w.Settled) (l : w.level ≤ 29) (c : Cong (chainPrimes.take w.level) (Rows.tp ^ w.e * h.phase w.sub w.c) v)
    (m : Meets h.S h.rows w.claim fun σ => σ v) : w.Good h v := by
  refine ⟨l, by rw [s.1]; norm_num, 0, ?_, fun σ => by simp [s.2], m⟩
  rwa [s.1, primes_zero, specials_zero, Nat.cast_one, one_mul, mul_zero, add_zero]
end Graupel.Proof.Noise.Moves

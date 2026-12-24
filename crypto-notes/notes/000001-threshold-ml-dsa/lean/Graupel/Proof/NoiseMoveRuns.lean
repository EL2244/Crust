import Graupel.Proof.NoiseMoveApply
import Graupel.Proof.NoiseMoveWitSpec
open Graupel.Proof.Rows
noncomputable section
namespace Graupel.Proof.Noise.Moves
open Classical Finset Graupel.Proof.Rows

theorem parted (q : ℕ) (x : RingSk) (pos : 0 < q) : ∃ r c, Rounded r q ∧ x - r = q * c := by
  obtain ⟨v, rfl⟩ := elt_surjective x
  obtain ⟨c, hc⟩ := (dvd_elt q (v - fun a k => (v a k).bmod q)).2 fun a k => Int.dvd_self_sub_bmod
  refine ⟨RingSk.element fun a k => (v a k).bmod q, c, ⟨_, rfl, fun a k => ?_⟩, by rw [← elt_sub, hc]⟩
  have lo := Int.le_bmod (x := v a k) pos
  have hi := Int.bmod_lt (x := v a k) pos
  have : 2 * |(v a k).bmod q| ≤ q := by rcases abs_cases ((v a k).bmod q) with h | h <;> omega
  have : 2 * |(((v a k).bmod q : ℤ) : ℝ)| ≤ q := by exact_mod_cast this
  have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  linarith
theorem parted_pair {q : ℕ} (pos : 0 < q) (x : RingSk × RingSk) : ∃ r c : RingSk × RingSk, Rounded r.1 q ∧ Rounded r.2 q ∧ x - r = q • c := by
  obtain ⟨r1, c1, a1, e1⟩ := parted q x.1 pos
  obtain ⟨r2, c2, a2, e2⟩ := parted q x.2 pos
  exact ⟨(r1, r2), (c1, c2), a1, a2, Prod.ext (by simpa using e1) (by simpa using e2)⟩
theorem congs_of_eq {ps : List ℕ} {c d : RingSk × RingSk} (e : c = d) : Congs ps c d := e ▸ ⟨cong_refl _ _, cong_refl _ _⟩
theorem congs_of_part {ps : List ℕ} {x r c : RingSk × RingSk} (e : x - r = ps.prod • c) : Congs ps x r :=
  ⟨fun p hp => by rw [← Prod.fst_sub, e, Prod.smul_fst, nsmul_eq_mul]; exact (Nat.cast_dvd_cast (List.dvd_prod hp)).mul_right _,
    fun p hp => by rw [← Prod.snd_sub, e, Prod.smul_snd, nsmul_eq_mul]; exact (Nat.cast_dvd_cast (List.dvd_prod hp)).mul_right _⟩
theorem solve {a : RingSk} {ps : List ℕ} (co : IsCoprime a ((ps.prod : ℕ) : RingSk)) (y : RingSk) : ∃ u, Cong ps (a * u) y := by
  obtain ⟨u, v, e⟩ := co
  refine ⟨u * y, fun p hp => ?_⟩
  convert (Nat.cast_dvd_cast (α := RingSk) (List.dvd_prod hp)).mul_left (-(v * y)) using 1
  linear_combination y * e
theorem solve_tp (l s e : ℕ) (y : RingSk) : ∃ u, Cong (primes l s) (Rows.tp ^ e * u) y := solve (tp_coprime (fun _ hp => hp) e) y
theorem has_digits (n : Name) (l s : ℕ) (f : RingSk) (hl : l ≤ n.shape.2.1) (hs : s ≤ n.shape.2.2.1) : ∃ D : Fin n.rows.length → RingSk,
    Cuts n l s f D ∧ ∀ g : Fin n.rows.length, Rounded (D g) ((n.moduli l).getD g 1) := by
  have nd := List.nodup_append.1 (primes_nodup (hl.trans (shaped n).1) n.shape.2.2.1)
  have each (g : Fin n.rows.length) : ∃ D, Rounded D ((n.moduli l).getD g 1) ∧ ∀ p ∈ n.rows[g].digit, p ∈ chainPrimes.take l →
      (p : RingSk) ∣ (((specials n.shape.2.2.1).drop s).prod : ℕ) * D - f := by
    obtain ⟨u, hu⟩ := solve (a := (((specials n.shape.2.2.1).drop s).prod : ℕ)) (ps := n.rows[g].digit.filter (· ∈ chainPrimes.take l))
      (Nat.coprime_list_prod_left_iff.2 fun a ha => Nat.coprime_list_prod_right_iff.2 fun b hb => (Nat.coprime_primes
        (primes_prime (l := l) (List.mem_append_right _ (List.mem_of_mem_drop ha))) (primes_prime (s := 0) (low_mem
          (modulus_mem.1 hb).2))).2 (nd.2.2 b (modulus_mem.1 hb).2 a (List.mem_of_mem_drop ha)).symm).cast f
    obtain ⟨r, c, round, e⟩ := parted _ u (modulus_pos n l g)
    refine ⟨r, round, fun p hp low => ?_⟩
    convert dvd_sub (hu p (modulus_mem.2 ⟨hp, low⟩)) ((modulus_dvd.1 ⟨c, e⟩ p hp low).mul_left
      (((specials n.shape.2.2.1).drop s).prod : ℕ)) using 1
    ring
  choose D round cls using each
  exact ⟨D, ⟨hl, hs, le_rfl, fun p hp => (shaped n).2.2.2.2.1 p (take_mono hl hp), cls⟩, round⟩
theorem digits_held : Digits := ⟨has_digits, parted⟩
theorem runnable : Runnable := fun G ws => by
  refine ⟨fun x n s st main kind hl hs => ?_, fun t n l s e kind hl hs fit => ?_, fun t k0 l s e b hl hs fit => ?_,
    fun x k st => ?_, fun x s st hs => ?_, fun x d hd => ?_⟩
  · obtain ⟨D, cuts, -⟩ := has_digits n _ s (n.map (ws x).c.2) hl hs
    exact ⟨⟨(ws x).level, s, (ws x).e, n.sub, gathered G n s (n.map (ws x).c.1, 0) D, _, _⟩, rfl, st, main, kind, rfl, rfl, rfl, rfl, _, D, cuts, congs_of_eq rfl, rfl⟩
  · obtain ⟨D, cuts, -⟩ := has_digits n l s (Rows.tp ^ e * (t.map fun j => (ws j.1).c.2 * (ws j.2).c.2).sum) hl hs
    exact ⟨⟨l, s, e, false, gathered G n s (Rows.tp ^ e • (t.map fun j => ((ws j.1).c.1 * (ws j.2).c.1,
      (ws j.1).c.1 * (ws j.2).c.2 + (ws j.1).c.2 * (ws j.2).c.1)).sum) D, _, _⟩, rfl, kind, rfl, fit, rfl, _, D, cuts, congs_of_eq rfl, rfl⟩
  · obtain ⟨y, hy⟩ := solve_tp l s e ((specials s).prod * k0)
    exact ⟨⟨l, s, e, b, _, _, _⟩, rfl, hl, hs, fit, ⟨y, hy, congs_of_eq rfl⟩, rfl, rfl⟩
  · obtain ⟨u, hu⟩ := solve_tp (ws x).level 0 k (ws x).c.1
    obtain ⟨v, hv⟩ := solve_tp (ws x).level 0 k (ws x).c.2
    exact ⟨{ ws x with e := (ws x).e + k, c := (u, v) }, st, rfl, hu, hv⟩
  · exact ⟨{ ws x with special := s, c := (specials s).prod • (ws x).c }, rfl, st, hs, rfl, congs_of_eq rfl⟩
  · obtain ⟨r, c, -, -, e⟩ := parted_pair (prod_pos (l := (ws x).level) (s := (ws x).special) fun p hp =>
      primes_split (ws x).level d (ws x).special ▸ List.mem_append_right _ hp) (ws x).c
    exact ⟨_, rfl, rfl, hd, r, c, congs_of_part e, congs_of_eq e.symm, rfl⟩
end Graupel.Proof.Noise.Moves

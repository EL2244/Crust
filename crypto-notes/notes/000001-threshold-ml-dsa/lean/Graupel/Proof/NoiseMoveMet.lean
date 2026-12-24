import Graupel.Proof.NoiseMovePath
import Graupel.Proof.NoiseMoveRuns
import Graupel.Proof.NoiseWitSpec
noncomputable section
namespace Graupel.Proof.Noise.Moves
open Classical Finset Graupel.Proof.Rows
open Graupel.RingOk (X)
open Graupel.Proof.Bind (ones)

theorem applies_some (G : Ground) (n : Name) {l : ℕ} (hl : l ≤ n.shape.2.1) (c : RingSk × RingSk) : ∃ c', Applies G n l c c' := by
  obtain ⟨D, cuts, round⟩ := has_digits n l _ (n.map c.2) hl le_rfl
  obtain ⟨r, c', r1, r2, e⟩ := parted_pair (specials_pos n.shape.2.2.1) (gathered G n n.shape.2.2.1 (n.map c.1, 0) D)
  exact ⟨c', _, D, r, cuts, round, r1, r2, congs_of_part e, congs_of_eq e.symm⟩
theorem unit_of {L : ℕ} (digit : List ℕ) (a : ℕ) : ∃ k, ∀ p ∈ chainPrimes.take L, k ≡ (if p ∈ digit then a else 0) [MOD p] := by
  have pr {q : ℕ → Bool} {p : ℕ} (hp : p ∈ (chainPrimes.take L).filter q) : p.Prime :=
    primes_prime (s := 0) (low_mem (List.mem_of_mem_filter hp))
  obtain ⟨k, ka, k0⟩ := Nat.chineseRemainder (n := ((chainPrimes.take L).filter (· ∈ digit)).prod)
    (m := ((chainPrimes.take L).filter (· ∉ digit)).prod) (Nat.coprime_list_prod_left_iff.2 fun p hp =>
      Nat.coprime_list_prod_right_iff.2 fun q hq => (Nat.coprime_primes (pr hp) (pr hq)).2 fun e => by
        simp only [List.mem_filter, decide_eq_true_eq] at hp hq; exact hq.2 (e ▸ hp.2)) a 0
  refine ⟨k, fun p hp => ?_⟩
  split_ifs with t
  · exact ka.of_dvd (List.dvd_prod (by simp [hp, t]))
  · exact k0.of_dvd (List.dvd_prod (by simp [hp, t]))
theorem rotates_some (G : Ground) (c : RingSk × RingSk) : ∃ c' ρ κ, Rotates G c c' ρ κ := by
  obtain ⟨D, cuts, -⟩ := has_digits (.dealt 5) 29 5 ((Name.dealt 5).map c.2) le_rfl le_rfl
  obtain ⟨r, c', r1, -, e⟩ := parted_pair (specials_pos 5) (gathered G (.dealt 5) 5 ((Name.dealt 5).map c.1, 0) D)
  exact ⟨c', _, _, D, r, cuts, r1, congs_of_part e, congs_of_eq e.symm, fun _ => ⟨le_rfl, le_rfl⟩⟩
theorem rotates_congr {G G' : Ground} (e : G'.key (.dealt 5) = G.key (.dealt 5)) {c c' ρ κ} (a : Rotates G c c' ρ κ) :
    Rotates G' c c' ρ κ := by
  have same (kept : RingSk × RingSk) (D : Fin (Name.dealt 5).rows.length → RingSk) :
      gathered G' (.dealt 5) 5 kept D = gathered G (.dealt 5) 5 kept D := by rw [gathered, gathered, e]
  simpa only [Rotates, same] using a
theorem turns (G : Ground) : ∃ t a, ∀ G' : Ground, G'.key (.dealt 5) = G.key (.dealt 5) → G'.seed = G.seed → G'.turned = t →
    G'.added = a → Turned G' := by
  choose next ρ κ step using rotates_some G
  refine ⟨_, _, fun G' key seed turned added => ⟨fun b k => next^[k] (G.seed b), fun b k => ρ (next^[k] (G.seed b)),
    fun b k => κ (next^[k] (G.seed b)), fun b => ⟨(congrFun seed b).symm, fun k _ => ?_⟩, congrFun turned,
    fun σ => (congrFun added σ).ge⟩⟩
  simp only [Function.iterate_succ_apply']
  exact rotates_congr key (step _)
theorem completes : Wit.Completes := fun G => by
  obtain ⟨t, a, turned⟩ := turns G
  have each (i : Fin 17) (g : ℕ) : ∃ row : RingSk × RingSk, ∀ hg : g < (Name.made i).rows.length,
      let x := derived i; let l := x.1.2.1; let top := dropped x.2.2.2 (x.2.2.2 - l); let P := (specials x.1.2.2.1).prod
      ∃ (k : ℕ) (c : ℕ → RingSk × RingSk) (r : RingSk × RingSk), c 0 = (0, (k : RingSk)) ∧
        (∀ p ∈ chainPrimes.take x.2.2.2, k ≡ (if p ∈ (Name.made i).rows[g].digit then top.prod else 0) [MOD p]) ∧
        (∀ j < x.2.2.1, Applies G (.dealt x.2.1) x.2.2.2 (c j) (c (j + 1))) ∧ Congs top (P • c x.2.2.1) r ∧
        Rounded r.1 top.prod ∧ Rounded r.2 top.prod ∧ Congs (primes l x.1.2.2.1) (top.prod • row) (P • c x.2.2.1 - r) := by
    by_cases hg : g < (Name.made i).rows.length
    · obtain ⟨k, hk⟩ := unit_of (L := (derived i).2.2.2) (Name.made i).rows[g].digit
        (dropped (derived i).2.2.2 ((derived i).2.2.2 - (derived i).1.2.1)).prod
      choose sw hsw using applies_some G (.dealt (derived i).2.1) (path i).2.2.1
      obtain ⟨r, row, r1, r2, e⟩ := parted_pair (prod_pos (s := 0) (ps := dropped (derived i).2.2.2 ((derived i).2.2.2 -
        (derived i).1.2.1)) fun p hp => low_mem (List.mem_of_mem_drop hp))
        ((specials (derived i).1.2.2.1).prod • sw^[(derived i).2.2.1] (0, (k : RingSk)))
      exact ⟨row, fun _ => ⟨k, fun j => sw^[j] (0, (k : RingSk)), r, rfl, hk, fun j _ => by simp only [Function.iterate_succ_apply']; exact hsw _,
        congs_of_part e, r1, r2, congs_of_eq e.symm⟩⟩
    · exact ⟨0, fun t => absurd t hg⟩
  choose K hK using each
  exact ⟨{ G with key := fun n => match n with | .dealt i => G.key (.dealt i) | .made i => K i, turned := t, added := a },
    ⟨fun i g => hK i g g.2, turned _ rfl rfl rfl rfl⟩, fun _ => rfl, rfl, rfl, rfl⟩
end Graupel.Proof.Noise.Moves

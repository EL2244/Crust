import TableFilling.TwoRounds
import TableStatements
/-! Instances and attackers that pin the game of Theorems 1 and 2. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace TableFilling
open Classical Fmt

section model
variable {F : Fmt} {A : Type} [Fintype A]
/-- A prover that never sets its flag makes no query and commutes with every operator on a cell.  One that always sets
it makes T₀ queries. -/
theorem flags_count (u : Run F A) (T0 : ℕ) (ψ : Reg A ℂ) (hψ : ‖ψ‖ = 1) :
    ((∀ t a, u.addr t a = none) → u.queries T0 (start F ψ) = 0 ∧ ∀ t z m, cell z m * u.step t = u.step t * cell z m) ∧
    ((∀ t a, u.addr t a ≠ none) → u.queries T0 (start F ψ) = T0) :=
  ⟨fun h => u.queries_none h _ _, fun h => by rw [u.queries_all h, start_norm, hψ, one_pow, mul_one]⟩
/-- One query in superposition gives the parity of a bit of two cells with certainty. -/
theorem superposed_query (h : F.Str → F.Dg) (hd : F.Mu → F.Dd) (y : Bool → F.Y) (β : F.Ans → Bool) :
    ‖plus2‖ = 1 ∧ (parity h hd y β).queries 2 (start F plus2) = 1 ∧
    ‖pj (fun b => b.1 = xor (β (b.2 (y false))) (β (b.2 (y true)))) ((parity h hd y β).upto 2 (start F plus2))‖ ^ 2 = 1 :=
  ⟨plus2_norm, (parity_spec h hd y β).1, by
    rw [(parity_spec h hd y β).2, (Run.upto_uni _ _).norm, start_norm, plus2_norm, one_pow]⟩
/-- The oracle is a uniform function: a prover that reads n cells makes n queries, and is accepted with the fraction of
the functions G on which its proof passes. -/
theorem reader_accept (h : F.Str → F.Dg) (hd : F.Mu → F.Dd) {n : ℕ} (y : Fin n → F.Y) {e : Fin F.r → ℝ} {V : Iop F}
    (hV : V.Hyp e) (out : (Fin n → F.Ans) → F.Prf) {P : Par} (hP : P.T0 = n) :
    (readExp h hd y hV out).queries P = n ∧ (readExp h hd y hV out).accept P
      = #{G : F.Y → F.Ans | (reader h hd y).acc V (tr out (fun t => G (y t), G))} / Fintype.card (F.Y → F.Ans) :=
  ⟨readExp_queries h hd y hV out hP, (readExp_accept h hd y hV out hP).trans (reader_prob h hd y _)⟩
/-- The terms for the hashes can vanish though the hashes have collisions.  If all outputs hold the same paths, every
game on the tree hash has difference 0 and no collision is found.  If outputs with one digest hold one message, so has
the game on the digest. -/
theorem binding_prover {K : Type} [Fintype K] {e : Fin F.r → ℝ} (X : Exp F A K e) {P : Par} (hF : F.Hyp) (hP : P.Ok F)
    (hq : X.queries P ≤ P.q) : ((∀ a a', (X.out a).2.2.2.2 = (X.out a').2.2.2.2) →
      (∀ j < F.r, ∀ i < P.J j, ∀ l, X.tree P j i l = 0) ∧ X.collision P = 0) ∧
    ∀ j : Fin F.r, (∀ κ a a', (X.u κ).hd (cut (j + 1) (X.out a).2.1) = (X.u κ).hd (cut (j + 1) (X.out a').2.1)
      → cut (j + 1) (X.out a).2.1 = cut (j + 1) (X.out a').2.1) → X.digest P j = 0 :=
  ⟨X.binding hF hP hq, fun j => X.one_message j⟩
end model

section merkle
variable {d g n : ℕ} {Dg Dd : Type} [Fintype Dg] [Inhabited Dg] [Fintype Dd] (rd : Dg × Dg → Bits d)
/-- A binary Merkle tree of any depth, any grinding and an oracle proof of error 2^(−d) meet the hypotheses. -/
theorem merkle_meets (N : Type) [Fintype N] (x : Bool) : (merkle d g Dg N Dd rd).Hyp ∧
    (twoIop (d := d) (g := g) (N := N) (Dd := Dd) (rd := rd) x).Hyp fun _ => 1 / 2 ^ d :=
  ⟨merkle_hyp .., two_hyp x⟩
variable (h : Dg × Dg → Dg) (hd : (Fin 1 → Option (Dg × Fin (n + 1))) → Dd) (lf : Bits d → Dg × Dg)
/-- The experiment with the prover that commits to lf and tries n + 1 nonces for an answer in S. -/
def grindExp (g : ℕ) (x : Bool) (S : Finset (merkle d g Dg (Fin (n + 1)) Dd rd).Ans) :=
  readExp (F := merkle d g Dg (Fin (n + 1)) Dd rd) h hd (points h hd lf x) (two_hyp x) (grind h hd lf x S)
variable (inj : Function.Injective (dig h hd lf)) {P : Par} (hP : P.T0 = n + 1)
include inj hP
/-- Completeness.  Under any tree hash, the honest prover fails only if all its nonces fail the grinding check. -/
theorem honest_accept (ok : ∀ p, rd (lf p) = fun _ => true) :
    (grindExp rd h hd lf g true (Fmt.valid _)).accept P = 1 - (1 - 1 / 2 ^ g) ^ (n + 1) := by
  rw [grindExp, readExp_accept _ _ _ _ _ hP, ← Run.accBut_three, grind_prob h hd lf true inj 3 _ fun v => by simp [ok],
    show Fmt.valid _ = hits _ univ from (filter_true_of_mem fun _ _ => mem_univ _).symm, share_valid, card_univ,
    div_self (by exact_mod_cast Fintype.card_ne_zero), mul_one]
/-- The term in e and the grinding check are real.  On the false statement, each nonce wins with probability
2^(−g)·2^(−d) and no witness is extracted. -/
theorem guess_accept : (grindExp rd h hd lf g false (hits _ {rd (lf fun _ => false)})).accept P
      = 1 - (1 - 1 / 2 ^ g * (1 / 2 ^ d)) ^ (n + 1) ∧
    ∀ S, (grindExp rd h hd lf g false S).witness P = 0 := by
  refine ⟨?_, fun S => Exp.no_witness _ fun _ ω a z b => by rw [show ω.1.1 = false from a] at b; cases b.1⟩
  rw [grindExp, readExp_accept _ _ _ _ _ hP, ← Run.accBut_three,
    grind_prob h hd lf false inj 3 _ fun v => by simp [hits, eq_comm], share_valid]
  simp
omit hP in
/-- Without the grinding check, each nonce wins with probability 2^(−d). -/
theorem drop_grinding : readProb (F := merkle d g Dg (Fin (n + 1)) Dd rd) h hd (points h hd lf false)
      (grind h hd lf false (shows _ {rd (lf fun _ => false)}))
      ((reader (F := merkle d g Dg (Fin (n + 1)) Dd rd) h hd (points h hd lf false)).accBut (twoIop false) 0)
    = 1 - (1 - 1 / 2 ^ d) ^ (n + 1) := by
  rw [grind_prob h hd lf false inj 0 _ fun v => by simp [shows, eq_comm], share_any]
  simp
end merkle

section broken
variable {d : ℕ} {Dg Dd : Type} [Fintype Dg] [Inhabited Dg] [Fintype Dd] (rd : Dg × Dg → Bits d) (sec : Bits d → Dg × Dg)
  (hs : ∀ s, rd (sec s) = s) (h : Dg × Dg → Dg) (hd : (Fin 1 → Option (Dg × Unit)) → Dd)
include hs
/-- Without the check of the paths, or without that of the digests, one query wins on the false statement, under any
hashes. -/
theorem drop_checks (c : Dg) (z : Dd) :
    readProb (F := merkle d 0 Dg Unit Dd rd) h hd (fun _ : Fin 1 => point false (hd fun _ => some (c, ())))
      (fun a => prf false (c, ()) (hd fun _ => some (c, ())) fun _ _ => sec (a 0).2)
      ((reader (F := merkle d 0 Dg Unit Dd rd) h hd fun _ : Fin 1 => point false (hd fun _ => some (c, ()))).accBut
        (twoIop false) 2) = 1 ∧
    readProb (F := merkle d 0 Dg Unit Dd rd) h hd (fun _ : Fin 1 => point false z)
      (fun a => prf false (root h fun _ : Bits d => sec (a 0).2, ()) z (paths h fun _ => sec (a 0).2))
      ((reader (F := merkle d 0 Dg Unit Dd rd) h hd fun _ : Fin 1 => point false z).accBut (twoIop false) 1) = 1 :=
  ⟨reader_all _ _ _ _ _ fun G => (prf_acc _ 2 false (c, ()) (hd fun _ => some (c, ()))
      (fun _ _ => sec (G (point false (hd fun _ => some (c, ())))).2) _ (by rfl) G).2
      ⟨fun _ => mem_filter.2 ⟨mem_univ _, Subsingleton.elim _ _⟩, fun _ => rfl, fun k => absurd rfl k, hs _⟩,
    reader_all _ _ _ _ _ fun G => (prf_acc _ 1 false (root h fun _ : Bits d => sec (G (point false z)).2, ()) z
      (paths h fun _ => sec (G (point false z)).2) _ (by rfl) G).2
      ⟨fun _ => mem_filter.2 ⟨mem_univ _, Subsingleton.elim _ _⟩, fun k => absurd rfl k,
        fun _ => paths_valid _ (reader (F := merkle d 0 Dg Unit Dd rd) h hd fun _ : Fin 1 => point false z) _ rfl _,
        by simpa [paths, node] using hs _⟩⟩
end broken

section sized
variable {d : ℕ} (d40 : 40 ≤ d) {Dg : Type} [Fintype Dg] [Inhabited Dg] (rd : Dg × Dg → Bits d)
include d40
/-- All hypotheses of Theorem 1 hold together with the hash terms 0.  With a tree of depth 40 or more under any hash, 8 bits of
grinding and 256 nonces, the honest prover is accepted with probability at least 1/2, and the extractor finds a witness
for at least 0.4 of its accepted proofs. -/
theorem honest_extraction {g n : ℕ} (hg : g = 8) (hn : n = 255) {Dd : Type} [Fintype Dd] (h : Dg × Dg → Dg) (hd : (Fin 1 → Option (Dg × Fin (n + 1))) → Dd)
    (lf : Bits d → Dg × Dg) (inj : Function.Injective (dig h hd lf)) (ok : ∀ p, rd (lf p) = fun _ => true) {P : Par}
    (hP : P = .one (merkle d g Dg (Fin (n + 1)) Dd rd) 256 4000 256 (1 / 2)) :
    1 / 2 ≤ (grindExp rd h hd lf g true (Fmt.valid _)).accept P ∧
    0.4 ≤ (grindExp rd h hd lf g true (Fmt.valid _)).witness P / (grindExp rd h hd lf g true (Fmt.valid _)).accept P := by
  obtain ⟨p0, pT, pq⟩ := hP ▸ one_fields (merkle d g Dg (Fin (n + 1)) Dd rd) 256 4000 256 (1 / 2)
  have hF := merkle_hyp d g Dg (Fin (n + 1)) Dd rd
  have a : 1 / 2 ≤ (grindExp rd h hd lf g true (Fmt.valid _)).accept P := by
    rw [honest_accept rd h hd lf inj (p0.trans (by omega)) ok, hg, hn]; norm_num
  have q : (grindExp rd h hd lf g true (Fmt.valid _)).queries P ≤ 256 :=
    (readExp_queries _ _ _ _ _ (p0.trans (by omega))).trans_le (by rw [hn]; norm_num)
  have o := (one_ok hF (by norm_num) le_rfl (by norm_num) (one_tree rd) hP).1.1
  obtain ⟨t, c⟩ := Exp.binding _ hF o (q.trans_eq pq.symm) fun _ _ => rfl
  have k := Exp.one hF (by norm_num) le_rfl (by norm_num) (one_tree rd) rfl hP _ q (Cd := 0) (Cl := 0) (Cr := 0) (by norm_num) a
    le_rfl le_rfl (fun j => (Exp.one_message _ j fun _ a a' e => ?_).le) (fun j hj i hi l _ => (t j hj i hi l).le) c.le
  · have s := small_size (F := merkle d g Dg (Fin (n + 1)) Dd rd) rfl pT (by rw [pq]; norm_num) (by rw [pq]; norm_num)
      (le_refl (1 / 2)) d40
    rw [Fin.sum_univ_one] at k
    exact ⟨a, by simp only [mul_zero, zero_div, sub_zero] at k; linarith⟩
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    have := inj ((congrArg hd (cut_one _)).symm.trans (e.trans (congrArg hd (cut_one _))))
    exact congrArg (fun t => cut 1 fun _ : Fin 1 => (root h lf, t)) this
/-- A broken tree hash.  Under a constant h and an injective digest, one query wins on the false statement, so the
terms of Theorem 1 for the tree hash are at least 0.4. -/
theorem broken_tree (sec : Bits d → Dg × Dg) (hs : ∀ s, rd (sec s) = s) (c : Dg) {P : Par}
    (hP : P = .one (merkle d 0 Dg Unit (Fin 1 → Option (Dg × Unit)) rd) 1 4000 1 1) {X}
    (hX : X = readExp (F := merkle d 0 Dg Unit (Fin 1 → Option (Dg × Unit)) rd) (fun _ => c) _root_.id
      (fun _ : Fin 1 => point false fun _ => some (c, ())) (two_hyp false)
      fun a => prf false (c, ()) (fun _ => some (c, ())) fun _ l => if l = Fin.last d then sec (a 0).2 else (c, c)) :
    X.queries P = 1 ∧ X.accept P = 1 ∧ X.witness P = 0 ∧ (∀ j, X.digest P j = 0) ∧
    ∀ Cl Cr : ℝ, 0 ≤ Cl → (∀ i < P.J 0, ∀ l < d + 1, X.tree P 0 i l ≤ Cl) → X.collision P ≤ Cr →
      0.4 ≤ ⌈Real.logb (5 / 4) 8⌉₊ * (d + 1) * Cl / 2 + Cr := by
  obtain ⟨p0, pT, pq⟩ := hP ▸ one_fields (merkle d 0 Dg Unit (Fin 1 → Option (Dg × Unit)) rd) 1 4000 1 1
  have hF := merkle_hyp d 0 Dg Unit (Fin 1 → Option (Dg × Unit)) rd
  have q : X.queries P = 1 := hX ▸ (readExp_queries _ _ _ _ _ p0).trans Nat.cast_one
  have a : X.accept P = 1 := by
    rw [hX, readExp_accept _ _ _ _ _ p0, ← Run.accBut_three]
    refine reader_all _ _ _ _ _ fun G => (prf_acc _ 3 false (c, ()) (fun _ => some (c, ()))
      (fun _ l => if l = Fin.last d then sec (G (point false fun _ => some (c, ()))).2 else (c, c)) _ (by rfl) G).2
      ⟨fun _ => mem_filter.2 ⟨mem_univ _, Subsingleton.elim _ _⟩, fun _ => rfl,
        fun _ => ⟨fun l hl => ?_, fun l hl => dif_neg (not_lt.2 hl)⟩, by rw [if_pos rfl]; exact hs _⟩
    cases l with
    | zero => rfl
    | succ l =>
      have hl : l < d := Nat.lt_of_succ_lt_succ hl
      have e : ∀ w : Dg × Dg, w = (c, c) → c = if bit (fun _ : Fin d => false) l then w.2 else w.1 := fun w e => by
        rw [e, ite_self]
      exact e _ ((dif_pos (show l < d + 1 by omega)).trans (if_neg fun k => hl.ne (congrArg Fin.val k)))
  have w : X.witness P = 0 := hX ▸ Exp.no_witness _ fun _ ω a z b => by rw [show ω.1.1 = false from a] at b; cases b.1
  have dg : ∀ j, X.digest P j = 0 := fun j => hX ▸ Exp.one_message _ j fun _ _ _ e => e
  refine ⟨q, a, w, dg, fun Cl Cr l0 hl hc => ?_⟩
  have k := Exp.one hF (by norm_num) le_rfl (by norm_num) (one_tree rd) rfl hP X q.le (Cd := 0) one_pos a.ge le_rfl l0
    (fun j => (dg j).le) (fun j hj => by obtain rfl : j = 0 := Nat.lt_one_iff.1 hj; exact hl) hc
  have s := small_size (F := merkle d 0 Dg Unit (Fin 1 → Option (Dg × Unit)) rd) rfl pT (by rw [pq]; norm_num)
    (by rw [pq]; norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num) d40
  rw [Fin.sum_univ_one, w] at k
  simp only [Nat.cast_one, mul_one, mul_zero, zero_div, sub_zero, div_one, Nat.cast_add, Nat.cast_ofNat] at k
  linarith
end sized
/-- A broken digest.  Under a constant digest, one query wins against a proof of error at most 2^(−40) that has no tree and no
witness, so the term of Theorem 1 for the digest is at least 0.4. -/
theorem broken_digest {d : ℕ} (d40 : 40 ≤ d) {P : Par} (hP : P = .one (plain d Unit) 1 4000 1 1) {X}
    (hX : X = readExp (F := plain d Unit) _root_.id (fun _ => ()) (fun _ : Fin 1 => (0, (), fun _ => some ()))
      (guess_hyp d Unit) (echo d)) :
    (plain d Unit).Hyp ∧ X.queries P = 1 ∧ X.accept P = 1 ∧ X.witness P = 0 ∧ P.J 0 = 0 ∧ X.collision P = 0 ∧
      0.4 ≤ 4 * X.digest P 0 / 3 := by
  obtain ⟨p0, pT, pq⟩ := hP ▸ one_fields (plain d Unit) 1 4000 1 1
  have hF := plain_hyp d Unit
  have q : X.queries P = 1 := hX ▸ (readExp_queries _ _ _ _ _ p0).trans Nat.cast_one
  have a : X.accept P = 1 := by
    rw [hX, readExp_accept _ _ _ _ _ p0]
    refine reader_all _ _ _ _ _ fun G => ⟨fun _ => mem_filter.2 ⟨mem_univ _, Subsingleton.elim _ _⟩, fun _ => rfl,
      fun _ _ k => k.elim, decide_eq_true ?_, trivial⟩
    exact congrArg (fun c => (G (0, (), c)).2) (cut_one ()).symm
  have w : X.witness P = 0 := hX ▸ Exp.no_witness _ fun _ _ _ _ b => b
  have ht : ∀ j < (plain d Unit).r, (plain d Unit).pl j ≠ ∅ → 1 ≤ (plain d Unit).t j ∧
      (plain d Unit).t j ≤ #((plain d Unit).pl j) ∧ (plain d Unit).t j ≤ 1 := fun _ _ c => absurd rfl c
  have o := (one_ok hF (by norm_num) le_rfl (by norm_num) ht hP).1.1
  have c : X.collision P = 0 := (X.binding hF o (q.le.trans_eq pq.symm) (by rw [hX]; exact fun _ _ => rfl)).2
  refine ⟨hF, q, a, w, ((o.fill 0 one_pos).resolve_right fun g => by have := g.t1; norm_num at this).2.1, c, ?_⟩
  have k := Exp.one hF (by norm_num) le_rfl (by norm_num) ht rfl hP X q.le (Cd := max 0 (X.digest P 0)) (Cl := 0) one_pos a.ge
    (le_max_left _ _) le_rfl (fun j => by obtain rfl : j = 0 := Subsingleton.elim _ _; exact le_max_right _ _)
    (fun _ _ _ _ l hl => absurd hl (Nat.not_lt_zero l)) c.le
  have s := small_size (F := plain d Unit) rfl pT (by rw [pq]; norm_num) (by rw [pq]; norm_num)
    (show (1 / 2 : ℝ) ≤ 1 by norm_num) d40
  rw [Fin.sum_univ_one, w] at k
  simp only [Nat.cast_one, mul_one, mul_zero, zero_div, sub_zero] at k
  rcases max_cases 0 (X.digest P 0) with m | m <;> rw [m.1] at k <;> linarith

section page
variable {d g t n : ℕ} {X Dg Dd : Type} [Fintype X] [Fintype Dg] [Inhabited Dg] [Fintype Dd]
  (chk : X → Bool → Bits d → Dg × Dg → Bool)
  (β : (Fin t → Bits d) → Bool) (θ : ℕ) (h : Dg × Dg → Dg) (hd : (Fin 2 → Option (Dg × Bool × Fin (n + 1))) → Dd)
  (lf : Bits d → Dg × Dg) (st : X) (inj : Distinct h hd lf) (ok : ∀ c p, chk st c p (lf p) = true) {P : Par}
  (hP : P.T0 = Fintype.card (Fin (n + 1) ⊕ Try n))
include inj ok hP
/-- Two rounds, one tree and t openings meet the hypotheses, for any statements and any tests of the leaves.  Under any tree
hash the honest prover, whose leaves pass both tests and which grinds in both rounds, is rejected only if all the nonces
of a round fail. -/
theorem two_rounds : (spot d g t n X Dg Dd).Hyp ∧
    (spotIop (g := g) (n := n) (Dd := Dd) chk β θ).Hyp (fun j => if j = 1 then (θ / 2 ^ d) ^ t else 0) ∧
    1 - (2 * n + 3) * (1 - 1 / 2 ^ g) ^ (n + 1) ≤ (spotExp g chk β θ h hd lf st).accept P :=
  ⟨spot_hyp .., spotIop_hyp chk β θ, spot_accept chk β θ h hd lf st inj ok hP⟩
/-- At the shape and the parameters of the worked example, all hypotheses of Theorem 2 hold with the hash terms 0, under
any tree hash, and the extractor succeeds on at least 0.16 of the honest prover's accepted proofs. -/
theorem worked_instance (hd16 : d = 16) (hg : g = 12) (ht : t = 70) (hn : n + 1 = 2 ^ 17) (hθ : θ = 19005) (hq : P.q = 2 ^ 60)
    (hT : P.T = 2 ^ 63) (hχ : P.χ = 0.12) (hA : P.A = 2.45) (hL : P.L = ⌈√(3 / 4 * P.Φ (spot d g t n X Dg Dd) 0.45)⌉₊)
    (z0 : P.ζ 0 = 0.368) (z1 : P.ζ 1 = 0) (J0 : P.J 0 = 27) (J1 : P.J 1 = 0) (n0 : P.n 0 = 2 ^ 30) (C0 : P.C 0 = 23) :
    0.45 ≤ (spotExp g chk β θ h hd lf st).accept P ∧
      0.16 ≤ (spotExp g chk β θ h hd lf st).witness P / (spotExp g chk β θ h hd lf st).accept P := by
  have hF := spot_hyp d g t n X Dg Dd
  have T0 : P.T0 ≤ 2 ^ 60 := by
    rw [hP, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hn]; norm_num
  have a : 0.45 ≤ (spotExp g chk β θ h hd lf st).accept P := by
    have k := many_tries hn
    have := spot_accept (g := g) chk β θ h hd lf st inj ok hP
    rw [← hg] at k; push_cast at k
    linarith
  have q : (spotExp g chk β θ h hd lf st).queries P ≤ P.q :=
    (readExp_queries _ _ _ _ _ hP).trans_le (by rw [← hP, hq]; exact_mod_cast T0)
  obtain ⟨o, -, x, y, z⟩ := worked_example (F := spot d g t n X Dg Dd) (e := (θ / 2 ^ d) ^ t) rfl hg
    (by rw [← hd16]; simp) rfl ht (T0.trans (by rw [hT]; norm_num)) hq.ge (by rw [hq, hT]; norm_num) (by positivity)
    (by rw [hq, hT, hθ, hd16, ht]; norm_num) hχ hA hL z0 z1 J0 J1 n0 C0
  obtain ⟨u, c⟩ := Exp.binding _ hF o q fun _ _ => rfl
  have k := free_parameters hF _ o q (Cd := 0) (Cl := fun _ _ => 0) (Cr := 0) (by norm_num) a le_rfl (fun _ _ => le_rfl)
    (fun j => (Exp.one_message _ j fun _ _ _ => inj j _ _).le) (fun j hj i hi l _ => (u j hj i hi l).le) c.le
  rw [y, Fin.sum_univ_two, if_neg (show ¬ (0 : Fin 2) = 1 by decide), if_pos rfl] at k
  simp only [sum_const_zero, mul_zero, zero_div, add_zero, zero_add, sub_zero] at k
  rw [hχ] at k x z
  exact ⟨a, by linarith⟩
omit inj ok hP in
/-- Success is not cheap.  The table then holds every position that the last challenge names, and more than θ of its
entries pass the test that the first challenge names. -/
theorem success_fills {A : Type} [Fintype A] (u : Run (spot d g t n X Dg Dd) A) (o) (w : u.witness (spotIop chk β θ) o) :
    (∀ i, o.1 0 ((o.2.2 1).2 i) ≠ none) ∧
      θ < #{p | ∃ v, o.1 0 p = some v ∧ chk o.2.1.1 (β (o.2.2 0).2) p (v (Fin.last d)) = true} := by
  obtain ⟨-, a, b, -⟩ := w
  have b := b 1
  have k : ∀ p x c, good chk x c p (strs o.1 0 p) = true ↔ ∃ v, o.1 0 p = some v ∧ chk x c p (v (Fin.last d)) = true :=
    fun p x c => by rw [strs]; cases o.1 0 p <;> simp [good]
  simp only [spotIop] at a b
  split_ifs at a with c
  swap; · cases a
  have a := fun i => (asks_run _ _ _).1 a _ (List.mem_ofFn.2 ⟨i, rfl⟩)
  refine ⟨fun i e => ?_, by_contra fun m => b ?_⟩
  · obtain ⟨v, x, -⟩ := (k _ _ _).1 (a i); cases e.symm.trans x
  have v : (view (F := spot d g t n X Dg Dd) ((1 : Fin 2) : ℕ) (it o.2)).2.2 0 = some (o.2.2 0).2 := rfl
  rw [v, if_pos ⟨trivial, by simp only [k, Option.elim_some]; exact not_lt.1 m⟩]
  exact Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_univ _, a i⟩
end page
section preimages
variable {d : ℕ} {D I : Type} (f : D → I)
/-- A statement lists two targets at each position.  Test c asks that one half of the leaf be a preimage of its target. -/
def preimage (x : Bits d → I × I) (c : Bool) (p : Bits d) (s : D × D) : Bool :=
  decide (if c then f s.1 = (x p).1 else f s.2 = (x p).2)
/-- The statement whose targets are the images of the leaves. -/
def images (lf : Bits d → D × D) : Bits d → I × I := fun p => (f (lf p).1, f (lf p).2)
theorem images_ok (lf : Bits d → D × D) (c p) : preimage f (images f lf) c p (lf p) = true := by
  cases c <;> simp [preimage, images]
/-- The relation has content.  If f misses a value, some statement has no witness, and no choice of bad sets and extractor
meets hypothesis (R) for this verifier and relation with errors that sum to less than (θ/2^d)^t. -/
theorem error_needed {g t n θ : ℕ} {Dd : Type} [Fintype D] [Inhabited D] [Fintype I] [Fintype Dd]
    (β : (Fin t → Bits d) → Bool) (hf : ¬ Function.Surjective f) (hθ : θ ≤ 2 ^ d) :
    (∃ x, ∀ w, ¬ (spotIop (g := g) (n := n) (Dd := Dd) (preimage f) β θ).rel x w) ∧
    ∀ (V : Iop (spot d g t n (Bits d → I × I) D Dd)) (e : Fin 2 → ℝ), V.ver = (spotIop (preimage f) β θ).ver →
      V.rel = (spotIop (preimage f) β θ).rel → V.Hyp e → (θ / 2 ^ d) ^ t ≤ e 0 + e 1 := by
  obtain ⟨y, hy⟩ := not_forall.1 hf
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Bits d))) (n := θ) (by simpa using hθ)
  let x : Bits d → I × I := fun p => if p ∈ S then (f default, f default) else (y, y)
  have hx : ∀ w, ¬ (spotIop (g := g) (n := n) (Dd := Dd) (preimage f) β θ).rel x w := fun w ⟨c, k⟩ =>
    k.not_ge ((card_le_card fun p m => by_contra fun a => by
      have m := (mem_filter.1 m).2
      cases e : w p with
      | none => simp [good, e] at m
      | some s => cases c <;> simp [good, e, preimage, x, a] at m <;> exact hy ⟨_, m⟩).trans_eq hS)
  refine ⟨⟨x, hx⟩, fun V e a b k => spot_error _ β θ hx (fun _ => some (default, default)) (fun c => ?_) a b k⟩
  exact hS.ge.trans (card_le_card fun p m => mem_filter.2 ⟨mem_univ _, by cases c <;> simp [good, preimage, x, m]⟩)
end preimages
/-- The hypothesis on the digest in two_rounds and worked_instance holds for a digest that forgets the root. -/
theorem distinct_meets {d n : ℕ} (lf : Bits d → Bool × Bool) :
    Distinct (n := n) (fun _ => false) (fun μ i => (μ i).map (·.2)) lf ∧
    ¬ Function.Injective fun (μ : Fin 2 → Option (Bool × Bool × Fin (n + 1))) i => (μ i).map (·.2) := by
  refine ⟨fun j x x' e => funext fun i => ?_, fun k => ?_⟩
  · have := congrFun e i
    simp only [dgs, cut] at this ⊢
    split_ifs at this ⊢ with c
    · fin_cases i <;> simpa [msg] using this
    · rfl
  · simpa using congrFun (k (a₁ := fun _ => some (false, false, 0)) (a₂ := fun _ => some (true, false, 0)) rfl) 0

/-- All terms for the hashes are 0, in the keyed form and in the fixed form with any number of tries. -/
def Exp.Quiet {F : Fmt} {A K : Type} [Fintype A] [Fintype K] {e : Fin F.r → ℝ} (X : Exp F A K e) (P : Par) : Prop :=
  ((∀ j, X.digest P j = 0) ∧ (∀ j < F.r, ∀ i < P.J j, ∀ l, X.tree P j i l = 0) ∧ X.collision P = 0) ∧
  ∀ m, (∀ j, (X.digestF P m j).diff 1 = 0) ∧ (∀ j < F.r, ∀ i < P.J j, ∀ l, (X.treeF P m j i l).diff 1 = 0) ∧
    X.collisionF P m = 0
theorem Exp.quiet {F : Fmt} {A K : Type} [Fintype A] [Fintype K] {e : Fin F.r → ℝ} (X : Exp F A K e) {P : Par}
    (d : ∀ j, X.digest P j = 0) (u : ∀ j < F.r, ∀ i < P.J j, ∀ l, X.tree P j i l = 0) (c : X.collision P = 0) :
    X.Quiet P :=
  ⟨⟨d, u, c⟩, fun m => ⟨fun j => (X.diff_again P m _).trans (mul_eq_zero_of_right _ (d j)),
    fun j hj i hi l => (X.diff_again P m _).trans (mul_eq_zero_of_right _ (u j hj i hi l)),
    (X.pr_again P m _ fun κ => (X.u κ).coll (X.V κ)).trans (mul_eq_zero_of_right _ c)⟩⟩
/-- The worked example with every choice made: preimages under any function, any leaves, any tree hash, an injective round
digest and explicit parameters.  The hypotheses of Theorem 2 hold together in both forms with the hash terms 0, passes and
tails exist, and both forms give 0.16. -/
theorem worked_meets (D I : Type) [Fintype D] [Inhabited D] [Fintype I] : ∃ (d g t n θ m : ℕ) (P : Par),
    (d = 16 ∧ g = 12 ∧ t = 70 ∧ n + 1 = 2 ^ 17 ∧ θ = 19005 ∧ m = 78 ∧ P.q = 2 ^ 60 ∧ P.T = 2 ^ 63 ∧ P.J 0 = 27) ∧
    let F := spot d g t n (Bits d → I × I) D (Fin 2 → Option (D × Bool × Fin (n + 1)))
    F.Hyp ∧ P.Ok F ∧ ∀ (f : D → I) h β lf,
      let X := spotExp (d := d) (t := t) (n := n) g (preimage f) β θ h _root_.id lf (images f lf)
      X.queries P ≤ P.q ∧ 0.45 ≤ X.accept P ∧ X.Quiet P ∧
      (∀ κ, Nonempty (Passes (X.V κ) X.out P Bool) ∧ Nonempty (Tails (X.V κ) X.out P Bool)) ∧
      0.16 ≤ X.witness P / X.accept P ∧ 0.16 ≤ X.witnessF P m / X.started P m := by
  obtain ⟨d, g, t, n, θ, m, T, hd, hg, ht, hn, hθ, hm, hT'⟩ : ∃ d g t n θ m T : ℕ,
      d = 16 ∧ g = 12 ∧ t = 70 ∧ n + 1 = 2 ^ 17 ∧ θ = 19005 ∧ m = 78 ∧ T = 2 ^ 63 :=
    ⟨_, _, _, 2 ^ 17 - 1, _, _, _, rfl, rfl, rfl, by norm_num, rfl, rfl, rfl⟩
  obtain ⟨P, hP, hq, hT, hχ, hA, hL, z0, z1, J0, J1, n0, C0⟩ : ∃ P : Par, P.T0 = Fintype.card (Fin (n + 1) ⊕ Try n) ∧
      P.q = 2 ^ 60 ∧ P.T = 2 ^ 63 ∧ P.χ = 0.12 ∧ P.A = 2.45 ∧ P.L = ⌈√(3 / 4 * P.Φ
        (spot d g t n (Bits d → I × I) D (Fin 2 → Option (D × Bool × Fin (n + 1)))) 0.45)⌉₊ ∧
      P.ζ 0 = 0.368 ∧ P.ζ 1 = 0 ∧ P.J 0 = 27 ∧ P.J 1 = 0 ∧ P.n 0 = 2 ^ 30 ∧ P.C 0 = 23 :=
    let Q : ℕ → Par := fun L => ⟨_, T, L, 2 ^ 60, 2.45, 0.12, fun j => if j = 0 then 0.368 else 0,
      fun j => if j = 0 then 27 else 0, fun _ => 2 ^ 30, fun _ => 23⟩
    ⟨Q ⌈√(3 / 4 * (Q 0).Φ (spot d g t n (Bits d → I × I) D (Fin 2 → Option (D × Bool × Fin (n + 1)))) 0.45)⌉₊,
      rfl, rfl, hT', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨d, g, t, n, θ, m, P, ⟨hd, hg, ht, hn, hθ, hm, hq, hT, J0⟩, ?_⟩
  intro F
  have hF : F.Hyp := spot_hyp ..
  have T0 : P.T0 ≤ 2 ^ 60 := by
    rw [hP, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hn]; norm_num
  obtain ⟨o, -, x, y, z⟩ := worked_example (F := F) (e := (θ / 2 ^ d) ^ t) rfl hg (by rw [← hd]; simp [F]) rfl ht
    (T0.trans (by rw [hT]; norm_num)) hq.ge (by rw [hq, hT]; norm_num) (by positivity)
    (by rw [hq, hT, hθ, hd, ht]; norm_num) hχ hA hL z0 z1 J0 J1 n0 C0
  refine ⟨hF, o, fun fn h β lf => ?_⟩
  intro X
  obtain ⟨a, w⟩ := worked_instance (preimage fn) β θ h _root_.id lf (images fn lf)
    (fun _ _ _ e => e) (images_ok fn lf) hP hd hg ht hn hθ hq hT hχ hA hL z0 z1 J0 J1 n0 C0
  have q : X.queries P ≤ P.q := (readExp_queries _ _ _ _ _ hP).trans_le (by rw [← hP, hq]; exact_mod_cast T0)
  obtain ⟨u, c⟩ := X.binding hF o q fun _ _ => rfl
  have f := X.quiet (fun j => X.one_message j fun _ _ _ e => e) u c
  have k := (fixed_hash hF X o q (n := m) (Cd := 0) (Cl := fun _ _ => 0) (Cr := 0) (by norm_num) a
    (by rw [hm, eq_comm, Nat.ceil_eq_iff (by norm_num)]; norm_num) rfl le_rfl (fun _ _ => le_rfl) (fun j => ((f.2 _).1 j).le)
    (fun j hj i hi l _ => ((f.2 _).2.1 j hj i hi l).le) (f.2 _).2.2.le).2
  rw [y, Fin.sum_univ_two, if_neg (show ¬ (0 : Fin 2) = 1 by decide), if_pos rfl] at k
  simp only [sum_const_zero, mul_zero, zero_div, add_zero, zero_add, sub_zero] at k
  rw [hχ] at k x z
  exact ⟨q, a, f, fun κ => ⟨(passes hF o (by rw [hq]; positivity) (X.hV κ) X.out).1,
    tails_ex (T0.trans_lt (by rw [hT]; norm_num))⟩, w, by linarith⟩

/-- The same format and prover at the parameters of Theorem 1.  Its hypotheses hold together in both forms with the hash
terms 0, and both forms give 0.36. -/
theorem fixed_meets (D I : Type) [Fintype D] [Inhabited D] [Fintype I] : ∃ (d g t n θ m T0 T : ℕ) (q : ℝ),
    (d = 16 ∧ g = 12 ∧ t = 70 ∧ n + 1 = 2 ^ 17 ∧ θ = 19005 ∧ m = 78 ∧ q = 2 ^ 60 ∧ T = 2 ^ 63 ∧ T0 ≤ T) ∧
    let F := spot d g t n (Bits d → I × I) D (Fin 2 → Option (D × Bool × Fin (n + 1)))
    let P := Par.one F T0 T q 0.45
    F.Hyp ∧ (∀ j < F.r, F.pl j ≠ ∅ → 1 ≤ F.t j ∧ F.t j ≤ #(F.pl j) ∧ F.t j ≤ t) ∧ ∀ (f : D → I) h β lf,
      let X := spotExp (d := d) (t := t) (n := n) g (preimage f) β θ h _root_.id lf (images f lf)
      X.queries P ≤ q ∧ 0.45 ≤ X.accept P ∧ X.Quiet P ∧
      0.36 ≤ X.witness P / X.accept P ∧ 0.36 ≤ X.witnessF P m / X.started P m := by
  obtain ⟨d, g, t, n, θ, m, T0, T, hd, hg, ht, hn, hθ, hm, hP, hT⟩ : ∃ d g t n θ m T0 T : ℕ, d = 16 ∧ g = 12 ∧ t = 70 ∧
      n + 1 = 2 ^ 17 ∧ θ = 19005 ∧ m = 78 ∧ T0 = Fintype.card (Fin (n + 1) ⊕ Try n) ∧ T = 2 ^ 63 :=
    ⟨_, _, _, 2 ^ 17 - 1, _, _, _, _, rfl, rfl, rfl, by norm_num, rfl, rfl, rfl, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 2 ^ 60 := ⟨_, rfl⟩
  have b0 : T0 ≤ 2 ^ 60 := by
    rw [hP, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hn]; norm_num
  have h0 : T0 ≤ T := b0.trans (by rw [hT]; norm_num)
  have T4 : 4000 ≤ T := by rw [hT]; norm_num
  have qT : q ≤ T := by rw [hq, hT]; norm_num
  refine ⟨d, g, t, n, θ, m, T0, T, q, ⟨hd, hg, ht, hn, hθ, hm, hq, hT, h0⟩, ?_⟩
  intro F P
  have hF : F.Hyp := spot_hyp ..
  have tr : ∀ j < F.r, F.pl j ≠ ∅ → 1 ≤ F.t j ∧ F.t j ≤ #(F.pl j) ∧ F.t j ≤ t := fun j _ c => by
    obtain rfl : j = 0 := by_contra fun k => c (if_neg k)
    have l : #(F.pl 0) = 2 ^ d := by simp [F]
    exact ⟨(by norm_num : 1 ≤ 70).trans ht.ge, by rw [l, hd]; exact ht.trans_le (by norm_num), le_rfl⟩
  refine ⟨hF, tr, fun fn h β lf => ?_⟩
  intro X
  obtain ⟨p0, pT, pq⟩ : P.T0 = T0 ∧ P.T = T ∧ P.q = q := one_fields ..
  have a : 0.45 ≤ X.accept P := by
    have k := many_tries hn
    have := spot_accept (g := g) (preimage fn) β θ h _root_.id lf (images fn lf)
      (fun _ _ _ e => e) (images_ok fn lf) (p0.trans hP)
    rw [← hg] at k; push_cast at k
    linarith
  have x : X.queries P ≤ q := (readExp_queries _ _ _ _ _ (p0.trans hP)).trans_le (by rw [← hP, hq]; exact_mod_cast b0)
  obtain ⟨u, c⟩ := X.binding hF (one_ok hF h0 T4 qT tr rfl).1.1 x fun _ _ => rfl
  have f := X.quiet (fun j => X.one_message j fun _ _ _ e => e) u c
  have z := (page_numbers (F := F) (P := P) rfl hg (pq.trans hq).ge (by rw [pq, pT]; exact qT) (e := (θ / 2 ^ d) ^ t)
    (by positivity) (by rw [pq, pT, hq, hT, hθ, hd, ht]; norm_num)).1
  have k := (fixed_parameters hF X h0 T4 qT (ht ▸ (by norm_num : 1 ≤ 70)) (Λ := 2 ^ d) Nat.one_le_two_pow tr
    (by simp [F, sum_range_succ]) rfl rfl x (by norm_num) a).2.2 0 0 0 le_rfl le_rfl (fun j => (f.1.1 j).le)
    (fun j hj i hi l _ => (u j hj i hi l).le) c.le
  have k' := fixed_parameters_hash hF X h0 T4 qT tr rfl rfl x (n := m) (Cd := 0) (Cl := 0) (Cr := 0) (by norm_num) a
    (by rw [hm, eq_comm, Nat.ceil_eq_iff (by norm_num)]; norm_num) rfl le_rfl le_rfl (fun j => ((f.2 _).1 j).le)
    (fun j hj i hi l _ => ((f.2 _).2.1 j hj i hi l).le) (f.2 _).2.2.le
  rw [Fin.sum_univ_two, if_neg (show ¬ (0 : Fin 2) = 1 by decide), if_pos rfl] at k k'
  simp only [mul_zero, zero_div, zero_add, sub_zero] at k k'
  have w : (0.36 : ℝ) ≤ 1 / 2 - 17 * P.κ F * P.Φ F 0.45 * (θ / 2 ^ d) ^ t := by linarith
  exact ⟨x, a, f, w.trans k, w.trans k'⟩
/-- The hypotheses of soundness_bound hold together at b = 1/2, for the prover that guesses on the false statement: depth
40, 8 bits of grinding, 256 nonces and any tree hash.  This prover is accepted with positive probability. -/
theorem guess_meets : ∃ d g n : ℕ, (d = 40 ∧ g = 8 ∧ n = 255) ∧ ∀ h lf,
    let F := merkle d g (Bits d) (Fin (n + 1)) (Fin 1 → Option (Bits d × Fin (n + 1))) Prod.fst
    let P := Par.one F 256 4000 256 (1 / 2)
    let X := grindExp (d := d) (n := n) Prod.fst h _root_.id lf g false (hits _ {(lf fun _ => false).1})
    F.Hyp ∧ (∀ κ τ, (X.V κ).extra τ → ∀ z, ¬ (X.V κ).rel τ.1.1 z) ∧ P.Ok F ∧ X.queries P ≤ P.q ∧ X.Quiet P ∧
      0.4 ≤ 1 - (1 + P.χ) * (F.r / Real.cosh P.A ^ 2 + tailc P.A * P.Φ F (1 / 2) / (4 * P.L ^ 2)) - ∑ j ∈ range F.r, P.ζ j
        - (1 + 1 / P.χ) * (4 * P.κ F * slope P.L P.A) * (1 / 2 ^ d) ∧ 0 < X.accept P := by
  obtain ⟨d, g, n, hd, hg, hn⟩ : ∃ d g n : ℕ, d = 40 ∧ g = 8 ∧ n = 255 := ⟨_, _, _, rfl, rfl, rfl⟩
  refine ⟨d, g, n, ⟨hd, hg, hn⟩, fun h lf => ?_⟩
  intro F P X
  obtain ⟨p0, pT, pq⟩ : P.T0 = 256 ∧ P.T = 4000 ∧ P.q = 256 := one_fields ..
  have hF : F.Hyp := merkle_hyp ..
  have p1 : P.T0 = n + 1 := p0.trans (by omega)
  have q : X.queries P ≤ 256 := (readExp_queries _ _ _ _ _ p1).trans_le (by rw [hn]; norm_num)
  have o : P.Ok F := (one_ok hF (by norm_num) le_rfl (by norm_num) (one_tree _) rfl).1.1
  obtain ⟨u, c⟩ := X.binding hF o q fun _ _ => rfl
  have k := Exp.one_le (P := P) hF (by norm_num) le_rfl (by norm_num) (one_tree _) rfl rfl X q (s := 1) (Cd := 0) (Cl := 0)
    (Cr := 0) one_pos le_rfl
  have s := small_size (F := F) rfl pT (by rw [pq]; norm_num) (by rw [pq]; norm_num) (le_refl (1 / 2)) hd.ge
  rw [Fin.sum_univ_one] at k
  simp only [sum_const_zero, mul_zero, zero_div, add_zero, sub_zero] at k
  refine ⟨hF, fun _ τ a z b => ?_, o, q, X.quiet (fun j => X.one_message j fun _ _ _ e => e) u c, by linarith, ?_⟩
  · rw [show τ.1.1 = false from a] at b; cases b.1
  · rw [(guess_accept Prod.fst h _root_.id lf (fun a b e => (Prod.mk.inj (Option.some.inj (congrFun e 0))).2) p1).1, sub_pos]
    refine pow_lt_one₀ ?_ (sub_lt_self _ (by positivity)) n.succ_ne_zero
    rw [hg, hd]; norm_num

end TableFilling
#print axioms TableFilling.flags_count
#print axioms TableFilling.superposed_query
#print axioms TableFilling.reader_accept
#print axioms TableFilling.binding_prover
#print axioms TableFilling.merkle_meets
#print axioms TableFilling.honest_accept
#print axioms TableFilling.guess_accept
#print axioms TableFilling.drop_grinding
#print axioms TableFilling.drop_checks
#print axioms TableFilling.honest_extraction
#print axioms TableFilling.broken_tree
#print axioms TableFilling.broken_digest
#print axioms TableFilling.two_rounds
#print axioms TableFilling.worked_instance
#print axioms TableFilling.success_fills
#print axioms TableFilling.error_needed
#print axioms TableFilling.distinct_meets
#print axioms TableFilling.worked_meets
#print axioms TableFilling.fixed_meets
#print axioms TableFilling.guess_meets

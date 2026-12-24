import GyreHelped.Witness.Opens
import GyreHelped.Engine.Proof.Deal.Masks
/-! # Controls for what a signer's locks rest on

A lock opens only on the true values `V(c)` of an attempt, as long as the signers hold the true `t`, their weighted shares sum to
the key, and all of them sign at one challenge, once. The controls here are identities on what the signers send and on what the
coordinator computes from it. They copy no step of the game, and they leave aside the public test that comes before round 3.

* **The common step** (`lock_opens`). Let the weighted shares of `σᵢ` give `⟨Kᵢ, pack (0, w)⟩` up to a known part. Then lock `i` opens on
  the replies `(ξ + w₁, x + w₂ - 16 c t)`, which the coordinator reads from round 2.
* **Scaled shares or a false `t`** (`scaled_opens`). If the weighted shares sum to `η` times the key up to known parts, or the signers
  hold another `t`, a lock opens on replies that are not `V(c)` (`scaled_differs`, `false_t_differs`). Three ways give `η ≠ 1`: fewer than
  `T` signers (`fewer_signers_open`), a party that stands at one place as a helper and at another as a holder (`swapped_places_open`),
  and a helper's last message to the holders that the coordinator makes itself (`replaced_message`, `scaled_key_opens`).
* **Two messages** (`two_messages`, `two_messages_differ`). If pads read neither the message nor the replies, two honest signers on two
  messages open both locks at a mix of the two challenges.
* **Two keys** (`two_keys_show`). If a corrupt holder's tags and its `σᵢ` read two keys, its own lock shows a linear form in `c s₁`.
* **A batch under another matrix** (`false_matrix_shows`). The values that a pass opens show `16 (A - A') c s₁` under a mask of at most
  144 in size.
* **A round answered twice** (`twice_shows`). Two openings of round 2 on one attempt differ by `8 (c - c') s₁`, with no noise.

The twins are `GyreHelped.Layer.lockSum` and `GyreHelped.Witness.false_reply_hides`: on true shares, the true `t` and one
challenge, a lock opens on `V(c)` and hides its seed on any other values. -/
noncomputable section
namespace GyreHelped.Engine.Witness.Locks
open Classical Finset Function Common Polynomial GyreHelped.Layer

section Locks
variable (L : LockField) {N : ℕ} (A : Mat) (s : Pair) (K : Fin N → Fin L.ℓ → L.F) (S P : Finset (Fin N))
  (xi : Vec 5 Fq) (x : Vec 6 Fq) (E : Fin 308 → Fq) (share : Fin N → Share L N) (key : Fin N → KeyShare L N) (g : Fin N → L.F)

/-- The values that the coordinator claims to a signer at the challenge `c` that holds `t`, when the key adds `w` to round 2. -/
def claimed (w : Vec 5 Fq × Vec 6 Fq) (c : Fin 256 → ℤ) (t : Vec 6 Fq) : Fin L.ℓ → L.F :=
  L.pack (E, xi + w.1, x + w.2 - 16 • scale c t)

/-- **The common step.** The signers `P` answer, signer `j` at the challenge `c j`. With the known part `τ₀` their tags sum to the true
tag, and their weighted shares of `σᵢ` give `⟨Kᵢ, pack (0, w)⟩` plus a known `β`. Then lock `i` gives its seed on the claimed values. -/
theorem lock_opens (c : Fin N → Fin 256 → ℤ) (t : Vec 6 Fq) (w : Vec 5 Fq × Vec 6 Fq) {i : Fin N} (hi : i ∈ S) (hP : i ∈ P)
    {τ₀ β : L.F} (htag : ∑ j ∈ P, (share j).2.2.2.2 i + τ₀ = dot L (K i) (L.pack (E, xi, x)))
    (hσ : ∑ j ∈ P, ∑ k, c j k • (weight S j • (key j).2 i k) = dot L (K i) (L.pack (0, w.1, w.2)) + β) :
    ∑ j ∈ P, lockOf L S j (share j) (key j) (K j) (g j) (c j) t (claimed L xi x E w (c j) t) i + τ₀ - β = g i := by
  have e : claimed L xi x E w (c i) t = L.pack (E, xi, x) + L.pack (0, w.1, w.2) + pubPart L (c i) t := by
    rw [claimed, pubPart, ← map_add, ← map_add]
    congr 1
    simp only [Prod.mk_add_mk, add_zero, sub_eq_add_neg]
  simp only [lockOf, if_pos hi, sum_add_distrib, sum_ite_eq, if_pos hP, hσ, e, dot_sub, dot_add]
  linear_combination htag

/-- What the signers `P` send in round 2 before their pads, signer `j` at the challenge `c j`. -/
def second (c : Fin N → Fin 256 → ℤ) : Vec 5 Fq × Vec 6 Fq :=
  ∑ j ∈ P, (((share j).1, (share j).2.1) + keyAt A (c j) (weight S j • (key j).1))

theorem pack_keyAt (η : Fq) (c : Fin 256 → ℤ) (i : Fin N) :
    dot L (K i) (L.pack (0, (η • keyAt A c (modq s.1)).1, (η • keyAt A c (modq s.1)).2)) = η • ∑ k, c k • sigma L A s (K i) k := by
  rw [sum_sigma, ← dot_smul, ← map_smul L.pack]
  simp only [keyAt_apply, Prod.smul_mk, smul_zero]

/-- **Scaled shares, or a false `t`.** Let the weighted shares of the signers `P` sum to `η s₁ + a` and to `η σᵢ + b`, for known `a` and
`b`, and let the signers hold any `t`. Then round 2 opens `(ξ, x) + η (8 c s₁, 16 A c s₁)` up to known parts, and lock `i` gives its
seed on these values less `16 c t`. -/
theorem scaled_opens (η : Fq) (c : Fin 256 → ℤ) (t : Vec 6 Fq) {a : Vec 5 Fq} {b : Fin 256 → L.F} {i : Fin N} (hi : i ∈ S)
    (hP : i ∈ P) {k₀ : Vec 5 Fq × Vec 6 Fq} {τ₀ : L.F} (h0 : ∑ j ∈ P, ((share j).1, (share j).2.1) + k₀ = (xi, x))
    (htag : ∑ j ∈ P, (share j).2.2.2.2 i + τ₀ = dot L (K i) (L.pack (E, xi, x)))
    (h1 : ∑ j ∈ P, weight S j • (key j).1 = η • modq s.1 + a)
    (h2 : ∀ k, ∑ j ∈ P, weight S j • (key j).2 i k = η • sigma L A s (K i) k + b k) :
    second L A S P share key (fun _ => c) + k₀ - keyAt A c a = (xi, x) + η • keyAt A c (modq s.1) ∧
      ∑ j ∈ P, lockOf L S j (share j) (key j) (K j) (g j) c t (claimed L xi x E (η • keyAt A c (modq s.1)) c t) i + τ₀ -
        ∑ k, c k • b k = g i := by
  refine ⟨?_, lock_opens L K S P xi x E share key g (fun _ => c) t _ hi hP htag ?_⟩
  · rw [second, sum_add_distrib, ← map_sum, h1, map_add, map_smul, ← h0]; abel
  · rw [pack_keyAt, sum_comm, Finset.smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← Finset.smul_sum, h2, smul_add, smul_comm]

/-- For `η ≠ 1` the values on which the locks open are not `V(c)`, unless `c s₁ = 0`. -/
theorem scaled_differs {η : Fq} (hη : η ≠ 1) {c : Fin 256 → ℤ} (hc : scale c (modq s.1) ≠ 0) (t : Vec 6 Fq) :
    claimed L xi x E (η • keyAt A c (modq s.1)) c t ≠ GyreHelped.Witness.trueV L s xi x E c := fun h => by
  have e := congrArg (·.2.1) (L.inj h)
  simp only [keyAt_apply, Prod.smul_mk, add_right_inj] at e
  refine hc (funext fun k => ?_)
  have ek := congrFun e k
  simp only [Pi.smul_apply, smul_eq_mul] at ek
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at ek
  have h8 : (η - 1) * 8 ≠ 0 := mul_ne_zero (sub_ne_zero.2 hη) (by decide)
  exact (mul_eq_zero.1 (show (η - 1) * 8 * scale c (modq s.1) k = 0 by linear_combination ek)).resolve_left h8
/-- For a false `t` they are not `V(c)` either, unless `c` times the error of `t` is zero. -/
theorem false_t_differs {c : Fin 256 → ℤ} {t : Vec 6 Fq} (hc : scale c (image A s - t) ≠ 0) :
    claimed L xi x E ((1 : Fq) • keyAt A c (modq s.1)) c t ≠ GyreHelped.Witness.trueV L s xi x E c := fun h => by
  have e := congrArg (·.2.2) (L.inj h)
  simp only [keyAt_apply, one_smul, ← round2_eq] at e
  refine hc (funext fun k => ?_)
  have ek := congrFun e k
  rw [scale_sub]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at ek ⊢
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at ek
  exact (mul_eq_zero.1 (show 16 * (scale c (image A s) k - scale c t k) = 0 by linear_combination ek)).resolve_left (by decide)
end Locks

/-! ## Three ways to scale the shares -/

section Scales
variable {V : Type} [AddCommGroup V] [Module Fq V] (y : V) (f : Fin 1 → V)
/-- On a line, the share at the point 2 is minus the secret plus twice the share at the point 1. -/
theorem second_share : shamir (N := 3) y f 1 = (-1 : Fq) • y + (2 : Fq) • shamir (N := 3) y f 0 := by
  simp only [shamir, point, Fin.sum_univ_one, Fin.val_zero, Fin.val_one]
  norm_num
  module
theorem third_share : shamir (N := 3) y f 2 = (-2 : Fq) • y + (3 : Fq) • shamir (N := 3) y f 0 := by
  simp only [shamir, point, Fin.sum_univ_one, Fin.val_zero, Fin.val_two]
  norm_num
  module
/-- **Fewer than `T` signers.** At threshold 2 with holder 0 corrupt, holder 1 signs alone with weight 1, and its share is `-1` times
the secret plus twice the corrupt holder's share. -/
theorem fewer_signers : ∑ j ∈ ({1} : Finset (Fin 3)), weight {1} j • shamir y f j = (-1 : Fq) • y + (2 : Fq) • shamir (N := 3) y f 0 := by
  rw [sum_singleton, second_share]
  simp [Layer.weight]
/-- **Two lists that differ in setting A.** At threshold 2, an honest party holds the helper's point of place 1 and signs at the
holder's place 0, beside a corrupt party that holds the point of place 0. Its weighted share is `-2` times the secret plus four
times the corrupt party's point. -/
theorem swapped_places : ∑ j ∈ ({0} : Finset (Fin 3)), weight {0, 1} j • shamir y f (Equiv.swap 0 1 j) =
    (-2 : Fq) • y + (4 : Fq) • shamir (N := 3) y f 0 := by
  have hw : weight ({0, 1} : Finset (Fin 3)) 0 = 2 := by
    rw [Layer.weight, show ({0, 1} : Finset (Fin 3)).erase 0 = {1} by decide, prod_singleton]
    simp only [point, Fin.val_zero, Fin.val_one]
    norm_num
  rw [sum_singleton, Equiv.swap_apply_left, second_share, hw]
  module
end Scales

/-- **A last message that the coordinator makes itself** (setting B). Three helpers hold the points of `W`, of degree 1, and helper 0
is corrupt. If the coordinator names helper 2's streams to the holders and its message, here as zero, the holders' shares lie
on a polynomial of degree below `T` whose value at 0 is three times `W(0)` less three times the corrupt helper's point. -/
theorem replaced_message {N T : ℕ} (hT : 1 ≤ T) (hN : N ≤ 1024) (S : Fin 3 → Finset (Fin N)) (hS : ∀ a, #(S a) = T)
    (st : Fin 3 → Fin N → ℕ → Fq) (W : Fq[X]) (hW : W.natDegree ≤ 1) :
    ∃ Q : Fq[X], Q.natDegree < T ∧ Q.eval 0 = 3 * W.eval 0 - 3 * W.eval (helperPt (0 : Fin 3)) ∧ ∀ j,
      Deal.holderShare (update (fun a => Deal.masked (S a) (st a) fun _ => W.eval (helperPt a)) 2 0)
        (update (fun a => Deal.maskTaken (S a) (st a) j (Deal.maskSent (S a) (st a) 1 j)) 2 0) 0 = Q.eval (helperPt j) := by
  obtain ⟨Q, h1, h2, h3⟩ := Deal.holderShares 3 N T 1 S (update st 2 0) (update (fun a _ => W.eval (helperPt a)) 2 0) hT hN hS 0
    one_pos
  have hp : ∀ j, Deal.maskPoly (S 2) (0 : Fin N → ℕ → Fq) j = 0 := fun j => map_zero (Lagrange.interpolate (S 2) helperPt)
  refine ⟨Q, h1, ?_, fun j => ?_⟩
  · have w0 : helperWeight (univ : Finset (Fin 3)) 0 0 = 3 := by
      rw [helperWeight, show (univ : Finset (Fin 3)).erase 0 = {1, 2} by decide, prod_pair (by decide)]
      simp only [helperPt, Fin.val_zero, Fin.val_one, Fin.val_two]
      have : (2 : Fq) ≠ 0 := by decide
      norm_num
      field_simp
    have w1 : helperWeight (univ : Finset (Fin 3)) 1 0 = -3 := by
      rw [helperWeight, show (univ : Finset (Fin 3)).erase 1 = {0, 2} by decide, prod_pair (by decide)]
      simp only [helperPt, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
    rw [h2, Fin.sum_univ_three, w0, w1, eq_X_add_C_of_natDegree_le_one hW]
    simp [helperPt]
    ring
  · rw [← h3 j]
    unfold Deal.holderShare
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : a = 2
    · subst ha
      simp only [update_self, Pi.zero_apply, Deal.masked, hp, Deal.maskTaken, Deal.maskSent]
      split_ifs <;> simp
    · simp only [update_of_ne ha]

section Joined
variable (L : LockField) (A : Mat) (s : Pair) (xi : Vec 5 Fq) (x : Vec 6 Fq) (E : Fin 308 → Fq)
/-- Lock `i` gives its seed, up to the known parts `τ₀` and `β`, on claimed values other than `V(c)`. -/
def OpensFalse {N : ℕ} (K : Fin N → Fin L.ℓ → L.F) (S P : Finset (Fin N)) (share : Fin N → Share L N) (key : Fin N → KeyShare L N)
    (g : Fin N → L.F) (c : Fin 256 → ℤ) (η : Fq) (i : Fin N) (τ₀ β : L.F) : Prop :=
  let v := claimed L xi x E (η • keyAt A c (modq s.1)) c (image A s)
  ∑ j ∈ P, lockOf L S j (share j) (key j) (K j) (g j) c (image A s) v i + τ₀ - β = g i ∧ v ≠ GyreHelped.Witness.trueV L s xi x E c

variable (K : Fin 3 → Fin L.ℓ → L.F) (share : Fin 3 → Share L 3) (g : Fin 3 → L.F) (c1 : Fin 1 → Vec 5 Fq)
  (cσ : Fin 3 → Fin 1 → Fin 256 → L.F) {c : Fin 256 → ℤ} (hc : scale c (modq s.1) ≠ 0) {τ₀ : L.F}
include hc
/-- **Fewer than `T` signers, joined.** Holder 1 signs alone at threshold 2, and its lock opens on false values. The known part comes
from the share of the corrupt holder 0. -/
theorem fewer_signers_open (htag : ∑ j ∈ ({1} : Finset (Fin 3)), (share j).2.2.2.2 1 + τ₀ = dot L (K 1) (L.pack (E, xi, x))) :
    let key := GyreHelped.Witness.keyOf L 2 A s K c1 cσ
    OpensFalse L A s xi x E K {1} {1} share key g c (-1) 1 τ₀ (∑ k, c k • ((2 : Fq) • (key 0).2 1) k) := by
  intro key
  exact ⟨(scaled_opens L A s K {1} {1} xi x E share key g (-1) c _ (by simp) (by simp) (add_sub_cancel _ (xi, x)) htag
    (fewer_signers _ c1) fun k => (Finset.sum_apply k _ _).symm.trans (congrFun (fewer_signers (sigma L A s (K 1)) (cσ 1)) k)).2,
    scaled_differs L A s xi x E (by decide) hc _⟩
/-- **Two lists that differ, joined.** The honest party at the holder's place 0 holds the shares of place 1, and its lock opens on false
values. -/
theorem swapped_places_open (htag : ∑ j ∈ ({0} : Finset (Fin 3)), (share j).2.2.2.2 0 + τ₀ = dot L (K 0) (L.pack (E, xi, x))) :
    let key := GyreHelped.Witness.keyOf L 2 A s K c1 cσ
    OpensFalse L A s xi x E K {0, 1} {0} share (fun j => key (Equiv.swap 0 1 j)) g c (-2) 0 τ₀
      (∑ k, c k • ((4 : Fq) • (key 0).2 0) k) := by
  intro key
  exact ⟨(scaled_opens L A s K {0, 1} {0} xi x E share (fun j => key (Equiv.swap 0 1 j)) g (-2) c _ (by simp) (by simp)
    (add_sub_cancel _ (xi, x)) htag (swapped_places _ c1)
    fun k => (Finset.sum_apply k _ _).symm.trans (congrFun (swapped_places (sigma L A s (K 0)) (cσ 0)) k)).2,
    scaled_differs L A s xi x E (by decide) hc _⟩
omit K share g c1 cσ in
/-- **Shares of a scaled key.** If the holders' shares lie on polynomials through `η s₁ + a` and `η σᵢ + bᵢ` with `η ≠ 1`, as
`replaced_message` gives value by value at `η = 3`, each lock of any `T` signers opens on false values. -/
theorem scaled_key_opens {N T : ℕ} (hN : N < q) (K : Fin N → Fin L.ℓ → L.F) (share : Fin N → Share L N) (g : Fin N → L.F)
    {S : Finset (Fin N)} (hS : #S = T + 1) {η : Fq} (hη : η ≠ 1) (a : Vec 5 Fq) (b : Fin N → Fin 256 → L.F) (c1 : Fin T → Vec 5 Fq)
    (cσ : Fin N → Fin T → Fin 256 → L.F) {i : Fin N} (hi : i ∈ S)
    (htag : ∑ j ∈ S, (share j).2.2.2.2 i + τ₀ = dot L (K i) (L.pack (E, xi, x))) :
    OpensFalse L A s xi x E K S S share
      (fun j => (shamir (η • modq s.1 + a) c1 j, fun i => shamir (η • sigma L A s (K i) + b i) (cσ i) j)) g c η i τ₀
      (∑ k, c k • b i k) :=
  ⟨(scaled_opens L A s K S S xi x E share _ g η c _ hi hi (add_sub_cancel _ (xi, x)) htag (lagrange hN hS _ c1)
    fun k => (Finset.sum_apply k _ _).symm.trans (congrFun (lagrange hN hS (η • sigma L A s (K i) + b i) (cσ i)) k)).2,
    scaled_differs L A s xi x E hη hc _⟩
end Joined

/-! ## Two messages, two keys, another matrix, and a round answered twice -/

section Rounds
variable (L : LockField) (A : Mat) (s : Pair) (xi : Vec 5 Fq) (x : Vec 6 Fq) (E : Fin 308 → Fq)

/-- **Two messages.** At threshold 2 among three holders, holder 0 is corrupt and holders 1 and 2 sign, at the challenges `c 1` and
`c 2` of two messages. Before pads, round 2 sums to the values of the mixed challenge `4 c₂ - 3 c₁` up to parts that the corrupt
holder's shares give, and each lock gives its seed on these values less `16 cⱼ t` for its own challenge. -/
theorem two_messages (K : Fin 3 → Fin L.ℓ → L.F) (share : Fin 3 → Share L 3) (g : Fin 3 → L.F) (c1 : Fin 1 → Vec 5 Fq)
    (cσ : Fin 3 → Fin 1 → Fin 256 → L.F) (c : Fin 3 → Fin 256 → ℤ) (t : Vec 6 Fq) {i : Fin 3} (hi : i ∈ ({1, 2} : Finset (Fin 3)))
    {k₀ : Vec 5 Fq × Vec 6 Fq} {τ₀ : L.F} (h0 : ∑ j ∈ ({1, 2} : Finset (Fin 3)), ((share j).1, (share j).2.1) + k₀ = (xi, x))
    (htag : ∑ j ∈ ({1, 2} : Finset (Fin 3)), (share j).2.2.2.2 i + τ₀ = dot L (K i) (L.pack (E, xi, x))) :
    let key := GyreHelped.Witness.keyOf L 2 A s K c1 cσ
    let w := (4 : Fq) • keyAt A (c 2) (modq s.1) - (3 : Fq) • keyAt A (c 1) (modq s.1)
    second L A {1, 2} {1, 2} share key c + k₀ - (6 : Fq) • (keyAt A (c 1) (key 0).1 - keyAt A (c 2) (key 0).1) = (xi, x) + w ∧
      ∑ j ∈ ({1, 2} : Finset (Fin 3)), lockOf L {1, 2} j (share j) (key j) (K j) (g j) (c j) t (claimed L xi x E w (c j) t) i + τ₀ -
        (6 : Fq) • (∑ k, c 1 k • (key 0).2 i k - ∑ k, c 2 k • (key 0).2 i k) = g i := by
  intro key w
  have w1 : weight ({1, 2} : Finset (Fin 3)) 1 = 3 := by
    rw [Layer.weight, show ({1, 2} : Finset (Fin 3)).erase 1 = {2} by decide, prod_singleton]
    simp only [point, Fin.val_two, Fin.val_one]
    norm_num
  have w2 : weight ({1, 2} : Finset (Fin 3)) 2 = -2 := by
    rw [Layer.weight, show ({1, 2} : Finset (Fin 3)).erase 2 = {1} by decide, prod_singleton]
    simp only [point, Fin.val_two, Fin.val_one]
    norm_num
  have a1 : (key 1).1 = (-1 : Fq) • modq s.1 + (2 : Fq) • (key 0).1 := second_share _ _
  have a2 : (key 2).1 = (-2 : Fq) • modq s.1 + (3 : Fq) • (key 0).1 := third_share _ _
  have b1 : (key 1).2 i = (-1 : Fq) • sigma L A s (K i) + (2 : Fq) • (key 0).2 i := second_share _ _
  have b2 : (key 2).2 i = (-2 : Fq) • sigma L A s (K i) + (3 : Fq) • (key 0).2 i := third_share _ _
  refine ⟨?_, lock_opens L K _ _ xi x E share key g c t w hi hi htag ?_⟩
  · rw [second, sum_add_distrib, ← h0, sum_pair (show (1 : Fin 3) ≠ 2 by decide) (f := fun j => keyAt A (c j) _), w1, w2, a1, a2]
    simp only [map_smul, map_add, w]
    module
  · have e : L.pack (0, w.1, w.2) = L.pack (0, ((4 : Fq) • keyAt A (c 2) (modq s.1)).1, ((4 : Fq) • keyAt A (c 2) (modq s.1)).2) -
        L.pack (0, ((3 : Fq) • keyAt A (c 1) (modq s.1)).1, ((3 : Fq) • keyAt A (c 1) (modq s.1)).2) := by
      rw [← map_sub]; simp only [w, Prod.mk_sub_mk, sub_zero, Prod.fst_sub, Prod.snd_sub]
    rw [e, dot_sub, pack_keyAt, pack_keyAt, sum_pair (show (1 : Fin 3) ≠ 2 by decide), w1, w2, b1, b2]
    simp only [Finset.smul_sum, smul_sub, ← sum_sub_distrib, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply]
    refine sum_congr rfl fun k _ => ?_
    simp only [Algebra.smul_def, zsmul_eq_mul, map_neg, map_ofNat, map_one]
    ring

/-- These values are not `V(c₁)`, unless `(c₂ - c₁) s₁ = 0`. -/
theorem two_messages_differ {c₁ c₂ : Fin 256 → ℤ} (hc : scale (c₂ - c₁) (modq s.1) ≠ 0) (t : Vec 6 Fq) :
    claimed L xi x E ((4 : Fq) • keyAt A c₂ (modq s.1) - (3 : Fq) • keyAt A c₁ (modq s.1)) c₁ t ≠
      GyreHelped.Witness.trueV L s xi x E c₁ := fun h => by
  have e := congrArg (·.2.1) (L.inj h)
  simp only [keyAt_apply, Prod.smul_mk, Prod.mk_sub_mk, add_right_inj] at e
  refine hc (funext fun k => ?_)
  have ek := congrFun e k
  rw [sub_scale]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply] at ek ⊢
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at ek
  exact (mul_eq_zero.1 (show 32 * (scale c₂ (modq s.1) k - scale c₁ (modq s.1) k) = 0 by linear_combination ek)).resolve_left
    (by decide)

/-- **Two keys.** Let a corrupt holder's tag read the key `K'` and its `σ` the key `K`. The sum of its lock, less a value that rounds 1
and 2 make public, is the product of `K - K'` with what the secret adds at `c`: a linear form in `c s₁`, with no noise. -/
theorem two_keys_show (K K' : Fin L.ℓ → L.F) (c : Fin 256 → ℤ) :
    dot L K' (L.pack (E, xi, x)) + ∑ k, c k • sigma L A s K k -
        dot L K' (GyreHelped.Witness.trueV L s xi x E c - pubPart L c (image A s)) =
      dot L (K - K') (L.pack (0, 8 • scale c (modq s.1), 16 • A.app (scale c (modq s.1)))) := by
  have h := tag_add_sigma L A s K' c E xi x
  rw [sum_sigma] at h
  rw [GyreHelped.Witness.trueV, ← h, sum_sigma, add_sub_add_left_eq_sub]
  exact ((dotLeft L _).map_sub K K').symm

/-- **A batch under another matrix.** Let the helpers prepare an attempt under `A'` while the key is under `A`. From the opened `ψ'` and
the response `z`, which a pass opens, anyone computes `16 (A - A') c s₁` plus a constant and a mask `16 m' + u` in `[-144, 143]`. At `A' = A`
only the mask is left. -/
theorem false_matrix_shows (A' : Mat) {e : Pair} (he : e ∈ maskKey.support) (u : Vec 6 (ZMod 16)) (c : Fin 256 → ℤ)
    (k : Fin (6 * 256)) :
    let z : Vec 5 Fq := (fun i => (((xi i).val / 8 : ℕ) : Fq) - 523776) - modq e.1 + scale c (modq s.1)
    ∃ n : ℤ, -144 ≤ n ∧ n ≤ 143 ∧
      (scaled A' xi (image A' e) u - 16 • scale c (modq s.2)) k - 16 * (A'.app z - scale c (image A s)) k =
        16 * (A.app (scale c (modq s.1)) - A'.app (scale c (modq s.1))) k + 16 * 261888 + (n : Fq) := by
  intro z
  have h1 := (inRange_of_mem he).2 k
  have h2 := ZMod.val_lt (u k)
  refine ⟨-16 * e.2 k + (u k).val, by omega, by omega, ?_⟩
  rw [scale_image]
  simp only [z, scaled, app_add, app_sub, Common.image, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, modq]
  push_cast
  ring

/-- **A round answered twice.** If the signers of one attempt answer round 2 at two challenges, each time under pads that sum to
zero, the two sums differ in `ψ` by `8 (c - c') s₁`. -/
theorem twice_shows {N : ℕ} (T : ℕ) (K : Fin N → Fin L.ℓ → L.F) (S : Finset (Fin N)) (share : Fin N → Share L N) (coord : Share L N)
    (c1 : Fin (T - 1) → Vec 5 Fq) (cσ : Fin N → Fin (T - 1) → Fin 256 → L.F) (hN : N < q) (hT : 1 ≤ T) (hS : #S = T)
    (p p' : Fin N → Vec 5 Fq × Vec 6 Fq) (hp : ∑ j ∈ S, p j = 0) (hp' : ∑ j ∈ S, p' j = 0) (c c' : Fin 256 → ℤ) :
    (∑ j ∈ S, GyreHelped.Witness.second L T A s K S share c1 cσ p c j).1 -
      (∑ j ∈ S, GyreHelped.Witness.second L T A s K S share c1 cσ p' c' j).1 = 8 • scale (c - c') (modq s.1) := by
  have h := congrArg Prod.fst (GyreHelped.Witness.opens_round2 L T A s K S _ _ share coord c1 cσ hN hT hS rfl rfl p hp c)
  have h' := congrArg Prod.fst (GyreHelped.Witness.opens_round2 L T A s K S _ _ share coord c1 cσ hN hT hS rfl rfl p' hp' c')
  simp only [Prod.fst_add] at h h'
  rw [sub_scale, smul_sub, eq_sub_of_add_eq h, eq_sub_of_add_eq h']
  abel
end Rounds
end GyreHelped.Engine.Witness.Locks

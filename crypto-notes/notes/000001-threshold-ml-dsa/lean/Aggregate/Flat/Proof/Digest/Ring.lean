import Aggregate.Flat.Proof.Digest.RingDigest
import Aggregate.Flat.Proof.Digest.RingRows
import Aggregate.Outer.Proof.WordReading.Top
open Aggregate.Iop Compressed

/-! # The rounds over the two primes are sound, and take their steps -/

set_option linter.unusedSectionVars false

noncomputable section
namespace Aggregate.Flat.DigestRing
open Classical Finset Polynomial Aggregate.Circuit Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Iop.Inner.FrontProof Aggregate.Iop.StreamProof Aggregate.Iop.OpFrame
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Circuit.Compact (W)

variable {F G : Type} [Field F] [Field G] [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G] {A : Ext F} {B : Ext G}
  {κ : ℚ} {g : Option ℕ}

theorem pass_le {a : ℕ} (ha : a ≤ 56) : 0 ≤ Iop.pass a ∧ Iop.pass a ≤ 1 := by
  rw [Iop.pass, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  rw [pow_add]
  exact le_trans (by norm_num [eighths]) (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two))
theorem doomed_drawn {S C : Type} [Fintype C] [Nonempty C] {k : C → Prot S} {R : S → Prop} (hg : ∀ a ∈ g, a ≤ 56)
    (Bad : Set C) {x : ℚ} (hB : chance Bad ≤ x) (hx : x * passing g ≤ κ)
    (h : ∀ c, c ∉ Bad → Doomed (ENNReal.ofReal κ) R (k c)) : Doomed (ENNReal.ofReal κ) R (drawn g C k) := by
  cases g with
  | none => exact doomed_draw_of Bad (hB.trans ((mul_one x).symm.trans_le hx)) h
  | some a => exact doomed_ground_of ((Nat.mod_le _ _).trans (hg a rfl)) Bad hB hx h

/-- The true claims `Tr` of rounds of degree 2, whose messages `step` reads, where `comb` gives a claim from the values at 0
and 1. -/
structure Fits {R : Type} [Field R] (step : ℕ → R → R → R → R → R) (Tr : ℕ → (ℕ → R) → R) : Prop where
  gap : ∀ k q c m₁ m₂, c ≠ Tr (k + 1) q → ∃ h : R[X], h ≠ 0 ∧ h.natDegree ≤ 2 ∧
    ∀ x, h.eval x = step k c m₁ m₂ x - Tr k (Function.update q k x)
theorem Fits.bad {R Ω : Type} [Field R] [Fintype Ω] {step Tr} (h : Fits (R := R) step Tr) {d : Ω → R} {ε : ℚ}
    (hd : ∀ v, chance {ω | d ω = v} ≤ ε) {k q c} (m₁ m₂ : R) (hc : c ≠ Tr (k + 1) q) :
    chance {ω | step k c m₁ m₂ (d ω) = Tr k (Function.update q k (d ω))} ≤ 2 * ε := by
  obtain ⟨f, f0, fd, fx⟩ := h.gap k q c m₁ m₂ hc
  refine le_trans (chance_mono fun ω hω => ?_) ((chance_roots_mass d hd f f0).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast fd) ((chance_nonneg _).trans (hd 0))))
  exact (fx _).trans (sub_eq_zero.2 hω)
theorem fits_plain {R : Type} [Field R] {Φ : (ℕ → R) → R} (hΦ : Deg 2 Φ) : Fits (fun _ => after) (cube Φ) := by
  refine ⟨fun k q c m₀ m₂ hc => ?_⟩
  obtain ⟨h, hd, hx, h01⟩ := hΦ.cube k q
  refine ⟨C m₀ + C (c - m₀ - m₀ - m₂) * X + C m₂ * X ^ 2 - h, fun e => hc ?_,
    (natDegree_sub_le _ _).trans (max_le (by compute_degree) hd), fun x => by rw [hx]; simp [after]; ring⟩
  rw [← h01, ← sub_eq_zero.1 e]; simp; ring
theorem fits_slots {Φ : (ℕ → F) → F} (hΦ : Deg 2 Φ) (t : ℕ → F) :
    Fits (fun k c m₁ m₂ x => c - t k * (m₁ + m₂) + x * (m₁ + x * m₂)) fun k q => cube (fun q => both k t q * Φ q) k q := by
  refine ⟨fun k q c m₁ m₂ hc => ?_⟩
  obtain ⟨h, hd, hx, h01⟩ := slot_round hΦ t k q
  refine ⟨C (c - t k * (m₁ + m₂)) + C m₁ * X + C m₂ * X ^ 2 - h, fun e => hc ?_,
    (natDegree_sub_le _ _).trans (max_le (by compute_degree) hd), fun x => by rw [hx]; simp; ring⟩
  rw [← h01, ← sub_eq_zero.1 e]; simp; ring

theorem both_left (hA : A.Ok 8380417 6) (hg : ∀ a ∈ g, a ≤ 56) (hκ : 2 * A.ε * passing g ≤ κ) {step Tr} (h : Fits step Tr) :
    ∀ k st, st.1.1 ≠ Tr k st.1.2 →
      Doomed (ENNReal.ofReal κ) (fun o => o.1.1 = Tr 0 o.1.2) (bothRounds A B g step (List.range k).reverse st)
  | 0, _, hc => hc
  | k + 1, st, hc => by
    rw [List.range_succ, List.reverse_append]
    exact fun m => doomed_drawn hg _ ((chance_fst _).trans_le (h.bad hA.2.2.2.2 (A.read m.1.1) (A.read m.1.2) hc)) hκ
      fun x hx => both_left hA hg hκ h k _ hx
theorem both_right (hB : B.Ok p 2) (hg : ∀ a ∈ g, a ≤ 56) (hκ : 2 * B.ε ≤ κ) (step) {Tr} (h : Fits (fun _ => after) Tr) :
    ∀ k st, st.2.1 ≠ Tr k st.2.2 →
      Doomed (ENNReal.ofReal κ) (fun o => o.2.1 = Tr 0 o.2.2) (bothRounds A B g step (List.range k).reverse st)
  | 0, _, hc => hc
  | k + 1, st, hc => by
    have e0 : 0 ≤ 2 * B.ε := mul_nonneg two_pos.le ((chance_nonneg _).trans (hB.2.2.2.2 0))
    have le : passing g ≤ 1 := by
      cases g with
      | none => exact le_rfl
      | some a => exact (pass_le (hg a rfl)).2
    rw [List.range_succ, List.reverse_append]
    exact fun m => doomed_drawn hg _ (chance_snd_le (fun _ => _) e0 fun _ =>
      h.bad hB.2.2.2.2 (B.read m.2.1) (B.read m.2.2) hc) ((mul_le_of_le_one_right e0 le).trans hκ)
      fun x hx => both_right hB hg hκ step h k _ hx
theorem digits_doomed (hB : B.Ok p 2) (hκ : 2 * B.ε ≤ κ) {Tr} (h : Fits (fun _ => after) Tr) :
    ∀ k st, st.1 ≠ Tr k st.2 → Doomed (ENNReal.ofReal κ) (fun o => o.1 = Tr 0 o.2) (digitRounds B (List.range k).reverse st)
  | 0, _, hc => hc
  | k + 1, st, hc => by
    rw [List.range_succ, List.reverse_append]
    exact fun m => doomed_draw_of _ ((h.bad hB.2.2.2.2 (B.read m.1) (B.read m.2) hc).trans hκ)
      fun x hx => digits_doomed hB hκ h k _ hx

variable {S : Digested} {z : ℕ → ℕ → W}
theorem sizes (h : S.Ok) : S.n ≤ 10 ∧ 4 ≤ S.r ∧ S.r ≤ S.n + 4 ∧ S.s ≤ 2 ^ S.n := by
  have := h.1
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  exact ⟨by omega, by omega, by omega, (Nat.le_add_right _ _).trans h.2.2⟩

/-- From a false first claim on the ring rows. -/
theorem rounds_left (hA : A.Ok 8380417 6) (hS : S.Ok) (hg : ∀ a ∈ g, a ≤ 56) (hκ : 2 * A.ε * passing g ≤ κ)
    (t r : ℕ → F) (ρ : G) (h : ∑ j ∈ range (2 ^ S.n), eqZ S.n t j * ∑ i : Fin 256, eqR 8 r i * rows A S z j i ≠ 0) :
    Doomed (ENNReal.ofReal κ) (fun o => (∀ y t, o.V y t < 2 ^ 64) → S.Summed A B o z) (S.rounds A B g t r ρ) := by
  obtain ⟨-, h4, hn, hs⟩ := sizes hS
  have hΦ : Deg 2 fun xs => cube (last A S z r xs) 8 0 := Deg.sum _ fun u _ => deg_last_xs A S z r _
  refine Doomed.bind (fun a ha => Doomed.bind (fun b hb => Doomed.bind (fun c _ v => ?_) (doomed_of_false _ _))
    (both_left hA hg hκ (fits_plain (deg_last_xu A S z r a.1.2)) 8 _ fun e => ha ?_))
    (both_left hA hg hκ (fits_slots hΦ t) S.n _ fun e => h ?_)
  · refine doomed_check.2 fun hc => doomed_check.2 fun _ => doomed_ret.2 fun hR => hb ?_
    have := summed_left hA h4 hn (hR fun y t => Fin.is_lt _)
    dsimp only at this
    rw [cube_zero, last, ← this, hc]
    ring
  · rw [cube_zero, both, prod_range_zero, one_mul]
    exact e
  · refine Eq.trans ?_ e.symm
    simp only [cube, both_mix]
    exact sum_congr rfl fun j hj => congrArg _ (last_bool A S z r hs (mem_range.1 hj)).symm

/-- From a false first claim on the digest. -/
theorem rounds_right (hB : B.Ok p 2) (hS : S.Ok) (hg : ∀ a ∈ g, a ≤ 56) (hκ : 2 * B.ε ≤ κ) (t r : ℕ → F) (ρ : G)
    (h : ∑ v ∈ range 4096, ρ ^ v * (algebraMap _ G (S.shown 0 v) + B.x * algebraMap _ G (S.shown 1 v)) ≠
      cube (onPlaces S.n (S.factor B ρ) (digits G S z)) S.n 0) :
    Doomed (ENNReal.ofReal κ) (fun o => (∀ y t, o.V y t < 2 ^ 64) → S.Summed A B o z) (S.rounds A B g t r ρ) := by
  obtain ⟨-, h4, hn, -⟩ := sizes hS
  unfold Digested.rounds
  generalize (∑ v ∈ range 4096, ρ ^ v * (algebraMap _ G (S.shown 0 v) + B.x * algebraMap _ G (S.shown 1 v))) = c₀ at h ⊢
  refine Doomed.bind (fun a ha => Doomed.bind (fun b hb => Doomed.bind (fun c hc v => ?_)
    (digits_doomed hB hκ (fits_plain ((deg_yg (n := S.n) (T := S.factor B ρ) a.2.2 b.2.2).mul
      (deg_yg (n := S.n) (T := digits G S z) a.2.2 b.2.2)))
      4 _ fun e => hb (by rw [cube_zero]; exact e)))
    (both_right hB hg hκ _ (fits_plain (deg_onDigits (n := S.n) (T := S.factor B ρ) (T' := digits G S z) a.2.2)) 8 _
      fun e => ha (by rw [cube_zero]; exact e)))
    (both_right hB hg hκ _ (fits_plain (deg_onPlaces (n := S.n) (T := S.factor B ρ) (T' := digits G S z))) S.n ((0, 0), c₀, 0) h)
  refine doomed_check.2 fun _ => doomed_check.2 fun e => doomed_ret.2 fun hR => hc ?_
  have := summed_right hB h4 hn (hR fun y t => Fin.is_lt _)
  dsimp only at this
  rw [cube_zero, ← this, ← e]
  rfl

theorem digestRingSound : DigestRingSound := by
  intro F G _ _ _ _ A B S z κ g₁ g₂ g hA hB hS h₁ h₂ hg l₁ l₂ hbad R
  obtain ⟨hn, -, -, hs⟩ := sizes hS
  have a0 : 0 ≤ A.ε := (chance_nonneg _).trans (hA.2.2.2.2 0)
  have b0 : 0 ≤ B.ε := (chance_nonneg _).trans (hB.2.2.2.2 0)
  have m₁ := (Nat.mod_le g₁ 64).trans h₁
  have m₂ := (Nat.mod_le g₂ 64).trans h₂
  rcases hbad with ⟨j, hj, hbad⟩ | hbad
  · obtain ⟨i₀, hi⟩ := rows_ne A S z hA hj hbad
    have first := (chance_ext hA.2.2.2.2 (fun j => rows A S z j i₀) (hj.trans_le hs) hi).trans
      (mul_le_mul_of_nonneg_right (show (S.n : ℚ) ≤ 10 by exact_mod_cast hn) a0)
    let f (tf : Fin S.n → Fin A.draws → Word) (i : ℕ) : F := if h : i < 256 then
      ∑ j ∈ range (2 ^ S.n), eqZ S.n (point (A.draw ∘ tf)) j * rows A S z j ⟨i, h⟩ else 0
    have second (tf) (h : ∑ j ∈ range (2 ^ S.n), eqZ S.n (point (A.draw ∘ tf)) j * rows A S z j i₀ ≠ 0) :=
      chance_ext hA.2.2.2.2 (n := 8) (f tf) i₀.2 (by simp only [f, dif_pos i₀.2]; exact h)
    have rest (tf) (ρ : Fin 8 → Fin A.draws → Word) (ρ' : G) (h : ∑ i ∈ range (2 ^ 8), eqZ 8 (point (A.draw ∘ ρ)) i * f tf i ≠ 0) :=
      rounds_left (B := B) (z := z) hA hS hg l₁ (point (A.draw ∘ tf)) (point (A.draw ∘ ρ)) ρ' fun e => h (by
        rw [show 2 ^ 8 = 256 from rfl, sum_range, ← e]
        simp only [f, Fin.is_lt, dif_pos, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _)
    refine ⟨fun c₁ c₂ _ => doomed_ground_of m₁ _ first c₁ fun tf htf => doomed_ground_of m₂ _
      ((chance_fst _).trans_le (second tf htf)) (by simpa using c₂) fun d hd => rest tf d.1 _ hd, fun c₁ _ => ?_⟩
    have e8 : 0 ≤ 8 * A.ε := by positivity
    have joint := chance_fst_or_snd_le _ (fun tf => {d : (Fin 8 → Fin A.draws → Word) × (Fin B.draws → Word) |
      d.1 ∈ {ρ | ∑ i ∈ range (2 ^ 8), eqZ 8 (point (A.draw ∘ ρ)) i * f tf i = 0}}) first e8
      fun tf htf => (chance_fst {ρ : Fin 8 → Fin A.draws → Word |
        ∑ i ∈ range (2 ^ 8), eqZ 8 (point (A.draw ∘ ρ)) i * f tf i = 0}).trans_le ((second tf htf).trans_eq (by norm_num))
    exact doomed_ground_of m₁ _ joint (by linarith) fun d hd =>
      rest d.1 d.2.1 _ fun e => hd (.inr e)
  · obtain ⟨Φ, Φ0, Φd, hΦ⟩ := start_gap B S z hB hS.2.2 hbad
    have roots := (chance_roots_mass B.draw hB.2.2.2.2 Φ Φ0).trans
      (mul_le_mul_of_nonneg_right (show (Φ.natDegree : ℚ) ≤ 4095 by exact_mod_cast Φd) b0)
    have rest (t r : ℕ → F) (w) (h : Φ.eval (B.draw w) ≠ 0) :=
      rounds_right (A := A) (z := z) hB hS hg l₂ t r (B.draw w) fun e => h (by rw [hΦ, e, sub_self])
    have two {C : Type} [Fintype C] : chance {d : C × (Fin B.draws → Word) | d.2 ∈ {w | Φ.eval (B.draw w) = 0}} ≤ 4095 * B.ε :=
      chance_snd_le (fun _ => _) (by positivity) fun _ => roots
    refine ⟨fun c₁ _ c₃ => doomed_ground_of m₁ ∅ (chance_empty.trans_le (by positivity : (0 : ℚ) ≤ 10 * A.ε)) c₁
      fun tf _ => doomed_ground_of m₂ _ two c₃ fun d hd => rest _ _ _ hd, fun _ c₃ => ?_⟩
    exact doomed_ground_of m₁ _ (chance_snd_le (fun _ => _) (by positivity) fun _ => two) c₃ fun d hd => rest _ _ _ hd

/-! ## The steps -/

theorem follows_drawn {T C : Type} [Fintype C] [Nonempty C] {k : C → Prot T} {ss : List Step} {d : Decode C}
    (hd : d.Uniform) (h : ∀ c, Follows (k c) ss) : Follows (drawn g C k) (drawnStep g d :: ss) := by
  cases g with
  | none => exact follows_draw hd h
  | some a => exact follows_ground (pair_uniform word_uniform hd) h
theorem words_onto (n : ℕ) : Function.Surjective ((Decode.pi n Decode.word).pair (Decode.pi n Decode.word)).run :=
  pair_onto (Keeps.surjective (pi_uniform n word_uniform)) (Keeps.surjective (pi_uniform n word_uniform))

section
variable {F G : Type} [CommRing F] [CommRing G] [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G] (A : Ext F) (B : Ext G)
theorem follows_both (g step) : ∀ (ks : List ℕ) st {n}, ks.length = n → Follows (bothRounds A B g step ks st)
    ((List.range n).flatMap fun _ => [.msg (((Decode.pi A.reads Decode.word).pair (Decode.pi A.reads Decode.word)).pair
      ((Decode.pi B.reads Decode.word).pair (Decode.pi B.reads Decode.word))),
      drawnStep g ((Decode.pi A.draws Decode.word).pair (Decode.pi B.draws Decode.word))])
  | [], _, _, rfl => rfl
  | _ :: ks, _, _, rfl => by
    rw [List.length_cons, flatMap_const_succ]
    exact follows_send (pair_onto (words_onto _) (words_onto _)) fun _ => follows_drawn
      (pair_uniform (pi_uniform _ word_uniform) (pi_uniform _ word_uniform)) fun _ => follows_both g step ks _ rfl
theorem follows_digits : ∀ (ks : List ℕ) st {n}, ks.length = n → Follows (digitRounds B ks st) ((List.range n).flatMap
    fun _ => [.msg ((Decode.pi B.reads Decode.word).pair (Decode.pi B.reads Decode.word)), .draw (Decode.pi B.draws Decode.word)])
  | [], _, _, rfl => rfl
  | _ :: ks, _, _, rfl => by
    rw [List.length_cons, flatMap_const_succ]
    exact follows_send (words_onto _) fun _ => follows_draw (pi_uniform _ word_uniform) fun _ => follows_digits ks _ rfl
theorem follows_rounds (S : Digested) (g t r ρ) : Follows (S.rounds A B g t r ρ) (S.roundSteps A B g) := by
  rw [Digested.roundSteps, List.range_add, List.flatMap_append, List.flatMap_map, List.append_assoc, List.append_assoc]
  exact follows_bind (fun _ => follows_bind (fun _ => follows_bind (fun _ => follows_send
    (Keeps.surjective (pi_uniform _ (pi_uniform _ word_uniform))) fun _ => follows_check (follows_check (follows_ret _)))
    (follows_digits B _ _ (by simp))) (follows_both A B g _ _ _ (by simp))) (follows_both A B g _ _ _ (by simp))
theorem follows_ringTwo (S : Digested) (g₁ g₂ g) : Follows (S.ringTwo A B g₁ g₂ g)
    (tested [.draw (Decode.pi S.n (Decode.pi A.draws Decode.word)),
      .draw ((Decode.pi 8 (Decode.pi A.draws Decode.word)).pair (Decode.pi B.draws Decode.word))] ++ S.roundSteps A B g) :=
  have w (n) := pi_uniform n word_uniform
  follows_ground (pair_uniform word_uniform (pi_uniform _ (w _))) fun _ => follows_ground
    (pair_uniform word_uniform (pair_uniform (pi_uniform _ (w _)) (w _))) fun _ => follows_rounds A B S g _ _ _
theorem follows_ringOne (S : Digested) (g₁ g) : Follows (S.ringOne A B g₁ g)
    (tested [.draw ((Decode.pi S.n (Decode.pi A.draws Decode.word)).pair
      ((Decode.pi 8 (Decode.pi A.draws Decode.word)).pair (Decode.pi B.draws Decode.word)))] ++ S.roundSteps A B g) :=
  have w (n) := pi_uniform n word_uniform
  follows_ground (pair_uniform word_uniform (pair_uniform (pi_uniform _ (w _)) (pair_uniform (pi_uniform _ (w _)) (w _))))
    fun _ => follows_rounds A B S g _ _ _
end

end Aggregate.Flat.DigestRing

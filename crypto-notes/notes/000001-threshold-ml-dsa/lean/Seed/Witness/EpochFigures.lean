import Seed.Proof.EpochReal
/-! # What the epoch's bounds come to

The bounds of Seed.epoch_real and Seed.epoch_printed are advantages of written-out reductions plus numbers. This file
parts the two. At up to 128 parties, 512 keyed views, 2^39 processes that do not restart, 2^64 calls and 2^43 rounds,
with the sizes of the specification and FIPS 203's failure rate, the numbers sum to at most 2^-125 for the message and
for roots, and 2^-124 for seeds. The advantages keep the chances that two keys meet and that two signed posts share a
digest, which have no figure here. -/
noncomputable section
namespace Seed.Witness.EpochFigures
open Classical Finset Common Seed.Keys Seed.EpochReal Seed.EpochReal.World
variable {w : Seed.EpochReal.World} (c : Phase.Real.Code w.keys.keys w.Dg) (𝒜 : w.Adversary)

/-- The phase's advantages: forgery and shared digests under each phase key, and IND-CCA for each link. -/
def keysAdv (seeds : Bool) : ℝ :=
  ∑ π, (w.core.euf (Sig.onDigests w.digest (toEuf seeds π 𝒜)) + w.core.clash w.digest (toEuf seeds π 𝒜)) +
    ∑ l ∈ Phase.Real.links w.keys.keys, |w.kem.cca (KeysOpen.toCca w.kem c l (toOpen seeds 𝒜)) true -
      w.kem.cca (KeysOpen.toCca w.kem c l (toOpen seeds 𝒜)) false|
/-- The session's advantages: IND-CCA for each link, and the term for its signatures. -/
def seedAdv (real own : Bool) : ℝ :=
  ∑ l ∈ Session.Real.links w.seed, |w.kem.cca (Session.Real.toCca real w.kem l (toKem c own 𝒜)) true -
      w.kem.cca (Session.Real.toCca real w.kem l (toKem c own 𝒜)) false| +
    (∑ ψ, Session.Real.hforge (schemes (phaseKeys ψ)) w.hash real w.kem
      (Session.Real.toSigned (toSession c ψ own 𝒜))) / Fintype.card (w.Pr → w.Ss)
/-- The advantages against the view's key: IND-CCA twice, G and PRF. -/
def keyAdv : ℝ := let ℬ := toKey c 𝒜; let m := w.keys.kem
  |Timelock.cca m (Timelock.toCca m ℬ) true - Timelock.cca m (Timelock.toCca m ℬ) false| +
    |Timelock.cca m (Timelock.toFind m ℬ) true - Timelock.cca m (Timelock.toFind m ℬ) false| +
    Timelock.advG m ℬ + Timelock.advPrf m ℬ
def hopAdv (seeds : Bool) : ℝ := keysAdv c 𝒜 seeds + 3 * seedAdv c 𝒜 true (!seeds) + seedAdv c 𝒜 false (!seeds)

variable (w) in
/-- The sizes: keys, coins and seeds of 32 bytes, key seeds and long-term secrets of 64, digests of 48, heads of 21
values, checks of 36 rows, and 0.575 / 2^174 for FIPS 203's failure rate of 2^-174.8. A process that does not restart
has at most 2N links, and the phase has fewer than (f + 1) N^2. -/
structure Sizes (N B B' : ℕ) (η η' γ : ℝ) (k : Tally) : Prop where
  parties : N ≤ 128 ∧ Fintype.card w.R ≤ 512 ∧ Fintype.card w.Pr ≤ 2 ^ 39 ∧ Fintype.card w.P ≤ 2 ^ 20
  links : #(Session.Real.links w.seed) ≤ 2 ^ 47 ∧ #(Phase.Real.links w.keys.keys) ≤ 2 ^ 20
  short : Fintype.card w.K = 2 ^ 256 ∧ Fintype.card w.Cn = 2 ^ 256 ∧ Fintype.card w.Bs = 2 ^ 256 ∧
    Fintype.card w.Gs = 2 ^ 256
  long : Fintype.card w.Sd = 2 ^ 512 ∧ Fintype.card w.Lg = 2 ^ 512 ∧ Fintype.card w.Dg = 2 ^ 384 ∧ w.p.a = 21
  check : B ≤ 2 ^ 129 ∧ B' ≤ 2 ^ 129 ∧ 0 ≤ η ∧ η ≤ 1 / 3329 ^ 36 ∧ 0 ≤ η' ∧ η' ≤ 1 / 3329 ^ 36
  kem : 0 ≤ γ ∧ γ ≤ 1 / 2 ^ 249 ∧ w.kem.fails ≤ 0.575 / 2 ^ 174 ∧ Timelock.fails w.keys.kem ≤ 0.575 / 2 ^ 174 ∧
    Timelock.failsStock w.keys.kem ≤ 0.575 / 2 ^ 174
  calls : k.q ≤ 2 ^ 64 ∧ k.n ≤ 2 ^ 64 ∧ k.l ≤ 2 ^ 64 ∧ k.m ≤ 2 ^ 64 ∧ k.l' ≤ 2 ^ 64 ∧ k.h ≤ 2 ^ 64 ∧ k.v ≤ 2 ^ 64
  rounds : k.a ≤ 2 ^ 43 ∧ k.a' ≤ 2 ^ 43

variable {N B B' : ℕ} {η η' γ : ℝ} {k : Tally} (h : Sizes w N B B' η η' γ k)
theorem cast_le {a : ℕ} (b : ℕ) (e : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast e
theorem fails_nonneg : 0 ≤ w.kem.fails := by unfold Kem.fails Seed.share; positivity
include h
theorem keys_le (s : Bool) : keysTerm c N k.q γ 𝒜 k.a' s ≤ keysAdv c 𝒜 s + 1 / 2 ^ 153 := by
  have hN := cast_le _ h.parties.1; have hq := cast_le _ h.calls.1; have ha := cast_le _ h.rounds.2
  have hl := cast_le _ h.links.2; have h0 := fails_nonneg (w := w); obtain ⟨g0, g1, g2, -⟩ := h.kem
  simp only [keysTerm, keysAdv, KeysOpen.added, Phase.Real.collide, sum_add_distrib, sum_const, nsmul_eq_mul,
    h.short.1, h.short.2.2.1, h.long.2.2.1]
  push_cast at *
  have : (((N : ℝ) + 1) ^ 2 * (2 * ((3 * N + 1) * k.q) + 26 * k.a') + 2) ^ 2 / 2 ^ 384 +
      #(Phase.Real.links w.keys.keys) * w.kem.fails + #(Phase.Real.links w.keys.keys) *
        (2 * (2 * ((3 * N + 1) * k.q) + 2 * (N + 1) ^ 2 * k.a') / 2 ^ 256) + 4 * ((3 * N + 1) * k.q) / 2 ^ 256 +
      2 * ((3 * N + 1) * k.q) * γ ≤ (((128 : ℝ) + 1) ^ 2 * (2 * ((3 * 128 + 1) * 2 ^ 64) + 26 * 2 ^ 43) + 2) ^ 2 / 2 ^ 384 +
      2 ^ 20 * (0.575 / 2 ^ 174) + 2 ^ 20 *
        (2 * (2 * ((3 * 128 + 1) * 2 ^ 64) + 2 * (128 + 1) ^ 2 * 2 ^ 43) / 2 ^ 256) +
      4 * ((3 * 128 + 1) * 2 ^ 64) / 2 ^ 256 + 2 * ((3 * 128 + 1) * 2 ^ 64) * (1 / 2 ^ 249) := by
    gcongr <;> norm_num at * <;> assumption
  have e : (((128 : ℝ) + 1) ^ 2 * (2 * ((3 * 128 + 1) * 2 ^ 64) + 26 * 2 ^ 43) + 2) ^ 2 / 2 ^ 384 +
      2 ^ 20 * (0.575 / 2 ^ 174) + 2 ^ 20 *
        (2 * (2 * ((3 * 128 + 1) * 2 ^ 64) + 2 * (128 + 1) ^ 2 * 2 ^ 43) / 2 ^ 256) +
      4 * ((3 * 128 + 1) * 2 ^ 64) / 2 ^ 256 + 2 * ((3 * 128 + 1) * 2 ^ 64) * (1 / 2 ^ 249) ≤ 1 / 2 ^ 153 := by
    rw [show (2 : ℝ) ^ 384 = 2 ^ 256 * 2 ^ 128 from pow_add 2 256 128]
    norm_num
  linarith
theorem seed_le (real own : Bool) : seedTerm c N k.q γ 𝒜 1 k.a real own ≤ seedAdv c 𝒜 real own + 0.2 / 2 ^ 125 := by
  have hN := cast_le _ h.parties.1; have hq := cast_le _ h.calls.1; have ha := cast_le _ h.rounds.1
  have hR := cast_le _ h.parties.2.1; have hP := cast_le _ h.parties.2.2.1; have hP' := cast_le _ h.parties.2.2.2
  have hl := cast_le _ h.links.1; have h0 := fails_nonneg (w := w); obtain ⟨g0, g1, g2, -⟩ := h.kem
  simp only [seedTerm, seedAdv, Session.Real.added, Session.Real.collide, Session.Real.guess, sum_add_distrib,
    sum_const, nsmul_eq_mul, h.short.1, h.short.2.1, h.short.2.2.2, h.long.1, h.long.2.1, h.long.2.2.1,
    Fintype.card_sum]
  push_cast at *
  have key : ∀ t n Q T M Q' : ℝ, 0 ≤ t → 0 ≤ n → 0 ≤ Q → t ≤ T → n ≤ M → Q ≤ Q' →
      T = 6 * Q' + (128 + 2) ^ 2 * 2 ^ 43 → M = 2 ^ 39 + 2 ^ 20 → Q' = (4 * 128 + 2 * 512 + 1) * 2 ^ 64 →
      (((N : ℝ) + 2) * (6 * Q) + 9 * (N + 1) ^ 2 * k.a + 2) ^ 2 / 2 ^ 384 +
        #(Session.Real.links w.seed) * (w.kem.fails + n / 2 ^ 512 + 2 * t / 2 ^ 256 + 2 * t / 2 ^ 256) +
        Fintype.card w.P * (2 * t / 2 ^ 256) + 2 * (6 * Q) * γ + 2 * n * w.kem.fails +
        ((Q + Fintype.card w.Pr) / 2 ^ 256 + (Q + Fintype.card w.P) * Fintype.card w.P / 2 ^ 512) ≤
      0.2 / 2 ^ 125 := fun t n Q T M Q' t0 n0 Q0 t1 n1 Q1 eT eM eQ => by
    have T0 := t0.trans t1; have M0 := n0.trans n1; have Q2 := Q0.trans Q1
    refine le_trans (b := (((128 : ℝ) + 2) * (6 * Q') + 9 * (128 + 1) ^ 2 * 2 ^ 43 + 2) ^ 2 / 2 ^ 384 +
        2 ^ 47 * (0.575 / 2 ^ 174 + M / 2 ^ 512 + 2 * T / 2 ^ 256 + 2 * T / 2 ^ 256) +
        2 ^ 20 * (2 * T / 2 ^ 256) + 2 * (6 * Q') * (1 / 2 ^ 249) + 2 * M * (0.575 / 2 ^ 174) +
        ((Q' + 2 ^ 39) / 2 ^ 256 + (Q' + 2 ^ 20) * 2 ^ 20 / 2 ^ 512)) ?_ ?_
    · gcongr <;> norm_num at * <;> assumption
    · rw [eT, eM, eQ, show (2 : ℝ) ^ 384 = 2 ^ 256 * 2 ^ 128 from pow_add 2 256 128,
        show (2 : ℝ) ^ 512 = 2 ^ 256 * 2 ^ 256 from pow_add 2 256 256]
      norm_num
  have Q1 : ((4 : ℝ) * N + 2 * Fintype.card w.R + 1) * k.q ≤ (4 * 128 + 2 * 512 + 1) * 2 ^ 64 := by
    gcongr <;> norm_num at * <;> assumption
  have := key (6 * ((4 * N + 2 * Fintype.card w.R + 1) * k.q) + (N + 2) ^ 2 * k.a)
    (Fintype.card w.Pr + Fintype.card w.P) ((4 * N + 2 * Fintype.card w.R + 1) * k.q) _ _ _ (by positivity)
    (by positivity) (by positivity) (by gcongr <;> norm_num at * <;> assumption)
    (by gcongr <;> norm_num at * <;> assumption) Q1 rfl rfl rfl
  linarith
theorem splits_le : Session.Frame.split (Pr := w.Pr) N B η k.l ≤ 1 / 2 ^ 200 ∧
    Phase.Game.split N B' η' k.l' k.a' ≤ 1 / 2 ^ 200 := by
  have hN := cast_le _ h.parties.1; have hP := cast_le _ h.parties.2.2.1; have ha := cast_le _ h.rounds.2
  have hl := cast_le _ h.calls.2.2.1; have hl' := cast_le _ h.calls.2.2.2.2.1
  obtain ⟨b1, b2, e0, e1, e2, e3⟩ := h.check
  have b1 := cast_le _ b1; have b2 := cast_le _ b2
  push_cast at *
  constructor
  · refine le_trans (b := ((2 : ℝ) ^ 64 + 2 ^ 39 * 128) * 2 ^ 129 * (1 / 3329 ^ 36)) ?_ (by norm_num)
    unfold Session.Frame.split
    gcongr <;> norm_num at * <;> assumption
  · refine le_trans (b := ((2 : ℝ) ^ 64 + 2 * 128 * 2 ^ 43) * 2 ^ 129 * (1 / 3329 ^ 36)) ?_ (by norm_num)
    unfold Phase.Game.split
    gcongr <;> norm_num at * <;> assumption
theorem rest_le : (k.n : ℝ) / Fintype.card w.K + k.m / Fintype.card Zp ^ w.p.a ≤ 1 / 2 ^ 170 ∧
    ∀ x : ℝ, (1 / 2 ^ 261 + x + Timelock.fails w.keys.kem + Timelock.failsStock w.keys.kem +
      2 * (k.v + k.h) / 2 ^ 256) / (1 - 0.9 / 2 ^ 83) ≤ x / (1 - 0.9 / 2 ^ 83) + 1 / 2 ^ 170 := by
  have hn := cast_le _ h.calls.2.1; have hm := cast_le _ h.calls.2.2.2.1
  have hh := cast_le _ h.calls.2.2.2.2.2.1; have hv := cast_le _ h.calls.2.2.2.2.2.2
  obtain ⟨-, -, -, f1, f2⟩ := h.kem
  rw [h.short.1, h.long.2.2.2, ZMod.card]
  push_cast at *
  refine ⟨le_trans (b := (2 : ℝ) ^ 64 / 2 ^ 256 + 2 ^ 64 / 3329 ^ 21) ?_ (by norm_num), fun x => ?_⟩
  · gcongr <;> norm_num at * <;> assumption
  · have d : (0 : ℝ) < 1 - 0.9 / 2 ^ 83 := by norm_num
    have : (1 / 2 ^ 261 + Timelock.fails w.keys.kem + Timelock.failsStock w.keys.kem + 2 * (k.v + k.h) / 2 ^ 256) /
        (1 - 0.9 / 2 ^ 83) ≤ (1 : ℝ) / 2 ^ 170 := by
      refine le_trans (b := (1 / 2 ^ 261 + 0.575 / 2 ^ 174 + 0.575 / 2 ^ 174 + 2 * (2 ^ 64 + 2 ^ 64) / 2 ^ 256) /
        (1 - 0.9 / 2 ^ 83)) ?_ (by rw [show (2 : ℝ) ^ 261 = 2 ^ 256 * 2 ^ 5 from pow_add 2 256 5]; norm_num)
      gcongr <;> norm_num at * <;> assumption
    refine le_trans (le_of_eq ?_) (add_le_add_right this (x / (1 - 0.9 / 2 ^ 83)))
    ring
/-- Beside the advantages, the bounds for the message and for roots hold at most 2^-125, and that for seeds 2^-124. -/
theorem terms_small : let t := bounds c N γ 𝒜 B B' 1 η η' k
    t.message ≤ hopAdv c 𝒜 true + keyAdv c 𝒜 / (1 - 0.9 / 2 ^ 83) + 1 / 2 ^ 125 ∧
    t.seeds ≤ hopAdv c 𝒜 true + hopAdv c 𝒜 false + 1 / 2 ^ 124 ∧
    t.root ≤ 2 * keysAdv c 𝒜 true + 4 * seedAdv c 𝒜 true false + 1 / 2 ^ 125 := by
  have k1 := keys_le c 𝒜 h true; have k2 := keys_le c 𝒜 h false
  have s1 := seed_le c 𝒜 h true false; have s2 := seed_le c 𝒜 h false false
  have s3 := seed_le c 𝒜 h true true; have s4 := seed_le c 𝒜 h false true
  obtain ⟨p1, p2⟩ := splits_le h
  obtain ⟨r1, r2⟩ := rest_le h
  have r2 := r2 (keyAdv c 𝒜)
  simp only [bounds, hopAdv, keyAdv, Bool.not_true, Bool.not_false, ← add_assoc] at *
  refine ⟨?_, ?_, ?_⟩ <;> norm_num at * <;> linarith
/-- So under the premises of Seed.epoch_real the message and seeds stay hidden, and final roots are true, up to the
advantages and these numbers. -/
theorem epoch_figures {ε : ℝ} (ok : w.Ok N B B' 1 ε η η' γ) (t : Tallied some 𝒜 k) :
    |play true 𝒜 (fun b e _ => b = e.2.2.1) - 1 / 2| ≤
      hopAdv c 𝒜 true + keyAdv c 𝒜 / (1 - 0.9 / 2 ^ 83) + 1 / 2 ^ 125 ∧
    |play true 𝒜 (fun b _ _ => b) - play false 𝒜 fun b _ _ => b| ≤
      hopAdv c 𝒜 true + hopAdv c 𝒜 false + 1 / 2 ^ 124 ∧
    play true 𝒜 (fun _ e σ => KeysOpen.FalseKeys w.kem e.1 σ.2) ≤
      2 * keysAdv c 𝒜 true + 4 * seedAdv c 𝒜 true false + 1 / 2 ^ 125 :=
  let a := (w.claim N B B' 1 ε η η' γ c ok 𝒜 k t).2; let b := terms_small c 𝒜 h
  ⟨a.1.trans b.1, a.2.1.trans b.2.1, a.2.2.trans b.2.2⟩
omit h
/-- The counts of sets that the checks pay meet Sizes at up to 128 parties, for each f. -/
theorem sets_small {N : ℕ} (h : N ≤ 128) (f : ℕ) :
    max (N.choose (f + 2)) ((N + 1).choose (2 * f + 2)) ≤ 2 ^ 129 :=
  max_le ((Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right two_pos (by omega)))
    ((Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right two_pos (by omega)))
end Seed.Witness.EpochFigures

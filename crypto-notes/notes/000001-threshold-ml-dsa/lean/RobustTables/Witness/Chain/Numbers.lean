import RobustTables.Witness.Chain.Ledger
import RobustTables.Witness.Batches.Numbers
import RobustTables.Proof.Chain.Numbers

/-! # The two cases for nonces, and the terms of the joined bounds in numbers -/
noncomputable section
namespace RobustTables.Chain.Witness
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinCores (bits)
open RobustTools (Extra Committing)
open Firm Firm.Course Batch Batch.Numbers
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {X : Batch.Rules F C C'}
set_option exponentiation.threshold 1100

/-- Each set of enough preparers has an accepted request with all nonces, kits and coins. -/
theorem Takes.full {κ : ℕ} (t : Takes κ E X) (pos : 0 < F.most) {S : Finset p.Party} (hT : p.T ≤ #S) (hS : 2 * p.f + κ ≤ #S) :
    ∃ s o, X.request s = some o ∧ o.crew = S ∧ o.nonces = F.most ∧ o.kits = F.most ∧ o.coins = F.most :=
  let o : Request F := ⟨⟨F.most, F.most, F.most, fun _ => Classical.arbitrary _⟩, S⟩
  let ⟨s, h⟩ := (t.requests o).2 ⟨⟨⟨le_rfl, le_rfl, le_rfl⟩, hT, .inl pos⟩, .inr hS⟩
  ⟨s, o, h, rfl, rfl, rfl, rfl⟩
/-- What both cases meet, with nonces on `κ` slots among the sets of preparers that meet `makes`. -/
def Case (x : ℕ × ℕ) (κ : ℕ) (makes : ∀ p : Profile, Finset p.Party → Prop) : Prop :=
  ∃ (p : Profile) (d : MoulinTables.Chains) (F : Frame p) (Y : Yard F) (R : Y.firm.Course) (_ : Fintype F.R.Slot) (_ : Fintype F.R.R₁),
    (p.N, p.f) = x ∧ ChainsFit d ∧ p.dev = devs 17 d ∧ F.most = 128 ∧ #((range F.most).image F.nonceSlot) = κ ∧
    (∀ C : Finset p.Party, #C ≤ p.f → ∃ C' : Sets p.Party p.f, C ⊆ C'.1) ∧ ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), C ⊆ C'.1 →
      ∃ (E : Extra (F.setting C C')) (X : Batch.Rules F C C'), Tied E R X (bits 256) ∧ (∀ S, makes p S ↔ ∃ s o, X.request s = some o ∧ o.crew = S ∧ o.nonces = F.most) ∧
        ∀ a b, a ≤ 2 ^ 120 → F.most * b ≤ 2 ^ 120 →
          let y := (2 ^ 128 : ℕ) * bits 256 + error X E (2 ^ 128) (2 ^ 120) + R.price C (2 ^ 128 + (p.N + 1) * a) (2 * 2 ^ 120 + 3 * F.most * b); bits 123 < y ∧ y ≤ bits 121
theorem case_of {x : ℕ × ℕ × ℕ × ℕ × ℕ} (hx : x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)]) {κ : ℕ} (low : 1 ≤ κ) (top : κ ≤ x.2.1 + 1) {makes : ∀ p : Profile, Finset p.Party → Prop}
    (iff : ∀ (p : Profile) S, p.N = 3 * p.f + 1 → p.f = x.2.1 → (makes p S ↔ 2 * p.f + κ ≤ #S)) : Case (x.1, x.2.1) κ makes := by
  obtain ⟨p, d, F, Y, R, i, k, e, m⟩ := chain_met x hx κ low top
  have hN : p.N ≤ 25 := by
    subst e
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx; omega
  refine ⟨p, d, F, Y, R, i, k, e ▸ rfl, m.chains.1, m.chains.2, m.sized.most, m.slots.1, m.sets, fun C C' sub => ?_⟩
  obtain ⟨_, all⟩ := m.tied
  obtain ⟨E, X, -, t, tied⟩ := all C C' sub
  refine ⟨E, X, tied, fun S => (iff p S m.ok.holders.1 (e ▸ rfl)).trans ⟨fun h => ?_, ?_⟩, fun a b ha hb => ⟨?_, ?_⟩⟩
  · obtain ⟨s, o, h⟩ := t.full tied.most (m.ok.holders.2.1.trans_le (by omega)) h
    exact ⟨s, o, h.1, h.2.1, h.2.2.1⟩
  · rintro ⟨s, o, h, rfl, n⟩
    exact (((t.requests o).1 ⟨s, h⟩).2.resolve_left (n ▸ tied.most.ne'))
  · have low := Batch.Witness.error_above (X := X) tied.joined.fields.1
      ((SeedEngine.Witness.residues_of_onto (.id F.R.K) Function.surjective_id).trans (Nat.card_eq_fintype_card.trans m.sized.fields.1)) m.sized.fields.2.1 m.sized.fields.2.2.2 (2 ^ 120)
    have one : 0 ≤ (2 ^ 128 : ℕ) * bits 256 := by rw [Batch.Numbers.b 256]; positivity
    have two (h m) : 0 ≤ R.price C h m := by unfold price; positivity
    exact low.trans_le ((le_add_of_nonneg_left one).trans (le_add_of_nonneg_right (two _ _)))
  · exact chainNumbers p F Y C C' E R X (fun _ => []) 0 _ tied _ _ _ b a hN m.sized.hash.1 t.sizes.1.ge t.sizes.2.1.ge t.sizes.2.2.ge
      (fun c => t.sizes.2.2.ge.trans (tied.joined.fields.2 c)) m.least.1.ge m.digests.ge le_rfl le_rfl le_rfl ha hb
/-- **Nonces in one slot.** Among 4 holders beside 1 and among 25 beside 8, the premises on batches and the run are met, and each set of `2f + 1` or more preparers has an accepted request
with 128 nonces. At `2^128` calls of each kind of oracle beside `H₊` and `2^120` other moves (calls of `H₊` among them), leaves, batches and the run add between `2^-123` and `2^-121`. -/
theorem tied_any_crew : ∀ x ∈ [(4, 1), (25, 8)], Case x 1 fun p S => 2 * p.f + 1 ≤ #S := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨case_of (.head _) le_rfl (by decide) fun _ _ _ _ => .rfl, case_of (.tail _ (.head _)) le_rfl (by decide) fun _ _ _ _ => .rfl⟩
/-- **Nonces on `f + 1` slots.** The same holds with nonces on all slots, where all holders prepare each batch that has nonces. -/
theorem tied_all_slots : ∀ x ∈ [(4, 1), (25, 8)], Case x (x.2 + 1) fun _ S => S = univ := by
  have whole (p : Profile) (S : Finset p.Party) {f} (h : p.N = 3 * p.f + 1) (e : p.f = f) : S = univ ↔ 2 * p.f + (f + 1) ≤ #S := by
    have all : Fintype.card p.Party = 3 * p.f + 1 := (Fintype.card_fin _).trans h
    have := card_le_univ S
    exact ⟨fun z => by rw [z, card_univ]; omega, fun z => eq_univ_of_card _ (by omega)⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨case_of (.head _) (by decide) le_rfl fun p S => whole p S, case_of (.tail _ (.head _)) (by decide) le_rfl fun p S => whole p S⟩

/-! ## With accounts, signatures and pair keys too, at a cap of 33 batches -/
theorem error_wide (hN : p.N ≤ 25) (hD : 2 ^ 512 ≤ Fintype.card F.Dg) (hS : 2 ^ 256 ≤ Fintype.card E.Salt) (hZ : 2 ^ 256 ≤ Fintype.card E.Seed)
    (hk : 2 ^ 256 ≤ E.least) (hr : ∀ c, 2 ^ 256 ≤ residues ((F.setting C C').ring c).Λ) {h m : ℕ} (hh : h ≤ 2 ^ 128) (hm : m ≤ 36 * 2 ^ 120) :
    error X E h m ≤ 88 / 2 ^ 128 := by
  have N : (p.N : ℝ) ≤ 25 := by exact_mod_cast hN
  have D : (2 : ℝ) ^ 512 ≤ Fintype.card F.Dg := by exact_mod_cast hD
  have S : (2 : ℝ) ^ 256 ≤ Fintype.card E.Salt := by exact_mod_cast hS
  have Z : (2 : ℝ) ^ 256 ≤ Fintype.card E.Seed := by exact_mod_cast hZ
  have k : (2 : ℝ) ^ 256 ≤ E.least := by exact_mod_cast hk
  have K : (2 : ℝ) ^ 256 ≤ residues F.R.K := by exact_mod_cast hr .two
  have L : (2 : ℝ) ^ 256 ≤ residues F.words.check.Λ := by exact_mod_cast hr (.more false)
  have L' : (2 : ℝ) ^ 256 ≤ residues F.small.check.Λ := by exact_mod_cast hr (.more true)
  have x : (h : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hh
  have y : (m : ℝ) ≤ 36 * 2 ^ 120 := by exact_mod_cast hm
  rw [error_eq X E (Nat.one_le_two_pow.trans hk)]
  generalize hM : (36 * 2 ^ 120 : ℝ) = M at y
  calc _ ≤ (3 : ℝ) * ((25 + 3) * (2 ^ 128 + 6 * M) + M) ^ 2 / 2 ^ 512 + (2 ^ 128 + 6 * M) * (14 * (1 / 2 ^ 256 + 1 / 2 ^ 256 + 1 / 2 ^ 256)) +
        (M / 2 ^ 256 + (2 ^ 128 + 25 * M) / 2 ^ 256 + (2 ^ 128 + 25 * M + 2 * M + (25 + 1) * (2 ^ 128 + M) + M) ^ 2 / 2 ^ 512 +
          (2 ^ 128 + 25 * M) * (1 / 2 ^ 256 + 1 / 2 ^ 512)) := by
        have : 0 ≤ M := hM ▸ by positivity
        gcongr
    _ ≤ _ := by rw [← hM]; norm_num
theorem price_wide {X : Firm p} (R : X.Course) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (hN : p.N ≤ 25)
    (hl : 2 ^ 256 ≤ R.least) (hd : 2 ^ 512 ≤ Fintype.card R.Dg) {h m : ℕ} (hh : h ≤ 283 * 2 ^ 120) (hm : m ≤ 12747 * 2 ^ 120) : R.price C h m ≤ 2010 / 2 ^ 128 := by
  have l : (2 : ℝ) ^ 256 ≤ R.least := by exact_mod_cast hl
  have d : (2 : ℝ) ^ 512 ≤ Fintype.card R.Dg := by exact_mod_cast hd
  have x : (h : ℝ) ≤ 283 * 2 ^ 120 := by exact_mod_cast hh
  have y : (m : ℝ) ≤ 12747 * 2 ^ 120 := by exact_mod_cast hm
  have n : Fintype.card p.Party ≤ 25 := by simpa using hN
  have s : Fintype.card Salt = 2 ^ 256 := Batch.Witness.card_salt
  have b : (R.tallying C).commits.bound ⟨h, h, m, m, m⟩ ≤ .ofReal (1296 / 2 ^ 128) := by
    have t : (R.tallying C).commits.tries ⟨h, h, m, m, m⟩ ≤ 283 * 2 ^ 120 + 25 * (12747 * 2 ^ 120) := by
      unfold Committing.tries; dsimp only; gcongr
    have a : (R.tallying C).commits.all ⟨h, h, m, m, m⟩ ≤ 2 ^ 140 := by
      unfold Committing.all; dsimp only
      calc _ ≤ (283 * 2 ^ 120 + 25 * (12747 * 2 ^ 120)) + 12747 * 2 ^ 120 + (25 + 1) * (283 * 2 ^ 120 + 12747 * 2 ^ 120) + 12747 * 2 ^ 120 := by gcongr
        _ ≤ _ := by norm_num
    unfold Committing.bound
    calc _ ≤ ((12747 * 2 ^ 120 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) + (283 * 2 ^ 120 + 25 * (12747 * 2 ^ 120) : ℕ) / (2 ^ 256 : ℕ) +
          ((2 ^ 140 : ℕ) : ℝ≥0∞) ^ 2 / (2 ^ 512 : ℕ) := by
          refine add_le_add (add_le_add (ENNReal.div_le_div (Nat.cast_le.2 hm) (Nat.cast_le.2 hl)) (ENNReal.div_le_div (Nat.cast_le.2 t) (Nat.cast_le.2 s.ge)))
            (ENNReal.div_le_div (pow_le_pow_left' (Nat.cast_le.2 a) 2) (Nat.cast_le.2 hd))
      _ ≤ _ := by
          rw [← Nat.cast_pow, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (2 ^ 256), ← ENNReal.ofReal_natCast (_ + _),
            ← ENNReal.ofReal_natCast (_ ^ 2), ← ENNReal.ofReal_natCast (2 ^ 512), ← ENNReal.ofReal_div_of_pos (by positivity),
            ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by norm_num)
  rw [price]
  calc _ ≤ (283 * 2 ^ 120 + 12747 * 2 ^ 120 : ℝ) * (14 / 2 ^ 256) + 3 * (283 * 2 ^ 120 + 12747 * 2 ^ 120) ^ 2 / 2 ^ 512 + 1296 / 2 ^ 128 := by
        have z := add_le_add x y
        have z0 : (0 : ℝ) ≤ h + m := add_nonneg (Nat.cast_nonneg h) (Nat.cast_nonneg m)
        clear hl hd hh hm n s hN
        refine add_le_add (add_le_add (mul_le_mul z ?_ (div_nonneg (by norm_num) (Nat.cast_nonneg _)) (z0.trans z)) ?_)
          (ENNReal.toReal_le_of_le_ofReal (by positivity) b)
        · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) l
        · exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z0 z 2) (by norm_num)) (by positivity) d
    _ ≤ _ := by norm_num
/-- **The terms of `OnWhole` in numbers,** at a cap of 33 batches and one dispute for a summary. Take at most 25 holders, batches of at most 128, digests of 64 bytes, salts and strings of 32,
residue fields of `2^256` elements or more, `2^128` calls of `H`, `2^128` of the hashes of batches, `2^128` of the other oracles beside `H₊` together, `2^120`
other moves in all (calls of `H₊` among them) and `most · b ≤ 2^120`. All terms beside signatures, the floor and the
last term are under `2^-116` together. Up to `2^65` attempts the floor with its factor is under `2^-93`, and the forger calls the hash at most `2^149` times. -/
theorem whole_numbers [Fintype F.R.Slot] [Fintype F.R.R₁] (J : Y.firm.Joint) (hN : p.N ≤ 25) (most : F.most ≤ 128) (one : J.Y.most ≤ 1) (hD : 2 ^ 512 ≤ Fintype.card F.Dg)
    (hS : 2 ^ 256 ≤ Fintype.card E.Salt) (hZ : 2 ^ 256 ≤ Fintype.card E.Seed) (hk : 2 ^ 256 ≤ E.least) (hr : ∀ c, 2 ^ 256 ≤ residues ((F.setting C C').ring c).Λ)
    (hl : 2 ^ 256 ≤ J.R.least) (hd : 2 ^ 512 ≤ Fintype.card J.R.Dg) (hg : 2 ^ 512 ≤ Fintype.card J.Y.Dg) (hs : 2 ^ 512 ≤ Fintype.card J.Y.Sm) {N h h' h'' m b' a g : ℕ}
    (hQ : N ≤ 2 ^ 65) (hh : h ≤ 2 ^ 128) (hh' : h' ≤ 2 ^ 128) (hh'' : h'' ≤ 2 ^ 128) (hm : m ≤ 2 ^ 120) (ha : a ≤ 2 ^ 120) (hg' : g ≤ 2 ^ 120) (hb : F.most * b' ≤ 2 ^ 120) :
    let m₁ := (J.Y.most + 2) * m + 33 * g; let n' := h' + m + (p.N + 1) * a; let n := 2 * m₁ + 3 * F.most * (b' + 33 * g)
    h' * bits 256 + (h' + m) ^ 2 / Fintype.card J.Y.Dg + (h' + m) ^ 2 / Fintype.card J.Y.Sm + (h' + m : ℕ) * bits 256 + error X E h'' m₁ + J.R.price C n' n +
      factors p.N * ((3 * n' + 34 * n) * bits 256) < bits 116 ∧ factors p.N * floor N (h + 1088 * n) (66 * n) < bits 93 ∧ h + 36992 * n ≤ 2 ^ 149 := by
  intro m₁ n' n
  have f := Batch.Witness.factors_le hN
  have c₁ : m₁ ≤ 36 * 2 ^ 120 := by have := Nat.mul_le_mul (show J.Y.most + 2 ≤ 3 by omega) hm; omega
  have c₂ : n' ≤ 283 * 2 ^ 120 := by have := Nat.mul_le_mul (show p.N + 1 ≤ 26 by omega) ha; omega
  have c₃ : n ≤ 12747 * 2 ^ 120 := by
    have := Nat.mul_le_mul most hg'
    rw [show n = 2 * m₁ + 3 * (F.most * b') + 99 * (F.most * g) by simp only [n]; ring]; omega
  have e := error_wide (X := X) hN hD hS hZ hk hr hh'' c₁
  have r := price_wide J.R C hN hl hd c₂ c₃
  have x : (n' : ℝ) ≤ 283 * 2 ^ 120 := by exact_mod_cast c₂
  have y : (n : ℝ) ≤ 12747 * 2 ^ 120 := by exact_mod_cast c₃
  have z : (h' : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hh'
  have w : (m : ℝ) ≤ 2 ^ 120 := by exact_mod_cast hm
  have u : (h : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hh
  have v : (N : ℝ) ≤ 2 ^ 65 := by exact_mod_cast hQ
  have dg : (2 : ℝ) ^ 512 ≤ Fintype.card J.Y.Dg := by exact_mod_cast hg
  have sm : (2 : ℝ) ^ 512 ≤ Fintype.card J.Y.Sm := by exact_mod_cast hs
  refine ⟨?_, ?_, by omega⟩
  · rw [b 256, b 116, Nat.cast_add]
    calc _ ≤ (2 : ℝ) ^ 128 * (1 / 2 ^ 256) + (2 ^ 128 + 2 ^ 120) ^ 2 / 2 ^ 512 + (2 ^ 128 + 2 ^ 120) ^ 2 / 2 ^ 512 + (2 ^ 128 + 2 ^ 120) * (1 / 2 ^ 256) + 88 / 2 ^ 128 + 2010 / 2 ^ 128 +
          1.002 * ((3 * (283 * 2 ^ 120) + 34 * (12747 * 2 ^ 120)) * (1 / 2 ^ 256)) := by gcongr
      _ < _ := by norm_num
  · have far : bits Row.three.farBits = 1 / 2 ^ 160 := by
      simp only [Row.farBits]; exact b 160
    simp only [MoulinTables.floor, Row.floor, far, b 217, b 299, b 333, b 490, b 93]
    push_cast
    calc _ ≤ (1.002 : ℝ) * (1 / 2 ^ 217 + 1 / 2 ^ 299 + (66 * (12747 * 2 ^ 120) + 1) * (1 / 2 ^ 333) +
          (2 ^ 128 + 1088 * (12747 * 2 ^ 120) + 2 ^ 18 * (66 * (12747 * 2 ^ 120) + 1)) * (66 * (12747 * 2 ^ 120) + 1) * (1 / 2 ^ 490) + 2 * 2 ^ 65 * (1 / 2 ^ 160)) := by gcongr
      _ < _ := by norm_num
/-- **The rows meet these sizes.** On the run of the row and with digests of accounts of 64 bytes, the premises of `OnWhole` on the setting hold together with
the first bound, at `2^128` calls of each kind of oracle beside `H₊`,
`2^120` other moves in all (calls of `H₊` among them) and `2^113` reads of `υ_U`, starts or takings of results. -/
theorem whole_numbers_met : ∀ x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)], ∀ κ, 1 ≤ κ → κ ≤ x.2.1 + 1 →
    ∃ (p : Profile) (d : MoulinTables.Chains) (F : Frame p) (Y : Yard F) (R : Y.firm.Course) (_ : Fintype F.R.Slot) (_ : Fintype F.R.R₁),
      (p.N, p.f, p.T₁, p.T₂, Y.digits) = x ∧ ChainMet p d F Y R κ ∧ ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), C ⊆ C'.1 → ∀ Γ : Adaptive.Records.Scheme,
        ∃ (E : Extra (F.setting C C')) (X : Batch.Rules F C C') (J : Y.firm.Joint), Takes κ E X ∧ LedgerFits J R C Γ 64 ∧ Tied E J.R X (bits 256) ∧
          let h' : ℕ := 2 ^ 128; let m : ℕ := 2 ^ 120
          let m₁ := (J.Y.most + 2) * m + 33 * m; let n' := h' + m + (p.N + 1) * m; let n := 2 * m₁ + 3 * F.most * (2 ^ 113 + 33 * m)
          h' * bits 256 + (h' + m) ^ 2 / Fintype.card J.Y.Dg + (h' + m) ^ 2 / Fintype.card J.Y.Sm + (h' + m : ℕ) * bits 256 + error X E h' m₁ + J.R.price C n' n +
            factors p.N * ((3 * n' + 34 * n) * bits 256) < bits 116 := fun x hx κ low top => by
  obtain ⟨p, d, F, Y, R, i, k, e, m, all⟩ := whole_met x hx κ low top
  have hN : p.N ≤ 25 := by
    subst e
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx; omega
  refine ⟨p, d, F, Y, R, i, k, e, m, fun C C' sub Γ => ?_⟩
  obtain ⟨E, X, J, t, fits, tied, ok⟩ := all C C' sub Γ 64
  exact ⟨E, X, J, t, fits, tied, (whole_numbers J hN m.sized.most.le fits.most.le m.sized.hash.1.ge t.sizes.1.ge t.sizes.2.1.ge t.sizes.2.2.ge
    (fun c => t.sizes.2.2.ge.trans (tied.joined.fields.2 c)) (fits.run ▸ m.least.1.ge) (fits.run ▸ m.digests.ge) fits.digests.1.ge fits.digests.2.ge
    (N := 0) (h := 0) (Nat.zero_le _) (Nat.zero_le _) le_rfl le_rfl le_rfl le_rfl le_rfl (by rw [m.sized.most]; norm_num)).1⟩

end RobustTables.Chain.Witness

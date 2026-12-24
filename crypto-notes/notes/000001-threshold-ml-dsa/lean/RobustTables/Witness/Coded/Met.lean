import RobustTables.Proof.Coded
import RobustTables.Witness.SwornLedger
import RobustTables.Witness.Batches.Numbers

/-! # Accounts on finite data: the premises are met, and the bound in numbers

The numbers for ring elements, slots and digests lie under the size of their ring or set, and each signed text has a fixed length. Both come from counting, so no witness shows that they
are cheap to compute. No size is stated for the ring of words and the rings in it, and no bound for the numbers of signatures. The instance has no room for inputs. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical SeedEngine Firm
open MoulinCores (bits)
open Adaptive.Records (Scheme)
open RobustTables.Batch.Numbers (b)
open Coded.Sworn
set_option exponentiation.threshold 1100
namespace Coding
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}

/-- A finite type has numbers under its size. -/
theorem numbers (α : Type) [Finite α] : ∃ g : α → ℕ, Injective g ∧ ∀ x, g x < Nat.card α :=
  ⟨fun x => (Finite.equivFin α x).val, Fin.val_injective.comp (Finite.equivFin α).injective, fun _ => Fin.isLt _⟩
/-- The numbers of ring elements and slots lie under the size of their ring or set. -/
def ShortFirm (i : X.Letters) : Prop := (∀ x, i.K x < Nat.card X.R.K) ∧ (∀ x, i.L x < Nat.card X.R.L) ∧ (∀ x, i.R₁ x < Nat.card X.R.R₁) ∧
  (∀ x, i.R₂ x < Nat.card X.R.R₂) ∧ (∀ x, i.slot x < Nat.card X.R.Slot) ∧ ∀ x, i.F x < Nat.card X.F
/-- The same for the ring of words and for digests. -/
def ShortLedger (i : Y.Letters) : Prop := (∀ x, i.Λ x < Nat.card Y.Λ) ∧ (∀ x, i.Dg x < Nat.card Y.Dg) ∧ ∀ x, i.Sm x < Nat.card Y.Sm
/-- Rings that enter the ring of words one to one, and finitely many slots, have short numbers. -/
theorem firm_letters (ok : Y.Ok C) [Finite X.R.Slot] : ∃ i : X.Letters, ShortFirm i := by
  have : Finite X.R.R₁ := .of_injective _ ok.words.2.2.1
  have : Finite X.R.R₂ := .of_injective _ ok.words.2.2.2
  obtain ⟨a, ha, a'⟩ := numbers X.R.K
  obtain ⟨c, hc, c'⟩ := numbers X.R.L
  obtain ⟨d, hd, d'⟩ := numbers X.R.R₁
  obtain ⟨e, he, e'⟩ := numbers X.R.R₂
  obtain ⟨g, hg, g'⟩ := numbers X.R.Slot
  obtain ⟨k, hk, k'⟩ := numbers X.F
  exact ⟨⟨a, c, d, e, g, k, ha, hc, hd, he, hg, hk⟩, a', c', d', e', g', k'⟩
theorem ledger_letters (Y : X.Ledger) (g : ∃ g : Y.Γ.Sig → ℕ, Injective g) : ∃ i : Y.Letters, ShortLedger i := by
  obtain ⟨a, ha, a'⟩ := numbers Y.Λ
  obtain ⟨c, hc, c'⟩ := numbers Y.Dg
  obtain ⟨d, hd, d'⟩ := numbers Y.Sm
  obtain ⟨e, he⟩ := g
  exact ⟨⟨a, c, d, e, ha, hc, hd, he⟩, a', c', d'⟩
/-- Signed texts have a code of 70 bytes more than a digest. -/
theorem short_code {d} (h : Met p d X) (N : p.N ≤ 25) {n : ℕ} (cD : Fintype.card Y.Dg = 2 ^ (8 * n)) (cS : Fintype.card Y.Sm = 2 ^ (8 * n)) :
    ∃ code : X.Text Y.Dg Y.Sm → Bytes, Injective code ∧ ∀ t, (code t).length = n + 70 := by
  let e : X.Text Y.Dg Y.Sm → (p.Party × Y.Sm) ⊕ (p.Party × Y.Dg × X.Both) := fun | .summary j s => .inl (j, s) | .sketch j D ψ => .inr (j, D, ψ)
  have inj : Injective e := by rintro (_ | _) (_ | _) h <;> cases h <;> rfl
  obtain ⟨g⟩ : Nonempty (((p.Party × Y.Sm) ⊕ (p.Party × Y.Dg × X.Both)) ↪ (Fin (n + 70) → Fin 256)) := Embedding.nonempty_of_card_le (by
    have z : 25 + 25 * Fintype.card X.Both ≤ 256 ^ 70 := by
      rw [Fintype.card_prod, h.rings.fields.1, h.rings.fields.2]; decide +kernel
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod Y.Dg, Fintype.card_fin, cD, cS,
      pow_add, pow_mul, show 2 ^ 8 = 256 from rfl]
    generalize 256 ^ n = a
    generalize 256 ^ 70 = u at z ⊢
    generalize Fintype.card X.Both = y at z ⊢
    calc _ ≤ 25 * a + 25 * (a * y) := by gcongr
      _ = a * (25 + 25 * y) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ z)
  exact ⟨fun t => List.ofFn (g (e t)), fun a b h => inj (g.injective (List.ofFn_injective h)), fun t => List.length_ofFn⟩
end Coding
open Coding

/-- The data of an instance: the rings and seeds of proofs/frazil-robust.md and batches that specs/frazil-robust.md admits (`Met`), the premises of the claims
on finite data, one dispute a summary, digests of `n` bytes, a cap of 1024 rows, two
levels of 5 blocks, no input, two vectors of 32 weights, signed texts of `n + 70` bytes and numbers under the size of their ring or set. -/
structure CodedFits {p : Profile} (d : MoulinTables.Chains) {X : Firm p} (Y : X.Ledger) (C C' : Finset p.Party) (Γ : Scheme) (n : ℕ) : Prop where
  (met : Met p d X) (fine : X.Fine C C' (bits 256)) (ok : Y.Ok C) (scheme : Y.Γ = Γ) (most : Y.most = 1)
  (digests : Fintype.card Y.Dg = 2 ^ (8 * n) ∧ Fintype.card Y.Sm = 2 ^ (8 * n)) (holders : p.N ≤ 25) (words : residues Y.Λ = 2 ^ 256)
  caps : Y.cap = 1024 ∧ Y.wide = 0 ∧ Y.deep = 2 ∧ (∀ k, Y.blocks k = [5, 5]) ∧ ∀ c, Fintype.card (Y.A c) = 32 ∧ Fintype.card (Y.B c) = 32
  texts : ∀ t, (Y.code t).length = n + 70
  letters : (∃ i : X.Letters, ShortFirm i) ∧ ∃ i : Y.Letters, ShortLedger i

/-- **The premises of the claims on finite data are met** among 4 holders beside 1 and among 25 beside 8, for each scheme whose signatures have one-to-one numbers, each
length of digests and each set of at most `f` corrupt holders. -/
theorem coded_met : ∀ x ∈ [(4, 1), (25, 8)], ∃ (p : Profile) (d : MoulinTables.Chains) (X : Firm p), (p.N, p.f) = x ∧
    ∀ (Γ : Scheme) (n : ℕ) (C : Finset p.Party), (∃ g : Γ.Sig → ℕ, Injective g) → #C ≤ p.f →
      ∃ (C' : Finset p.Party) (Y : X.Ledger), CodedFits d Y C C' Γ n := by
  have all {p : Profile} {d} {X : Firm p} (h : Met p d X) (k : LedgerMet X) (N : p.N ≤ 25) (Γ : Scheme) (n : ℕ) (C : Finset p.Party)
      (g : ∃ g : Γ.Sig → ℕ, Injective g) (hC : #C ≤ p.f) : ∃ (C' : Finset p.Party) (Y : X.Ledger), CodedFits d Y C C' Γ n := by
    obtain ⟨C', Y, fine, ok, rfl, most, -, words, -, cD, cS⟩ := k Γ n 0 C hC
    have : Finite X.R.Slot := Nat.finite_of_card_ne_zero (h.rings.slots.1.trans_ne (Nat.succ_ne_zero _))
    obtain ⟨code, inj, len⟩ := short_code h N cD cS
    refine ⟨C', { Y with
        A _ := Fin 32, B _ := Fin 32, left _ := inferInstance, right _ := inferInstance, pair _ k := (.ofNat 32 (k / 32), .ofNat 32 k)
        cap := 1024, wide := 0, deep := 2, blocks _ := [5, 5], code := code }, h, fine,
      ⟨⟨fun c => ⟨(ok.fine.1 c).1, (ok.fine.1 c).2.1, fun a ha b hb e => ?_⟩, ok.fine.2⟩, ok.words, ok.residues,
        ⟨by norm_num, ?_, ok.room.2.2.1, fun k hk _ => ⟨by simp, by show k < 5 * (5 * 1); omega, le_rfl⟩⟩, inj, ok.away⟩,
      rfl, most, ⟨cD, cS⟩, N, words, ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => ⟨Fintype.card_fin _, Fintype.card_fin _⟩⟩, len, firm_letters ok, ledger_letters _ g⟩
    · have ha : a < 1024 := ha
      have hb : b < 1024 := hb
      have e₁ : a / 32 % 32 = b / 32 % 32 := congrArg (·.1.val) e
      have e₂ : a % 32 = b % 32 := congrArg (·.2.val) e
      omega
    · show Fintype.card (p.Party ⊕ Sym2 p.Party) ≤ 1024
      rw [Fintype.card_sum, Sym2.card, Fintype.card_fin]
      have : (p.N + 1).choose 2 ≤ (25 + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
      have : (25 + 1).choose 2 = 325 := by decide
      omega
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  obtain ⟨p, d, X, e, h, k⟩ := ledger_met (4, 1, 2, 3, 11) (by simp)
  obtain ⟨p', d', X', e', h', k'⟩ := ledger_met (25, 8, 12, 17, 12) (by simp)
  simp only [Prod.mk.injEq] at e e'
  exact ⟨⟨p, d, X, by rw [e.1, e.2.1], all h k (by omega)⟩, p', d', X', by rw [e'.1, e'.2.1], all h' k' (by omega)⟩

/-- **On these instances, with digests of 64 bytes, the whole bound on finite data is the terms for signatures, `2^-93` and the last term,** at up to `2^65` attempts,
`2^128` calls and `2^120` moves. The terms for signatures and the last term get no figure. -/
theorem coded_bound {p : Profile} {d} {X : Firm p} [X.Letters] {Y : X.Ledger} [Y.Letters] {C C' Γ} (fits : CodedFits d Y C C' Γ 64)
    (Q : ℕ) (hQ : Q ≤ 2 ^ 65) (a : ℝ) (A : KeyShown → Player Y C (Bytes × Sig)) (calls : ∀ w, (A w).Calls (2 ^ 128) (2 ^ 128) (2 ^ 120)) :
    let G := sworn C' Q A; let E := oraclesBy Y C (fun _ => unif Out) (MoulinTables.drawn 17 d); let n := (Y.most + 2) * 2 ^ 120
    let B := forger C C' Q (reduce C C' Q (MoulinTables.drawn 17 d) (roundings 17) fun w => unsworn C' (A w))
    (Y.Γ.beside p.N False E).Pr G ≤ ∑ j, (Y.Γ.scheme Oracle.Val).euf E (Scheme.forger G j) + bits 93 +
      1.002 * (2 ^ (0.19 + a / 256) * max (latticeTerm B (2 ^ 128 + 1088 * n) (66 * n)) (bits a)) := by
  have L := (codedLattices p X Y d C C' Q _ a A _ _ _ fits.fine fits.ok fits.met.fit fits.met.dev hQ calls).1
  intro G E n B
  have f := Batch.Witness.factors_le fits.holders
  have pos : 0 ≤ (2 : ℝ) ^ (0.19 + a / 256) * max (latticeTerm B (2 ^ 128 + 1088 * n) (66 * n)) (bits a) :=
    mul_nonneg (Real.rpow_pos_of_pos two_pos _).le ((Real.rpow_pos_of_pos two_pos _).le.trans (le_max_right _ _))
  have z := mul_le_mul_of_nonneg_right f pos
  have hn : n = 3 * 2 ^ 120 := by simp only [n, fits.most]
  have v : (Q : ℝ) ≤ 2 ^ 65 := by exact_mod_cast hQ
  have far : bits Row.three.farBits = 1 / 2 ^ 160 := by simp only [Row.farBits]; exact b 160
  have t₁ : factors p.N * ((3 * ((2 ^ 128 + 2 ^ 120 : ℕ) : ℝ) + 34 * (n : ℝ)) * bits 256) ≤ 1 / 2 ^ 125 := by
    rw [b 256, hn]
    push_cast
    calc _ ≤ (1.002 : ℝ) * ((3 * (2 ^ 128 + 2 ^ 120) + 34 * (3 * 2 ^ 120)) * (1 / 2 ^ 256)) := by norm_num at f ⊢; linarith
      _ ≤ _ := by norm_num
  have t₂ : factors p.N * MoulinTables.floor Q (2 ^ 128 + 1088 * n) (66 * n) ≤ 1.01 / 2 ^ 94 := by
    rw [hn]
    simp only [MoulinTables.floor, Row.floor, far, b 217, b 299, b 333, b 490]
    calc _ ≤ (1.002 : ℝ) * (1 / 2 ^ 217 + 1 / 2 ^ 299 + (66 * (3 * 2 ^ 120) + 1) * (1 / 2 ^ 333) +
          (2 ^ 128 + 1088 * (3 * 2 ^ 120) + 2 ^ 18 * (66 * (3 * 2 ^ 120) + 1)) * (66 * (3 * 2 ^ 120) + 1) * (1 / 2 ^ 490) + 2 * 2 ^ 65 * (1 / 2 ^ 160)) := by
            push_cast; gcongr <;> norm_num
      _ ≤ _ := by norm_num
  have P : price E G (bits 256) (2 ^ 128) (2 ^ 120) ≤ ∑ j, (Y.Γ.scheme Oracle.Val).euf E (Scheme.forger G j) + 1 / 2 ^ 127 := by
    rw [price, fits.digests.1, fits.digests.2, b 256]
    generalize ∑ j, (Y.Γ.scheme Oracle.Val).euf E (Scheme.forger G j) = S
    rw [add_assoc, add_assoc]
    exact add_le_add le_rfl (by norm_num)
  have w : 1 / 2 ^ 127 + 1 / 2 ^ 125 + 1.01 / 2 ^ 94 ≤ bits 93 := by rw [b 93]; norm_num
  change _ ≤ price E G (bits 256) (2 ^ 128) (2 ^ 120) + factors p.N * ((3 * ((2 ^ 128 + 2 ^ 120 : ℕ) : ℝ) + 34 * (n : ℝ)) * bits 256 +
    MoulinTables.floor Q (2 ^ 128 + 1088 * n) (66 * n) + 2 ^ (0.19 + a / 256) * max (latticeTerm B (2 ^ 128 + 1088 * n) (66 * n)) (bits a)) at L
  rw [mul_add, mul_add] at L
  refine L.trans ((add_le_add P (add_le_add (add_le_add t₁ t₂) z)).trans ?_)
  generalize 1.002 * (2 ^ (0.19 + a / 256) * max (latticeTerm B (2 ^ 128 + 1088 * n) (66 * n)) (bits a)) = R
  generalize ∑ j, (Y.Γ.scheme Oracle.Val).euf E (Scheme.forger G j) = S
  linarith

end RobustTables.Witness

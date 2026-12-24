import RobustTables.Witness.BothRings
import RobustTables.Proof.Both.RowsPlan
import MoulinTables.Witness.Steady

/-! # The premises on accounts and the run together are met among 4 and among 25 holders

The check ring of the run is the ring of words. Two vectors of 256 weights number `2^16` rows, and up to 11 levels of 8 blocks fold fewer than `8^11` products. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical SeedEngine SeedEngine.Witness Firm
open MoulinCores (bits)
open Adaptive.Records (Scheme)
variable {p : Profile} {X : Firm p}

/-- All that the data of accounts and of the run meet, for the corrupt set `C` inside `U`, the scheme `Γ` and digests of accounts of `n` bytes. -/
structure JointFits (J : X.Joint) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (Γ : Scheme) (n : ℕ) : Prop where
  fine : X.Fine C U.1 (bits 256)
  ok : J.Ok C
  roomy : Rowing.Roomy J
  run : RunMet J.R
  scheme : J.Y.Γ = Γ
  most : J.Y.most = 1
  digests : Fintype.card J.Y.Dg = 2 ^ (8 * n) ∧ Fintype.card J.Y.Sm = 2 ^ (8 * n)
  large : residues J.Y.Λ = 2 ^ 256 ∧ ∀ c, 15 < residues (J.Y.carrier c)
  /-- The check ring of the run is the ring of words. -/
  one : Bijective J.ι
  caps : J.Y.cap = 2 ^ 16 ∧ J.Y.wide = 9 ∧ J.Y.deep = 11 ∧ ∀ k, J.Y.blocks k = List.replicate (Nat.log 8 k + 1) 8
/-- For each scheme, each length of digests and each set of at most `f` corrupt holders, there are data that meet all this. -/
def JointMet (X : Firm p) [Fintype X.R.Slot] [Fintype X.R.R₁] : Prop :=
  ∀ (Γ : Scheme) (n : ℕ) (C : Finset p.Party), #C ≤ p.f → ∃ (U : Sets p.Party p.f) (J : X.Joint), JointFits J C U Γ n

namespace Joining
variable [Fintype X.R.Slot] [Fintype X.R.R₁]
/-- The check ring of the run as the ring of words. -/
def wordsOf (R : X.Course) : X.Words where
  Λ := R.Λ
  pts := R.pts
  slot := R.slotsΛ.a default
  in₁ := R.emb
  in₂ := R.emb.toAddMonoidHom.comp R.twice
/-- Levels of 8 blocks fold each number of products under `8^11`. -/
theorem eights {k : ℕ} (pos : 0 < k) (h : k < 8 ^ 11) : let l := List.replicate (Nat.log 8 k + 1) 8
    (∀ b ∈ l, 1 ≤ b ∧ b ≤ 8) ∧ k < l.prod ∧ l.length ≤ 11 := by
  refine ⟨fun b hb => by rw [List.eq_of_mem_replicate hb]; decide, ?_, ?_⟩
  · rw [List.prod_replicate]; exact Nat.lt_pow_succ_log_self (by decide) k
  · rw [List.length_replicate]; exact Nat.log_lt_of_lt_pow pos.ne' h
theorem card_pos_eq (R : X.Course) : Fintype.card R.Pos = R.most * 256 + (15 + Fintype.card X.R.Slot) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

theorem exists_joint {d : MoulinTables.Chains} (h : Met p d X) (hf : p.f ≤ 8) (res : ∀ j, X.R.ptsL.x j ∈ X.R.up.range) {R : X.Course} (hR : Faithful R) :
    JointMet X := fun Γ n C hC => by
  obtain ⟨C', fine⟩ := h.sets C hC
  have N := h.ok.holders.1
  have many (c : Ring) : 15 < residues ((wordsOf R).carrier c) := by
    cases c
    · exact ((Ledgers.residues_field X.R.K).trans h.rings.fields.1).ge.trans_lt' (by norm_num)
    · exact ((Ledgers.residues_field X.R.L).trans h.rings.fields.2).ge.trans_lt' (by norm_num)
    · exact ((Ledgers.residues_field X.F).trans h.laid.field).ge.trans_lt' (by norm_num)
    · exact hR.met.least.2.ge.trans_lt' (by norm_num)
  choose node nodes _ using fun c => exists_nodes _ (many c).le
  obtain ⟨code, inj⟩ := Ledgers.exists_code (X := X) (Fin n → Fin 256) (Fin n → Fin 256)
  obtain ⟨away, far⟩ := Ledgers.exists_away fine.sub fine.card (by omega)
  have cD : Fintype.card (Fin n → Fin 256) = 2 ^ (8 * n) := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]; rfl
  have hide := RobustTools.Proof.allHide p.Party p.f C ((card_le_card fine.sub).trans fine.card.le) (by rw [Fintype.card_fin]; omega)
  have slots : Fintype.card X.R.Slot ≤ 9 := by have := hR.met.slots; omega
  let Y : X.Ledger := { wordsOf R with
    A _ := Fin 256, B _ := Fin 256, node := node, pair _ k := (.ofNat 256 (k / 256), .ofNat 256 k), cap := 2 ^ 16, wide := 9, deep := 11, most := 1
    blocks k := List.replicate (Nat.log 8 k + 1) 8, Dg := Fin n → Fin 256, Sm := Fin n → Fin 256, Γ := Γ, code := code, away := away }
  let J : X.Joint := ⟨Y, R, .id R.Λ⟩
  have elements : Rowing.elements J ≤ 55440 := by
    show (R.deep + 2) * Fintype.card R.Pos ≤ _
    rw [card_pos_eq, hR.sizes.1, hR.sizes.2]; omega
  refine ⟨⟨C', fine.card⟩, J, fine,
    ⟨⟨⟨fun c => ⟨Submodule.subset_span (Set.mem_insert ..), nodes c, fun a ha b hb e => ?_⟩, hide, fun c => ⟨?_, fun _ => rfl⟩⟩,
      ⟨fun _ => rfl, fun j y => ?_, hR.emb, hR.emb.comp hR.twice⟩, res,
      ⟨by norm_num [J, Y], ?_, le_rfl, fun k hk pos => eights pos (by omega)⟩, inj, far⟩, hR.met.ok, ?_, fun _ => rfl, fun _ => rfl, injective_id⟩,
    ⟨?_, slots, fun b k hk pos => eights pos (hk.trans_lt ?_)⟩, hR.met, rfl, rfl, ⟨cD, cD⟩, ⟨hR.met.least.2, many⟩, bijective_id, rfl, rfl, rfl, fun _ => rfl⟩
  · have ha : a < 65536 := ha
    have hb : b < 65536 := hb
    have e₁ : a / 256 % 256 = b / 256 % 256 := congrArg (·.1.val) e
    have e₂ : a % 256 = b % 256 := congrArg (·.2.val) e
    omega
  · cases c
    · exact h.ok.rings.zero.1
    · exact h.ok.rings.zero.2.1
    · exact fun j => by simpa [Ledger.points, Ledger.base] using (h.ok.rings.zero.2.2 j).map X.emb
    · exact R.slotsΛ.slot default
  · exact (congrArg R.emb (hR.met.ok.twice.1 j y)).trans (map_mul R.emb _ _)
  · show Fintype.card (p.Party ⊕ Sym2 p.Party) ≤ 65536
    rw [Fintype.card_sum, Sym2.card, Fintype.card_fin]
    have : (p.N + 1).choose 2 ≤ (25 + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
    have : (25 + 1).choose 2 = 325 := by decide
    omega
  · exact hR.met.least.1.ge.trans_lt' (by norm_num)
  · show _ ≤ 65536
    omega
  · have few : (X.attempts b).length = 36 := by simp [h.laid.attempts]
    have each : 36 * 2816 + Fintype.card X.R.Slot * 8 ^ 4 ≤ 138240 := by omega
    have last : Fintype.card X.R.Slot * (Fintype.card X.R.Slot + 2817) ≤ 9 * (9 + 2817) := Nat.mul_le_mul slots (by omega)
    have := Nat.mul_le_mul elements each
    show Rowing.elements J * ((X.attempts b).length * 2816 + Fintype.card X.R.Slot * 8 ^ R.deep) + Fintype.card X.R.Slot * (Fintype.card X.R.Slot + 2817) < _
    rw [few, hR.sizes.2]; omega
end Joining
open Joining

/-- **The premises on accounts and the run together are met** on the rows among 4 holders beside 1 and among 25 beside 8. The check ring of the run is the ring of words, with
`2^256` residues, and caps of `2^16` rows, 9 inputs and 11 levels have room for the account of each run. -/
theorem joint_met : ∀ x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)],
    ∃ (p : Profile) (d : MoulinTables.Chains) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁),
      (p.N, p.f, p.T₁, p.T₂, X.digits) = x ∧ Met p d X ∧ JointMet X := by
  have all {p : Profile} {d} {X : Firm p} (h : Met p d X) (hf : p.f ≤ 8) (res : ∀ j, X.R.ptsL.x j ∈ X.R.up.range) :
      ∃ (X' : Firm p) (_ : Fintype X'.R.Slot) (_ : Fintype X'.R.R₁), X'.digits = X.digits ∧ Met p d X' ∧ JointMet X' :=
    let ⟨X', a, b, _, e, h', res', hY⟩ := met_joined h hf res; ⟨X', a, b, e, h', exists_joint h' hf res' hY⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  obtain ⟨d, R, h, a, -⟩ := Ledgers.met_over (f := 1) (T₁ := 2) (T₂ := 3) 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨d', R', h', a', -⟩ := Ledgers.met_over (f := 8) (T₁ := 12) (T₂ := 17) 12 (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
  obtain ⟨X, i, k, e, m, t⟩ := all h (show 1 ≤ 8 by decide) a
  obtain ⟨X', i', k', e', m', t'⟩ := all h' le_rfl a'
  exact ⟨⟨_, d, X, i, k, by rw [e]; rfl, m, t⟩, _, d', X', i', k', by rw [e']; rfl, m', t'⟩

/-- **The same with a stock key and a batch,** for each number `M` of preparers from `2f + 1` to `3f + 1`. The holders outside the batch are corrupt, the batch has an attempt and two
preparers, and its check has no fold exactly if all holders prepare. -/
theorem joint_batch_met : ∀ x ∈ [(4, 1), (25, 8)], ∃ (p : Profile) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁) (key : Key),
    (p.N, p.f) = x ∧ key.2 ∈ Stock.key.support ∧ KeyTest key.2 ∧ ∀ (Γ : Scheme) (n M : ℕ), 2 * p.f + 1 ≤ M → M ≤ 3 * p.f + 1 →
      ∃ (b a : Name) (U : Sets p.Party p.f) (J : X.Joint), JointFits J (X.crew b)ᶜ U Γ n ∧ #(X.crew b) = M ∧ (J.R.blocks b = none ↔ M = 3 * p.f + 1) ∧
        a ∈ X.attempts b ∧ ∃ j ∈ X.crew b, ∃ l ∈ X.crew b, j ≠ l := fun x hx => by
  obtain ⟨p, d, X, _, _, e, h, all⟩ : ∃ (p : Profile) (d : MoulinTables.Chains) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁),
      ((p.N, p.f) = x ∧ 0 < p.f) ∧ Met p d X ∧ JointMet X := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · obtain ⟨p, d, X, _, _, e, h⟩ := joint_met _ List.mem_cons_self
      simp only [Prod.mk.injEq] at e
      exact ⟨p, d, X, _, _, ⟨Prod.ext e.1 e.2.1, by omega⟩, h⟩
    · obtain ⟨p, d, X, _, _, e, h⟩ := joint_met _ (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [Prod.mk.injEq] at e
      exact ⟨p, d, X, _, _, ⟨Prod.ext e.1 e.2.1, by omega⟩, h⟩
  obtain ⟨s, hs, hk, -⟩ := MoulinTables.Witness.stock_key
  refine ⟨p, X, ‹_›, ‹_›, (0, s), e.1, hs, hk, fun Γ n M lo hi => ?_⟩
  have whole : #(univ : Finset p.Party) = 3 * p.f + 1 := by simp [h.ok.holders.1]
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset p.Party)) (n := M) (by omega)
  obtain ⟨b, rfl⟩ : ∃ b, X.crew b = S := (h.laid.often S (by rw [h.ok.holders.2.1]; omega)).nonempty
  have out : #(X.crew b)ᶜ + M = 3 * p.f + 1 := by rw [← hS, card_compl_add_card, ← whole, card_univ]
  obtain ⟨U, J, fits⟩ := all Γ n (X.crew b)ᶜ (by omega)
  refine ⟨b, 36 * b, U, J, fits, hS, ?_, by simp [h.laid.attempts], one_lt_card.1 (by omega)⟩
  rw [fits.run.folds]; split_ifs <;> simp <;> omega

/-- **A batch with no fold among 4 honest holders,** with a stock key that passes its test, an attempt and two preparers. -/
theorem joint_flat_met : ∃ (p : Profile) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁) (key : Key), p.N = 4 ∧ p.f = 1 ∧ key.2 ∈ Stock.key.support ∧
    KeyTest key.2 ∧ ∀ (Γ : Scheme) (n : ℕ), ∃ (b a : Name) (U : Sets p.Party p.f) (J : X.Joint) (j l : p.Party), JointFits J ∅ U Γ n ∧ X.crew b = univ ∧
      J.R.blocks b = none ∧ a ∈ X.attempts b ∧ j ≠ l := by
  obtain ⟨p, X, _, _, key, e, hs, hk, all⟩ := joint_batch_met _ List.mem_cons_self
  obtain ⟨hN, hf⟩ := Prod.mk.inj e
  refine ⟨p, X, ‹_›, ‹_›, key, hN, hf, hs, hk, fun Γ n => ?_⟩
  obtain ⟨b, a, U, J, fits, card, flat, ha, j, -, l, -, ne⟩ := all Γ n 4 (by omega) (by omega)
  have whole : X.crew b = univ := eq_univ_of_card _ (by rw [card, Fintype.card_fin, hN])
  rw [whole, compl_univ] at fits
  exact ⟨b, a, U, J, j, l, fits, whole, flat.2 (by omega), ha, ne⟩

end RobustTables.Witness

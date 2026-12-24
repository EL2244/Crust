import RobustTables.Witness.BothMet
import RobustTables.Proof.Joined.Rows

/-! # The premises on joined accounts and the run are met among 4 and among 25 holders

The check ring of the run is the ring of words. Two vectors of 256 weights number `2^16` rows, and five levels of 8 blocks fold fewer than `8^5` products. -/
noncomputable section
namespace RobustTables.Witness.Knitted
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical SeedEngine SeedEngine.Witness Firm
open MoulinCores (bits)
open Adaptive.Records (Scheme)
open Joining (wordsOf Faithful met_joined)
variable {p : Profile} {X : Firm p}

/-- All that the data of joined accounts and of the run meet, for the bundles `θ`, the corrupt set `C` inside `U`, the scheme `Γ` and digests of accounts of `n` bytes. -/
structure KnitFits (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] (θ : Name → List J.Bundle) (C : Finset p.Party) (U : Sets p.Party p.f) (Γ : Scheme)
    (n : ℕ) : Prop where
  fine : X.Fine C U.1 (bits 256)
  ok : J.Ok C
  /-- The rule for the account of a run is the joined one. For covering, independent bundles that share no element it is that of proofs/frazil-robust.md, in the second form of the check. -/
  rule : J.account = Joint.joinedRun θ
  bundles : ∀ b, (θ b).length ≤ 9216
  holders : p.N ≤ 25
  run : RunMet J.R
  scheme : J.Y.Γ = Γ
  most : J.Y.most = 1
  digests : Fintype.card J.Y.Dg = 2 ^ (8 * n) ∧ Fintype.card J.Y.Sm = 2 ^ (8 * n)
  large : residues J.Y.Λ = 2 ^ 256 ∧ ∀ c, 15 < residues (J.Y.carrier c)
  /-- The check ring of the run is the ring of words. -/
  one : Bijective J.ι
  caps : J.Y.cap = 2 ^ 16 ∧ J.Y.wide = 9 ∧ J.Y.deep = 5 ∧ ∀ k, J.Y.blocks k = List.replicate (Nat.log 8 k + 1) 8
/-- The run has 36 groups of 256 elements, and the data meet all this for each list of at most `36 · 256` bundles a batch. -/
def Fitted (J : X.Joint) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (Γ : Scheme) (n : ℕ) : Prop :=
  J.R.most = 36 ∧ ∀ θ : Name → List J.Bundle, (∀ b, (θ b).length ≤ 9216) → KnitFits ⟨J, Joint.joinedRun θ⟩ θ C U Γ n
/-- For each scheme, each length of digests and each set of at most `f` corrupt holders, there are such data. -/
def KnitMet (X : Firm p) [Fintype X.R.Slot] [Fintype X.R.R₁] : Prop :=
  ∀ (Γ : Scheme) (n : ℕ) (C : Finset p.Party), #C ≤ p.f → ∃ (U : Sets p.Party p.f) (J : X.Joint), Fitted J C U Γ n

section Parts
variable [Fintype X.R.Slot] [Fintype X.R.R₁]
theorem Fitted.run {J : X.Joint} {C U Γ n} (h : Fitted J C U Γ n) : RunMet J.R := (h.2 (fun _ => []) fun _ => Nat.zero_le _).run
/-- Levels of 8 blocks fold each number of products under `8^5`. -/
theorem five_levels {k : ℕ} (pos : 0 < k) (h : k < 8 ^ 5) : let l := List.replicate (Nat.log 8 k + 1) 8
    (∀ b ∈ l, 1 ≤ b ∧ b ≤ 8) ∧ k < l.prod ∧ l.length ≤ 5 := by
  refine ⟨fun b hb => by rw [List.eq_of_mem_replicate hb]; decide, ?_, ?_⟩
  · rw [List.prod_replicate]; exact Nat.lt_pow_succ_log_self (by decide) k
  · rw [List.length_replicate]; exact Nat.log_lt_of_lt_pow pos.ne' h

theorem exists_knit {d : MoulinTables.Chains} (h : Met p d X) (hf : p.f ≤ 8) (res : ∀ j, X.R.ptsL.x j ∈ X.R.up.range) {R : X.Course} (hR : Faithful R) :
    KnitMet X := fun Γ n C hC => by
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
  let Y : X.Ledger := { wordsOf R with
    A _ := Fin 256, B _ := Fin 256, node := node, pair _ k := (.ofNat 256 (k / 256), .ofNat 256 k), cap := 2 ^ 16, wide := 9, deep := 5, most := 1
    blocks k := List.replicate (Nat.log 8 k + 1) 8, Dg := Fin n → Fin 256, Sm := Fin n → Fin 256, Γ := Γ, code := code, away := away }
  let J : X.Joint := ⟨Y, R, .id R.Λ⟩
  suffices ok : J.Ok C from ⟨⟨C', fine.card⟩, J, hR.sizes.1, fun θ few => ⟨fine, (joinedRule p X J C _ h.ok ok).1 θ, rfl, few, by omega, hR.met, rfl, rfl,
    ⟨cD, cD⟩, ⟨hR.met.least.2, many⟩, bijective_id, rfl, rfl, rfl, fun _ => rfl⟩⟩
  refine ⟨⟨⟨fun c => ⟨Submodule.subset_span (Set.mem_insert ..), nodes c, fun a ha b hb e => ?_⟩, hide, fun c => ⟨?_, fun _ => rfl⟩⟩,
      ⟨fun _ => rfl, fun j y => ?_, hR.emb, hR.emb.comp hR.twice⟩, res,
      ⟨by norm_num [J, Y], ?_, le_rfl, fun k hk pos => five_levels pos (by omega)⟩, inj, far⟩, hR.met.ok, ?_, fun _ => rfl, fun _ => rfl, injective_id⟩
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
end Parts

/-- **The premises on joined accounts and the run are met** on the rows among 4 holders beside 1 and among 25 beside 8, with the joined account of a run as the rule. The check ring of
the run is the ring of words, with `2^256` residues, and the caps are `2^16` rows, 9 inputs and 5 levels. -/
theorem knit_met : ∀ x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)],
    ∃ (p : Profile) (d : MoulinTables.Chains) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁),
      (p.N, p.f, p.T₁, p.T₂, X.digits) = x ∧ Met p d X ∧ KnitMet X := by
  have all {p : Profile} {d} {X : Firm p} (h : Met p d X) (hf : p.f ≤ 8) (res : ∀ j, X.R.ptsL.x j ∈ X.R.up.range) :
      ∃ (X' : Firm p) (_ : Fintype X'.R.Slot) (_ : Fintype X'.R.R₁), X'.digits = X.digits ∧ Met p d X' ∧ KnitMet X' :=
    let ⟨X', a, b, _, e, h', res', hY⟩ := met_joined h hf res; ⟨X', a, b, e, h', exists_knit h' hf res' hY⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  obtain ⟨d, R, h, a, -⟩ := Ledgers.met_over (f := 1) (T₁ := 2) (T₂ := 3) 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨d', R', h', a', -⟩ := Ledgers.met_over (f := 8) (T₁ := 12) (T₂ := 17) 12 (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
  obtain ⟨X, i, k, e, m, t⟩ := all h (show 1 ≤ 8 by decide) a
  obtain ⟨X', i', k', e', m', t'⟩ := all h' le_rfl a'
  exact ⟨⟨_, d, X, i, k, by rw [e]; rfl, m, t⟩, _, d', X', i', k', by rw [e']; rfl, m', t'⟩

/-- **The same with a stock key and a batch,** for each number `M` of preparers from `2f + 1` to `3f + 1`. The holders outside the batch are corrupt, the batch has an attempt and two
preparers, and its check has no fold exactly if all holders prepare. -/
theorem knit_batch_met : ∀ x ∈ [(4, 1), (25, 8)], ∃ (p : Profile) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁) (key : Key),
    (p.N, p.f) = x ∧ key.2 ∈ Stock.key.support ∧ KeyTest key.2 ∧ ∀ (Γ : Scheme) (n M : ℕ), 2 * p.f + 1 ≤ M → M ≤ 3 * p.f + 1 →
      ∃ (b a : Name) (U : Sets p.Party p.f) (J : X.Joint), Fitted J (X.crew b)ᶜ U Γ n ∧ #(X.crew b) = M ∧ (J.R.blocks b = none ↔ M = 3 * p.f + 1) ∧
        a ∈ X.attempts b ∧ ∃ j ∈ X.crew b, ∃ l ∈ X.crew b, j ≠ l := fun x hx => by
  obtain ⟨p, d, X, _, _, e, h, all⟩ : ∃ (p : Profile) (d : MoulinTables.Chains) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁),
      ((p.N, p.f) = x ∧ 0 < p.f) ∧ Met p d X ∧ KnitMet X := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · obtain ⟨p, d, X, _, _, e, h⟩ := knit_met _ List.mem_cons_self
      simp only [Prod.mk.injEq] at e
      exact ⟨p, d, X, _, _, ⟨Prod.ext e.1 e.2.1, by omega⟩, h⟩
    · obtain ⟨p, d, X, _, _, e, h⟩ := knit_met _ (List.mem_cons_of_mem _ List.mem_cons_self)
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
theorem knit_flat_met : ∃ (p : Profile) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁) (key : Key), p.N = 4 ∧ p.f = 1 ∧ key.2 ∈ Stock.key.support ∧
    KeyTest key.2 ∧ ∀ (Γ : Scheme) (n : ℕ), ∃ (b a : Name) (U : Sets p.Party p.f) (J : X.Joint) (j l : p.Party), Fitted J ∅ U Γ n ∧ X.crew b = univ ∧
      J.R.blocks b = none ∧ a ∈ X.attempts b ∧ j ≠ l := by
  obtain ⟨p, X, _, _, key, e, hs, hk, all⟩ := knit_batch_met _ List.mem_cons_self
  obtain ⟨hN, hf⟩ := Prod.mk.inj e
  refine ⟨p, X, ‹_›, ‹_›, key, hN, hf, hs, hk, fun Γ n => ?_⟩
  obtain ⟨b, a, U, J, fits, card, flat, ha, j, -, l, -, ne⟩ := all Γ n 4 (by omega) (by omega)
  have whole : X.crew b = univ := eq_univ_of_card _ (by rw [card, Fintype.card_fin, hN])
  rw [whole, compl_univ] at fits
  exact ⟨b, a, U, J, j, l, fits, whole, flat.2 (by omega), ha, ne⟩

end RobustTables.Witness.Knitted

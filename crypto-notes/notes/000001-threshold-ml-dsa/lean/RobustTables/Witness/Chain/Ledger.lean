import RobustTables.Witness.Chain.Met
import RobustTables.Witness.BothMet
import RobustTables.Statement.Whole.Game

/-! # The premises on batches, the run and accounts together are met among 4 and among 25 holders

The check ring of the run is the ring of words. Two vectors of 512 weights number `2^18` rows, and up to 13 levels of 8 blocks fold fewer than `8^13` products. -/
noncomputable section
namespace RobustTables.Chain.Witness
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical SeedEngine SeedEngine.Witness Firm
open MoulinTables.Run (Frame)
open MoulinCores (bits)
open RobustTools (Extra)
open RobustTables.Witness (Ledgers.residues_field Ledgers.exists_code Ledgers.exists_away)
open RobustTables.Witness.Joining (wordsOf card_pos_eq)
open Adaptive.Records (Scheme)
open Batch
variable {p : Profile} {F : Frame p} {Y : Yard F} [Fintype F.R.Slot] [Fintype F.R.R₁]

/-- All that the data of accounts meet beside the run `R`, for the corrupt set `C`, the scheme `Γ` and digests of accounts of `n` bytes. -/
structure LedgerFits (J : Y.firm.Joint) (R : Y.firm.Course) (C : Finset p.Party) (Γ : Scheme) (n : ℕ) : Prop where
  run : J.R = R
  ok : J.Ok C
  roomy : Rowing.Roomy J
  scheme : J.Y.Γ = Γ
  most : J.Y.most = 1
  digests : Fintype.card J.Y.Dg = 2 ^ (8 * n) ∧ Fintype.card J.Y.Sm = 2 ^ (8 * n)
  large : residues J.Y.Λ = 2 ^ 256 ∧ ∀ c, 15 < residues (J.Y.carrier c)
  /-- The check ring of the run is the ring of words. -/
  one : Bijective J.ι
  caps : J.Y.cap = 2 ^ 18 ∧ J.Y.wide = 9 ∧ J.Y.deep = 13 ∧ ∀ k, J.Y.blocks k = List.replicate (Nat.log 8 k + 1) 8

/-- Levels of 8 blocks fold each number of products under `8^13`. -/
theorem eights {k : ℕ} (pos : 0 < k) (h : k < 8 ^ 13) : let l := List.replicate (Nat.log 8 k + 1) 8
    (∀ b ∈ l, 1 ≤ b ∧ b ≤ 8) ∧ k < l.prod ∧ l.length ≤ 13 := by
  refine ⟨fun b hb => by rw [List.eq_of_mem_replicate hb]; decide, ?_, ?_⟩
  · rw [List.prod_replicate]; exact Nat.lt_pow_succ_log_self (by decide) k
  · rw [List.length_replicate]; exact Nat.log_lt_of_lt_pow pos.ne' h

/-- A row with at most 25 holders has such data, for each scheme, each length of digests and each pair of sets. -/
theorem ChainMet.ledger {d κ} {R : Y.firm.Course} (h : ChainMet p d F Y R κ) (hf : p.f ≤ 8) (Γ : Scheme) (n : ℕ) {C : Finset p.Party} {C' : Sets p.Party p.f}
    (sub : C ⊆ C'.1) : ∃ J : Y.firm.Joint, LedgerFits J R C Γ n := by
  have N := h.ok.holders.1
  have many (c : Ring) : 15 < SeedEngine.residues ((wordsOf R).carrier c) := by
    cases c
    · exact ((Ledgers.residues_field F.R.K).trans h.rings.fields.1).ge.trans_lt' (by norm_num)
    · exact ((Ledgers.residues_field F.R.L).trans h.rings.fields.2).ge.trans_lt' (by norm_num)
    · exact ((Ledgers.residues_field Y.firm.F).trans h.field).ge.trans_lt' (by norm_num)
    · exact h.least.2.ge.trans_lt' (by norm_num)
  choose node nodes _ using fun c => exists_nodes _ (many c).le
  obtain ⟨code, inj⟩ := Ledgers.exists_code (X := Y.firm) (Fin n → Fin 256) (Fin n → Fin 256)
  obtain ⟨away, far⟩ := Ledgers.exists_away sub C'.2 (by omega)
  have cD : Fintype.card (Fin n → Fin 256) = 2 ^ (8 * n) := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]; rfl
  have hide := RobustTools.Proof.allHide p.Party p.f C ((card_le_card sub).trans C'.2.le) (by rw [Fintype.card_fin]; omega)
  have slots : Fintype.card Y.firm.R.Slot ≤ 9 := (Nat.card_eq_fintype_card.symm.trans h.rings.slots.1).trans_le (by omega)
  let L : Y.firm.Ledger := { wordsOf R with
    A _ := Fin 512, B _ := Fin 512, node := node, pair _ k := (.ofNat 512 (k / 512), .ofNat 512 k), cap := 2 ^ 18, wide := 9, deep := 13, most := 1
    blocks k := List.replicate (Nat.log 8 k + 1) 8, Dg := Fin n → Fin 256, Sm := Fin n → Fin 256, Γ := Γ, code := code, away := away }
  let J : Y.firm.Joint := ⟨L, R, .id R.Λ⟩
  have elements : Rowing.elements J ≤ 196752 := by
    show (R.deep + 2) * Fintype.card R.Pos ≤ _
    rw [card_pos_eq, h.caps.1, h.caps.2]; omega
  refine ⟨J, rfl,
    ⟨⟨⟨fun c => ⟨Submodule.subset_span (Set.mem_insert ..), nodes c, fun a ha b hb e => ?_⟩, hide, fun c => ⟨?_, fun _ => rfl⟩⟩,
      ⟨fun _ => rfl, fun j y => ?_, h.faithful.1, h.faithful.1.comp h.faithful.2⟩, h.residues,
      ⟨by norm_num [J, L], ?_, le_rfl, fun k hk pos => eights pos (by omega)⟩, inj, far⟩, h.course, ?_, fun _ => rfl, fun _ => rfl, injective_id⟩,
    ⟨?_, slots, fun b k hk pos => eights pos (hk.trans_lt ?_)⟩, rfl, rfl, ⟨cD, cD⟩, ⟨h.least.2, many⟩, bijective_id, rfl, rfl, rfl, fun _ => rfl⟩
  · have ha : a < 262144 := ha
    have hb : b < 262144 := hb
    have e₁ : a / 512 % 512 = b / 512 % 512 := congrArg (·.1.val) e
    have e₂ : a % 512 = b % 512 := congrArg (·.2.val) e
    omega
  · cases c
    · exact h.ok.rings.zero.1
    · exact h.ok.rings.zero.2.1
    · exact fun j => by simpa [Ledger.points, Ledger.base] using (h.ok.rings.zero.2.2 j).map Y.emb
    · exact R.slotsΛ.slot default
  · exact (congrArg R.emb (h.course.twice.1 j y)).trans (map_mul R.emb _ _)
  · show Fintype.card (p.Party ⊕ Sym2 p.Party) ≤ 262144
    rw [Fintype.card_sum, Sym2.card, Fintype.card_fin]
    have : (p.N + 1).choose 2 ≤ (25 + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
    have : (25 + 1).choose 2 = 325 := by decide
    omega
  · exact h.least.1.ge.trans_lt' (by norm_num)
  · show _ ≤ 262144
    omega
  · have each : 128 * 2816 + Fintype.card Y.firm.R.Slot * 8 ^ 4 ≤ 397312 := by omega
    have last : Fintype.card Y.firm.R.Slot * (Fintype.card Y.firm.R.Slot + 2817) ≤ 9 * (9 + 2817) := Nat.mul_le_mul slots (by omega)
    have := Nat.mul_le_mul elements each
    show Rowing.elements J * ((Y.firm.attempts b).length * 2816 + Fintype.card Y.firm.R.Slot * 8 ^ R.deep) + Fintype.card Y.firm.R.Slot * (Fintype.card Y.firm.R.Slot + 2817) < _
    rw [h.attempts, h.caps.2]; omega

/-- **The premises on batches, the run and accounts together are met** among 4 holders beside 1 and among 25 beside 8, for each number `κ` of slots for nonces from 1 to `f + 1`,
each pair of sets, each scheme for claims and each length of digests of accounts. -/
theorem whole_met : ∀ x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)], ∀ κ, 1 ≤ κ → κ ≤ x.2.1 + 1 →
    ∃ (p : Profile) (d : MoulinTables.Chains) (F : Frame p) (Y : Yard F) (R : Y.firm.Course) (_ : Fintype F.R.Slot) (_ : Fintype F.R.R₁),
      (p.N, p.f, p.T₁, p.T₂, Y.digits) = x ∧ ChainMet p d F Y R κ ∧ ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), C ⊆ C'.1 → ∀ (Γ : Scheme) (n : ℕ),
        ∃ (E : Extra (F.setting C C')) (X : Batch.Rules F C C') (J : Y.firm.Joint), Takes κ E X ∧ LedgerFits J R C Γ n ∧ Tied E J.R X (bits 256) ∧ J.Ok C := fun x hx κ low top => by
  obtain ⟨p, d, F, Y, R, _, _, e, h⟩ := chain_met x hx κ low top
  have hf : p.f ≤ 8 := by
    subst e
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx; omega
  refine ⟨p, d, F, Y, R, _, _, e, h, fun C C' sub Γ n => ?_⟩
  obtain ⟨_, all⟩ := h.tied
  obtain ⟨E, X, -, t, tied⟩ := all C C' sub
  obtain ⟨J, fits⟩ := h.ledger hf Γ n sub
  exact ⟨E, X, J, t, fits, fits.run ▸ tied, fits.ok⟩

/-- **A cap of 33 batches serves.** The statement of a party on sums, single keys, lanes or a run reads at most one batch. On a dispute it reads at most 33, if the list has at most 16
positions, which List demands. It reads at most one dispute. -/
theorem many_serves {C : Finset p.Party} {C' : Sets p.Party p.f} {J : Y.firm.Joint} {ε : ℝ} (ok : Y.firm.Ok ε) (L : Whole.Log (C := C) (C' := C') J) (j : p.Party) (c : J.Matter)
    (short : ∀ d mine ψ, c = .inl (.inr (.row d mine ψ)) → d.view.list.positions.length ≤ 16) :
    (L.sources j c).batches.length ≤ 33 ∧ (L.sources j c).disputes.length ≤ 1 ∧ ((∀ d mine ψ, c ≠ .inl (.inr (.row d mine ψ))) → (L.sources j c).batches.length ≤ 1) := by
  have few (l : List Item) : (((l.map Y.batch).dedup).filterMap (L.kept j)).length ≤ l.length :=
    (List.length_filterMap_le ..).trans ((List.dedup_sublist _).length_le.trans_eq (List.length_map ..))
  rcases c with ((_ | _) | (_ | ⟨d, mine, ψ⟩)) | ⟨b, r⟩
  iterate 3 exact ⟨(few _).trans (by simp [Joint.sourcesOf, Ledger.sourcesOf]), Nat.zero_le _, fun _ => few _⟩
  · refine ⟨(few _).trans ?_, le_rfl, fun h => absurd rfl (h d mine ψ)⟩
    have := short d mine ψ rfl
    simp only [Joint.sourcesOf, Ledger.sourcesOf, Listing.items, List.length_cons, List.length_flatMap, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
    omega
  · have one : (L.sources j (.inr (b, r))).batches.length ≤ 1 := by
      refine (List.length_filterMap_le ..).trans ((List.Nodup.subperm (List.nodup_dedup _) (l₂ := [b]) fun x hx => ?_).length_le)
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hx)
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
      exact List.mem_singleton.2 ((RobustTables.Witness.Run.mem_attempts ok).1 ha)
    exact ⟨one.trans (by norm_num), Nat.zero_le _, fun _ => one⟩

end RobustTables.Chain.Witness

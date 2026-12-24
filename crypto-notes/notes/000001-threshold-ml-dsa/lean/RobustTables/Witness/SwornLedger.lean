import RobustTables.Witness.SwornLedgerRings
import RobustTables.Witness.Rows.Firm
import RobustTools.Proof.Keys

/-! # The premises on accounts are met among 4 and among 25 holders

The ring of words is a Galois ring over the values modulo `2^17` with `2^256` residues. Two vectors of 32 weights number 1024 rows, and two levels of 5 blocks fold
18 products. Digests may have any length, and the scheme for claims is any scheme. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical SeedEngine SeedEngine.Witness Firm
open MoulinCores (bits Picked)
open MoulinTables.Wire.Witness (AsInText)
open Adaptive.Records (Scheme)
open Rows
namespace Ledgers
variable {p : Profile} {X : Firm p}

/-- The ring of words, for the profile. -/
def Over.words' {l : ℕ} (o : Over X.R l) : X.Words := @Words.mk p X o.Λ o.ring o.isLocal o.fin o.pts o.slot o.in₁ o.in₂
/-- Texts have codes. -/
theorem exists_code (Dg Sm : Type) [Finite Dg] [Finite Sm] : ∃ code : X.Text Dg Sm → Bytes, Injective code := by
  let e : X.Text Dg Sm → (p.Party × Sm) ⊕ (p.Party × Dg × X.Both) := fun | .summary j s => .inl (j, s) | .sketch j D ψ => .inr (j, D, ψ)
  have inj : Injective e := by rintro (_ | _) (_ | _) h <;> cases h <;> rfl
  obtain ⟨n, hn⟩ := (inj.countable : Countable (X.Text Dg Sm)).exists_injective_nat'
  exact ⟨fun t => List.replicate (n t) 0, fun a b h => hn (by simpa using congrArg List.length h)⟩
/-- For each holder, `f` others that hold the corrupt ones if the holder is honest. -/
theorem exists_away {C C' : Finset p.Party} (sub : C ⊆ C') (card : #C' = p.f) (lt : p.f < p.N) :
    ∃ away : p.Party → Finset p.Party, ∀ j, #(away j) = p.f ∧ j ∉ away j ∧ (j ∉ C → C ⊆ away j) := by
  obtain ⟨o, ho⟩ : ∃ o, o ∉ C' := by
    by_contra h
    push Not at h
    have := card_le_card (show univ ⊆ C' from fun o _ => h o)
    rw [card_univ, Fintype.card_fin] at this
    omega
  refine ⟨fun j => if j ∈ C' then insert o (C'.erase j) else C', fun j => ?_⟩
  dsimp only
  split_ifs with h
  · refine ⟨?_, ?_, fun c l hl => mem_insert_of_mem (mem_erase.2 ⟨fun e => c (e ▸ hl), sub hl⟩)⟩
    · have := card_pos.2 ⟨j, h⟩
      rw [card_insert_of_notMem fun e => ho (mem_of_mem_erase e), card_erase_of_mem h]
      omega
    · rw [mem_insert, not_or]
      exact ⟨fun e => ho (e ▸ h), notMem_erase j C'⟩
  · exact ⟨card, h, fun _ => sub⟩
theorem residues_field (K : Type) [Field K] [Fintype K] : residues K = Fintype.card K :=
  (residues_of_onto (.id K) surjective_id).trans Nat.card_eq_fintype_card

/-- **A ledger exists** on each profile with these rings and at most 25 holders. -/
theorem exists_ledger {d : MoulinTables.Chains} (h : Met p d X) (hf : p.f ≤ 8) (res : ∀ j, X.R.ptsL.x j ∈ X.R.up.range) (o : Over X.R 256) (Γ : Scheme)
    (n wide : ℕ) {C C' : Finset p.Party} (fine : X.Fine C C' (bits 256)) :
    ∃ Y : X.Ledger, Y.Ok C ∧ Y.Γ = Γ ∧ Y.most = 1 ∧ Y.wide = wide ∧ residues Y.Λ = 2 ^ 256 ∧ Y.in₂ 1 = 2 ∧
      Fintype.card Y.Dg = 2 ^ (8 * n) ∧ Fintype.card Y.Sm = 2 ^ (8 * n) := by
  have N := h.ok.holders.1
  have few (c : Ring) : 15 ≤ residues (o.words'.carrier c) := by
    cases c
    · exact ((residues_field X.R.K).trans h.rings.fields.1).ge.trans' (by norm_num)
    · exact ((residues_field X.R.L).trans h.rings.fields.2).ge.trans' (by norm_num)
    · exact ((residues_field X.F).trans h.laid.field).ge.trans' (by norm_num)
    · exact o.large.ge.trans' (by norm_num)
  choose node nodes _ using fun c => exists_nodes _ (few c)
  obtain ⟨code, inj⟩ := exists_code (X := X) (Fin n → Fin 256) (Fin n → Fin 256)
  obtain ⟨away, far⟩ := exists_away fine.sub fine.card (by omega)
  have cD : Fintype.card (Fin n → Fin 256) = 2 ^ (8 * n) := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]; rfl
  have hide := RobustTools.Proof.allHide p.Party p.f C ((card_le_card fine.sub).trans fine.card.le) (by rw [Fintype.card_fin]; omega)
  refine ⟨{ o.words' with
      A _ := Fin 32, B _ := Fin 32, node := node, pair _ k := (.ofNat 32 (k / 32), .ofNat 32 k), cap := 1024, wide := wide, deep := 2, most := 1
      blocks _ := [5, 5], Dg := Fin n → Fin 256, Sm := Fin n → Fin 256, Γ := Γ, code := code, away := away },
    ⟨⟨fun c => ⟨Submodule.subset_span (Set.mem_insert ..), nodes c, fun a ha b hb e => ?_⟩, hide, fun c => ⟨?_, fun _ => rfl⟩⟩, o.words, res,
      ⟨by norm_num, ?_, le_rfl, fun k hk _ => ⟨by simp, by show k < 5 * (5 * 1); omega, le_rfl⟩⟩, inj, far⟩, rfl, rfl, rfl, o.large, o.twice, cD, cD⟩
  · have ha : a < 1024 := ha
    have hb : b < 1024 := hb
    have e₁ : a / 32 % 32 = b / 32 % 32 := congrArg (·.1.val) e
    have e₂ : a % 32 = b % 32 := congrArg (·.2.val) e
    omega
  · cases c
    · exact h.ok.rings.zero.1
    · exact h.ok.rings.zero.2.1
    · exact fun j => by simpa [Ledger.points, Ledger.base] using (h.ok.rings.zero.2.2 j).map X.emb
    · exact o.isSlot
  · show Fintype.card (p.Party ⊕ Sym2 p.Party) ≤ 1024
    rw [Fintype.card_sum, Sym2.card, Fintype.card_fin]
    have : (p.N + 1).choose 2 ≤ (25 + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
    have : (25 + 1).choose 2 = 325 := by decide
    omega

theorem met_over {f T₁ T₂ : ℕ} (r : ℕ) (hf : f ≤ 8) (hs : (3 * f + 1).choose f ≤ 5200300) (h₁ : f + 1 ≤ T₁) (h₂ : T₁ ≤ T₂) (h₃ : T₂ ≤ 2 * f + 1) :
    ∃ (d : MoulinTables.Chains) (R : Rings (row f T₁ T₂ (devs 17 d))), Met _ d (firm R r) ∧ (∀ j, R.ptsL.x j ∈ R.up.range) ∧ Nonempty (Over R 256) := by
  obtain ⟨d, fit, x, y⟩ := MoulinTables.chainsExist .three (T₁ - f) (T₂ - f) (by omega) (by omega) (by omega) (by omega)
  have s := Sampled.smooth_pos .three
  have u := MoulinTables.Witness.wide_enough (n := 17) (by omega) (by linarith [s.1]) x.2.2.1
  have v := MoulinTables.Witness.wide_enough (n := 16) (by omega) (by linarith [s.2]) y.2.2.1
  have pos : 0 < (3 * f + 1).choose f := Nat.choose_pos (by omega)
  have big (b) : 2 * f + 1 ≤ #(crew (3 * f + 1) (2 * f + 1) b) := le_crew (by omega) b
  obtain ⟨R, hR, text, extra⟩ := rings_over (row f T₁ T₂ (devs 17 d)) 8 256 f (by decide) le_rfl le_rfl (show 2 * f + 1 ≤ 256 by omega)
    (show 3 * f + 1 ≤ 256 by omega) (show 3 * f + 1 + (f + 1) ≤ 2 ^ 8 by omega)
  have ok : (firm R r).Ok (bits 256) :=
    { profile := ⟨by simp [row]; omega, ⟨show 3 * f + 1 ≤ 256 by omega, show _ - 1 + 1 ≤ _ by omega, h₁, h₁.trans h₂⟩,
        fun _ => ⟨fun _ => card_panel _ _ (h₂.trans (h₃.trans (big _))), fun _ => card_panel _ _ (h₃.trans (big _))⟩, ⟨u.1, v.1, u.2, v.2⟩,
        Honest.ranked_injective⟩
      holders := ⟨rfl, rfl, rfl⟩, rings := hR, salts := le_rfl, items := items_ok, crews := big
      panels := fun _ => ⟨fun _ => rfl, fun _ => rfl, union_subset (filter_subset _ _) (filter_subset _ _)⟩
      nested := fun _ => .inl (panel_mono _ _ h₂) }
  refine ⟨d, R, ⟨Nat.sub_add_cancel pos, rfl, fit, rfl, ⟨x, y⟩, ok, text, ⟨?_, fun _ => rfl, fun _ => crew_often, fun _ _ _ => ⟨rfl, rfl⟩⟩, fun C hC => ?_⟩, extra⟩
  · exact Nat.card_eq_fintype_card.symm.trans (GaloisField.card Common.q 11 (by norm_num))
  · obtain ⟨C', a, -, b⟩ := exists_subsuperset_card_eq (subset_univ C) hC ((show f ≤ 3 * f + 1 by omega).trans_eq (card_fin _).symm)
    exact ⟨C', ok, a, b⟩
end Ledgers
open Ledgers

/-- For each scheme, each length `n` of digests in bytes, each cap on inputs and each set of at most `f` corrupt holders, the premises on accounts are met with one dispute
a summary and a ring of words with `2^256` residues, into which 1 modulo `2^16` enters as 2. -/
def LedgerMet {p : Profile} (X : Firm p) : Prop := ∀ (Γ : Scheme) (n wide : ℕ) (C : Finset p.Party), #C ≤ p.f → ∃ (C' : Finset p.Party) (Y : X.Ledger),
  X.Fine C C' (bits 256) ∧ Y.Ok C ∧ Y.Γ = Γ ∧ Y.most = 1 ∧ Y.wide = wide ∧ residues Y.Λ = 2 ^ 256 ∧ Y.in₂ 1 = 2 ∧
    Fintype.card Y.Dg = 2 ^ (8 * n) ∧ Fintype.card Y.Sm = 2 ^ (8 * n)
/-- **The premises on accounts are met** on the rows among 4 holders beside 1 and among 25 beside 8. -/
theorem ledger_met : ∀ x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)],
    ∃ (p : Profile) (d : MoulinTables.Chains) (X : Firm p), (p.N, p.f, p.T₁, p.T₂, X.digits) = x ∧ Met p d X ∧ LedgerMet X := by
  have all {p : Profile} {d} {X : Firm p} (h : Met p d X) (hf : p.f ≤ 8) (res : ∀ j, X.R.ptsL.x j ∈ X.R.up.range) (o : Nonempty (Over X.R 256)) : LedgerMet X :=
    fun Γ n wide C hC => let ⟨C', fine⟩ := h.sets C hC; let ⟨Y, hY⟩ := exists_ledger h hf res o.some Γ n wide fine; ⟨C', Y, fine, hY⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  obtain ⟨d, R, h, a, b⟩ := met_over (f := 1) (T₁ := 2) (T₂ := 3) 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨d', R', h', a', b'⟩ := met_over (f := 8) (T₁ := 12) (T₂ := 17) 12 (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
  exact ⟨⟨_, d, _, rfl, h, all h (show 1 ≤ 8 by decide) a b⟩, _, d', _, rfl, h', all h' le_rfl a' b'⟩

end RobustTables.Witness

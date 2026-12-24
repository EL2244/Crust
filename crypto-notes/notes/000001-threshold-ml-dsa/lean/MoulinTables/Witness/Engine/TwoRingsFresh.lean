import MoulinTables.Witness.Engine.TwoRings
import SeedEngine.Setup.Witness.Sizes
import SeedEngine.Setup.Witness.FreshRun

/-! # Frazil's program under the figure from fresh bytes -/
noncomputable section
namespace MoulinTables.Run.Witness
open Common Finset SeedEngine SeedEngine.Setting Frame MoulinTables.Witness
open SeedEngine.Setup.Setting (Premises Hedging Joint Derive above reorder goal freshOpens freshSimulator wiredTerms unhedged setTerms)
open SeedEngine.Setup.Witness SeedEngine.Setup.Witness.Serving SeedEngine.Keyed.Witness
open GyreHelped.Links (Key Digest)

set_option exponentiation.threshold 600 in
/-- **The program on the row 17 of 25 meets the premises of `SeedEngine.MoreRings.FreshAtSize`,** with one hidden seed, and its bound holds
up to `2¹²⁸` calls that read. It misses the premises on sizes and rings of `SeedEngine.Setup.FreshAtSize`. The proof takes padded streams of bits, one run
for each holder, constant hashes and functions under pair keys, and a toy KEM. So the solvers' terms may be large, and it shows only that the premises hold together. -/
theorem two_rings_fresh (g : Gates) : ∃ F : Frame large, F.most = 128 ∧ ∀ (C : Finset large.Party) (C' : Sets large.Party large.f), C ⊆ C'.1 →
    ∀ read, ∃ layout, let E := F.setting C C'; let X := Rules.profile (F := F) (C := C) (C' := C') ⟨layout, read⟩
      E.Untied 256 ∧ E.FewRings 256 X.used ∧ (∀ l, ¬ E.Sized l ∧ ¬ E.Paired l ∧ ¬ E.Rings l X.used) ∧
      ∃ (K : E.Keying) (P : Setup.Setting) (T : Setup.Setting.Serves E K P) (W : P.Wiring) (D : Hedging W), (P.Ok ∧
        Premises K X {E.plus} Frame.matching (SeedEngine.q ^ 11) 1 1 (1 / 2 ^ 300) ∧ Fintype.card P.K = 2 ^ 256 ∧ Fintype.card P.Dg = 2 ^ 512 ∧
        Fintype.card P.Id ≤ 2 ^ 64 ∧ Fintype.card P.H ≤ 32 ∧ W.κ.failure ≤ 1 / 2 ^ 174 ∧ Fintype.card D.Fresh = 2 ^ 512 ∧
        ∀ m ≤ 2 ^ 128, E.perStep * (m : ℕ) * (1 / 2 ^ 300 : ℝ) ≤ 1 / 2 ^ 129) ∧
      ∀ (Φ : P.Dg → K.Fn) (A : Joint K P (Setup.Setting.Wire W ⊕ Derive D) (Two Setup.Setting.Wire.Ans (Derive.Ans D)) Prop)
        (N : SeedEngine.Setting.Counts) (m : ℕ), Setup.Setting.Counted A N m → N.Capped X → m ≤ 2 ^ 128 → A.Calls Served.hashes (2 ^ 128) →
        let A' := (above T X Φ A).via (reorder D)
        Setup.Setting.hedged D A' < goal T X Φ (freshOpens D) (freshSimulator D) {E.plus} Frame.matching A + wiredTerms (unhedged D A') +
          |setTerms T X Φ (freshOpens D) (freshSimulator D) {E.plus} A| + 1 / 2 ^ 119 + Fintype.card P.Id / 2 ^ 169 := by
  obtain ⟨F, -, z, nine, -, all⟩ := joined_nine g
  refine ⟨F, z.most, fun C C' h read => ?_⟩
  obtain ⟨layout, J, packs⟩ := all C C' h read
  have ok := setting_ok F J.sets.1 h
  have good := (programGood _ F C C' _ J.frame J.rules).1
  have untied : (F.setting C C').Untied 256 := ⟨(SeedEngine.fieldResidues _ _ F.K ok.field).trans (by convert z.fields.1),
    inferInstanceAs (IsEmpty Empty), z.hash.1, z.hash.2⟩
  have few : (F.setting C C').FewRings 256 univ := ⟨.inl rfl, fun r _ => by cases r; exacts [z.fields.2.1.ge, z.fields.2.2.2.ge],
    (card_le_univ _).trans (by decide : Fintype.card Bool ≤ 8)⟩
  have holders : Fintype.card (F.setting C C').H = 25 := Fintype.card_fin _
  have keys : ∀ B ∈ (F.setting C C').family, 2 ≤ #B := fun B hB => by
    let o : F.Order := ⟨1, 1, 1, fun _ => Classical.arbitrary _⟩
    have fits : o.Fits := by simp [Order.Fits, o, z.most]
    let x : F.Spot := .difference ⟨0, by rw [z.most]; omega⟩
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 ((packs o).1 x Nat.zero_lt_one).2
    have := ((J.rules o fits).2.2.2.2.2.2.2.1 x b hb).1.2.2.1 B hB
    rw [show Fintype.card (F.setting C C').σ = 9 from nine] at this
    omega
  have k : Fintype.card Key = 2 ^ 256 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have d : Fintype.card Digest = 2 ^ 512 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have cost (m : ℕ) (hm : m ≤ 2 ^ 128) : (F.setting C C').perStep * m * (1 / 2 ^ 300 : ℝ) ≤ 1 / 2 ^ 129 := by
    have a : ((F.setting C C').perStep : ℝ) ≤ 2 ^ 38 :=
      (Nat.cast_le.2 (Served.perStep_le _ (holders.trans_le (by norm_num)))).trans_eq (by norm_num)
    have b : (m : ℝ) ≤ 2 ^ 128 := (Nat.cast_le.2 hm).trans_eq (by norm_num)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul a b m.cast_nonneg (by norm_num)) (by norm_num)).trans (by norm_num)
  have pre : Premises (bitKeying _) (Rules.profile (F := F) (C := C) (C' := C') ⟨layout, read⟩) {(F.setting C C').plus} Frame.matching
      (SeedEngine.q ^ 11) 1 1 (1 / 2 ^ 300) :=
    ⟨ok, good, by norm_num [SeedEngine.q], MoreRings.Proof.least (.inr (.inr untied)) few, .inl rfl, (bits_meet ..).1,
      mem_singleton_self _, fun U hU => by rw [mem_singleton.1 hU]; exact ok.within⟩
  let P := under (F.setting C C') (bitKeying _) (0 : Fin 25) Key (fun _ => 0) (fun _ => 0) fun _ => 0
  have okP : P.Ok := under_ok (holders ▸ (by decide : 8 + 2 ≤ 25)) keys
  have runs : Fintype.card P.Id ≤ 2 ^ 64 := holders.trans_le (by norm_num)
  have parties : Fintype.card P.H ≤ 32 := holders.trans_le (by norm_num)
  let W : P.Wiring := toy _ fun _ z => Classical.choice (Setup.Setting.Label.some _ z)
  let D : Hedging W := Fresh.toyHedging _ _ Digest
  have fresh : Fintype.card D.Fresh = 2 ^ 512 := d
  have kem : W.κ.failure ≤ 1 / 2 ^ 174 := toy_failure.trans_le (by positivity)
  exact ⟨layout, untied, few, fun l => ⟨fun s => s.odd.choose.elim, fun s => s.odd.choose.elim,
    fun r => Bool.false_ne_true ((r.2 true (mem_univ _)).2 false (mem_univ _))⟩, bitKeying _, P, serves (Fintype.equivFinOfCardEq k),
    W, D, ⟨okP, pre, k, d, runs, parties, kem, fresh, cost⟩,
    fun Φ A N m count cap hm calls => MoreRings.freshAtSize _ _ P okP _ _ Φ _ _ 256 _ (.inr (.inr untied)) few pre k d runs parties W D kem fresh
      A N m count cap (cost m hm) calls⟩

end MoulinTables.Run.Witness

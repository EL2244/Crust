import Refine.Frazil.Statement.Sources
import Refine.SeedEngine.Proof.Keys
import Refine.SeedEngine.Proof.Hash
import Refine.SeedEngine.Proof.Pieces
import Refine.SeedEngine.Proof.Large
import Refine.SeedEngine.Proof.Gr.Base
import Refine.SeedEngine.Proof.ListsK
import Rust.Std.Spec
/-! # Positions and small facts -/
noncomputable section
namespace Refine.Frazil.Sources
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.sources (Want Expanded)
open Refine.SeedEngine.Large (P room IsP pointP RedSix elsSix elSix Fp inSix sixFrom)
open Refine.Mldsa (read)

deriving instance Inhabited for Want
theorem get_set {α : Type} [Inhabited α] (l : List α) (i j : ℕ) (v : α) (h : i < l.length) :
    (l.set i v)[j]! = if j = i then v else l[j]! := by
  split
  · subst j; simp [h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ‹_›)]
theorem shl_one (i : Usize) (h : i.val < 32) : (1#usize <<< i : Result Usize) ⦃ r => r.val = 2 ^ i.val ⦄ := by
  have hb : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
  step as ⟨r, hr⟩
  rw [hr, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt]
  rw [Usize.size, Usize.numBits]
  exact Nat.pow_lt_pow_right (by norm_num) (by simp only [UScalarTy.numBits]; omega)
theorem shl_lit (a : Usize) (ha : a.val < 4) : (a <<< 20#i32 : Result Usize) ⦃ r => r.val = a.val * 2 ^ 20 ⦄ := by
  have hb : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
  step as ⟨r, hr⟩
  rw [hr, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
  rw [Usize.size, Usize.numBits]
  have : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) hb
  simp only [UScalarTy.numBits]
  omega

/-- Keys on all sets are seeded. -/
theorem _root_.Refine.SeedEngine.Fit.seeded {k : seed_engine.keys.Keys} (hk : Fit k) : Seeded k := by
  have hl : k.sets.val.length = (sets k.terms.n.val k.terms.f.val (2 ^ k.me.val)).length := by rw [← hk.sets, nats_length]
  refine ⟨hk.valid, hk.me, ⟨hk.seeds, ?_⟩, fun U hU => ?_, .inl hk.tag.2.2.2⟩
  · rw [hl, sets_length _ _ _ hk.valid.2.2.1 hk.me]; exact hk.valid.2.2.2.1
  · rw [hk.sets, mem_sets] at hU
    exact ⟨hU.1, hU.2.2⟩
theorem seeded_on {F} {k : seed_engine.keys.Keys} (hk : FitOn F k) (hl : k.sets.val.length ≤ 2 ^ 22) : Seeded k := by
  have ok := hk.kin F rfl
  obtain ⟨v, en, -⟩ := hk.serves
  have sg : nats k.tag.signed.val = _ := hk.tag.2.2.2
  have st : nats k.sets.val = (nats F.sets.val).filter (!·.testBit k.me.val) := hk.sets
  simp only [Option.elim_some] at sg
  refine ⟨v, hk.me, ⟨hk.seeds, hl⟩, fun U hU => ?_, ?_⟩
  · obtain ⟨a, b⟩ := List.mem_filter.1 (st ▸ hU)
    exact ⟨en ▸ (ok.rising.2 U a).1, by rw [Nat.and_two_pow]; simp_all⟩
  by_cases c : F.signers.val = 0
  · have : F.signed.val = [] := List.eq_nil_of_length_eq_zero (by rw [ok.signed, if_pos c])
    exact .inl (by simpa [this, nats] using sg)
  · have le : (nats F.sets.val).length ≤ (nats F.signed.val).length := by simp [ok.signed, c]
    refine .inr ⟨?_, fun V hV => ?_⟩
    · rw [← nats_length, ← nats_length k.sets.val, sg, st, List.length_map, ← List.length_map (f := Prod.fst),
        show (fun x : ℕ × ℕ => !x.1.testBit k.me.val) = (fun U => !U.testBit k.me.val) ∘ Prod.fst from rfl, ← List.filter_map,
        List.map_fst_zip le]
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (sg ▸ hV)
      exact en ▸ ok.below _ (List.of_mem_zip (List.mem_filter.1 hx).1).2
theorem signed_on {F} {σ : Source} (hk : FitOn F σ.keys) : if F.signers.val = 0 then σ.keys.tag.signed.val = []
    else ∀ a < σ.keys.sets.val.length, (σ.set a, σ.signed a) ∈ (nats F.sets.val).zip (nats F.signed.val) := by
  have ok := hk.kin F rfl
  have sg : nats σ.keys.tag.signed.val = _ := hk.tag.2.2.2
  have st : nats σ.keys.sets.val = (nats F.sets.val).filter (!·.testBit σ.keys.me.val) := hk.sets
  simp only [Option.elim_some] at sg
  split
  · have : F.signed.val = [] := List.eq_nil_of_length_eq_zero (by rw [ok.signed, if_pos ‹_›])
    simpa [this, nats] using sg
  · intro a ha
    have le : (nats F.sets.val).length ≤ (nats F.signed.val).length := by simp [ok.signed, *]
    set Z := ((nats F.sets.val).zip (nats F.signed.val)).filter (!·.1.testBit σ.keys.me.val)
    have e : nats σ.keys.sets.val = Z.map (·.1) := by
      rw [st]
      conv_lhs => rw [← List.map_fst_zip le]
      exact List.filter_map ..
    have lz : a < Z.length := by have := congrArg List.length e; simp at this; omega
    have ne : σ.keys.tag.signed.val ≠ [] := fun c => by
      have := congrArg List.length sg
      rw [c, List.length_map, nats_length, List.length_nil] at this; omega
    rw [Source.set, Source.signed, if_neg ne, e, sg, getElem!_pos _ a (by simpa using lz), getElem!_pos _ a (by simpa using lz),
      List.getElem_map, List.getElem_map]
    exact (List.mem_filter.1 (List.getElem_mem lz)).1
instance {k : seed_engine.keys.Keys} : Coe (Fit k) (Seeded k) := ⟨Fit.seeded⟩
/-- The number of held sets, and each set. -/
theorem sets_facts {k : seed_engine.keys.Keys} (hk : Seeded k) :
    k.sets.val.length ≤ 2 ^ 22 ∧ ∀ a < k.sets.val.length, (k.sets.val[a]!).val < 2 ^ k.terms.n.val :=
  ⟨hk.seeds.2, fun a ha => (hk.sets _ (List.mem_map.2 ⟨_, by rw [getElem!_pos k.sets.val a ha]; exact List.getElem_mem _, rfl⟩)).1⟩
theorem signed_lt {σ : Source} (hk : Seeded σ.keys) {a : ℕ} (ha : a < σ.keys.sets.val.length) : σ.signed a < 2 ^ σ.keys.terms.n.val := by
  unfold Source.signed
  split
  · rw [Source.set, Gr.nats_at]; exact (sets_facts hk).2 a ha
  · obtain ⟨l, h⟩ := hk.signed.resolve_left ‹_›
    exact h _ (by rw [getElem!_pos _ a (by simp; omega)]; exact List.getElem_mem _)
theorem form_spec (σ : Source) (a : Usize) (U : U32) (hk : Seeded σ.keys) (ha : a.val < σ.keys.sets.val.length) (hU : U.val = σ.set a.val) :
    sources.form σ.keys a U ⦃ r => r.val = σ.signed a.val ⦄ := by
  unfold sources.form Source.signed
  simp only [seed_engine.keys.Keys.signed, bind_tc_ok, core.slice.Slice.is_empty]
  by_cases c : σ.keys.tag.signed.val = []
  · simp [c, hU]
  · obtain ⟨l, -⟩ := hk.signed.resolve_left c
    rw [if_neg (by simpa using c), if_neg c]
    refine spec_mono (Slice.index_usize_spec _ a (by simp; omega)) fun r hr => ?_
    rw [hr, Gr.nats_at, getElem!_pos σ.keys.tag.signed.val a.val (by omega)]; simp
/-- The calls of pieces.rs on seeded keys. -/
theorem hands (W : Words64) (X : seed_engine.Ext) (aes) (A : Aes X aes) (k : seed_engine.keys.Keys) (hk : Seeded k) :
    (∀ nm : Array U8 64#usize, seed_engine.pieces.Pieces.new k nm ⦃ p => Opens p k (bytes nm.val) ⦄) ∧
    ∀ p nm, Opens p k nm → seed_engine.pieces.Pieces.impl.sets p ⦃ r => r.val = k.sets.val ⦄ ∧
      (∀ runs : Slice (Usize × Usize), Short (runsOf runs.val) → seed_engine.pieces.Pieces.fix p runs ⦃ p' => Opens p' k nm ∧ Fixes p' (runsOf runs.val) ⦄) ∧
      ∀ a : Usize, a.val < k.sets.val.length →
        (∀ (runs : Slice (Usize × Usize)) (out : alloc.vec.Vec U64), Short (runsOf runs.val) → 2 * blocksIn (runsOf runs.val) ≤ out.val.length →
          seed_engine.pieces.Pieces.read p a runs out ⦃ p' r => Opens p' k nm ∧ nats r.val =
            wordsOf (runBytes (pieceTape aes k nm a.val) (runsOf runs.val)) ++ (nats out.val).drop (2 * blocksIn (runsOf runs.val)) ⦄) ∧
        (∀ runs, Fixes p runs → seed_engine.pieces.Pieces.fill p a ⦃ p' => Opens p' k nm ∧ Fixes p' runs ∧
          seed_engine.pieces.Pieces.filled p' ⦃ b => bytes b.val = runBytes (pieceTape aes k nm a.val) runs ⦄ ⦄) ∧
        ∀ s : Usize, seed_engine.pieces.Pieces.spare p a s ⦃ x => x.val = spare aes k.terms.long (pieceKey k nm a.val) false s.val ⦄ ∧
          ∀ bound, seed_engine.pieces.Pieces.spare_under p a s bound ⦃ x => x.val = spareUnder aes k.terms.long (pieceKey k nm a.val) s.val bound.val ⦄ :=
  ⟨pieces_new_on W hk.seeds.1 hk.seeds.2, fun _ _ h => ⟨pieces_sets_spec h, pieces_fix_spec W h,
    fun a ha => ⟨pieces_read_spec W A h a ha, fun _ hf => pieces_fill_spec W A h a ha hf,
      fun s => ⟨pieces_spare_spec A h a ha s, pieces_spare_under_spec A h a ha s⟩⟩⟩⟩

theorem name_spec (rid : Array U8 64#usize) : sources.name rid ⦃ r => bytes r.val = digest "frazil/pieces" (bytes rid.val) ⦄ := by
  unfold sources.name
  simp only [lift, bind_tc_ok]
  refine spec_mono (digest_spec "frazil/pieces" _ (by unfold Label; decide)) fun r h => ?_
  rw [h]; simp [joined, parts]
section
variable (W : Words64) (y i : Usize) (hy : y.val < 2 ^ 32) (hi : i.val < 2 ^ 32)
include W hy
theorem attempt_spec : sources.attempt y ⦃ r => r.val = attemptAt y.val ⦄ := by
  have := usize_max W
  unfold sources.attempt sources.ROOM
  step as ⟨r, hr⟩; simpa [attemptAt] using hr
theorem kit_spec : sources.kit y ⦃ r => r.val = kitAt y.val ⦄ := by
  have := usize_max W
  unfold sources.kit sources.ROOM
  step with shl_lit 1#usize (by simp) as ⟨a, ha⟩
  simp at ha
  step as ⟨b, hb⟩
  step as ⟨r, hr⟩; simp [kitAt, hr, hb, ha]
theorem coin_spec : sources.coin y ⦃ r => r.val = coinAt y.val ⦄ := by
  have := usize_max W
  unfold sources.coin sources.ROOM
  step with shl_lit 2#usize (by simp) as ⟨a, ha⟩
  simp at ha
  step as ⟨b, hb⟩
  step as ⟨r, hr⟩; simp [coinAt, hr, hb, ha]
theorem verdicts_spec : sources.verdicts y ⦃ r => r.val = verdictsAt y.val ⦄ := by
  have := usize_max W
  unfold sources.verdicts
  step with kit_spec W y hy as ⟨a, ha⟩
  unfold kitAt at ha
  step as ⟨r, hr⟩; simp only [verdictsAt, kitAt]; scalar_tac
theorem step_spec : sources.step y ⦃ r => r.val = stepAt y.val ⦄ := by
  have := usize_max W
  unfold sources.step sources.ROOM sources.LABEL_BLOCKS
  step with shl_lit 3#usize (by simp) as ⟨a, ha⟩
  simp at ha
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨r, hr⟩; simp [stepAt, hr, hb, ha, hc]
include hi
theorem seed_spec : sources.seed y i ⦃ r => r.val = seedAt y.val i.val ⦄ := by
  have := usize_max W
  unfold sources.seed
  step with kit_spec W y hy as ⟨a, ha⟩
  unfold kitAt at ha
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨r, hr⟩; simp only [seedAt, kitAt]; scalar_tac
theorem keeper_key_spec : sources.keeper_key y i ⦃ r => r.val = keeperKeyAt y.val i.val ⦄ := by
  have := usize_max W
  unfold sources.keeper_key
  step with kit_spec W y hy as ⟨a, ha⟩
  unfold kitAt at ha
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨r, hr⟩; simp only [keeperKeyAt, kitAt]; scalar_tac
theorem keeper_blind_spec : sources.keeper_blind y i ⦃ r => r.val = keeperBlindAt y.val i.val ⦄ := by
  have := usize_max W
  unfold sources.keeper_blind
  step with kit_spec W y hy as ⟨a, ha⟩
  unfold kitAt at ha
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨r, hr⟩; simp only [keeperBlindAt, kitAt]; scalar_tac
theorem coin_key_spec : sources.coin_key y i ⦃ r => r.val = coinKeyAt y.val i.val ⦄ := by
  have := usize_max W
  unfold sources.coin_key
  step with coin_spec W y hy as ⟨a, ha⟩
  unfold coinAt at ha
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨r, hr⟩; simp only [coinKeyAt, coinAt]; scalar_tac
end
theorem gives_spec (k : seed_engine.keys.Keys) (w : Want) (U : U32) (without : U64) :
    sources.gives k w U without ⦃ r => (r = true ↔ U.val &&& w.owner.val = 0) ⦄ := by
  unfold sources.gives rule.ALL_SETS rule.holds
  step as ⟨i, hi⟩
  simp only [lift, bind_tc_ok, if_true, spec_ok, decide_eq_true_eq]
  rw [Nat.and_comm, ← UScalar.val_and]
  exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩

end Refine.Frazil.Sources

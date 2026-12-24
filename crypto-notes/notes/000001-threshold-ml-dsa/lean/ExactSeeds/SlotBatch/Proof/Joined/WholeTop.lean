import ExactSeeds.SlotBatch.Proof.Joined.WholeSwap
import ExactSeeds.SlotBatch.Proof.Joined.WholeCountsHost
import ExactSeeds.SlotBatch.Proof.Joined.WholeAnyWorld
/-! # The whole protocol: the steps put together -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Whole
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setup.Setting (Serves Wire price)
open Keys (Single low lowOn upper upper₀ desk₀ memory₀ Won single)
open scoped ENNReal

theorem key_ok (hm : Prep.Key.Design.Matched) {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {E C k} (f : S.Fits E C k) :
    S.X.Ok S.π.matching := by
  refine ⟨fun x z e => ?_, f.rings.1, f.rings.2.1, f.rings.2.2.1⟩
  obtain ⟨a, b, s, t, -⟩ := f.programs x z e
  obtain ⟨y, get⟩ := Option.ne_none_iff_exists'.1 b
  have p := (S.π.ok _ _ get).1
  refine ⟨?_, a⟩
  rw [Prep.Key.Design.Picker.matching, get, ← p]
  exact hm S.K f.design S.X y (p ▸ s) (p ▸ t)

theorem wholeReduces_of (hw : Prep.Key.Design.Realized) (hm : Prep.Key.Design.Matched) (core : Keys.Core) (h₁ : ToCells)
    (h₂ : CellsMirror) (h₃ : Around) (h₄ : ToTables) (h₅ : ToSingle) (h₆ : BackIs) : WholeReduces := by
  intro H E Γ G S Y P T F W C cap k r q apart δ η strong B m n ok fk fb fr reads keeps few cost
  obtain rfl := fk.matrix
  have given : Given Y C k δ apart := ⟨fk, fb, fr, reads⟩
  have w := whole_near (C := {S.E.plus}) (M := S.π.matching) (link := 1) ok T S.X F ⟨fk.design.setting, key_ok hm fk, fk.rings.2.2.2.1,
    fk.rings.2.2.2.2, .inl rfl, reads.key, mem_singleton_self _, fun U hU => by
      rw [mem_singleton.1 hU, fk.sets.2.1, fk.sets.2.2]; exact map_subset_map.2 fr.corrupt⟩ (S.π.world S.X)
    (fun B hB => hw S.K S.π S.X fk.design ⟨fk.rings.1, fk.rings.2.1, fk.rings.2.2.1, fun x z hz =>
      let ⟨a, b, c, d, _⟩ := fk.programs x z hz; ⟨a, b, c, d⟩⟩ k fk.rings.2.2.2.1 fk.rings.2.2.2.2 _ B m hB) W
    (whole Y W H C cap strong B) (WholeCounts.whole_counted keeps cap strong) (WholeCounts.whole_pairs keeps cap strong)
  have K := innerKeeps Γ G S Y P T F W B m n q keeps
  have δ0 := reads.key.pos
  have η0 : 0 ≤ η := le_trans (by unfold reading SeedEngine.Setting.readCost; positivity) (cost (S.K.expandA 0))
  let F' := cells Y H C cap strong
  have one (rho : Rho) (s : Pair) (j : ℕ) :
      mean (lawWith (Keys.right F' C (cell Y H C cap strong rho s) (image (S.K.expandA rho) s) j) (inner Y T F W B)
        (Keys.Right.start F' _)) (fun z => ind ((cell Y H C cap strong rho s).wins z.2.2.2.2.2 z.1.2.1 z.1.2.2)) ≤
      mean (lawWith (under (lowOn F' (single S H C cap strong rho s) (image (S.K.expandA rho) s) j) upper)
        (outer Y C T F W B) (upper₀ S, desk₀ S, fun _ => none, none))
        (fun z => ind ((single S H C cap strong rho s).wins z.2.2.2.2 z.1.1.2.1 z.1.1.2.2)) + .ofReal η := by
    obtain ⟨D, cD, qD, eD⟩ := h₃ Γ G S C F' rho (image (S.K.expandA rho) s) j _ m n K
    rw [eD, ← swap Γ G S Y C P T F W B, mean_lawWith_serve]
    refine ((h₄ Γ G S Y H C k δ apart cap strong rho s D n given cD (qD _ (inner_tight B))).trans
      (add_le_add (h₅ Γ G S Y H C k δ apart cap strong rho s D n given cD) le_rfl)).trans ?_
    rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by unfold SeedEngine.Setting.readCost; positivity)]
    exact add_le_add (eD _).ge (ENNReal.ofReal_le_ofReal ((add_comm _ _).le.trans (cost _)))
  have calls : (inner Y T F W B).Calls (onKeys Sum.isLeft) (n.batch.hashes + n.hashes) := (K.batchHashes.or K.hashes).of_le (by
    rintro (z | c) h
    · cases h
    · cases c
      case under kid x => rcases x with (z | z) | x <;> first | rfl | cases h
      all_goals cases h)
  have c := core Γ G S _ C k fk fr F' (cell Y H C cap strong) (fun rho s => (h₂ Γ G S Y H C cap strong rho s).some) _ r _
    (K.keyNames.mono Subset.rfl few) calls
  have a := h₁ Γ G S Y H C P T F W k δ apart cap strong B given
  rw [← swap Γ G S Y C P T F W B, mean_lawWith_serve] at a
  have b := h₆ Γ G S Y H C P T F W k δ apart cap strong r B given
  set L := (World.plain H S.K.expandA).env.law (game S.J H S.K.expandA C cap strong (toOne Y T F W H C r B)) True with hL
  have total : SeedEngine.Setting.streamed {S.E.plus} (Classical.arbitrary _) (S.π.world S.X)
      (SeedEngine.Setup.Setting.beneath T F Wire.opens (SeedEngine.Setup.Setting.wiredSimulator W) {S.E.plus}
        (whole Y W H C cap strong B)) True ≤
      (r + 1 : ℕ) * (L + .ofReal ((n.batch.hashes + n.hashes : ℕ) / 2 ^ 256) + .ofReal η) := by
    refine (a.trans c).trans ((sum_le_sum fun j _ => add_le_add (mean_mono _ fun rho _ => mean_mono _ fun s _ => one rho s j)
      le_rfl).trans ?_)
    simp only [mean_add_const, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
      mul_add, mul_add, add_right_comm]
    gcongr
  have fin : L ≠ ⊤ := PMF.apply_ne_top _ _
  have real : (SeedEngine.Setting.streamed {S.E.plus} (Classical.arbitrary _) (S.π.world S.X)
      (SeedEngine.Setup.Setting.beneath T F Wire.opens (SeedEngine.Setup.Setting.wiredSimulator W) {S.E.plus}
        (whole Y W H C cap strong B)) True).toReal ≤ (r + 1) * (L.toReal + (n.batch.hashes + n.hashes : ℕ) / 2 ^ 256 + η) := by
    refine (ENNReal.toReal_mono (by finiteness) total).trans (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top, ENNReal.toReal_add fin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal η0, ENNReal.toReal_natCast, Nat.cast_add r, Nat.cast_one]
  refine w.trans ?_
  unfold once price
  change _ ≤ _ + (r + 1) * (L.toReal + _ + η)
  linarith
end ExactSeeds.SlotBatch.Joined.Proof.Whole

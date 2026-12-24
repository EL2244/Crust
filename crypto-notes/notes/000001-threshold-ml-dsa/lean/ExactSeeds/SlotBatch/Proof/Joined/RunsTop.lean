import ExactSeeds.SlotBatch.Proof.Joined.RunsCore
import ExactSeeds.SlotBatch.Proof.Joined.Keys
import ExactSeeds.SlotBatch.Proof.Joined.Whole
/-! # The two reductions at a factor for joined runs -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open scoped ENNReal

namespace Keys
open Ends
theorem gameRuns_eq {Γ : Profile} {G : Engine Γ} (S : Suite Γ G) (H : Bytes → Out) (C : Finset G.H) (runs cap : ℕ) (strong : Bool)
    (B : S.Forger) : ((Prep.Key.simulated S.π.link S.K.reading S.K.expandA S.π.matching S.X).served
      (SeedEngine.Setting.frontBy S.X S.π.matching (SeedEngine.Setting.sampler S.K.tools)) (Bench.start S).sim).law (playRuns H C runs cap strong B) True =
    mean (lawWith (left (worlds S H C cap strong) C none 0) B (Left.start _)) fun z =>
      ind (z.2.1.1.joined C ≤ runs ∧ Won (worlds S H C cap strong) C z) := by
  have s : (stacked S).start = .pure (seen H C cap strong (Left.start (worlds S H C cap strong)).2).2 :=
    (congrArg _ ((congrArg _ (PMF.pure_map _ _)).trans (PMF.pure_map _ _))).trans (PMF.pure_map _ _)
  refine (Env.law_true _ _).trans ?_
  rw [show _ = _ from s, mean_pure]
  simp only [playRuns, ← serve_host, bind_pure_comp, Functor.map_map]
  refine (mean_lawWith_map _ _ _ _ _).trans ((mean_lawWith_serve _ _ _ _ _ _).trans ?_)
  have a := lawWith_abs (seen H C cap strong) (down_left H C cap strong) (B.serve (parties C) (memory₀ S))
    (Left.start (worlds S H C cap strong)).2
  refine (congrArg (mean · _) a.symm).trans ((mean_map _ _ _).trans ((mean_lawWith_serve _ _ _ _ _ _).trans ?_))
  rfl
end Keys

open Keys in
theorem runsReduce : RunsReduce := by
  intro H E Γ G S C cap k r strong B m n f g keeps
  obtain rfl := f.matrix
  have serves : S.π.Serves S.X := ⟨f.rings.1, f.rings.2.1, f.rings.2.2.1,
    fun x z hz => let ⟨a, b, c, d, _⟩ := f.programs x z hz; ⟨a, b, c, d⟩⟩
  have counts : m.Bound (playRuns H C (r + 1) cap strong B) :=
    KeyCounts.bound_map (fun z : (S.Kid × Bytes × Sig) × S.Memory × S.Worlds => z.2.1.joined C ≤ r + 1 ∧
      Wins H C cap strong z.2.1 z.1.1 ((z.2.2 z.1.1).elim (.start _) (·.1.1)) z.1.2.1 z.1.2.2)
      (KeyCounts.serve_counts (fun _ kid key x s => KeyCounts.quiet_apart kid key x s 0) keeps _)
  have d := Prep.keyRealized S.K S.π S.X f.design serves k f.rings.2.2.2.1 f.rings.2.2.2.2 _ (playRuns H C (r + 1) cap strong B) m counts
  have b0 := (statDist_nonneg _ _).trans d
  have calls : B.Calls (onKeys Sum.isLeft) (n.batch.hashes + n.hashes) :=
    (keeps.batchHashes.or keeps.hashes).of_le fun x => by
      rcases x with x | x
      · simp [onKeys]
      cases x with
      | under kid y => rcases y with (y | y) | y <;> simp [onKeys]
      | _ => simp [onKeys]
  have c := coreRuns f g (worlds S H C cap strong) (single S H C cap strong)
    (fun rho s => (mirrored Γ G S H C cap strong rho s).some) B r _ _ keeps.keyNames calls
  rw [← gameRuns_eq, sum_add_distrib, ← guessIs, sum_const, card_range, nsmul_eq_mul, ← mul_add] at c
  have a := (mean_le_add_excess ((SeedEngine.Setting.real S.X).law (playRuns H C (r + 1) cap strong B)) _ ind_le_one).trans
    (add_le_add le_rfl (excess_le_ofReal d))
  rw [mean_ind_true, mean_ind_true] at a
  have top : ((n.batch.hashes + n.hashes : ℕ) : ℝ≥0∞) / 2 ^ 256 ≠ ⊤ := ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp)
  have := toReal_le_add_ofReal (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, top⟩)) b0 (a.trans (add_le_add c le_rfl))
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (PMF.apply_ne_top _ _) top, ENNReal.toReal_div] at this
  rw [ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat, Nat.cast_succ] at this
  exact this.trans_eq (add_comm _ _)

namespace Whole
open SeedEngine.Setup.Setting (Serves Wire goal price wiredSimulator Top)
open Keys (Upper low lowOn upper upper₀ desk₀ memory₀ Won single)
open Cells
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (Y : S.Keyring) (H : Bytes → Out) (C : Finset G.H) (runs cap : ℕ) (strong : Bool)
  {P : SeedEngine.Setup.Setting} (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring) (B : S.Attacker W)
theorem wholeRuns_eq : wholeRuns Y W H C runs cap strong B = (fun r => r.2.1.joined C ≤ runs ∧
    Wins H C cap strong r.2.1 r.1.1 (r.2.2 r.1.1).1 r.1.2.1 r.1.2.2) <$> WholeCounts.served Y H C B := rfl
theorem calls_runs (o n) : (wholeRuns Y W H C runs cap strong B).Calls o n ↔ (whole Y W H C cap strong B).Calls o n := by
  rw [wholeRuns_eq, WholeCounts.whole_eq]
  exact ⟨fun h => h.of_map.map, fun h => h.of_map.map⟩
theorem cells_runs {k δ ways} (given : Given Y C k δ ways) :
    SeedEngine.Setting.streamed {S.E.plus} (Classical.arbitrary _) (S.π.world S.X)
      (SeedEngine.Setup.Setting.beneath T F Wire.opens (wiredSimulator W) {S.E.plus} (wholeRuns Y W H C runs cap strong B)) True ≤
    mean (lawWith (under (low (cells Y H C cap strong) none 0) upper) (outer Y C T F W B)
      (upper₀ S, desk₀ S, fun _ => none, False))
      fun z => ind (z.1.2.1.joined C ≤ runs ∧ Won (cells Y H C cap strong) C (z.1.1, z.1.2, z.2)) := by
  let φ (r : ((S.Kid × Bytes × Sig) × S.Memory × Unit) × S.Stores × Sim S) : ℝ≥0∞ :=
    ind (r.1.2.1.joined C ≤ runs ∧ Wins H C cap strong r.1.2.1 r.1.1.1 (r.2.1 r.1.1.1).1 r.1.1.2.1 r.1.1.2.2)
  have g := congrArg (mean · φ) (grounded Γ G S Y H C P T F W k δ ways cap strong B _ (stand Y H C cap strong) (opening S) given _
    (Back.salts none 0 _ (fun _ _ => rfl) fun kid key x e r hr => by
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      rfl) fun j h => h rfl)
  simp only [mean_map, mean_bind] at g
  refine le_of_eq ((PMF.bind_apply _ _ _).trans ?_)
  refine (congrArg (mean _) (funext fun g => ideal_eq _)).trans ((mean_beneath once _ _).trans ?_)
  refine Eq.trans (congrArg (mean _) (funext fun f => ?_)) (g.symm.trans ?_)
  · rw [wholeRuns_eq, served_eq, Functor.map_map, mean_lawWith_map]
    refine (mean_lawWith_serve _ _ _ _ _ _).trans ?_
    have a := lawWith_abs (fun u : S.Stores × (Front Y W × Hid Y) × Sim S => ((u.2.1, u.1), u.2.2))
      (shared_eq Y H C cap strong T F W) (B.serve (atop Y C W) (memory₀ S)) (Stores.start, (f, fun _ => none), opening S)
    exact Eq.symm ((congrArg (mean · _) a.symm).trans (mean_map _ _ _))
  · have a := lawWith_abs (fun u : Upper S × Keys.Ground (cells Y H C cap strong) => ((((u.1, u.2.1), ()), u.2.2.1) : Sim S × Cells Y))
      (apart_eq Y H C cap strong) (outer Y C T F W B) (upper₀ S, desk₀ S, fun _ => none, False)
    refine (congrArg (mean · _) a.symm).trans ((mean_map _ _ _).trans (congrArg _ (funext fun z => ?_)))
    simp only [φ, Wins, Won, cells, Forged, storesOf]
    cases z.2.2.2.1 z.1.1.1 <;> rfl
end Whole

open Whole Keys SeedEngine.Setup.Setting in
theorem wholeRunsReduce : WholeRunsReduce := by
  intro H E Γ G S Y P T F W C cap k r q apart δ η strong B m n ok fk fb fr reads keeps cost
  obtain rfl := fk.matrix
  have given : Given Y C k δ apart := ⟨fk, fb, fr, reads⟩
  have old := WholeCounts.whole_counted (H := H) (Y := Y) (C := C) keeps cap strong
  have same := calls_runs Y H C (r + 1) cap strong W B
  have w := whole_near (C := {S.E.plus}) (M := S.π.matching) (link := 1) ok T S.X F ⟨fk.design.setting,
    key_ok Prep.keyMatched fk, fk.rings.2.2.2.1, fk.rings.2.2.2.2, .inl rfl, reads.key, mem_singleton_self _, fun U hU => by
      rw [mem_singleton.1 hU, fk.sets.2.1, fk.sets.2.2]; exact map_subset_map.2 fr.corrupt⟩ (S.π.world S.X)
    (fun B hB => Prep.keyRealized S.K S.π S.X fk.design ⟨fk.rings.1, fk.rings.2.1, fk.rings.2.2.1, fun x z hz =>
      let ⟨a, b, c, d, _⟩ := fk.programs x z hz; ⟨a, b, c, d⟩⟩ k fk.rings.2.2.2.1 fk.rings.2.2.2.2 _ B m hB) W
    (wholeRuns Y W H C (r + 1) cap strong B)
    ⟨⟨(same _ _).2 old.1.1, (same _ _).2 old.1.2.1, (same _ _).2 old.1.2.2.1, (same _ _).2 old.1.2.2.2.1,
      few_map (few_serve WholeCounts.few_parties keeps.keyNames _)⟩, (same _ _).2 old.2⟩
    ((same _ _).2 (WholeCounts.whole_pairs keeps cap strong))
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
    obtain ⟨D, cD, qD, eD⟩ := around Γ G S C F' rho (image (S.K.expandA rho) s) j _ m n K
    rw [eD, ← swap Γ G S Y C P T F W B, mean_lawWith_serve]
    refine ((toTables Γ G S Y H C k δ apart cap strong rho s D n given cD (qD _ (inner_tight B))).trans
      (add_le_add (toSingle Γ G S Y H C k δ apart cap strong rho s D n given cD) le_rfl)).trans ?_
    rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by unfold SeedEngine.Setting.readCost; positivity)]
    exact add_le_add (eD _).ge (ENNReal.ofReal_le_ofReal ((add_comm _ _).le.trans (cost _)))
  have calls : (inner Y T F W B).Calls (onKeys Sum.isLeft) (n.batch.hashes + n.hashes) := (K.batchHashes.or K.hashes).of_le (by
    rintro (z | c) h
    · cases h
    · cases c
      case under kid x => rcases x with (z | z) | x <;> first | rfl | cases h
      all_goals cases h)
  have c := coreRuns fk fr F' (cell Y H C cap strong) (fun rho s => (cellsMirror Γ G S Y H C cap strong rho s).some) _ r _ _
    K.keyNames calls
  have a := cells_runs Y H C (r + 1) cap strong T F W B given
  rw [← swap Γ G S Y C P T F W B, mean_lawWith_serve] at a
  have b := backIs_of storeStep Γ G S Y H C P T F W k δ apart cap strong r B given
  set L := (World.plain H S.K.expandA).env.law (game S.J H S.K.expandA C cap strong (toOne Y T F W H C r B)) True with hL
  have total : SeedEngine.Setting.streamed {S.E.plus} (Classical.arbitrary _) (S.π.world S.X)
      (beneath T F Wire.opens (wiredSimulator W) {S.E.plus} (wholeRuns Y W H C (r + 1) cap strong B)) True ≤
      (r + 1 : ℕ) * (L + .ofReal ((n.batch.hashes + n.hashes : ℕ) / 2 ^ 256) + .ofReal η) := by
    refine (a.trans c).trans ((sum_le_sum fun j _ => add_le_add (mean_mono _ fun rho _ => mean_mono _ fun s _ => one rho s j)
      le_rfl).trans ?_)
    simp only [mean_add_const, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
      mul_add, mul_add, add_right_comm]
    gcongr
  have fin : L ≠ ⊤ := PMF.apply_ne_top _ _
  have real : (SeedEngine.Setting.streamed {S.E.plus} (Classical.arbitrary _) (S.π.world S.X) (beneath T F Wire.opens (wiredSimulator W)
      {S.E.plus} (wholeRuns Y W H C (r + 1) cap strong B)) True).toReal ≤ (r + 1) * (L.toReal + (n.batch.hashes + n.hashes : ℕ) / 2 ^ 256 + η) := by
    refine (ENNReal.toReal_mono (by finiteness) total).trans (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top, ENNReal.toReal_add fin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal η0, ENNReal.toReal_natCast, Nat.cast_add r, Nat.cast_one]
  refine w.trans ?_
  unfold keyTerms price
  change _ ≤ _ + (r + 1) * (L.toReal + _ + η)
  linarith
theorem runsCalls : RunsCalls := fun H _ _ _ Y _ W C runs cap strong B => Whole.calls_runs Y H C runs cap strong W B
end ExactSeeds.SlotBatch.Joined.Proof

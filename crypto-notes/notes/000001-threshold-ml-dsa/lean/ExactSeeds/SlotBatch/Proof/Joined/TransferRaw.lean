import ExactSeeds.SlotBatch.Proof.Joined.TransferRawSetUp
import ExactSeeds.SlotBatch.Proof.Joined.TransferRawShape
/-! # After an honest set-up on uniform functions the parties read uniform streams -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Transfer.Raw
open Finset Classical Function
open Common hiding shown
open SeedEngine.Setup SeedEngine.Setup.Setting SeedEngine.Setup.Proof SeedEngine.Setup.Proof.Feed SeedEngine.Setup.Proof.Stored
  SeedEngine.Setup.Proof.Net SeedEngine.Setup.Witness.Serving SeedEngine.Setup.Witness.Gating SeedEngine.Setup.Witness.Passing
open SeedEngine.Setting (Has asks give engine Real.first)
open GyreHelped.Links (Key)
open GyreHelped.Links.Kem (Seeds seeds)
open SeedEngine.Keyed.Proof
open scoped ENNReal BigOperators
open Suite (wholeChance meanChance afterSetUp)

variable {Γ : Profile} {G : SlotRuns.Engine Γ} {S : Suite Γ G} (Y : S.Keyring) (H : Bytes → Out) {α : Type} (B : S.Caller α) (φ : S.Test α)
/-- The chance of the test on the streams `g`. -/
def onStreams (g : Y.keying.Streams) : ℝ≥0∞ :=
  mean (lawWith (low S.X g) ((signer Y H ∅ B φ).via (reads g)) (opened S)) fun r => ind r.1
variable {P : Setting} (T : Serves S.E Y.keying P) (W : P.Wiring)
include W in
theorem mean_onStreams {δ apart} (r : Y.Reads δ apart) : mean (unif Y.keying.Streams) (onStreams Y H B φ) = onRaw Y H B φ := by
  let V' : S.E.Use ⊕ Y.keying.Other → Type := Two Y.Raw₀ Y.keying.Out
  let ι : S.E.Use ⊕ Y.keying.Other → Y.keying.Label := Sum.map id fun x => (Y.name x.1 x.2, x)
  have hι : Injective ι := Sum.map_injective.2 ⟨injective_id, fun _ _ h => congrArg Prod.snd h⟩
  let e : ∀ y, Y.keying.Ans (ι y) ≃ V' y := fun | .inl _ => .refl _ | .inr _ => .refl _
  have : ∀ y, Fintype (V' y) := fun | .inl u => Y.raw₀ u | .inr x => Y.keying.out x
  have : ∀ y, Nonempty (V' y) := fun | .inl u => Y.some₀ u | .inr x => Y.keying.out' x
  let ψ (w : (y : _) → V' y) : ℝ≥0∞ := mean (lawWith (asked Y fun u => w (.inl u)) (played Y H (fun x => w (.inr x)) B φ) (opened S))
    fun r => ind r.1
  have a : onStreams Y H B φ = fun g => ψ fun y => e y (g (ι y)) := funext fun g => by
    rw [onStreams, signer_reads Y H W r]; rfl
  let s : (Raw₀ Y × Raw₁ Y) ≃ ((y : _) → V' y) :=
    ⟨fun x => fun | .inl u => x.1 u | .inr u => x.2 u, fun w => (fun u => w (.inl u), fun u => w (.inr u)), fun _ => rfl,
      fun w => funext fun y => by cases y <;> rfl⟩
  rw [a, mean_pick hι e ψ _ _ inferInstance inferInstance, ← mean_unif_congr s, mean_unif_prod]
  rfl

variable (τ : P.Terms) (run : P.H → P.Id) (c₀ : W.κ.CT)
/-- The chance on fixed functions, keys, links and answers of the hash. -/
def onAll (F : P.Dg → Y.keying.Fn) (F' : P.K → P.Known) (z : Seeds W.κ P.H P.Slot) (hash : P.Pairing Key → P.K) : ℝ≥0∞ :=
  mean (lawWith (net { W with F := F' } z hash) (above T S.X F (do
      (sending (W := { W with F := F' }) τ run c₀).via fun c => .ask (.inl (.inl c)) .ret
      admitEach (fun j => run (T.same j)) univ.toList
      (signer Y H ∅ B φ).via (lift P))) (fun _ => none, blank P P.K)) fun r => ind r.1
theorem chance_eq (F F') : wholeChance H ∅ Y T F { W with F := F' } (afterSetUp Y T _ τ run c₀ B) φ =
    (mean (seeds W.κ (Slot.host (G := P))) fun z => mean (Stored.tables fun _ : P.Pairing Key => P.K) fun hash =>
      onAll Y H B φ T W τ run c₀ F F' z hash).toReal :=
  (congrArg (fun A => wired (above T S.X F A)) (whole_shape Y H ∅ T { W with F := F' } τ run c₀ B φ)).trans (wired_eq _)
variable {W τ run} in
theorem onAll_eq (ok : P.Ok) (hon : ∀ j ∈ P.holders τ, j ∉ P.corrupt) (fit : T.fits τ) (inj : Set.InjOn run (P.holders τ)) (j₀ : S.E.H)
    (F F') {z : Seeds W.κ P.H P.Slot} (good : ∀ x : P.Slot, W.κ.decaps (z.keys x.host).2 (z.links x).1 = (z.links x).2) (hash) :
    onAll Y H B φ T W τ run c₀ F F' z hash = mean (firstRound W τ run z hash) fun r =>
      let n := P.hashName (naming τ (salted r.1))
      onStreams Y H B φ (streamsOf T j₀ n (pairKey τ run z hash T n) (setKey { W with F := F' } τ run z hash T (salted r.1)) F F') := by
  let W' : P.Wiring := { W with F := F' }
  have mem (j) : T.same j ∈ P.holders τ := T.all τ fit ▸ mem_map_of_mem _ (mem_univ j)
  rw [onAll, above, aside, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve]
  refine (mean_lawWith_seq ..).trans ((congrArg (mean · _) (host_messages T F _ _ _ _ _ _)).trans ((mean_map ..).trans ?_))
  rw [sending_eq, via_bind, mean_lawWith_seq, ← firstRound_eq W τ run z hash F']
  refine mean_congr _ fun r hr => (mean_congr _ fun r' hr' => ?_).trans (mean_const _ _)
  have st := rest_kept (W := W') c₀ hash ok hon inj good (salted r.1) (firstRound_salted (W := W') hash hon inj hr) r' hr'
  exact after_admit T F _ (look_still (W := W') z hash _ r'.2) (n := P.hashName (naming τ (salted r.1)))
    (fun j => ⟨_, by simp only [SeedEngine.Setup.Witness.Passing.shown, st _ (mem j)]; rfl, rfl, fit, rfl⟩) _ (value_eq (W := W') hash ok T F fit st j₀) j₀ _ _ ind
end Raw
open Raw Finset Classical Common SeedEngine.Setup SeedEngine.Setup.Setting SeedEngine.Setup.Proof.Stored
open GyreHelped.Links.Kem (seeds)
open scoped ENNReal BigOperators

theorem toRaw : ToRaw := by
  intro H Γ G S Y P T W k τ run c₀ α B φ ok g fit inj
  have hon : ∀ j ∈ P.holders τ, j ∉ P.corrupt := fun j hj c => by
    obtain ⟨l, -, rfl⟩ := mem_map.1 (T.all τ fit ▸ hj)
    have := (T.corrupt l).1 c
    rw [g.keys.sets.2.1, map_empty] at this
    exact notMem_empty _ this
  obtain ⟨j₀⟩ : Nonempty S.E.H := by
    have := g.runs.profile.online
    exact ⟨S.holder ⟨0, by omega⟩⟩
  let Z := seeds W.κ (Slot.host (G := P))
  let U := SeedEngine.Setup.Proof.Stored.tables fun _ : P.Pairing GyreHelped.Links.Key => P.K
  let x (F) (F') : ℝ≥0∞ := mean Z fun z => mean U fun hash => onAll Y H B φ T W τ run c₀ F F' z hash
  have le (F F' z hash) : onAll Y H B φ T W τ run c₀ F F' z hash ≤ 1 := mean_le _ fun _ _ => ind_le_one _
  have le' (F F') : x F F' ≤ 1 := mean_le _ fun _ _ => mean_le _ fun _ _ => le ..
  obtain ⟨i, j, e⟩ : ∃ i j, Suite.meanChance H ∅ Y T W τ run c₀ B φ =
      (mean (@unif _ i inferInstance) fun F => mean (@unif _ j inferInstance) (x F)).toReal :=
    ⟨_, _, expect_twice _ _ x le' (chance_eq Y H B φ T W τ run c₀)⟩
  have f : 0 ≤ W.κ.failure := ENNReal.toReal_nonneg
  rw [e, sub_le_iff_le_add]
  refine toReal_le_add_ofReal (mean_ne_top _ fun _ => mean_le _ fun _ _ => le' ..) (by positivity) ?_
  have swap : (mean (@unif _ i inferInstance) fun F => mean (@unif _ j inferInstance) (x F)) = mean Z fun z => mean U fun hash =>
      mean (@unif _ j inferInstance) fun F' => mean (@unif _ i inferInstance) fun F => onAll Y H B φ T W τ run c₀ F F' z hash :=
    (mean_comm ..).trans ((mean_congr _ fun F' _ => mean_comm ..).trans ((mean_comm ..).trans (mean_congr _ fun z _ =>
      (mean_congr _ fun F' _ => mean_comm ..).trans (mean_comm ..))))
  rw [swap, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← mean_const Z (onRaw Y H B φ)]
  refine (mean_le_add_bad _ (B := fun z => ∃ x ∈ univ, W.κ.decaps (z.keys (Slot.host x)).2 (z.links x).1 ≠ (z.links x).2)
    (fun _ => mean_le _ fun _ _ => mean_le _ fun _ _ => mean_le _ fun _ _ => ind_le_one _) fun z _ good => ?_).trans
    (add_le_add le_rfl ((mean_ind_exists_le ..).trans_eq ?_))
  · push Not at good
    refine le_mean _ fun hash _ => ge_of_eq ?_
    simp only [onAll_eq Y H B φ T c₀ ok hon fit inj j₀ _ _ fun x => good x (mem_univ _)]
    refine (mean_congr _ fun F' _ => mean_comm ..).trans ((mean_comm ..).trans ((mean_congr _ fun r _ => ?_).trans (mean_const _ _)))
    exact (mean_streams T j₀ _ _ (fun F' => setKey { W with F := F' } τ run z hash T (salted r.1)) _ ..).trans
      (mean_onStreams Y H B φ W g.reads)
  · simp only [Z, GyreHelped.Links.Kem.fails, sum_const, card_univ, nsmul_eq_mul]
end ExactSeeds.SlotBatch.Joined.Proof.Transfer

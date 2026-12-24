import ExactSeeds.SlotSpecified.Proof.CoreRun
import ExactSeeds.SlotSpecified.Proof.CoreGood
import ExactSeeds.SlotSpecified.Proof.CoreHit
import ExactSeeds.SlotBatch.Proof.Joined.KeysCore
/-! # Many keys: from the ideal key generation to one key -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof.Many
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call User Hash)
open Joined.Proof.Keys (Desk base stepWith step_draw step_none fresh base_grows memory₀ upper₀ few_inv coupled_support)
open Prep.Key (generating)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {P : SeedEngine.Setup.Setting} {B : Type} {RB : B → Type}
  {F : Family Z} {C : Finset G.H}

/-- The call is the draw of number k. -/
def Plants (k : ℕ) (c : Low Z) (d : Desk S) : Prop :=
  ∃ rid, c = .inl (.inr (.draw rid)) ∧ d.1.2 rid = none ∧ (∃ R ∈ d.1.1.records rid, R.Joined) ∧ d.2.length = k
theorem low_same (o o' k) (c : Low Z) (z : Ground F) (h : ¬ Plants k c z.1.1) : low F o k c z = low F o' k c z := by
  obtain ⟨⟨⟨⟨s, v⟩, l⟩, T⟩, w, hit⟩ := z
  rcases c with (c | c) | c
  · rfl
  · suffices e : stepWith o k (.inr c) ((s, v), l) = stepWith o' k (.inr c) ((s, v), l) by simp only [low, base, under, e]
    simp only [stepWith]
    split
    · rename_i a
      obtain ⟨e, a₁, a₂⟩ := a.choose_spec
      have : l.length ≠ k := fun c => h ⟨_, congrArg (fun x => Sum.inl (Sum.inr x)) e, a₁, a₂, c⟩
      simp only [if_neg this]
    · rfl
  · rfl
theorem low_plants {k} {c : Low Z} {z : Ground F} (h : Plants k c z.1.1) :
    low F none k c z = fresh.bind (fun y => low F (some y) k c z) ∧ ∀ y, ∀ r ∈ (low F (some y) k c z).support, k < r.2.1.1.2.length := by
  obtain ⟨⟨⟨⟨s, v⟩, l⟩, T⟩, w, hit⟩ := z
  obtain ⟨rid, rfl, a₁, a₂, a₃⟩ := h
  dsimp only at a₁ a₂ a₃
  have e (o : Option (Rho × Pair)) : base o k (.inr (.draw rid)) (((s, v), l), T) = (o.elim fresh PMF.pure).map fun y =>
      (some (y.1, Common.image (S.K.expandA y.1) y.2), ((s, update v rid (some y)), l ++ [rid]), T) := by
    refine (congrArg (fun p => (lawWith _ p T).map _) (step_draw o k rid s v l)).trans (ext_mean fun φ => ?_)
    rw [if_pos ⟨a₁, a₂⟩, if_pos a₃]
    simp only [generating, if_pos a₂, update_self, update_idem, mean_map, mean_lawWith_map, mean_lawWith_seq, mean_lawWith_pure]
    cases o with
    | some y => exact (mean_pure _ _).trans (mean_pure y fun a =>
        φ (some (a.1, Common.image (S.K.expandA a.1) a.2), ((s, update v rid (some a)), l ++ [rid]), T)).symm
    | none =>
      refine (mean_bind _ _ _).trans (Eq.trans ?_ (mean_bind _ _ _).symm)
      refine congrArg _ (funext fun a => (mean_bind _ _ _).trans (Eq.trans ?_ (mean_map _ _ _).symm))
      exact congrArg _ (funext fun b => mean_pure _ _)
  refine ⟨(congrArg (PMF.map _) (e none)).trans (ext_mean fun φ => ?_), fun y r hr => ?_⟩
  · rw [mean_bind, mean_map, mean_map]
    refine congrArg _ (funext fun y => Eq.symm ((congrArg (mean · φ) (congrArg (PMF.map _) (e (some y)))).trans ?_))
    simp only [mean_map, Option.elim, mean_pure]
  · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (e _ ▸ hx)
    simp [← a₃]
theorem low_late (o o') {k} {α : Type} (p : Prog (Low Z) (Low.Ans Z) α) {z : Ground F} (h : k < z.1.1.2.length) :
    lawWith (low F o k) p z = lawWith (low F o' k) p z := by
  refine lawWith_congr (Inv := fun z : Ground F => k < z.1.1.2.length) (fun c z h => low_same _ _ _ c z fun ⟨_, _, _, _, e⟩ => h.ne' e)
    (fun c z h r hr => ?_) p h
  rcases c with c | y <;> obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exacts [h.trans_le (base_grows c _ y hy).order.length_le, h]
/-- The key of one draw may be drawn at the start. -/
theorem low_early {k} {α : Type} (p : Prog (Low Z) (Low.Ans Z) α) (z : Ground F) (φ : α × Ground F → ℝ≥0∞) :
    mean (lawWith (low F none k) p z) φ = mean fresh fun y => mean (lawWith (low F (some y) k) p z) φ := by
  induction p using Prog.induction_do generalizing z with
  | hp a => simp only [mean_lawWith_pure, mean_const]
  | hs β l f ih => simp only [mean_lawWith_sample_seq, ih]; exact mean_comm _ _ _
  | hc x f ih =>
    simp only [mean_lawWith_call_seq]
    by_cases h : Plants k x z.1.1
    · rw [(low_plants h).1, mean_bind]
      exact congrArg _ (funext fun y => mean_congr _ fun r hr => by rw [low_late none (some y) _ ((low_plants h).2 y r hr)])
    · simp only [ih, low_same (some _) none k x z h]
      exact mean_comm _ _ _
theorem left_early {φ : Type} (Φ : Filter Z P RB φ) (f : φ) {k} {α : Type} (A : Prog (Act Z P B) (Act.Ans RB) α)
    (ψ : α × Left φ F → ℝ≥0∞) : mean (lawWith (left Φ C F none k) A (Left.start F f)) ψ =
      mean fresh fun y => mean (lawWith (left Φ C F (some y) k) A (Left.start F f)) ψ := by
  have e (o) : mean (lawWith (left Φ C F o k) A (Left.start F f)) ψ =
      mean (lawWith (low F o k) (((A.serve (atop RB C) (memory₀ S)).serve (routed Φ) f).serve upper (upper₀ S)) (Left.start F f).2.2.2)
        fun r => ψ (r.1.1.1.1, r.1.1.1.2, r.1.1.2, r.1.2, r.2) :=
    ((mean_lawWith_serve _ _ _ _ _ _).trans ((mean_lawWith_serve (under (low F o k) upper) (routed Φ) (A.serve (atop RB C) (memory₀ S)) f
      (Left.start F f).2.2 fun r => ψ (r.1.1.1, r.1.1.2, r.1.2, r.2)).trans
      (mean_lawWith_serve _ _ _ _ _ fun r => ψ (r.1.1, r.1.2, r.2)))).symm
  simp only [e]
  exact low_early _ _ _
end ExactSeeds.SlotBatch.Joined.Specified.Proof.Many

namespace ExactSeeds.SlotBatch.Joined.Specified.Proof
open Classical Finset Function Common Many
open Joined.Proof.Keys (base step_none fresh few_inv coupled_support)

theorem core : Core := by
  intro Γ G S Z P B RB E C k' fit _ φ Φ f F O M A r q few calls
  have good (o k) := good_stays (F := F) (o := o) (k := k) (Φ := Φ) fit f
  have split : mean (lawWith (left Φ C F none 0) A (Left.start F f)) (fun z => ind (Won C F z)) ≤
      ∑ k ∈ range (r + 1), mean (lawWith (left Φ C F none 0) A (Left.start F f)) fun z =>
        ind (Won C F z ∧ z.2.2.2.2.1.1.2[k]? = some z.1.1.1) := by
    refine (mean_ind_mono _ fun z hz w => ?_).trans (mean_ind_exists_le _ _ _)
    obtain ⟨N, hN, h⟩ := few_inv (good none 0).2 few (good none 0).1 z hz
    obtain ⟨j, hj, e⟩ := (won_drawn h w).2
    exact ⟨j, mem_range.2 (hj.trans_le hN), w, e⟩
  refine split.trans (sum_le_sum fun k _ => ?_)
  rw [show left Φ C F none 0 = left Φ C F none k by unfold left low base; rw [step_none 0 k]]
  refine (mean_le_add_bad _ (B := fun z => z.2.2.2.2.2.2) (g' := fun z => ind ((Won C F z ∧ z.2.2.2.2.1.1.2[k]? = some z.1.1.1) ∧
    ¬ z.2.2.2.2.2.2)) (fun _ => ind_le_one _) fun z _ h => ind_mono fun w => ⟨w, h⟩).trans
    (add_le_add ?_ (hit_rare F Φ (good none k).1 (good none k).2 calls))
  rw [left_early, fresh, mean_bind]
  refine mean_mono _ fun rho _ => ?_
  rw [mean_map]
  refine mean_mono _ fun s _ => ?_
  have c := coupled_support (runs_beside (M rho s) k Φ f (good none k).1 (good _ k).2 A) (few_inv (good _ k).2 few (good none k).1)
  refine (c _ _ (fun _ => ind_le_one _) fun z v ⟨⟨N, _, h⟩, rel⟩ => ind_mono fun ⟨⟨w, p⟩, miss⟩ => ?_).trans_eq (by
    rw [one_mul, add_zero]; rfl)
  obtain (b | ⟨rid, R, p', hR, sp⟩) | ⟨e, b⟩ := rel
  · exact absurd b miss
  · obtain rfl := Option.some.inj (p.symm.trans p')
    exact absurd sp ((won_drawn h w).1 R hR)
  · exact e ▸ won_single b w p
end ExactSeeds.SlotBatch.Joined.Specified.Proof

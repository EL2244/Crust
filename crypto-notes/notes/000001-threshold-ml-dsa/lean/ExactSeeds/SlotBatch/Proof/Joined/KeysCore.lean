import ExactSeeds.SlotBatch.Proof.Joined.KeysRun
import ExactSeeds.SlotBatch.Proof.Joined.KeysGood
import ExactSeeds.SlotBatch.Proof.Joined.KeysHit
/-! # Many keys: from the ideal key generation to one key -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Keys
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call User Hash)
open Prep.Key (generating)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {F : Family S} {C : Finset G.H}

/-- A seed and a key. -/
def fresh : PMF (Rho × Pair) := (unif Rho).bind fun rho => Stock.key.map (rho, ·)
theorem step_none (k k' : ℕ) : stepWith (S := S) none k = stepWith none k' := by
  funext c ⟨⟨s, v⟩, l⟩
  rcases c with c | c
  · rfl
  · simp only [stepWith]
    split
    · rename_i h
      have e : update v h.choose none = v := update_eq_self_iff.2 h.choose_spec.2.1.symm
      simp only [e, ite_self]
    · rfl
/-- The call is the draw of number `k`. -/
def Plants (k : ℕ) (c : Low S) (d : Desk S) : Prop :=
  ∃ rid, c = .inl (.inr (.draw rid)) ∧ d.1.2 rid = none ∧ (∃ R ∈ d.1.1.records rid, R.Joined) ∧ d.2.length = k
theorem low_same (o o' k) (c : Low S) (z : Ground F) (h : ¬ Plants k c z.1.1) : low F o k c z = low F o' k c z := by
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
theorem low_plants {k} {c : Low S} {z : Ground F} (h : Plants k c z.1.1) :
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
theorem low_late (o o') {k} {α : Type} (p : Prog (Low S) (Low.Ans S) α) {z : Ground F} (h : k < z.1.1.2.length) :
    lawWith (low F o k) p z = lawWith (low F o' k) p z := by
  refine lawWith_congr (Inv := fun z : Ground F => k < z.1.1.2.length) (fun c z h => low_same _ _ _ c z fun ⟨_, _, _, _, e⟩ => h.ne' e)
    (fun c z h r hr => ?_) p h
  rcases c with c | ⟨kid, key, x⟩ <;> obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exacts [h.trans_le (base_grows c _ y hy).order.length_le, h]
/-- The key of one draw may be drawn at the start. -/
theorem low_early {k} {α : Type} (p : Prog (Low S) (Low.Ans S) α) (z : Ground F) (φ : α × Ground F → ℝ≥0∞) :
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
theorem left_early {k} {α : Type} (B : S.Caller α) (φ : α × Left F → ℝ≥0∞) :
    mean (lawWith (left F C none k) B (Left.start F)) φ = mean fresh fun y => mean (lawWith (left F C (some y) k) B (Left.start F)) φ := by
  have e (o) : mean (lawWith (left F C o k) B (Left.start F)) φ =
      mean (lawWith (low F o k) ((B.serve (parties C) (memory₀ S)).serve upper (upper₀ S)) (Left.start F).2.2)
        fun r => φ (r.1.1.1, r.1.1.2, r.1.2, r.2) :=
    ((mean_lawWith_serve _ _ _ _ _ _).trans (mean_lawWith_serve _ _ _ _ _ fun r => φ (r.1.1, r.1.2, r.2))).symm
  simp only [e]
  exact low_early _ _ _

theorem core : Core := by
  intro Γ G S E C k' f g F O M B r q few calls
  have good := goodStays Γ G S E C k' f g F
  have split : mean (lawWith (left F C none 0) B (Left.start F)) (fun z => ind (Won F C z)) ≤
      ∑ k ∈ range (r + 1), mean (lawWith (left F C none 0) B (Left.start F)) fun z =>
        ind (Won F C z ∧ z.2.2.2.1.1.2[k]? = some z.1.1.1) := by
    refine (mean_ind_mono _ fun z hz w => ?_).trans (mean_ind_exists_le _ _ _)
    obtain ⟨N, hN, h⟩ := few_inv (good none 0).2 few (good none 0).1 z hz
    obtain ⟨j, hj, e⟩ := (won_drawn h w).2
    exact ⟨j, mem_range.2 (hj.trans_le hN), w, e⟩
  refine split.trans (sum_le_sum fun k _ => ?_)
  rw [show left F C none 0 = left F C none k by unfold left low base; rw [step_none 0 k]]
  refine (mean_le_add_bad _ (B := fun z => z.2.2.2.2.2) (g' := fun z => ind ((Won F C z ∧ z.2.2.2.1.1.2[k]? = some z.1.1.1) ∧
    ¬ z.2.2.2.2.2)) (fun _ => ind_le_one _) fun z _ h => ind_mono fun w => ⟨w, h⟩).trans
    (add_le_add ?_ (hitRare_of goodStays Γ G S E C k' f g F k _ B q calls))
  rw [left_early, fresh, mean_bind]
  refine mean_mono _ fun rho _ => ?_
  rw [mean_map]
  refine mean_mono _ fun s _ => ?_
  have c := coupled_support (runs_beside (M rho s) k (good none k).1 (good _ k).2 B) (few_inv (good _ k).2 few (good none k).1)
  refine (c _ _ (fun _ => ind_le_one _) fun z v ⟨⟨N, _, h⟩, rel⟩ => ind_mono fun ⟨⟨w, p⟩, miss⟩ => ?_).trans_eq (by
    rw [one_mul, add_zero])
  obtain (b | ⟨rid, R, p', hR, sp⟩) | ⟨e, b⟩ := rel
  · exact absurd b miss
  · obtain rfl := Option.some.inj (p.symm.trans p')
    exact absurd sp ((won_drawn h w).1 R hR)
  · exact e ▸ won_single b w p
end ExactSeeds.SlotBatch.Joined.Proof.Keys

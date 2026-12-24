import MoulinHelped.Fallback.Proof.Steps
import MoulinHelped.Fallback.Statement
import MoulinHelped.Proof.AllNames
/-! Each failure gives a finding, for the coordinator that picks the kind. -/
open Common.Hop Shared.Gauss Moulin
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback
open Classical Finset Shared.Games Moulin.Proof Common Find MoulinHelped.Packed.Bound MoulinHelped.Packed
open scoped ENNReal
variable {G : Setup} {α β : Type}

section
variable {U : Above G} {μ : Mode G (Laws U)} (t : Task G) (b : BatchSeen G) (i : Party G) (S : Finset (Party G)) (c : Party G → ℕ)
theorem seen_some (p : PostCommit G β) (v x new opens c due m) (z : St U) :
    Gives μ (seenAfterCommit t i S p v x new opens c due) m z fun r _ _ => ∀ f ∈ r.getLeft?, f.Nonempty :=
  (gives_of_map (same_late t i S p v x new opens c due ▸ late_some t i S p v x new opens c due m z)).mono fun r _ _ h f hf => h f (by
    rcases r with r | r <;> cases hf; rfl)
theorem phases_some (n : ℕ) : ∀ p signed M m (z : St U),
    Gives μ (phases t b i S c n p signed M) m z fun r _ _ => ∀ f ∈ r.1.1, f.Nonempty := by
  induction n with
  | zero => exact fun _ _ _ _ _ => Gives.pure nofun
  | succ n ih =>
    intro p signed M m z
    rw [phases_succ]
    refine Gives.bind (gives_all _ _ _ fun a m' z' => ?_)
    split
    · refine Gives.bind (Gives.mono (Q := fun r _ _ => ∀ f ∈ r.1, f.Nonempty) ?_ fun r m'' z'' hr => ?_)
      · unfold onePhase
        split_ifs
        · exact Gives.map (seen_some t i S _ _ _ _ _ _ _ _ _)
        · exact Gives.map ((same_four t i S _ _ _ _ _).gives (brief_some t i S _ _ _ _ _ m' z'))
      by_cases e : r.1.isSome
      · rw [if_pos e]; exact Gives.pure hr
      · rw [if_neg e]; exact Gives.bind (gives_all _ _ _ fun _ _ _ => ih _ _ _ _ _)
    · exact Gives.pure nofun
theorem batchTail_some (key n M a m) (z : St U) : Gives μ (Fallback.batchTail t i key n M a) m z fun r _ _ => ∀ f ∈ r.1.1, f.Nonempty ∨ a = .inl f := by
  rcases a with y | ⟨κ, h, c⟩
  · exact Gives.pure fun f hf => by cases hf; exact Or.inr rfl
  · refine Gives.bind ((seen_some _ i _ _ _ _ _ _ _ _ m z).mono fun r m' z' hr => ?_)
    split
    · exact (phases_some _ _ i _ _ n _ false M m' z').mono fun r' _ _ h f hf => Or.inl (h f hf)
    · exact Gives.pure fun f hf => Or.inl (hr f hf)
theorem keepsMine_of_map {p : Coordinator G α} {f : α → β} (h : KeepsMine μ (f <$> p)) : KeepsMine μ p := fun m z hs hm => gives_of_map (h m z hs hm)
variable (hG : G.Ok) (hρ : Fitting (G := G) Task.plan)
include hG hρ
theorem keepsMine_phases (n : ℕ) : ∀ p signed M, KeepsMine μ (phases t b i S c n p signed M) := by
  induction n with
  | zero => exact fun _ _ _ => keepsMine_pure _
  | succ n ih =>
    intro p signed M
    rw [phases_succ]
    refine keepsMine_bind hG hρ (keepsMine_hear hG hρ _) fun a => ?_
    split
    · refine keepsMine_bind hG hρ ?_ fun r => ?_
      · unfold onePhase
        split_ifs
        · exact keepsMine_map _ (keepsMine_of_map (same_late t i S _ _ _ _ _ _ _ ▸ keepsMine_late hG hρ t i S _ _ _ _ _ _ _ fun j => keepsMine_move hG hρ _))
        · exact keepsMine_map _ fun m z hs hm => (same_four t i S _ _ _ _ _).gives (keepsMine_brief hG hρ t i S _ _ _ _ _ (fun j => keepsMine_move hG hρ _) m z hs hm)
      by_cases e : r.1.isSome
      · rw [if_pos e]; exact keepsMine_pure _
      · rw [if_neg e]; exact keepsMine_bind hG hρ (keepsMine_oracles _) fun _ => ih _ _ _
    · exact keepsMine_pure _
end
theorem keepsMine_batch {U : Above G} {μ : Mode G (Laws U)} (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (S : List (Party G)) (i key K n M) :
    KeepsMine μ (batch S i key K n M) := by
  rw [Fallback.batch_eq]
  refine keepsMine_bind hG hρ (keepsMine_early hG hρ _ key _ {} {} 0) fun a => ?_
  rcases a with y | ⟨κ, h, c⟩
  · exact keepsMine_pure _
  refine keepsMine_bind hG hρ (keepsMine_of_map (same_late _ i _ _ _ _ _ _ _ _ ▸ keepsMine_late hG hρ _ i _ _ _ _ _ _ _ _ fun j => keepsMine_move hG hρ _)) fun r => ?_
  split
  · exact keepsMine_phases _ _ i _ _ hG hρ n _ _ _
  · exact keepsMine_pure _

theorem batch_le_early (g : Oracles) (B : Cheaters G) (S : List (Party G)) (i : Party G) (key : KeyInfo) (K : Size) (n : ℕ) (M : Memory G) (m : CoordRuns G)
    (b : B.σ) (z : St (later G g)) :
    hubChance g B (batch S i key K n M) m b (fun y => ∃ f ∈ y.1.1, ¬ f.Nonempty) z ≤
      hubChance g B (coordBeforeCommit (.batch S.toFinset key K) key ((Task.batch S.toFinset key K).plan.party (.batch S.toFinset key K) i)
        {} {} 0) m b (fun y => ∃ f, y = .inl f ∧ ¬ f.Nonempty) z := by
  unfold hubChance runsBeside
  rw [Fallback.batch_eq, StateT.run_bind, serve_bind', Tool.Hyb.val_bind]
  unfold Hop.val
  refine Tool.Hyb.avg_mono _ fun r => ?_
  rcases r with ⟨⟨⟨a, m'⟩, b'⟩, z'⟩
  cases a with
  | inl f =>
    dsimp only
    have e : StateT.run (Fallback.batchTail (Task.batch S.toFinset key K) i key n M (Sum.inl f)) m' = pure (((some f, false), M), m') := rfl
    rw [e]
    show avg (PMF.pure _) _ ≤ _
    rw [avg_pure]
    by_cases hf : f.Nonempty <;> simp [hf]
  | inr k =>
    refine le_trans (le_of_eq ?_) zero_le
    dsimp only
    refine avg_zero_of_support _ _ fun r hr => ?_
    have hw := Wp.sound B (Fallback.batchTail_some (μ := realMode G g) (Task.batch S.toFinset key K) i key n M (.inr k) m' z') b' r hr
    rw [if_neg]
    push Not
    intro f hf
    exact (hw f hf).resolve_right (by simp)

theorem batch_pairs (g : Oracles) (B : Cheaters G) (S : List (Party G)) (i : Party G) (key : KeyInfo) (K : Size) (n : ℕ) (M : Memory G) (m : CoordRuns G)
    (b : B.σ) (z : St (later G g)) :
    hubChance g B (batch S i key K n M) m b (fun y => ∃ f ∈ y.1.1, ∃ e ∈ f.disputes, 2 < #e) z = 0 := by
  have h1 : Find.Always (fun r : ((Option (Finding G) × Bool) × Memory G) × CoordRuns G => ¬ ∃ f ∈ r.1.1.1, ∃ e ∈ f.disputes, 2 < #e)
      (batch S i key K n M m) := by
    refine always_mono ?_ _ (Fallback.batch_good i S key K n M m)
    rintro r hr ⟨f, hf, e, he, h2⟩
    exact absurd (hr f hf e he) (by omega)
  unfold hubChance runsBeside
  convert val_zero (step Task.plan (realMode G g)) (fun r : (((Option (Finding G) × Bool) × Memory G) × CoordRuns G) × B.σ =>
    ∃ f ∈ r.1.1.1.1, ∃ e ∈ f.disputes, 2 < #e) _ z (always_serve _ _ _ h1)
  rfl

def FindBatch' : Prop := ∀ (G : Setup) (g : Oracles) (B : Cheaters G) (S : List (Party G)) (i : Party G) (key : KeyInfo) (K : Size) (n : ℕ)
  (M : Memory G) (m : CoordRuns G) (b : B.σ) (z : St (later G g)), G.Ok → Few (.batch S.toFinset key K) → i ∈ (Task.batch S.toFinset key K).holders →
  (∃ j ∈ S, j ∉ G.corrupt) → Reaches g (.empty, GameState.init.2, false) z → (∀ c ∈ m.prep, c < z.1.runs.length) →
  hubChance g B (batch S i key K n M) m b (fun y => ∃ f ∈ y.1.1, ¬ f.Nonempty) z ≤ .ofReal (2 ^ (-22.88 : ℝ))
theorem findBatch_of (hit : EarlyHit) (audit : EarlyAudit) : FindBatch' := by
  intro G g B S i key K n M m b z hG few hi hS hz hm
  refine (Fallback.batch_le_early g B S i key K n M m b z).trans ?_
  unfold hubChance
  have split : Hop.val (step Task.plan (realMode G g)) (fun y _ => if (fun y => ∃ f, y = Sum.inl f ∧ ¬ f.Nonempty) y.1.1 then 1 else 0)
      (runsBeside B (batchEarly S i key K) m b) z ≤
      Hop.val (step Task.plan (realMode G g)) (fun y z' => (if (∃ f, y.1.1 = .inl f ∧ ¬ f.Nonempty) ∧
        OwnHit z.1.runs.length y.1.2 z'.1 then 1 else 0) + (if (∃ f, y.1.1 = .inl f ∧ ¬ f.Nonempty) ∧
        ¬ OwnHit z.1.runs.length y.1.2 z'.1 then 1 else 0)) (runsBeside B (batchEarly S i key K) m b) z := by
    unfold Hop.val
    refine Shared.Gauss.Tool.Hyb.avg_mono _ fun r => ?_
    dsimp only
    by_cases e : ∃ f, r.1.1.1 = Sum.inl f ∧ ¬ f.Nonempty
    · by_cases h : OwnHit z.1.runs.length r.1.1.2 r.2.1 <;> simp [e, h]
    · simp [e]
  refine split.trans ?_
  rw [val_add']
  refine (add_le_add (hit G g B S i key K m b z hG few hi hS hz hm) (audit G g B S i key K m b z hG hi hS hz hm)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := number 2125260 3881 le_rfl le_rfl
  push_cast at this
  linarith

theorem life_le (batch : FindBatch') (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (g : Oracles) (B : Cheaters G) (key : KeyInfo) (K : ℕ) :
    ∀ (n : ℕ) (p : Selector G), (∀ e ∈ p.disputes, #e ≤ 2) → ∀ (M : Memory G) (m : CoordRuns G) (b : B.σ) (z : St (later G g)),
      Reaches g (.empty, GameState.init.2, false) z → MineOk m z.1 →
      hubChance g B (lifetime key K n p M) m b (fun y => ∃ x ∈ y.1.2, ¬ x.2.Nonempty) z ≤ n * eps := by
  intro n
  induction n with
  | zero =>
    intro p _ M m b z hz _
    simp only [hubChance, runsBeside, lifetime, StateT.run_pure]
    show Hop.val _ _ (pure ((((p, []), M), m), b)) z ≤ _
    rw [Tool.Hyb.val_pure]
    simp
  | succ n ih =>
    have ih' : ∀ (p : Selector G), (∀ e ∈ p.disputes, #e ≤ 2) → ∀ (M : Memory G) (m : CoordRuns G) (b : B.σ) (z : St (later G g)),
        Reaches g (.empty, GameState.init.2, false) z → MineOk m z.1 →
        Hop.val (step Task.plan (realMode G g))
          (fun (r3 : (((Selector G × List (List (Party G) × Finding G)) × Memory G) × CoordRuns G) × B.σ) _ =>
            if ∃ x ∈ r3.1.1.1.2, ¬ x.2.Nonempty then (1 : ℝ≥0∞) else 0) (runsBeside B (lifetime key K n p M) m b) z ≤ n * eps := by
      intro p hp M m b z hz hm
      have := ih p hp M m b z hz hm
      unfold hubChance at this
      convert this
    intro p hp M m b z hz hm
    simp only [hubChance, runsBeside, lifetime, StateT.run_bind]
    rw [serve_bind', Tool.Hyb.val_bind]
    refine val_le_supp g _ _ z _ fun rr hrr => ?_
    obtain ⟨r, z'⟩ := rr
    have hz' : Reaches g (.empty, GameState.init.2, false) z' := supp_reaches g _ z hz _ hrr
    have hm' : MineOk r.1.2 z'.1 := supp_mine g B (keepsMine_hear hG hρ {}) m b z (reaches_sane' hG hρ g hz) hm _ hrr
    dsimp only
    split
    · rename_i x' p' i S hpk
      have hp' : ∀ e ∈ p'.disputes, #e ≤ 2 := by
        have := pick_pairs key.committee p r.1.1.search
        rw [hpk] at this
        rw [this]; exact hp
      simp only [StateT.run_bind]
      rw [serve_bind', Tool.Hyb.val_bind]
      have ind_app : ∀ (y : Option (Finding G)) (l : List (List (Party G) × Finding G)),
          (if ∃ x ∈ (Option.map (fun x => (if x.misfit.isSome then i :: S else (p'.widen key.committee (i :: S)).1, x)) y).toList ++ l, ¬ x.2.Nonempty then (1 : ℝ≥0∞) else 0) ≤
            (if ∃ f ∈ y, ¬ f.Nonempty then 1 else 0) + (if ∃ x ∈ l, ¬ x.2.Nonempty then 1 else 0) := by
        intro y l
        by_cases h1 : ∃ f ∈ y, ¬ f.Nonempty
        · rw [if_pos h1]; exact le_trans (by split_ifs <;> simp) le_self_add
        · rw [if_neg h1, zero_add]
          split_ifs with h2 h3
          · exact le_rfl
          · exfalso
            obtain ⟨x, hx, hx'⟩ := h2
            rcases List.mem_append.1 hx with hx | hx
            · cases y with
              | none => simp at hx
              | some f => simp at hx; subst hx; exact h1 ⟨f, rfl, hx'⟩
            · exact h3 ⟨x, hx, hx'⟩
          · exact bot_le
          · exact le_rfl
      refine (val_mono_supp g _ (fun (r2 : (((Option (Finding G) × Bool) × Memory G) × CoordRuns G) × B.σ) _ =>
          ((if ∃ f ∈ r2.1.1.1.1, ¬ f.Nonempty then (1 : ℝ≥0∞) else 0) + n * eps) +
            (if ∃ f ∈ r2.1.1.1.1, ∃ e ∈ f.disputes, 2 < #e then 1 else 0)) _ z' fun rr2 hrr2 => ?_).trans ?_
      · obtain ⟨r2, z2⟩ := rr2
        have hz2 : Reaches g (.empty, GameState.init.2, false) z2 := supp_reaches g _ z' hz' _ hrr2
        have hm2 : MineOk r2.1.2 z2.1 :=
          supp_mine g B (Fallback.keepsMine_batch hG hρ _ _ _ _ _ _) _ _ z' (reaches_sane' hG hρ g hz') hm' _ hrr2
        dsimp only
        rw [serve_bind', Tool.Hyb.val_bind]
        refine (val_mono_reach g (fin' := fun (r3 : (((Selector G × List (List (Party G) × Finding G)) × Memory G) × CoordRuns G) × B.σ) _ =>
            (if ∃ f ∈ r2.1.1.1.1, ¬ f.Nonempty then (1 : ℝ≥0∞) else 0) + (if ∃ x ∈ r3.1.1.1.2, ¬ x.2.Nonempty then 1 else 0))
            (fun r3 t3 _ => ?_) _ z2 hz2).trans ?_
        · show Hop.val _ _ (pure _) _ ≤ _
          rw [Tool.Hyb.val_pure]
          convert ind_app r2.1.1.1.1 r3.1.1.1.2 using 2
        · rw [val_add', val_const']
          by_cases hbad : ∃ f ∈ r2.1.1.1.1, ∃ e ∈ f.disputes, 2 < #e
          · rw [if_pos hbad]
            refine le_trans (add_le_add_right (Tool.Hyb.val_le_one _ _ (fun _ _ => by split_ifs <;> simp) _ _) _) ?_
            rw [add_assoc]
            exact add_le_add_right (le_add_self) _
          · rw [if_neg hbad, add_zero]
            refine add_le_add_right (ih' _ ?_ _ _ _ _ hz2 hm2) _
            have hp'' : ∀ e ∈ (if r2.1.1.1.2 = true then { p' with failed := false } else p').disputes, #e ≤ 2 := by
              split_ifs <;> exact hp'
            cases hy : r2.1.1.1.1 with
            | none => exact hp''
            | some f =>
              refine note_pairs _ _ _ f hp'' fun e he => ?_
              by_contra hc
              exact hbad ⟨f, by rw [hy]; rfl, e, he, by omega⟩
      · rw [val_add', val_add', val_const']
        obtain ⟨pre, nd, pw, on⟩ := pick_prefix (ρ := key.committee) (p := p) (z := r.1.1.search) (W := i :: S) (by rw [hpk])
        rw [hpk] at pre nd pw on
        obtain ⟨j, hj, hC⟩ := pick_honest hG key.committee p hp r.1.1.search (l := i :: S) (by rw [hpk]) (by simp)
        have hb' := batch G g B (p'.widen key.committee (i :: S)).1 i key
          ⟨if p'.failed = true then 4 else K, (p'.widen key.committee (i :: S)).2.1, (p'.widen key.committee (i :: S)).2.2, chosenSigners key.committee (i :: S) r.1.1.signers⟩ n M r.1.2 r.2 z' hG
          (few_widen p' (i :: S) key _ _) (by rw [widen_holders _ key _ _ pre nd pw (chosen_in hG pre on _)]; simp) ⟨j, (widen_between _ pre).1.subset hj, hC⟩ hz' hm'
        unfold hubChance at hb'
        have hz0 := Fallback.batch_pairs g B (p'.widen key.committee (i :: S)).1 i key
          ⟨if p'.failed = true then 4 else K, (p'.widen key.committee (i :: S)).2.1, (p'.widen key.committee (i :: S)).2.2, chosenSigners key.committee (i :: S) r.1.1.signers⟩ n M r.1.2 r.2 z'
        unfold hubChance at hz0
        calc _ ≤ eps + n * eps + 0 := by
              refine add_le_add (add_le_add_left ?_ _) (le_of_eq ?_)
              · convert hb'
                all_goals rfl
              · convert hz0
                all_goals rfl
          _ = (n + 1 : ℕ) * eps := by push_cast; ring
    · show Hop.val _ _ (pure ((((p, []), M), r.1.2), r.2)) z' ≤ _
      rw [Tool.Hyb.val_pure]
      simp

theorem worth_le (batch : FindBatch') (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (g : Oracles) (B : Cheaters G) (n L : ℕ) (last : RunSummary G × Memory G → State G → Box.X Bool)
    (hl : ∀ a s, fixed g (last a s) true ≤ if ∃ x ∈ a.1.2.2.1, ¬ x.2.Nonempty then 1 else 0) :
    worth Task.plan (realMode G g) (paid g last) (beside B n L ()) (GameState.init.2, false) ≤ n * eps := by
  unfold worth beside
  rw [Tool.Hyb.val_map]
  refine le_trans (val_mono_reach g (fin' := fun (r : ((KeyInfo × (Selector G × List (List (Party G) × Finding G)) × Memory G) × CoordRuns G) × B.σ) _ =>
    if ∃ x ∈ r.1.1.2.1.2, ¬ x.2.Nonempty then (1 : ℝ≥0∞) else 0) (fun r z _ => ?_) _ _ .refl) ?_
  · unfold paid
    by_cases h1 : z.2.2 = true
    · rw [if_pos h1]; exact bot_le
    · rw [if_neg h1]; exact hl _ _
  · simp only [StateT.run_bind]
    rw [serve_bind', Tool.Hyb.val_bind]
    refine val_le_supp g _ _ _ _ fun rr hrr => ?_
    obtain ⟨r, z'⟩ := rr
    have hz' : Reaches g (.empty, GameState.init.2, false) z' := supp_reaches g _ _ .refl _ hrr
    have hm' : MineOk r.1.2 z'.1 := supp_mine g B (keepsMine_hear hG hρ {}) {} _ _
      (reaches_sane' hG hρ g .refl) (fun c hc => by simp at hc) _ hrr
    dsimp only
    rw [serve_bind', Tool.Hyb.val_bind]
    refine le_trans (val_mono_reach g (fin' := fun (r3 : (((Selector G × List (List (Party G) × Finding G)) × Memory G) × CoordRuns G) × B.σ) _ =>
      if ∃ x ∈ r3.1.1.1.2, ¬ x.2.Nonempty then (1 : ℝ≥0∞) else 0) (fun r3 t3 _ => ?_) _ z' hz') ?_
    · show Hop.val _ _ (pure _) _ ≤ _
      rw [Tool.Hyb.val_pure]
    · have := Fallback.life_le batch hG hρ g B r.1.1.key (if r.1.1.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then r.1.1.attempts else 4) n {}
        (by simp) { limit := L } r.1.2 r.2 z' hz' hm'
      unfold hubChance at this
      convert this
      all_goals rfl

theorem finds_of (ends : MoulinHelped.Ends) (planned : Planned) (batch : FindBatch') : FailureGivesFinding := by
  intro G B n L hG
  have hD : (n : ℝ≥0∞) * eps ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) ENNReal.ofReal_ne_top
  refine le_trans (chance_le_of_fixed _ _ _ hD fun g => ?_) ?_
  · refine le_trans (le_of_eq (ends G (RunSummary G × Memory G) g _ (beside B n L) hG ?_).2) ?_
    · intro a s runs
      rfl
    · refine Fallback.worth_le batch hG (planned G hG) g B n L _ fun a s => ?_
      show (PMF.pure _ : PMF Bool) true ≤ _
      by_cases hb : ∃ x ∈ a.1.2.2.1, ¬ x.2.Nonempty
      · rw [if_pos hb]; exact PMF.coe_le_one _ _
      · rw [if_neg hb]; simp [hb]
  · rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)]
    have e2 : (2 : ℝ) ^ (-22.88 : ℝ) = 1 / 2 ^ (22.88 : ℝ) := by rw [Real.rpow_neg (by norm_num), one_div]
    rw [e2, mul_one_div]

theorem failureGivesFinding : FailureGivesFinding := Fallback.finds_of ends planned (Fallback.findBatch_of
  (earlyHit_of keeps planned midTied (hitFixed_of hitRid) (fixedRare_of (shiftBound_of keeps planned) planned shifts (Packed.shifts sizes)) (quietHit planned))
  (earlyAudit_of keeps planned))
end MoulinHelped.Fallback

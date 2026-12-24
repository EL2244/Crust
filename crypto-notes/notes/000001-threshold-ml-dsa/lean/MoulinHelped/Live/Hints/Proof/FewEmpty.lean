import MoulinHelped.Live.Hints.GamePlan
import MoulinHelped.Live.Proof.Completes.Top
/-! # Few batches end with an empty finding -/
open MoulinMajority
open Common.Hop Shared.Gauss MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Live.Hints
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Packed.Bound MoulinHelped.Find
open scoped ENNReal
variable {G : Setup}

/-- The first n batches, without records. -/
def plainFirst (key : KeyInfo) (K : ℕ) : ℕ → Selector G → Coordinator G (Selector G × List (List (Party G) × Finding G))
  | 0, p => pure (p, [])
  | n + 1, p => do
    let a ← askCorrupt {}
    let (p, some (i :: W)) := p.pick key.committee a.search | pure (p, [])
    let (S, k, w) := p.widen key.committee (i :: W)
    let (y, signed) ← batch S i key ⟨if p.failed then 4 else K, k, w, chosenSigners key.committee (i :: W) a.signers⟩ (n + 1)
    let p := if signed then { p with failed := false } else p
    let (p', l) ← plainFirst key K n (y.elim p (p.note key.committee (i :: W)))
    pure (p', (y.map fun y => (if y.misfit.isSome then i :: W else S, y)).toList ++ l)
theorem drop_first (key : KeyInfo) (K n : ℕ) : ∀ p : Selector G, Prod.fst <$> forgetCommands (firstBatches key K n p) = plainFirst key K n p := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro p
    simp only [firstBatches, plainFirst, drop_bind, drop_hearS, _root_.map_bind]
    congr 1; funext a
    rcases p.pick key.committee a.search with ⟨p₁, _ | _ | ⟨i, W⟩⟩
    · rfl
    · rfl
    simp only [drop_bind, drop_pure, _root_.map_bind, map_pure, ← drop_batch, ← ih, bind_map_left]
/-- The number of empty findings in a list. -/
def blanks (l : List (List (Party G) × Finding G)) : ℝ≥0∞ := (l.countP fun x => decide ¬ x.2.Nonempty : ℕ)
theorem blanks_app (f : Finding G → List (Party G)) (y : Option (Finding G)) (l : List (List (Party G) × Finding G)) :
    blanks ((y.map fun x => (f x, x)).toList ++ l) = (if ∃ x ∈ y, ¬ x.Nonempty then 1 else 0) + blanks l := by
  rcases y with _ | x
  · simp [blanks]
  · by_cases h : x.Nonempty <;> simp [blanks, h, add_comm]
theorem off_support {α : Type} {p : PMF α} {P : α → Prop} (h : avg p (fun a => @ite _ (P a) (propDecidable _) 1 0) = 0) :
    ∀ a ∈ p.support, ¬ P a := fun a ha hp => by
  have := ENNReal.tsum_eq_zero.1 h a
  dsimp only at this
  rw [if_pos hp, mul_one] at this
  exact ha this

theorem first_le (one : FindBatch) (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (g : Oracles) (B : MoulinHelped.Cheaters G) (key : KeyInfo) (K n : ℕ) :
    ∀ (p : Selector G), (∀ e ∈ p.disputes, #e ≤ 2) → ∀ (m : CoordRuns G) (b : B.σ) (z : St (later G g)),
      Reaches g (.empty, GameState.init.2, false) z → MineOk m z.1 →
      Hop.val (step Task.plan (realMode G g)) (fun r _ => blanks r.1.1.2) (runsBeside B (plainFirst key K n p) m b) z ≤ n * eps := by
  induction n with
  | zero =>
    intro p _ m b z _ _
    show Hop.val _ _ (pure (((p, []), m), b)) z ≤ _
    rw [Tool.Hyb.val_pure]
    simp [blanks]
  | succ n ih =>
    intro p hp m b z hz hm
    simp only [runsBeside, plainFirst, StateT.run_bind]
    rw [serve_bind', Tool.Hyb.val_bind]
    refine val_le_supp g _ _ z _ fun rr hrr => ?_
    obtain ⟨r, z'⟩ := rr
    have hz' : Reaches g (.empty, GameState.init.2, false) z' := supp_reaches g _ z hz _ hrr
    have hm' : MineOk r.1.2 z'.1 := supp_mine g B (keepsMine_hear hG hρ {}) m b z (reaches_sane' hG hρ g hz) hm _ hrr
    dsimp only
    split
    swap
    · show Hop.val _ _ (pure (((p, []), r.1.2), r.2)) z' ≤ _
      rw [Tool.Hyb.val_pure]
      simp [blanks]
    rename_i x' p' i S hpk
    have hp' : ∀ e ∈ p'.disputes, #e ≤ 2 := by
      have := pick_pairs key.committee p r.1.1.search
      rw [hpk] at this
      rw [this]; exact hp
    simp only [StateT.run_bind]
    rw [serve_bind', Tool.Hyb.val_bind]
    have pairs := off_support (batch_pairs g B (p'.widen key.committee (i :: S)).1 i key
      ⟨if p'.failed = true then 4 else K, (p'.widen key.committee (i :: S)).2.1, (p'.widen key.committee (i :: S)).2.2,
        chosenSigners key.committee (i :: S) r.1.1.signers⟩ (n + 1) r.1.2 r.2 z')
    refine (val_mono_supp g _ (fun (r2 : ((Option (Finding G) × Bool) × CoordRuns G) × B.σ) _ =>
      (if ∃ f ∈ r2.1.1.1, ¬ f.Nonempty then (1 : ℝ≥0∞) else 0) + n * eps) _ z' fun rr2 hrr2 => ?_).trans ?_
    · have fine := pairs rr2 hrr2
      obtain ⟨r2, z2⟩ := rr2
      have hz2 : Reaches g (.empty, GameState.init.2, false) z2 := supp_reaches g _ z' hz' _ hrr2
      have hm2 : MineOk r2.1.2 z2.1 := supp_mine g B (keepsMine_batch hG hρ _ _ _ _ _) _ _ z' (reaches_sane' hG hρ g hz') hm' _ hrr2
      dsimp only at fine ⊢
      rw [serve_bind', Tool.Hyb.val_bind]
      refine (val_mono_supp g _ (fun (r3 : ((Selector G × List (List (Party G) × Finding G)) × CoordRuns G) × B.σ) _ =>
        (if ∃ f ∈ r2.1.1.1, ¬ f.Nonempty then (1 : ℝ≥0∞) else 0) + blanks r3.1.1.2) _ z2 fun r3 _ => ?_).trans ?_
      · show Hop.val _ _ (pure _) _ ≤ _
        rw [Tool.Hyb.val_pure]
        exact (blanks_app (fun x => if x.misfit.isSome then i :: S else (p'.widen key.committee (i :: S)).1) r2.1.1.1 r3.1.1.1.2).le
      rw [val_add', val_const']
      refine add_le_add_right (ih _ ?_ _ _ _ hz2 hm2) _
      have hp'' : ∀ e ∈ (if r2.1.1.2 = true then { p' with failed := false } else p').disputes, #e ≤ 2 := by
        split_ifs <;> exact hp'
      cases hy : r2.1.1.1 with
      | none => exact hp''
      | some f => exact note_pairs _ _ _ f hp'' fun e he => by_contra fun hc => fine ⟨f, by rw [hy]; rfl, e, he, by omega⟩
    rw [val_add', val_const']
    obtain ⟨pre, nd, pw, on⟩ := pick_prefix (ρ := key.committee) (p := p) (z := r.1.1.search) (W := i :: S) (by rw [hpk])
    rw [hpk] at pre nd pw on
    obtain ⟨j, hj, hC⟩ := pick_honest hG key.committee p hp r.1.1.search (l := i :: S) (by rw [hpk]) (by simp)
    have hb := one G g B (p'.widen key.committee (i :: S)).1 i key
      ⟨if p'.failed = true then 4 else K, (p'.widen key.committee (i :: S)).2.1, (p'.widen key.committee (i :: S)).2.2,
        chosenSigners key.committee (i :: S) r.1.1.signers⟩ (n + 1) r.1.2 r.2 z' hG
      (few_widen p' (i :: S) key _ _) (by rw [widen_holders _ key _ _ pre nd pw (chosen_in hG pre on _)]; simp) ⟨j, (widen_between _ pre).1.subset hj, hC⟩ hz' hm'
    unfold hubChance at hb
    calc _ ≤ eps + n * eps := by
          refine add_le_add_left ?_ _
          convert hb
          all_goals rfl
      _ = (n + 1 : ℕ) * eps := by push_cast; ring

theorem beside_le (one : FindBatch) (hG : G.Ok) (g : Oracles) (B : MoulinHelped.Cheaters G) (n : ℕ) :
    Hop.val (step Task.plan (realMode G g)) (fun y _ => blanks y.1.2.2.1) (B.lift.withFirstBatches n ()) (.empty, GameState.init.2, false) ≤ n * eps := by
  have hρ := planned G hG
  rw [besideT_drop, Tool.Hyb.val_map, drop_bind, drop_hearS]
  erw [serve_bind'', Tool.Hyb.val_bind]
  refine val_le_supp g _ _ _ _ fun rr hrr => ?_
  obtain ⟨r, z'⟩ := rr
  have hz' : Reaches g (.empty, GameState.init.2, false) z' := supp_reaches g _ _ .refl _ hrr
  have hm' : MineOk r.1.2 z'.1 := supp_mine g B (keepsMine_hear hG hρ {}) {} _ _ (reaches_sane' hG hρ g .refl) (fun c hc => by simp at hc) _ hrr
  have h := first_le one hG hρ g B r.1.1.key (if r.1.1.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then r.1.1.attempts else 4) n (startFrom r.1.1)
    (by simp [startFrom]) r.1.2 r.2 z' hz' hm'
  rw [← drop_first, runsBeside, StateT.run_map, serve_map', Tool.Hyb.val_map] at h
  dsimp only
  rw [drop_bind]
  erw [serve_bind'', Tool.Hyb.val_bind]
  refine (val_mono_supp g _ _ _ _ fun r3 _ => ?_).trans h
  show Hop.val _ _ (pure _) _ ≤ _
  rw [Tool.Hyb.val_pure]

theorem fewEmpty : FewEmpty := fun G D n k hG => by
  have one : FindBatch := findBatch_of (earlyHit_of keeps planned midTied (hitFixed_of hitRid)
    (fixedRare_of (shiftBound_of keeps planned) planned shifts (Packed.shifts sizes)) (quietHit planned)) (earlyAudit_of keeps planned)
  have k0 : ((k + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  have kt : ((k + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have top : ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ * (n * eps) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 k0) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) ENNReal.ofReal_ne_top)
  refine le_trans (chance_le_of_fixed _ _ _ top fun g => ?_) (le_of_eq ?_)
  · refine le_trans (le_of_eq (ends G (Output G) g _ (network D n) hG fun _ _ _ => rfl).2) ?_
    refine le_trans ?_ (mul_le_mul_right (beside_le one hG g (faithful D (n + 1)) n) _)
    refine le_trans ?_ (le_of_eq (Correct.avg_mul_left' ..))
    unfold worth
    rw [network, Cheaters.withRecords]
    erw [Tool.Hyb.val_bind]
    refine avg_mono_supp' _ fun y _ => ?_
    dsimp only
    erw [Tool.Hyb.val_bind]
    refine val_le_supp g _ _ _ _ fun u _ => ?_
    show Hop.val _ _ (pure _) _ ≤ _
    rw [Tool.Hyb.val_pure]
    simp only [paid]
    split_ifs
    · exact zero_le
    show (PMF.pure _ : PMF Bool) true ≤ _
    by_cases h : k < empties (y.1.1, y.1.2, u.1.flatten)
    · refine (PMF.coe_le_one _ _).trans ?_
      rw [← ENNReal.inv_mul_cancel k0 kt]
      exact mul_le_mul_right (Nat.cast_le.2 h) _
    · simp [h]
  · rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity), Real.rpow_neg (by norm_num)]
    push_cast
    field_simp
end MoulinHelped.Live.Hints

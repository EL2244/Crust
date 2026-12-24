import MoulinHelped.Sealed.Keys.RealKem.Stored.Test
import MoulinHelped.Sealed.Keys.RealKem.OneKey.Proof
import MoulinHelped.Sealed.Keys.Stored.MoreProof
/-! # Stored shares with a KEM that all can run: the bounds -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.RealKem
open MoulinMajority Classical Finset Function Common Common.Threshold Common.Hop Shared.Games Moulin Moulin.Proof
open Moulin.Proof.Box (Ora X)
open MoulinHelped.LateNames (fixed_torn torn_mono tornAt)
set_option exponentiation.threshold 1024
set_option maxRecDepth 8000
variable {G : Setup} {W : Wire G} {K : MoulinHelped.Kem}

def splitAt (_ : Unit) (s : Seats W) : X Bool := (fun b : Bool => decide ((b = true ∨ s.Unpaired) ∧ Budget s.log ∧ Capped s.log)) <$> test s.kept
theorem judges_split : Judges (W := W) (split true) splitAt := fun g a c s e st => by
  have k : kept c = s.kept := by simp only [kept, Seats.kept, e, st]
  have u : Unpaired c ↔ s.Unpaired := by simp only [Unpaired, Seats.Unpaired, e, st]
  refine congrArg (fixed g) ?_
  simp only [split, splitAt, Keys.lifted, k, e, u, bind_pure_comp, Common.via_map, Functor.map_map, forall_true_left]
  exact congrArg (· <$> _) (funext fun _ => decide_eq_decide.2 Iff.rfl)
theorem split_fixed (o : (z : Ora) → z.Ans) (s : Seats W) :
    fixed o (splitAt () s) = .pure (decide (((Caught s.kept fun ρ => o (.a ρ)) ∨ s.Unpaired) ∧ Budget s.log ∧ Capped s.log)) := by
  rw [splitAt, fixed_map, fixed_test, PMF.pure_map]
  exact congrArg _ (decide_eq_decide.2 (by rw [decide_eq_true_eq]))
theorem booked_split {M} (room : Room G M) : Booked (W := W) splitAt (nothing G) (tornAt Win) M := fun _ A hM => by
  refine Core.Wider.books_by (fun o a s b => ?_) (fun o a w m J => ?_) (fun _ _ _ _ h _ => torn_renumbered h.ds.fair h.sr.stored) room hM
  · rw [split_fixed]; exact PMF.pure_apply_of_ne _ _ fun u => b (of_decide_eq_true u.symm).2
  · rw [split_fixed, fixed_torn]
    refine pure_le fun u => u.1.elim (fun v => torn_mono (kept_low J) (torn_of_caught room.1 v)) fun v => ?_
    have := unpaired_ends o () w m J
    rw [unpairedAt, decide_eq_true ⟨v, u.2⟩] at this
    simp at this
theorem consistent : Consistent := fun G K W n M S A sz room few a m => by
  rw [add_assoc]
  exact (classical_by (steps Solve.reduced) sz room few a m judges_split (booked_split room)).trans (add_le_add (LateNames.storedConsistent G _ _ room.1) le_rfl)
theorem consistentQuantum : ConsistentQuantum := fun G _ _ _ _ _ _ _ _ sz room few caps m =>
  near_up (quantum_by (steps Solve.reduced) sz room few caps m judges_split (booked_split room)) le_rfl (add_le_add (LateNames.storedConsistent G _ _ room.1) le_rfl)
theorem consistentBorne : ConsistentBorne := fun G K W e e' A hG few => reach_le hG (fun g a c s => by
  simp only [split, _root_.map_bind, map_pure, fixed_bind, fixed_pure, PMF.bind_apply]
  exact ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl (pure_le fun v => ⟨v.1, budget_of hG few s v.2.1, fun _ => v.2.2⟩)) A

/-! ## No cap -/
theorem log_grows' (x) (c : Config (real K W)) : Pay (fun _ => 0) ((Model.static fun c => c.T - 1 : Model (real K W)).answer x c) 0
    fun y => y.2.log.events.length ≤ c.log.events.length + (!Threshold.Move.isOracle x).toNat := by
  cases x with
  | oracle z => exact .map _ ((Pay.free _).mono le_rfl fun _ _ => Nat.le_add_right ..)
  | corrupt i => rw [Model.answer, if_neg fun u => u.1]; exact .ret (Nat.le_add_right ..)
  | ideal _ x => rw [Model.answer]; split_ifs; exacts [.map _ ((Pay.free _).mono le_rfl fun _ _ => Nat.le_add_right ..), .ret (Nat.le_add_right ..)]
  | step i run x =>
    refine pay_ite (fun _ => ?_) fun _ => .ret (Nat.le_add_right ..)
    exact Pay.bind (n := 0) (m := 0) (Pay.free _) fun v _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun ⟨⟨y, s⟩, _⟩ _ => .ret (le_refl _)
theorem log_short' {α : Type} (p : Prog (Threshold.Move (real K W)) Threshold.Move.Reply α) (c : Config (real K W)) (M : ℕ)
    (h : Law.Calls (!Threshold.Move.isOracle ·) p M) : Pay (fun _ => 0) (p.serve (Model.static fun c => c.T - 1 : Model (real K W)).answer c) 0
      fun y => y.2.log.events.length ≤ c.log.events.length + M := by
  induction p generalizing c M with
  | ret a => exact Nat.le_add_right ..
  | draw q k ih => exact fun b hb => ih b c M (h b hb)
  | ask x k ih => exact Pay.bind (n := 0) (m := 0) (log_grows' x c) fun r u => (ih r.1 r.2 _ (h.2 r.1)).mono le_rfl fun y v => by have := h.1; beta_reduce at *; omega
theorem uncapped : Uncapped := fun G K W M A hM a b => by
  have := countable_oracle (G := G)
  have cap (g) (y) (m : y ∈ (fixed g ((Model.static fun c => c.T - 1 : Model (real K W)).play G.corrupt A)).support) : Capped (plain y.2).log := by
    have : Pay (fun _ => 0) ((Model.static fun c => c.T - 1 : Model (real K W)).play G.corrupt A) 0 fun y => y.2.log.events.length ≤ #G.corrupt + M :=
      Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => (log_short' _ _ M (hM _)).mono le_rfl fun y v => by simpa using v
    have l : (plain y.2).log.events.length ≤ _ := (List.length_map _).trans_le (this.support g y m)
    exact capped_of_short _ (l.trans a) (l.trans b)
  rw [reach, reach, Model.adv, Model.adv, MoulinHelped.Threshold.pr_lazy, MoulinHelped.Threshold.pr_lazy]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ((lazy_le (Oracle.law G) _ ((fun b => decide b) <$> (Model.static fun c => c.T - 1 : Model (real K W)).game G.corrupt
    (fun a g => split true a (plain g)) A) (pure false) 1 0 fun g => ?_).trans ?_)
  swap; · rw [show lazy (Oracle.law G) (pure false : Prog (Oracle G) (Oracle.Ans G) Bool) (fun _ => none) = PMF.pure false from rfl]; simp
  rw [one_mul, add_zero, Model.game, Model.game, _root_.map_bind, _root_.map_bind, fixed_bind, fixed_bind, PMF.bind_apply, PMF.bind_apply]
  refine le_add_right (ENNReal.tsum_le_tsum fun y => ?_)
  by_cases m : y ∈ (fixed g ((Model.static fun c => c.T - 1 : Model (real K W)).play G.corrupt A)).support
  · simp only [split, cap g y m, implies_true, le_refl]
  · rw [(PMF.apply_eq_zero_iff ..).2 m, zero_mul, zero_mul]

/-! ## Records -/
theorem move_appends' (x) (c : Config (real K W)) : Pay (fun _ => 0) ((Model.static fun c => c.T - 1 : Model (real K W)).answer x c) 0 fun y => ∀ i, ∃ l l',
    ((plain y.2).state i).2.records = ((plain c).state i).2.records ++ l ∧ (plain y.2).log.events = l' ++ (plain c).log.events ∧ l.map (·.1) = l'.reverse.filterMap (wroteBy i) := by
  have same (i) : ∃ l l', ((plain c).state i).2.records = ((plain c).state i).2.records ++ l ∧ (plain c).log.events = l' ++ (plain c).log.events ∧
      l.map (·.1) = l'.reverse.filterMap (wroteBy i) := ⟨[], [], (List.append_nil _).symm, rfl, rfl⟩
  cases x with
  | oracle z => exact .map _ ((Pay.free _).mono le_rfl fun _ _ => same)
  | corrupt i => rw [Model.answer, if_neg fun u => u.1]; exact .ret same
  | ideal _ x => rw [Model.answer]; split_ifs; exacts [.map _ ((Pay.free _).mono le_rfl fun _ _ => same), .ret same]
  | step i run x =>
    refine pay_ite (fun _ => ?_) fun _ => .ret same
    have k (v) : Pay (fun _ => 0) ((real K W).step i run x v (c.state i)) 0 fun y => ∃ l, y.2.1.2.records = (c.state i).1.2.records ++ l ∧ l.map (·.1) = y.1.1.stored.toList := by
      refine Pay.via (w := fun _ => 0) ?_ fun _ => Pay.free _
      apply Pay.map
      exact ((desk_appends (W := W) i (c.state i).1.2 x).via fun _ => Pay.free _).serve (fun _ _ => Pay.free _) _
    refine Pay.bind (n := 0) (m := 0) (Pay.free _) fun v _ => Pay.bind (n := 0) (m := 0) ((k v).serve (fun _ _ => Pay.free _) _) fun ⟨⟨y, s⟩, _⟩ ⟨l, a, b⟩ => .ret fun j => ?_
    by_cases e : j = i
    · subst e
      refine ⟨l, [.step j run x y.1 y.2], by simpa only [plain, update_self] using a, rfl, b.trans ?_⟩
      simp only [List.reverse_singleton, List.filterMap_cons, wroteBy, if_true, List.filterMap_nil]
      cases y.1.stored <;> rfl
    · refine ⟨[], [.step i run x y.1 y.2], ?_, rfl, by simp [wroteBy, Ne.symm e]⟩
      rw [List.append_nil]; exact congrArg (·.1.2.records) (@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e s c.state)
theorem grows : Grows := fun G K W o => ⟨fun x g y m i => let ⟨l, _, e, _⟩ := (move_appends' x g).support o y m i; ⟨l, e.symm⟩, fun α A y m i => by
  let I (c : Config (real K W)) := ∀ i, ((plain c).state i).2.records.map (·.1) = (plain c).log.events.reverse.filterMap (wroteBy i)
  have all (p : Prog (Threshold.Move (real K W)) Threshold.Move.Reply α) (c) (h : I c) :
      Pay (fun _ => 0) (p.serve (Model.static fun c => c.T - 1 : Model (real K W)).answer c) 0 fun y => I y.2 := by
    induction p generalizing c with
    | ret a => exact h
    | draw q k ih => exact fun b _ => ih b c h
    | ask x k ih =>
      refine Pay.bind (n := 0) (m := 0) (move_appends' x c) fun r u => ih r.1 r.2 fun i => ?_
      obtain ⟨l, q, a, b, e⟩ := u i
      rw [a, b, List.map_append, List.reverse_append, List.filterMap_append, h i, e]
  have e' : (Model.static fun c => c.T - 1 : Model (real K W)).play G.corrupt A = start'' K W >>= fun z => (A z.1).serve (Model.static fun c => c.T - 1 : Model (real K W)).answer z.2 := by
    simp only [Model.play, start'', bind_map_left]
  have start : Pay (fun _ => 0) (start'' K W) 0 fun y => I y.2 :=
    .map _ (Pay.bind (n := 0) (m := 0) (P := fun y => ∀ i, (y.2.1 i).2 = {})
      (Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => .ret fun _ => rfl) fun y u =>
      Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => .ret fun i => by
        show (y.2.1 i).2.records.map (·.1) = _
        rw [u i]
        refine (List.filterMap_eq_nil_iff.2 fun e v => ?_).symm
        obtain ⟨_, v', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 v)
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 v'; rfl)
  refine ((Pay.bind (n := 0) (m := 0) start fun z h => all (A z.1) z.2 h).support o y (e' ▸ m) i).trans (List.filterMap_congr fun e _ => ?_)
  cases e <;> rfl⟩

/-! ## Figures -/
theorem layer_figures (k r : ℕ) : let G : Setup := { broad with maxRuns := 2 ^ 64, maxKeys := k, maxReshares := r }; let v := Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 64)
    addedTerm' (.counted (2 ^ 128)) G (own G (2 ^ 54)) (2 ^ 54) ≤ 1 / 2 ^ 120 + 1 / 2 ^ 126 ∧ addedTerm' v G (own G (2 ^ 54)) (2 ^ 54) ≤ 1 / 2 ^ 120 + 1 / 2 ^ 120 ∧
    1 / 2 ^ 47 + 1 / 2 ^ 47 ≤ rootTerm' v G (own G (2 ^ 54)) (2 ^ 54) ∧ rootTerm' v G (own G (2 ^ 54)) (2 ^ 54) ≤ 1 / 2 ^ 46 + 1 / 2 ^ 47 := by
  intro G v
  have root {x : ℝ} {k : ℕ} (h : x ≤ (1 / 2 ^ k) ^ 2) : √x ≤ 1 / 2 ^ k := Real.sqrt_le_iff.2 ⟨by positivity, h⟩
  have a : addedTerm (.counted (2 ^ 128)) G (own G (2 ^ 54)) (2 ^ 54) ≤ (1 / 2 ^ 120 : ℝ) := by
    unfold addedTerm own secrets
    dsimp only [Gains.counted, G, broad]
    norm_num
  have a' : (Gains.counted (2 ^ 128)).hideE 1 (own G (2 ^ 54)) (1 / 2 ^ 256) ≤ 1 / 2 ^ 126 := by
    unfold own; dsimp only [Gains.counted, G, broad]; norm_num
  have x : rootTerm v G (own G (2 ^ 54)) (2 ^ 54) ≤ (1 / 2 ^ 46 : ℝ) := by
    unfold rootTerm own secrets
    dsimp only [v, Gains.quantum, G, broad]
    refine le_trans (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (root (k := 130) ?_) zero_le_two) (by norm_num))
      (mul_le_mul_of_nonneg_left (root (k := 48) ?_) zero_le_two)) (root (k := 99) ?_ |>.trans_eq' rfl)) (mul_le_mul_of_nonneg_left (root (k := 112) ?_) zero_le_two)) ?_ <;> norm_num
  have e : addedTerm v G (own G (2 ^ 54)) (2 ^ 54) ≤ (1 / 2 ^ 120 : ℝ) := by
    have : √(2 * (1 * (2 : ℝ) ^ 32 + 1 * 2 ^ 64) * (1 * 2 ^ 128 + 1 * 2 ^ 64)) ≤ 2 ^ 97 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
    have e : (Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 64)).collide 1 (own broad (2 ^ 54)) (1 / 2 ^ 512) ≤
        (2 * 2 ^ 97 + own broad (2 ^ 54)) ^ 2 * ((1 * 2 ^ 128 + 1 * 2 ^ 64 + own broad (2 ^ 54)) * (1 / 2 ^ 512)) := by
      simp only [Gains.quantum, Nat.cast_one, show max ((2 : ℝ) * 1 - 1) 0 = 1 by norm_num, Nat.cast_pow, Nat.cast_ofNat]
      gcongr
    unfold addedTerm
    refine le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl e) le_rfl) le_rfl) le_rfl) le_rfl) ?_
    unfold own secrets
    dsimp only [v, Gains.quantum, G, broad]
    norm_num
  have x' : v.hideX 1 (own G (2 ^ 54)) (1 / 2 ^ 256) = 1 / 2 ^ 47 := by
    dsimp only [v, Gains.quantum]
    rw [show ((1 : ℕ) : ℝ) * ((2 ^ 32 : ℕ) : ℝ) * ((2 ^ 128 : ℕ) : ℝ) * (1 / 2 ^ 256) = (1 / 2 ^ 48) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have e' : v.hideE 1 (own G (2 ^ 54)) (1 / 2 ^ 256) ≤ 1 / 2 ^ 120 := by
    unfold own; dsimp only [v, Gains.quantum, G, broad]; norm_num
  have l : (1 / 2 ^ 47 : ℝ) ≤ rootTerm v G (own G (2 ^ 54)) (2 ^ 54) := floors_hold.2.2.1 G (2 ^ 64) _ _
  exact ⟨add_le_add a a', add_le_add e e', add_le_add l x'.ge, add_le_add x x'.le⟩
theorem consistentFigures : ConsistentFigures := by
  unfold ConsistentFigures
  intro rest v whole
  refine ⟨?_, ?_⟩
  · let G : Setup := { broad with maxRuns := 2 ^ 64, maxKeys := 2 ^ 23, maxReshares := 2 ^ 54 }
    obtain ⟨a, e, lo, hi⟩ := layer_figures (2 ^ 23) (2 ^ 54)
    have s : rest G (2 ^ 31) ≤ 1 / 2 ^ 121 := by dsimp only [rest]; unfold slips secrets; dsimp only [G, broad]; norm_num
    have r : √(rest G (2 ^ 31) + addedTerm' v G (own G (2 ^ 54)) (2 ^ 54)) ≤ 1 / 2 ^ 59 := Real.sqrt_le_iff.2 ⟨by positivity, (add_le_add s e).trans (by norm_num)⟩
    exact ⟨G, rfl, rfl, rfl, rfl, ⟨broad_ok, by decide, by decide, by decide⟩, (add_le_add s a).trans (by norm_num),
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (lo.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))) 2),
      (pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (le_trans (by norm_num) lo)) (add_le_add r hi) 2).trans (by norm_num)⟩
  let G : Setup := { broad with maxRuns := 2 ^ 64, maxKeys := 2 ^ 54 + 256, maxReshares := 2 ^ 54 + 256 }
  obtain ⟨a, e, lo, hi⟩ := layer_figures (2 ^ 54 + 256) (2 ^ 54 + 256)
  have s : rest G (2 ^ 54) ≤ 33 / 32 / 2 ^ 92 := by dsimp only [rest]; unfold slips secrets; dsimp only [G, broad]; norm_num
  have r : √(rest G (2 ^ 54) + addedTerm' v G (own G (2 ^ 54)) (2 ^ 54)) ≤ 17 / 16 / 2 ^ 46 := Real.sqrt_le_iff.2 ⟨by positivity, (add_le_add s e).trans (by norm_num)⟩
  exact ⟨G, rfl, by decide, by decide, ⟨broad_ok, by decide, by decide, by decide⟩, (add_le_add s a).trans (by norm_num),
    (pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (le_trans (by norm_num) lo)) (add_le_add r hi) 2).trans (by norm_num)⟩
end MoulinHelped.Sealed.Keys.RealKem

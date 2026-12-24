import Rime.Estimates.Repair.Proof.KeyGeneration.ShellEufForge
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shell
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β : Type} {w n : ℕ} {C' : PieceSet G} {ld : Party G}

section Counts
variable {Q : Type} {R : Q → Type} {hash : Bytes → Prog Q R Out}
theorem calls_pointOf (h : ∀ y, Law.Calls (fun _ => true) (hash y) 1) (k m y) : Law.Calls (fun _ => true) (pointOf hash k m y) 7 := by
  have r s : Law.Calls (fun _ => true) (recompute hash k m s) 3 :=
    calls_add (n := 2) (calls_add (h _) fun _ => calls_add (m := 0) (h _) fun _ => calls_pure _) fun _ =>
      calls_add (m := 0) (h _) fun _ => calls_pure _
  unfold pointOf
  cases Strong.sigDecode y with
  | none => exact calls_pure _
  | some s =>
    exact calls_add (n := 4) (calls_add (r s) fun _ => calls_add (m := 0) (h _) fun _ => calls_pure _) fun _ =>
      calls_add (m := 0) (r s) fun _ => calls_pure _
end Counts
theorem calls_base {p : X T α} (h : Law.Calls (fun _ => true) p n) : Law.Calls (fun _ => true) (p.via base) n :=
  Law.calls_mono (calls_via (k := 1) h fun _ => calls_one _) (by omega)
theorem calls_signer {p : Full T α} (h : Law.Calls (fun _ => true) p n) : Law.Calls (fun _ => true) (p.via signer) n :=
  Law.calls_mono (calls_via (k := 1) h fun z => by cases z <;> exact ⟨le_rfl, fun _ => trivial⟩) (by omega)
theorem calls_lower {c} {p : Low T α} (h : Law.Calls (fun _ => true) p n) : Law.Calls c (lower p) n :=
  Law.calls_mono (calls_via (k := 1) h fun _ => calls_one _) (by omega)
theorem calls_ending (c : Win) (f : Forgery G) (s : Now T) : Law.Calls (fun _ => true) (ending c f s) (3 * G.width + 25) := by
  have a : Law.Calls (fun _ => true) (found f s) (G.width + 3) := low_signer (found f s) ▸ calls_signer (cnt_found f s).1
  refine calls_le (m := 2 * G.width + 22) a (fun _ => calls_le (n := G.width + 18) (m := G.width + 4) (calls_base ?_)
    (fun _ => calls_add (m := 0) (calls_base ?_) fun _ => calls_pure _) (by omega)) (by omega)
  · simp only [game, raise_lower]
    cases s.1.description with
    | none => exact calls_pure _
    | some p =>
      refine calls_add (m := 14) (pl_check p f.recoveryData).ok.1 fun | none => calls_pure _ | some g => ?_
      exact calls_add (calls_pointOf (fun _ => calls_one _) ..) fun _ =>
        calls_add (m := 0) (calls_pointOf (fun _ => calls_one _) ..) fun _ => calls_pure _
  · cases s.1.description with
    | none => exact calls_pure _
    | some p => exact (pl_check p f.recoveryData).ok.1
theorem noted_steps (fit : Fit T C' ld w) (c : Win) (E) :
    (noted T c E).Steps Call.isOra (onSide watch) (fun _ => True) (work G w) := by
  refine ⟨fun _ => spends_of (calls_lower ?_) (leaves_true _), fun x s _ _ => spends_of (calls_lower (calls_signer (cnt_serve fit x s).1))
    (leaves_true _), fun a s _ => calls_lower (calls_le (m := 0) (calls_ending c a s) (fun _ => calls_pure _) (by have := le_work (G := G) w; omega))⟩
  refine calls_le (m := 0) (calls_each (n := 1) fun i => calls_ite (calls_one _) (calls_pure _)) (fun _ => calls_pure _) ?_
  have : G.n ≤ G.width := Nat.le_add_right ..
  have := le_work (G := G) w; omega
theorem noted_profile (c : Win) (E) : (noted T c E).Profile Call.isOra (fun _ => false) fun _ => 1 := fun x s o => by
  cases x with
  | ora z => exact ⟨call (Sum.inr (Sum.inl z)), rfl, fun _ => weigh_side _ le_rfl⟩
  | _ => cases o
theorem spread (c : Win) (E) : Spread (noted T c E) watch mark (1 / 2 ^ 512) := by
  have one (d : Option Dig) : (unif Dig).toOuterMeasure {y | some y = d} ≤ .ofReal (1 / 2 ^ 512) := by
    refine le_trans (MeasureTheory.measure_mono (t := {d.getD 0}) fun y h => by cases h; rfl) ?_
    rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, Nat.cast_pow,
      show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
  have two (d : Option Dig) : (unif (Key × Dig)).toOuterMeasure {y | some y.2 = d} ≤ .ofReal (1 / 2 ^ 512) := by
    have e : (unif (Key × Dig)).map Prod.snd = unif Dig :=
      (Reprogram.unif_prod _).trans ((congrArg _ (funext fun _ => PMF.bind_pure _)).trans (PMF.bind_const ..))
    have := one d
    rw [← e, PMF.toOuterMeasure_map_apply] at this
    exact this
  intro z z' y' h _ u; clear u
  rcases z with (x | x | x | x) | x
  · cases x <;> first | (cases h; done) | exact one _ | exact two _
  · cases h
  · cases h
  · cases h
  · cases x with
    | seed i x => cases x <;> first | (cases h; done) | exact one _
    | _ => cases h
theorem leaves_lazy {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) (U) :
    ∀ a ∈ (lazy ν p U).support, P a := by
  induction p generalizing U with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b) U a hb
  | ask z k ih =>
    cases e : U z with
    | some v => rw [lazy_ask_some _ e]; exact ih v (h v) U
    | none => rw [lazy_ask_none _ e]; intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b) _ a hb
theorem leaves_serve {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α}
    (r : (x : Q) → σ → Prog Q' R' (R x × σ)) (h : Leaves P p) (s : σ) : Leaves (fun y => P y.1) (p.serve r s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact leaves_bind (leaves_true _) fun a _ => ih a.1 (h a.1) a.2
theorem logged_law (c : Win) (A : Attacker T) : ∃ q : PMF (Ending × Now T × Seen (Below T)),
    (∀ y ∈ q.support, y.2.1.2.forged.isSome → y.1.forged) ∧ ∀ E (fin : Bool → Now T → Seen (Below T) → Prop),
    ((noted T c E).logged Call.isOra watch fin).chance A = (avg q fun y => indB (decide (fin (decide (E y.1 y.2.1)) y.2.1 y.2.2))).toReal := by
  let Γ := (noted T c fun _ _ => True).logged Call.isOra watch fun _ _ _ => True
  refine ⟨lazy (law T) (play (raise (Γ.first ())) (fun x s => raise (Γ.host x s))
    (fun a s => (fun r => (r.1, s.1, r.2)) <$> (ending c a s.1).serve (logger watch) s.2) A) fun _ => none, leaves_lazy _ ?_ _, fun E fin => ?_⟩
  · refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun r _ => leaves_bind (leaves_serve
      (P := fun e : Ending => r.2.1.2.forged.isSome → e.forged) _ ?_ _) fun _ h => h
    refine leaves_bind (P := fun x : Option (Forged G) => r.2.1.2.forged.isSome → x.isSome) ?_ fun _ h => leaves_bind (leaves_true _) fun _ _ =>
      leaves_bind (leaves_true _) fun _ _ => h
    unfold found
    cases r.2.1.2.forged with
    | none => exact leaves_map _ fun _ h => by cases h
    | some y => exact fun _ => rfl
  · rw [chance_eq, ← map_true, ← lazy_map, ← play_map]
    refine congrArg (fun l => (lazy (law T) (play (raise (Γ.first ())) (fun x s => raise (Γ.host x s)) l A) (fun _ => none) true).toReal) ?_
    funext a s
    simp only [Game.logged, noted, Game.on, raise_lower, map_eq_pure_bind, serve_then, LawfulMonad.bind_assoc, pure_bind]
    rfl
theorem charges (tl : Tools) : Charges := fun G T c C' ld w A v N fit hv hs => by
  obtain ⟨q, hq, e⟩ := logged_law c A
  have col := ((tl.collides _ _ _ _ (noted T c fun _ _ => True) Call.isOra watch A).2 v 1 (calls G w N) (noted_profile c _) hv).1
    _ mark _ (by positivity) (spread c _) |>.1 ((tl.owns _ _ _ _ _ _ _ _ _ _ _ A N hs).1 _ _ (noted_steps fit c _))
  have forg := (forged_le fit c A).trans (tl.forges _ _ _)
  refine (seeded_le fit.count c A).trans ?_
  rw [← (tl.collides _ _ _ _ _ Call.isOra watch A).1] at forg ⊢
  refine le_trans ?_ (add_le_add_left (add_le_add_left (add_le_add col forg) _) _)
  refine (e _ _).trans_le (le_of_le_of_eq ?_ (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (e _ _) (e _ _))
    (e Stray fun b _ l => b ∧ Apart mark l)) (sum_congr rfl fun r _ => e (Event r) fun b _ l => b ∧ Apart mark l)).symm)
  have fin (φ : Ending × Now T × Seen (Below T) → Bool) : (avg q fun y => indB (φ y)) ≠ ⊤ := map_true q φ ▸ PMF.apply_ne_top _ _
  rw [← ENNReal.toReal_sum fun _ _ => fin _, ← ENNReal.toReal_add (fin _) (fin _),
    ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨fin _, fin _⟩) (fin _),
    ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨fin _, fin _⟩, fin _⟩) (ENNReal.sum_ne_top.2 fun _ _ => fin _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨fin _, fin _⟩, fin _⟩,
    ENNReal.sum_ne_top.2 fun _ _ => fin _⟩) ?_
  unfold avg
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_add, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun y => ?_
  by_cases z : q y = 0
  · simp [z]
  rw [← mul_sum, ← mul_add, ← mul_add, ← mul_add]
  refine mul_le_mul_right ?_ _
  have hy := hq y ((PMF.mem_support_iff ..).2 z)
  obtain ⟨y, s, l⟩ := y
  have le (b : Bool) : indB b ≤ 1 := by cases b <;> simp [indB]
  have yes (P : Prop) (i : Decidable P) (h : P) : 1 ≤ indB (@decide P i) := by simp [indB, h]
  have pick (F : ℕ → ℝ≥0∞) (r : ℕ) (hr : r ≤ G.W.qG) (h : 1 ≤ F r) : 1 ≤ ∑ r ∈ range (G.W.qG + 1), F r :=
    h.trans (single_le_sum (fun _ _ => zero_le) (mem_range.2 (Nat.lt_succ_of_le hr)))
  by_cases a : Apart mark l
  swap
  · exact (le _).trans (le_trans (yes _ _ a) (le_self_add.trans (le_self_add.trans le_self_add)))
  by_cases f : y.forged
  · exact (le _).trans (le_trans (by simp [indB, f]) (le_add_self.trans (le_self_add.trans le_self_add)))
  by_cases b : y.win
  swap
  · simp [indB, f, b]
  by_cases t : Twice s
  · refine (le _).trans (le_trans (pick _ _ le_rfl (yes _ _ ⟨decide_eq_true ?_, a⟩)) le_add_self)
    rw [Event, if_pos rfl]
    exact ⟨t, by simpa using fun h => f (hy h)⟩
  by_cases st : Stray y s
  · exact (le _).trans (le_trans (by simp [indB, st, a]) (le_add_self.trans le_self_add))
  simp only [Stray, b, f, true_and, not_forall, not_not, Bool.false_eq_true, not_false_eq_true] at st
  obtain ⟨r, hr, m, hm, gid, hg, V, P, x, h⟩ := st
  refine (le _).trans (le_trans (pick _ r hr.le (yes _ _ ⟨decide_eq_true ?_, a⟩)) le_add_self)
  rw [Event, if_neg hr.ne]
  exact ⟨b, f, t, m, hm, gid, hg, V, P, x, h⟩
end Rime.Estimates.Repair.Still.Keygen.Shell

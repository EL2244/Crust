import Fips204.Proof.Fixed.Literal
import Fips204.Proof.Derived.Both
import Common.Tools.OracleTable
/-! # From the standard's secrets to uniform ones, one problem at a time -/
noncomputable section
namespace Fips204.Fixed
open Common Common.Prog Fips204.Derived Common.Threshold.Witness Function
open scoped ENNReal
set_option maxRecDepth 10000
variable {X : Xof} {b : Bound} {strong full : Bool} {Q α β : Type} {V : Q → Type} {B : Forger}

/-- The three parts of 128 uniform bytes are uniform and independent. -/
theorem mean_parts (g : Bytes → Bytes → Bytes → ℝ≥0∞) : mean (unif (Fin 128 → Fin 256)) (fun x =>
    g (part (List.ofFn x) 0 32) (part (List.ofFn x) 32 64) (part (List.ofFn x) 96 32)) =
    mean (unif Dig) fun r => mean (unif Rho) fun rho => mean (unif Rho) fun K => g (List.ofFn rho) (List.ofFn r) (List.ofFn K) := by
  rw [mean_comm, ← mean_unif_congr (Fin.appendEquiv 96 32), mean_unif_prod, ← mean_unif_congr (Fin.appendEquiv 32 64),
    mean_unif_prod]
  refine mean_congr _ fun rho _ => mean_congr _ fun r _ => mean_congr _ fun K _ => ?_
  have e : List.ofFn (n := 128) (Fin.appendEquiv 96 32 (Fin.appendEquiv 32 64 (rho, r), K)) =
      List.ofFn rho ++ (List.ofFn r ++ List.ofFn K) := by
    rw [← List.append_assoc, ← List.ofFn_fin_append, ← List.ofFn_fin_append]; rfl
  rw [e, part_append_left _ _ List.length_ofFn, part_append_right _ _ 0 64 (a := 32) List.length_ofFn,
    part_append_left _ _ List.length_ofFn, part_append_right _ _ 64 32 (a := 32) List.length_ofFn,
    part_append_right _ _ 0 32 (a := 64) List.length_ofFn, ← List.append_nil (List.ofFn K),
    part_append_left _ _ List.length_ofFn, List.append_nil]

theorem seed_key : Env.closed.Pr (sample (unif _) >>= seedD X b strong full B) =
    Env.closed.Pr ((sample (unif Dig) >>= fun r => pure (expandS ml65 X b (List.ofFn r))) >>= keyD X b strong full B) := by
  rw [pr_val, pr_val]
  refine congrArg (fun p : PMF Prop => (p True).toReal) (ext_mean fun φ => ?_)
  rw [val_sample, mean_bind]
  refine (mean_parts fun rho r K => mean (val (Prod.fst <$> play X b strong full B (derived X b K) rho (expandS ml65 X b r))) φ).trans ?_
  change _ = mean ((unif Dig).bind fun r => (unif Rho).bind fun rho => (unif Rho).bind fun K => val (Prod.fst <$>
    play X b strong full B (derived X b (List.ofFn K)) (List.ofFn rho) (expandS ml65 X b (List.ofFn r)))) φ
  simp only [mean_bind]

theorem key_nonce : prf .closed (fun (K : Fin 32 → Fin 256) x => pure fun i : Fin 64 => X.H (List.ofFn K ++ x) i)
    (nonceD X b strong full B) = Env.closed.Pr (sample uniformKey >>= keyD X b strong full B) -
      Env.closed.Pr (aside (fun _ => unif Dig) (nonceD X b strong full B)) := by
  refine congrArg (· - _) (Same.pr (Same.symm ?_) _)
  simp only [nonceD, onUniformKey, via_map, via_bind, via_sample, play_via, via_call, map_bind]
  refine (Same.sample_swap _ _ _).trans (Same.trans ?_ (Same.sample_swap _ _ _))
  exact Same.right _ fun rho => Same.sample_swap _ _ _

/-- Requests before j get uniform nonces, and the others ExpandMask at a uniform rho''. -/
def hybrid (X : Xof) (b : Bound) (j : ℕ) : Source fun _ : Empty => Unit := fun i _ =>
  if i < j then sample (uniformMasks b) else (fun r : Dig => masks X b (List.ofFn r)) <$> sample (unif Dig)
/-- The chance of a win on a uniform key and the given source. -/
def wins (X : Xof) (b : Bound) (strong full : Bool) (B : Forger) (src : Source fun _ : Empty => Unit) : ℝ :=
  Env.closed.Pr (Prod.fst <$> onUniformKey X b strong full B src)

theorem mask_early (l : PMF Nonces) (j : ℕ) : (sample l >>= maskD X b strong full B j).Same
    (Prod.fst <$> onUniformKey X b strong full B (put j (sample l) (hybrid X b j))) := by
  have e (v : Nonces) : maskD X b strong full B j v =
      Prod.fst <$> onUniformKey X b strong full B (put j (pure v) (hybrid X b j)) := by
    refine congrArg (fun src => Prod.fst <$> onUniformKey X b strong full B src) (funext fun i => funext fun x => ?_)
    simp only [put, hybrid]
    split_ifs <;> first | rfl | omega
  rw [funext e, ← map_bind]
  refine Same.map ?_ _
  exact (Same.sample_swap _ _ _).trans (Same.right _ fun rho => (Same.sample_swap _ _ _).trans
    (Same.right _ fun s => play_early _ _ _ _ _))
theorem mask_step (j : ℕ) : prg .closed (fun r : Dig => pure (masks X b (List.ofFn r))) (uniformMasks b)
    (maskD X b strong full B j) = wins X b strong full B (hybrid X b j) - wins X b strong full B (hybrid X b (j + 1)) := by
  rw [prg, Common.tell, (mask_early _ j).pr, show put j (sample (uniformMasks b)) (hybrid X b j) = hybrid X b (j + 1) from
    funext fun i => funext fun x => by simp only [put, hybrid]; split_ifs <;> first | rfl | omega]
  refine congrArg (· - _) (Same.pr ?_ _)
  refine (Same.sample_map (unif Dig) (fun r => masks X b (List.ofFn r)) _).symm.trans ((mask_early _ j).trans (Same.map ?_ _))
  refine Same.right _ fun rho => Same.right _ fun s => play_same (fun i x => ?_) _ _
  simp only [put, hybrid]
  split_ifs with h h'
  · omega
  · exact Same.sample_map (unif Dig) (fun r => masks X b (List.ofFn r)) pure
  · rfl
  · rfl
theorem hybrid_last {qS : ℕ} (hB : ∀ k, (B k).Calls (·.isRight) qS) :
    wins X b strong full B (hybrid X b qS) = wins X b strong full B fun _ _ => sample (uniformMasks b) := by
  simp only [wins, onUniformKey, play_budget (src := hybrid X b qS) (src' := fun _ _ => sample (uniformMasks b)) hB
    fun i hi => funext fun _ => if_pos hi]

/-! ## A random function at new inputs -/

abbrev Called : Empty ⊕ Bytes → Type := Two (fun _ => Unit) fun _ => Dig
abbrev Held := Tab (fun _ : Bytes => Dig) × Unit
/-- The empty host, and the private random function. -/
abbrev nil : (x : Empty) → Unit → PMF (Unit × Unit) := fun _ _ => .pure ((), ())
abbrev table : (x : Empty ⊕ Bytes) → Held → PMF (Called x × Held) := under nil (keeps fun _ => unif Dig)
abbrev asked (X : Xof) (b : Bound) : Source Called := fun _ x => (fun r : Dig => masks X b (List.ofFn r)) <$> call (Sum.inr x)
theorem table_none {x : Bytes} {T : Held} (h : T.1 x = none) : ∃ next : Dig → Tab fun _ : Bytes => Dig,
    (∀ v, Tab.size (next v) ≤ Tab.size T.1 + 1) ∧ table (.inr x) T = (unif Dig).map fun v => (v, next v, ()) := by
  refine ⟨_, fun v => Tab.size_update_le T.1 x v, ?_⟩
  simp only [table, under, keeps, h, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
theorem repeats {T : Tab fun _ : Bytes => Dig} {n : ℕ} (h : Tab.size T ≤ n) (mu : Bytes) :
    mean (unif Rho) (fun rnd => ind (T (List.ofFn rnd ++ mu) ≠ none)) ≤ n / 2 ^ 256 := by
  have := mean_unif_set (α := Rho) {rnd | T (List.ofFn rnd ++ mu) ≠ none} n
    ((Set.encard_le_encard_of_injOn (f := fun rnd : Rho => List.ofFn rnd ++ mu) (t := Tab.dom T) (fun _ h => h)
      fun _ _ _ _ e => List.ofFn_injective (List.append_cancel_right e)).trans h)
  rwa [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num,
    ← pow_mul] at this
theorem play_table {qS : ℕ} (hB : ∀ k, (B k).Calls (·.isRight) qS) (rho s) :
    Both (fun r r' => r.1 = r'.1) (qS * (qS / 2 ^ 256))
      (lawWith table (play X b strong full B (asked X b) rho s) (fun _ => none, ()))
      (lawWith nil (play X b strong full B (hybrid X b 0) rho s) ()) := by
  unfold play
  split
  swap
  · exact (Both.pure (Rel := fun r r' => r.1 = r'.1) rfl).mono (fun _ _ r => r) zero_le
  rename_i A s1 s2 _
  dsimp only
  generalize X.h _ 64 = tr
  generalize Vector.map (fun x => Vector.map (fun r => (power2Round r).2) x) _ = t0
  rw [lawWith_seq, lawWith_seq, lawWith_serve, lawWith_serve, PMF.bind_map, PMF.bind_map]
  refine ((Both.run (δ := 0) (δ' := qS / 2 ^ 256) (Inv := fun n (u : State × Held) (u' : State × Unit) => u.1 = u'.1 ∧ Tab.size u.2.1 + n ≤ qS)
    (o := (·.isRight)) (o' := (·.isRight)) (fun x u u' n hn i => ?_) (hB _) (hB _) ⟨rfl, by simp [Tab.size, Tab.dom]⟩).bind
    (ε₂ := 0) (Rel₂ := fun r r' => r.1 = r'.1) ?_).mono (fun _ _ r => r) (by simp)
  swap
  · rintro ⟨a, st, T⟩ ⟨_, _, _⟩ ⟨rfl, _, rfl, -⟩
    refine Both.pure ?_; rfl
  obtain x | M := x
  · exact x.elim
  obtain ⟨st, T⟩ := u
  obtain ⟨_, ⟨⟩⟩ := u'
  obtain ⟨rfl, i⟩ := i
  have hn : 1 ≤ n := hn
  refine Both.map ?_
  rw [signer_eq, signer_eq, lawWith_sample_seq, lawWith_sample_seq]
  refine ((Both.off (unif Rho) (repeats (T := T.1) (n := qS) (le_self_add.trans i) (X.h (tr ++ M) 64))).bind (ε₂ := 0) ?_).mono
    (fun _ _ r => r) (by simp)
  rintro rnd _ ⟨rfl, h⟩
  obtain ⟨next, hs, e⟩ := table_none (not_not.1 h)
  rw [asked, hybrid, if_neg (Nat.not_lt_zero _), bind_map_left, bind_map_left, lawWith_call_seq, lawWith_sample_seq,
    e, PMF.bind_map, ← add_zero 0]
  refine (Both.refl _).bind ?_
  rintro v _ rfl
  refine Both.pure ⟨rfl, rfl, ?_⟩
  calc _ ≤ Tab.size T.1 + 1 + ((n - 1 : ℕ) : ℕ∞) := add_le_add (hs v) le_rfl
    _ = Tab.size T.1 + n := by rw [add_assoc]; congr 1; exact_mod_cast Nat.add_sub_cancel' hn
    _ ≤ _ := i
theorem nonce_mask {qS : ℕ} (hB : ∀ k, (B k).Calls (·.isRight) qS) :
    |Env.closed.Pr (aside (fun _ => unif Dig) (nonceD X b strong full B)) - wins X b strong full B (hybrid X b 0)| ≤
      qS ^ 2 / 2 ^ 256 := by
  have c : Both (fun r r' => r.1 = r'.1) (qS * (qS / 2 ^ 256)) (lawWith table (nonceD X b strong full B) (fun _ => none, ()))
      (lawWith nil (Prod.fst <$> onUniformKey X b strong full B (hybrid X b 0)) ()) := by
    rw [nonceD, lawWith_map, lawWith_map, ← zero_add (qS * _ : ℝ≥0∞), ← zero_add (qS * _ : ℝ≥0∞)]
    refine Both.map ((Both.refl (unif Rho)).bind (f := fun rho => lawWith table (sample uniformKey >>= play X b strong full B
      (asked X b) (List.ofFn rho)) _) ?_)
    rintro rho _ rfl
    refine (Both.refl uniformKey).bind ?_
    rintro s _ rfl
    exact (play_table hB _ _).mono (fun _ _ r => congrArg Prod.fst r) le_rfl
  have e1 : Env.closed.Pr (aside (fun _ => unif Dig) (nonceD X b strong full B)) =
      (mean (lawWith table (nonceD X b strong full B) (fun _ => none, ())) fun r => ind r.1).toReal := by
    rw [Env.Pr, aside, Env.law_serve, Env.law_true]
    simp only [Env.served, Env.closed, Env.fixed, PMF.pure_map, mean_pure]
  have e2 : wins X b strong full B (hybrid X b 0) = (mean (lawWith nil
      (Prod.fst <$> onUniformKey X b strong full B (hybrid X b 0)) ()) fun r => ind r.1).toReal := by
    rw [wins, Env.pr_eq_mean]; exact congrArg _ (mean_pure _ _)
  have t : ((qS : ℝ≥0∞) * (qS / 2 ^ 256)).toReal = (qS : ℝ) ^ 2 / 2 ^ 256 := by simp [sq, mul_div_assoc]
  have f : (qS : ℝ≥0∞) * (qS / 2 ^ 256) ≠ ⊤ := ENNReal.mul_ne_top (by simp) (ENNReal.div_ne_top (by simp) (by simp))
  have h1 := toReal_le_add (mean_ind_ne_top _ _) f (by
    simpa using c.1 (fun r => ind r.1) (fun r => ind r.1) (fun _ => ind_le_one _) fun _ _ r => r ▸ le_rfl)
  have h2 := toReal_le_add (mean_ind_ne_top _ _) f (by
    simpa using c.2 (fun r => ind r.1) (fun r => ind r.1) (fun _ => ind_le_one _) fun _ _ r => r ▸ le_rfl)
  rw [e1, e2, abs_sub_le_iff, ← t]
  constructor <;> linarith

/-- The standard's game is the game on uniform draws plus the advantages, up to a repeated rnd. -/
theorem chance_uniform {qS : ℕ} (hB : ∀ k, (B k).Calls (·.isRight) qS) :
    |chance X b strong full B - advantage X b strong full B qS - wins X b strong full B fun _ _ => sample (uniformMasks b)| ≤
      qS ^ 2 / 2 ^ 256 := by
  have := nonce_mask (X := X) (b := b) (strong := strong) (full := full) hB
  rw [advantage, Finset.sum_congr rfl fun j _ => mask_step j, Finset.sum_range_sub', hybrid_last hB, prg, prg, Common.tell, Common.tell,
    ← chance_eq, ← seed_key, key_nonce]
  convert this using 2
  ring
theorem nonce_calls {qS : ℕ} (hB : ∀ k, (B k).Calls (·.isRight) qS) : (nonceD X b strong full B).Calls (·.isRight) qS :=
  Calls.map (Calls.sample_bind fun _ => Calls.sample_bind fun _ => play_calls (fun _ _ => (Calls.call_one _).map) hB _ _)
end Fips204.Fixed

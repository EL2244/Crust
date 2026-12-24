import Graupel.Adaptive.Whole.Proof.SumKnown
import Graupel.Proof.RangeUnion
import Graupel.Proof.Top.KeyChain
import Graupel.Proof.Top.OutHash
import Graupel.Proof.UpMoreFive
/-! # Graupel under adaptive corruption: from the game on sums to one ideal signer -/
noncomputable section
namespace Graupel.Falls.Sums
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Graupel.Proof.Up (still fixed_still)
open Graupel.Proof.Whole (costs_add costs_le costs_map costs_then costs_call costs_sample costs_drawn costs_each)
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open scoped ENNReal
attribute [local irreducible] each
set_option exponentiation.threshold 1300

theorem val_kept {Q Z κ σ τ α : Type} {V : Q → Type} {R : Z → Type} (H : (x : Z) → τ → PMF (R x × τ))
    (h : κ → (x : Q) → σ → Prog Z R (V x × σ)) (k : κ) (F) (p : Prog Q V α) : ∀ s u,
    val H F (p.serve (fun x s => (fun r => (r.1, s.1, r.2)) <$> h s.1 x s.2) (k, s)) u =
      val H (fun r => F (r.1, k, r.2)) (p.serve (h k) s) u := by
  induction p with
  | ret a => exact fun s u => (val_pure ..).trans (val_pure H (fun r => F (r.1, k, r.2)) (a, s) u).symm
  | draw q f ih => exact fun s u => (val_draw ..).trans ((congrArg _ (funext fun b => ih b s u)).trans (val_draw ..).symm)
  | ask x f ih =>
    exact fun s u => (val_bind ..).trans ((val_map ..).trans ((congrArg (val H · _ u) (funext₂ fun (r : V x × σ) t => ih r.1 r.2 t)).trans
      (val_bind ..).symm))
variable (g : (z : Top) → z.Ans engine) {E : Evaluator} {κ : Up.Keys engine} {n : ℕ} (rel : Bool)
  (B : Public engine → Prog Call Call.Reply Output)
section
variable (n1 : 1 ≤ n) (n2 : n ≤ 128) (ex : (setup E n 128 ∅).Exact κ) (pk : κ.k.pk = κ.table.pk)
include n1 n2 ex pk
theorem known_all : ∀ x, Known g E κ n rel x
  | .ora z => fun _ _ _ _ _ _ _ _ _ _ _ _ _ sound c go => by
    rw [val_ora (reads_boxed g E κ _), val_ora (c := calling E _) (reads_signer g rel)]; exact go _ _ _ _ _ _ _ _ _ _ _ _ sound c
  | .more .. => known_more g rel _ _
  | .moment x => known_moment g rel n1 n2 ex pk x
  | .tell .. => known_tell g rel n1 n2 ex _ _ _
  | .seal .. => known_seal g rel n1 n2 ex _ _ _
  | .lock .. => known_lock g rel n1 n2 ex _ _ _ _
  | .fall i => known_fall g rel i
  | .look z => known_look g rel z
theorem known_run (table : Up.Sums.tableOf g κ.table.toPublic = κ.table) :
    val (simBox E n (ringElement κ.x')) (fun b _ => indB b) (middle g E κ n rel B) .start ≤
      val (signer g rel) ((Signer.sign caps engine rel).fix g).fin ((toSign E n).run B κ.table.toPublic)
        ((κ.k, engine.key κ.x), (.start, ()), .start) := by
  have y {δ} (f : δ → _ → ℝ≥0∞) := (reads_signer g rel).yields f
  refine (val_aside ..).trans_le (le_of_le_of_eq ?_ ((val_aside ..).trans ((val_bind ..).trans ((y _ _ _ _).trans
    ((y _ _ _ _).trans (y _ _ _ _))))).symm)
  refine le_of_le_of_eq ?_ (Eq.symm (val_pure ..))
  refine le_of_le_of_eq ?_ ((val_bind ..).trans (val_kept _ (fun T => (calling E T).serve E T n) ..)).symm
  rw [inner, val_bind]
  erw [congrArg Table.above table]
  refine serve_le (fun a b a' b' => ∃ t φ K fr share chains W m u s T, a = (t, ⟨W, K, fr⟩) ∧ b = (T, ⟨share, chains, W, fun _ => none⟩) ∧
    a' = (t.put φ, ⟨share, chains, W, m⟩) ∧ b' = (T, (κ.k, engine.key κ.x), (u, ()), s) ∧ Sound E (.above κ.table) n t ∧
    Tied κ t φ K fr share m u s) ?_ ?_ _ _ _ _ _ ⟨_, fun _ => (none, 0), _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, .start n1, .start⟩
  · rintro x _ _ _ _ F F' ⟨t, φ, K, fr, share, chains, W, m, u, s, T, rfl, rfl, rfl, rfl, sound, c⟩ go
    exact known_all g rel n1 n2 ex pk x _ _ _ _ _ _ _ _ _ _ _ _ _ sound c fun _ _ _ _ _ _ _ _ _ _ _ _ s c =>
      go _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, s, c⟩
  rintro o _ _ _ _ ⟨t, φ, K, fr, share, chains, W, m, u, s, T, rfl, rfl, rfl, rfl, -, c⟩
  refine (val_pure ..).trans_le (le_of_le_of_eq ?_ (Eq.symm (val_pure ..)))
  refine le_of_le_of_eq ?_ ((Up.fin_on ..).trans ((Hops.Tool.Hyb.avg_ind _).symm.trans ((fixed_still ..).trans
    (Up.val_yields (Sign.yields_forges _ _ _ _ (v := Up.hashOf g) fun _ => (Up.reads_still (g := g)).yields _ _ _))))).symm
  rw [pk]
  cases rel
  · exact (congrArg (fun l => indB (Sign.forgesOf _ _ o l)) c.mus).ge
  · rcases o with _ | o
    · exact le_rfl
    simp only [Sign.forgesOf, Option.elim, if_true, indB, decide_eq_true_eq]
    split_ifs with a b
    exacts [le_rfl, (b ⟨a.1, fun q => a.2 (c.freed q)⟩).elim, zero_le, le_rfl]
end

/-- A tangent lies above the power. -/
theorem tangent {θ Y y : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (Y0 : 0 < Y) (y0 : 0 ≤ y) : y ^ θ ≤ θ * Y ^ (θ - 1) * y + (1 - θ) * Y ^ θ := by
  have a := mul_le_mul_of_nonneg_right (Real.geom_mean_le_arith_mean2_weighted h0 (sub_nonneg.2 h1) y0 Y0.le (by ring))
    (Real.rpow_pos_of_pos Y0 (θ - 1)).le
  have b : Y * Y ^ (θ - 1) = Y ^ θ := by rw [Real.rpow_sub_one Y0.ne']; field_simp
  rw [mul_assoc, ← Real.rpow_add Y0, show 1 - θ + (θ - 1) = 0 by ring, Real.rpow_zero, mul_one, add_mul, mul_assoc _ Y, b] at a
  linarith
variable (E n) in
/-- The dealer's keys miss the bounds on phases. -/
def missed : Prog Top (Sign.Top.Ans engine) Bool := (fun κ => decide ¬ (setup E n 128 ∅).Exact κ) <$> Two.Up.start engine
theorem missed_le {ε : ℝ} (n1 : 1 ≤ n) (n2 : n ≤ 128) (e0 : 0 ≤ ε) (ok : E.Correct ε) :
    lazy (Sign.Top.dist engine) (missed E n) (fun _ => none) true ≤ .ofReal (ε + 1 / 2 ^ 193) := by
  have a := (ranged E n 128 ∅ ε n2 le_rfl n1 e0 ok).rare
  have b := Two.Actual.sizes _ _ _ E.host n 128 ∅ (rosters E n 128 ∅) rfl
  refine (congrArg (· true) (lazy_map ..)).trans_le (le_trans (le_of_eq ?_) ((Reshare.Range.chance_mono _ (E := fun κ => ¬ (setup E n 128 ∅).Exact κ)
    fun κ _ h => ?_).trans ((Reshare.Range.chance_or ..).trans ((add_le_add a b).trans ?_))))
  · refine (PMF.map_apply ..).trans ?_
    refine Eq.trans ?_ (PMF.toOuterMeasure_apply ..).symm
    exact tsum_congr fun κ => by by_cases h : (setup E n 128 ∅).Exact κ <;> simp [h, Set.indicator]
  · by_contra! c
    have z : Up.Held.added κ.table 0 = κ.table := by simp only [Up.Held.added, add_zero]
    exact h (by simpa only [z] using c.1.table 0 (.inl rfl) (by rw [z]; exact c.2))
  · have p (k : ℕ) : (2 : ℝ) ^ (-(k : ℝ)) = 1 / 2 ^ k := by rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]
    have p1 := p 194; have p2 := p 1248
    have : (1 : ℝ) / 2 ^ 1248 ≤ 1 / 2 ^ 194 := by gcongr <;> norm_num
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    erw [p1, p2]
    rw [pow_succ _ 193] at this ⊢
    linarith [show (1 : ℝ) / (2 ^ 193 * 2) + 1 / (2 ^ 193 * 2) = 1 / 2 ^ 193 by ring]
theorem indB_le (b : Bool) : indB b ≤ 1 := by cases b <;> simp [indB]
theorem at_table (n1 : 1 ≤ n) (n2 : n ≤ 128) {c d : ℝ≥0∞} (line : ∀ x ≤ 1, (.ofReal 1.04 * x) ^ (4095 / 4096 : ℝ) ≤ c * x + d) :
    fixed g (aside Place.law ((sums E n rel).play B)) true ≤
      c * fixed g ((Signer.sign caps engine rel).play ((toSign E n).run B)) true + fixed g (missed E n) true + d := by
  have e : Two.Sign.start engine = (fun κ => (κ.table.toPublic, κ.k, engine.key κ.x)) <$> Two.Up.start engine := rfl
  rw [← Hops.Tool.Hyb.avg_ind, fixed_still, ← Hops.Tool.Hyb.avg_ind (fixed g (missed E n)), missed]
  refine ((val_aside ..).trans (congrArg (val _ _ · _) (play_on ..))).trans_le (le_of_le_of_eq ?_ (congrArg (c * · + _ + d) (Up.worth_on ..)))
  refine ((val_bind ..).trans ((val_bind ..).trans (Up.val_via (reads_plain g) ..))).trans_le (le_of_le_of_eq (b := avg
    (fixed g (Two.Up.start engine)) fun κ => c * val (signer g rel) ((Signer.sign caps engine rel).fix g).fin
      ((toSign E n).run B κ.table.toPublic) ((κ.k, engine.key κ.x), (.start, ()), .start) +
      indB (decide ¬ (setup E n 128 ∅).Exact κ) + d) (avg_le_avg fun κ hκ => ?_) ?_)
  · obtain ⟨table, pk⟩ := Two.Up.Sums.start_keys g hκ
    by_cases ex : (setup E n 128 ∅).Exact κ
    swap
    · exact (mean_le_one _ fun _ => mean_le_one _ fun r => indB_le _).trans (le_add_right (le_add_left (by simp [ex, indB])))
    refine ((val_bind ..).trans (val_sample ..)).trans_le (le_trans (avg_le_avg fun a _ => ?_) ((veiled E n (ringElement κ.x') _
      (middle g E κ n rel B) indB n1 (middle_falls g E κ n rel B) (middle_sums g E κ n rel B) indB_le).trans
      ((line _ (mean_le_one _ fun r => indB_le _)).trans
        (add_le_add_left (le_add_right (mul_le_mul_right (known_run g rel B n1 n2 ex pk table) _)) _))))
    refine (val_pure ..).trans_le (le_trans ?_ (fresh_le g rel n1 n2 ex B))
    refine (val_bind ..).trans_le (le_of_le_of_eq ?_ (val_bind ..).symm)
    exact (val_kept _ (fun k : Up.Keys engine × (Party → RQ) => (plain E k.1 k.2).serve E (.above k.1.table) n) ..).le
  · simp only [Common.avg_eq_mean, mean_add, mean_const, mean_mul]
    refine congrArg₂ (c * · + · + d) ?_ ((congrArg (mean · _) (fixed_map ..)).trans (mean_map ..)).symm
    have first : ((Signer.sign caps engine rel).fix g).first = _ := (Up.first_on ..).trans ((fixed_map ..).trans
      ((congrArg _ ((congrArg _ e).trans (fixed_map ..))).trans (PMF.map_comp ..)))
    refine Eq.symm ((congrArg (avg · _) first).trans ?_)
    exact mean_map ..
theorem smudged : Smudged := fun E n ε rel B n1 n2 e0 ok => by
  have := @Up.Sums.top_countable engine
  set R := (Signer.sign caps engine rel).chance ((toSign E n).run B)
  have R0 : 0 ≤ R := ENNReal.toReal_nonneg
  have key (Y : ℝ) (Y0 : 0 < Y) : (sums E n rel).chance B ≤ ε + 1 / 2 ^ 193 +
      (4095 / 4096 * Y ^ (4095 / 4096 - 1 : ℝ) * (1.04 * R) + (1 - 4095 / 4096) * Y ^ (4095 / 4096 : ℝ)) := by
    have h := lazy_le (Sign.Top.dist engine) _ _ _ (.ofReal (4095 / 4096 * Y ^ (4095 / 4096 - 1 : ℝ) * 1.04))
      (.ofReal ((1 - 4095 / 4096) * Y ^ (4095 / 4096 : ℝ))) fun g => at_table (E := E) g rel B n1 n2 fun x x1 => by
        lift x to NNReal using ne_top_of_le_ne_top ENNReal.one_ne_top x1
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), mul_assoc _ 1.04]
        exact ENNReal.ofReal_le_ofReal (tangent (by norm_num) (by norm_num) Y0 (by positivity))
    replace h := (congrArg (· true) (Out.lazy_side (Sign.Top.dist engine) Place.law ((sums E n rel).play B))).symm.trans_le h
    rw [chance_eq]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans ((add_le_add_left (add_le_add_right (missed_le n1 n2 e0 ok) _) _).trans_eq ?_))
    have e : lazy (Sign.Top.dist engine) ((Signer.sign caps engine rel).play ((toSign E n).run B)) (fun _ => none) true = .ofReal R :=
      (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm.trans (congrArg _ (chance_eq (Signer.sign caps engine rel) _).symm)
    rw [e, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  rcases R0.eq_or_lt with z | z
  · rw [← z, mul_zero, Real.zero_rpow (by norm_num), add_zero]
    refine le_of_forall_pos_le_add fun δ δ0 => (key (δ ^ (4096 / 4095 : ℝ)) (by positivity)).trans ?_
    rw [← z, ← Real.rpow_mul δ0.le (4096 / 4095) (4095 / 4096)]
    norm_num; linarith
  · refine (key (1.04 * R) (by positivity)).trans_eq ?_
    rw [Real.rpow_sub_one (by positivity)]; field_simp; ring

theorem paid : Paid := fun E n d s m => by
  have up (T z) : Whole.Costs (Whole.sided (Signer.Call.rate d s m) 0) ((calling E T).up z) d := costs_call _ le_rfl
  refine ⟨fun i => costs_le (n := d) (costs_call _ le_rfl) (fun _ => costs_add (n := d) (costs_call _ le_rfl) fun _ =>
    costs_add (n := d) (m := 0) (costs_call _ le_rfl) fun _ => trivial) (by omega), fun x ⟨T, t, h⟩ => costs_map ?_, fun _ _ => trivial⟩
  have one (x) (o : Signer.Call.rate d s m x ≤ m) : Whole.Costs (Whole.sided (Signer.Call.rate d s m) 0) (below x) m := costs_call _ o
  rcases x with z | ⟨pre, nb⟩ | x | ⟨τ, j, x⟩ | ⟨τ, x, keys⟩ | ⟨τ, j, l', x⟩ | i | z <;> simp only [Code.serve, Call.rate]
  · exact costs_map (up ..)
  · split_ifs
    swap; · trivial
    refine costs_le (costs_map (one _ le_rfl)) (fun _ => costs_add (up ..) fun _ => costs_map (costs_each fun _ =>
      costs_add (up ..) fun _ => up ..)) ?_
    have := nb.2; nlinarith
  · repeat' split
    any_goals trivial
    refine costs_le (n := m) (costs_drawn fun _ => costs_drawn fun _ => costs_drawn fun _ => costs_drawn fun _ => costs_map (one _ le_rfl))
      (fun _ => costs_add (costs_add (up ..) fun _ => costs_add (up ..) (m := 0) fun _ => trivial) fun _ => costs_add (m := 0)
        (costs_add (costs_each fun _ => up ..) fun _ => costs_map (costs_each fun _ => costs_map (up ..))) fun _ => trivial) (by omega)
  · repeat' split
    any_goals trivial
    exact costs_map (costs_drawn fun _ => costs_drawn fun _ => trivial)
  · repeat' split
    any_goals trivial
    exact costs_then (costs_drawn fun _ => costs_drawn fun _ => costs_map (one _ le_rfl)) (by omega)
  · repeat' split
    any_goals trivial
    exact costs_le (costs_each fun _ => up ..) (fun _ => costs_map (costs_drawn fun _ => costs_add (m := 0) (one _ le_rfl) fun _ =>
      costs_drawn fun _ => costs_drawn fun _ => trivial)) (by omega)
  · split_ifs
    exacts [costs_map (costs_drawn fun _ => costs_drawn fun _ => trivial), trivial]
  · split_ifs
    swap; · trivial
    refine costs_map (Whole.costs_elim ?_ fun _ => trivial)
    obtain ⟨j, w, _ | _ | _ | _ | _ | _ | _ | _, x⟩ := z <;> cases h.string _ <;>
      first | exact costs_call _ zero_le | exact costs_map (costs_call _ le_rfl)
/-- The layer passes its caller's output on. -/
theorem hinted (h : ∀ i, Leaves Key.Hinted (B i)) (i) : Leaves Key.Hinted ((toSign E n).run B i) := by
  exact Key.leaves_run (toSign E n) h (fun _ _ o => o) i
end Graupel.Falls.Sums

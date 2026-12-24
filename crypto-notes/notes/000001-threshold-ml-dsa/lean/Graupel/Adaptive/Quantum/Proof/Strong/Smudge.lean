import Graupel.Adaptive.Quantum.Proof.Strong.SmudgeBox
/-! # From the game on sums with picked points to the ideal signer with its record -/
noncomputable section
namespace Graupel.Falls.Sums.Marked
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Graupel.OneMore (unpack)
open Graupel.Proof.Up (hashOf still fixed_still)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Release.Marks (Points yields_beaten)
open scoped ENNReal
attribute [local irreducible] each
set_option exponentiation.threshold 1300
variable (g : (z : Top) → z.Ans engine) {E : Evaluator} {κ : Up.Keys engine} {n : ℕ} (B : Public engine → Prog Call Call.Reply Output)

/-- The two records hold the same points, and the second lists no more attempts. -/
def Within (p p' : Points) : Prop := p'.point = p.point ∧ p'.freed ⊆ p.freed
/-- A sound list with a point that is not spent holds a valid signature at such a point. -/
theorem Within.beaten {p p' : Points} (h : Within p p') {pk o} (sound : Sign.Low.Sound (hashOf g) pk o) (win : verdict g pk o p = true) :
    p'.Beaten (hashOf g) pk o := by
  rcases o with _ | f
  · cases win
  obtain ⟨e, he, free⟩ := of_decide_eq_true win
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun e : OneMore.High × Sig =>
    decide (¬ p'.Spent (muOf (hashOf g) pk f.1 ++ w1Encode e.1) ∧ Common.weight e.2.h ≤ 55))).2 ⟨e, he, decide_eq_true
      ⟨fun ⟨τ, a, b⟩ => free ⟨τ, h.2 a, h.1 ▸ b⟩, ((sound f rfl).1 e he).2.1⟩⟩)
  obtain ⟨v, -, w⟩ := (sound f rfl).1 d (List.mem_of_find?_eq_some hd)
  have found := List.find?_some hd
  exact ⟨(f.1, d.2), by simp only [Points.chosen, Option.bind_some, hd, Option.map_some]; rfl, v, w ▸ (of_decide_eq_true found).1⟩
/-- Under true replies the result meets P. -/
theorem val_gives {Q Z σ τ α : Type} {V : Q → Type} {R : Z → Type} {H : (x : Z) → τ → PMF (R x × τ)} {h : (x : Q) → σ → Prog Z R (V x × σ)}
    {ok : (x : Q) → V x → Prop} (exact : ∀ x s, Leaves (fun r => ok x r.1) (h x s)) {P : α → Prop} {p : Prog Q V α} (k : Sign.Low.Gives ok P p) (F) :
    ∀ s u, val H F (p.serve h s) u ≤ val H (fun r u => if P r.1 then F r u else 0) (p.serve h s) u := by
  induction p with
  | ret a =>
    exact fun s u => (val_pure ..).trans_le ((if_pos (show P a from k)).symm.trans (val_pure H (fun (r : α × σ) u => if P r.1 then F r u else 0) (a, s) u).symm).le
  | draw d t ih => exact fun s u => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b (k b) s u).trans_eq (val_draw ..).symm)
  | ask x t ih =>
    refine fun s u => (val_bind ..).trans_le (((val_leaves (exact x s) _ u).trans (avg_le_avg fun r _ => ?_)).trans_eq (val_bind ..).symm)
    beta_reduce
    split_ifs with c
    exacts [ih r.1.1 (k.2 _ c) r.1.2 r.2, zero_le]
variable (n1 : 1 ≤ n) (n2 : n ≤ 128) (ex : (setup E n 128 ∅).Exact κ) (pk : κ.k.pk = κ.table.pk)
include n1 n2 ex pk
theorem Within.next {p p' t φ K fr share m u s t' φ' K' fr' share' m' u' s' W} (h : Within p p') (sound : Sound E (.above κ.table) n t)
    (c : Tied κ t φ K fr share m u s) (c' : Tied κ t' φ' K' fr' share' m' u' s') {x : Call} {r}
    (fit : Fits g E κ t fr x (r, t', ⟨W, K', fr'⟩)) : Within (noted g κ.table.pk x r fr fr' p)
      (tracked g x r ((κ.k, engine.key κ.x), (u, ()), s) ((κ.k, engine.key κ.x), (u', ()), s') p') := by
  cases x <;> try exact h
  case moment x =>
    cases r
    · exact h
    simp only [noted, tracked, c.used, c'.used, if_pos (fit rfl), pk]
    exact ⟨by rw [h.1], h.2⟩
  case lock τ j l' x =>
    have keep : Within (noted g κ.table.pk (.lock τ j l' x) r fr fr' p) p' := by
      simp only [noted]; split_ifs
      exacts [⟨h.1, List.subset_cons_of_subset _ h.2⟩, h]
    simp only [tracked, c.locked, c'.locked]
    split_ifs with a
    swap; · exact keep
    obtain ⟨k, e, grows⟩ := fit a
    obtain ⟨ok, rfl, -⟩ := sound.kept τ k e
    obtain ⟨i, z, stage, -⟩ := c.held _ k e
    simp only [stage]
    split_ifs with o
    swap; · exact keep
    simp only [noted, if_pos (grows fun j => (Release.holds_iff (fits n1 n2).unit ex j l' ok.2.1 ok.2.2).2
      (Release.released (x := ⟨k.x.τ, 0, l', 1, 0, 0, one_pos, zero_le⟩) (c := k.name) (z := z) o))]
    exact ⟨h.1, List.cons_subset_cons _ h.2⟩
theorem known_run (table : Up.Sums.tableOf g κ.table.toPublic = κ.table) (sound : Strong.Sound B) :
    val (simBox E n (ringElement κ.x')) (fun b _ => indB b) (middle g E κ n B) .start ≤
      val (Strong.sign.fix g).host (Strong.sign.fix g).fin ((toSign E n).run B κ.table.toPublic)
        (((κ.k, engine.key κ.x), (.start, ()), .start), .start) := by
  let X := lazily g
  have y {δ} (f : δ → _ → ℝ≥0∞) := X.reads.2.yields f
  refine (val_aside ..).trans_le (le_of_le_of_eq ?_ ((val_aside ..).trans ((val_bind ..).trans ((y _ _ _ _).trans
    ((y _ _ _ _).trans (y _ _ _ _))))).symm)
  refine le_of_le_of_eq ?_ (Eq.symm (val_pure ..))
  refine le_of_le_of_eq ?_ ((val_bind ..).trans (val_kept _ (fun T => (calling E T).serve E T n) ..)).symm
  rw [inner, val_bind]
  erw [congrArg Table.above table]
  have key : κ.table.pk = ⟨κ.table.rho, g (.inr (.a κ.table.rho)), high κ.table.T⟩ := congrArg Up.Table.pk table.symm
  refine (val_gives (h := noting g E κ n) (ok := Strong.trueSum (hashOf g) κ.table.rho (g (.inr (.a κ.table.rho))))
    (fun x s => leaves_bind (fits_serve g E κ n x s.1.1 s.1.2) fun r c => ?_) (key ▸ sound _ _ κ.table.toPublic) _ _ _).trans ?_
  · cases x <;> try trivial
    exact (congrArg (Sign.Low.trueTop _ _ _ _) (c : r.1 = _)).mpr (Sign.Low.true_of g _ _)
  refine serve_le (fun a b a' b' => ∃ t φ K fr share chains W m u s T p p', a = ((t, ⟨W, K, fr⟩), p) ∧
    b = (T, ⟨share, chains, W, fun _ => none⟩) ∧ a' = (t.put φ, ⟨share, chains, W, m⟩) ∧ b' = (T, ((κ.k, engine.key κ.x), (u, ()), s), p') ∧
    Sound E (.above κ.table) n t ∧ Tied κ t φ K fr share m u s ∧ Within p p') ?_ ?_ _ _ _ _ _
    ⟨_, fun _ => (none, 0), _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, .start n1, .start, rfl, List.Subset.refl _⟩
  · rintro x _ _ _ _ F F' ⟨t, φ, K, fr, share, chains, W, m, u, s, T, p, p', rfl, rfl, rfl, rfl, sound, c, w⟩ go
    refine ((val_map ..).trans_le (val_leaves (fits_serve g E κ n x t ⟨W, K, fr⟩) _ _)).trans (le_of_le_of_eq ?_
      (X.track E _ n x (fun τ h e => let ⟨k, a, b⟩ := of_put e; b ▸ (sound.kept τ k a).2.1) _ (T, (κ.k, engine.key κ.x), (u, ()), s) p' F').symm)
    refine known_all g true n1 n2 ex pk x _ _ _ _ _ _ _ _ _ _ _ _ _ sound c fun _ _ _ _ _ _ _ _ _ _ _ _ sound' c' => ?_
    split_ifs with fit
    exacts [go _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, sound', c', w.next g n1 n2 ex pk sound c c' fit⟩, zero_le]
  rintro o _ _ _ _ ⟨t, φ, K, fr, share, chains, W, m, u, s, T, p, p', rfl, rfl, rfl, rfl, -, -, w⟩
  split_ifs with ok
  swap; · exact zero_le
  refine (val_pure ..).trans_le (le_of_le_of_eq ?_ (Eq.symm (val_pure ..)))
  have hash (z) : Sign.Yields (fixed g : Prog _ _ Bool → _) (Up.hashing call z) (hashOf g z) := fun _ => rfl
  refine le_of_le_of_eq ?_ ((congrArg (fixed g · true) (raise_lower _)).trans (congrArg (· true) (yields_beaten p' κ.k.pk hash o).fixed)).symm
  cases e : verdict g κ.table.pk o p
  · exact zero_le
  · rw [pk, decide_eq_true (w.beaten g ok e)]; exact (PMF.pure_apply_self _).ge
omit ex pk
theorem at_table (sound : Strong.Sound B) {c d : ℝ≥0∞} (line : ∀ x ≤ 1, (.ofReal 1.04 * x) ^ (4095 / 4096 : ℝ) ≤ c * x + d) :
    fixed g (aside Place.law ((Strong.sums E n).play B)) true ≤
      c * fixed g (Strong.sign.play ((toSign E n).run B)) true + fixed g (missed E n) true + d := by
  have e : Two.Sign.start engine = (fun κ => (κ.table.toPublic, κ.k, engine.key κ.x)) <$> Two.Up.start engine := rfl
  rw [← Hops.Tool.Hyb.avg_ind, fixed_still, ← Hops.Tool.Hyb.avg_ind (fixed g (missed E n)), missed]
  refine (val_aside ..).trans_le (le_of_le_of_eq ?_ (congrArg (c * · + _ + d) (Up.worth_on ..)))
  refine ((val_bind ..).trans ((congrArg (val _ _ · _) ((raise_map ..).trans (congrArg _ (raise_lower _)))).trans ((val_map ..).trans
    ((val_bind ..).trans (Up.val_via (reads_plain g) ..))))).trans_le (le_of_le_of_eq (b := avg
    (fixed g (Two.Up.start engine)) fun κ => c * val (Strong.sign.fix g).host (Strong.sign.fix g).fin
      ((toSign E n).run B κ.table.toPublic) (((κ.k, engine.key κ.x), (.start, ()), .start), .start) +
      indB (decide ¬ (setup E n 128 ∅).Exact κ) + d) (avg_le_avg fun κ hκ => ?_) ?_)
  · obtain ⟨table, pk⟩ := Two.Up.Sums.start_keys g hκ
    by_cases ex : (setup E n 128 ∅).Exact κ
    swap
    · exact (mean_le_one _ fun _ => mean_le_one _ fun r => indB_le _).trans (le_add_right (le_add_left (by simp [ex, indB])))
    refine ((val_bind ..).trans (val_sample ..)).trans_le (le_trans (avg_le_avg fun a _ => ?_) ((veiled E n (ringElement κ.x') _
      (middle g E κ n B) indB n1 (middle_calls g E κ n B (middle_falls g E κ n true B))
      (fun k => middle_calls g E κ n B (middle_sums g E κ n true B k)) indB_le).trans
      ((line _ (mean_le_one _ fun r => indB_le _)).trans
        (add_le_add_left (le_add_right (mul_le_mul_right (known_run g B n1 n2 ex pk table sound) _)) _))))
    exact (val_pure ..).trans_le (fresh_le g B n1 n2 ex)
  · simp only [Common.avg_eq_mean, mean_add, mean_const, mean_mul]
    refine congrArg₂ (c * · + · + d) ?_ ((congrArg (mean · _) (fixed_map ..)).trans (mean_map ..)).symm
    have first : (Strong.sign.fix g).first = _ := (congrArg _ ((raise_map ..).trans (congrArg _ (raise_lower _)))).trans ((fixed_map ..).trans
      ((congrArg _ ((fixed_map ..).trans ((congrArg _ ((congrArg _ e).trans (fixed_map ..))).trans (PMF.map_comp ..)))).trans (PMF.map_comp ..)))
    refine Eq.symm ((congrArg (avg · _) first).trans ?_)
    exact mean_map ..
end Graupel.Falls.Sums.Marked
namespace Graupel.Adaptive.Strong
open Common Common.Hop Graupel.Falls Graupel.Falls.Sums Graupel.Proof
set_option exponentiation.threshold 1300 in
theorem smudged : Smudged := fun E n ε B n1 n2 e0 ok sound => by
  have := @Up.Sums.top_countable engine
  set R := sign.chance ((Sums.toSign E n).run B)
  have R0 : 0 ≤ R := ENNReal.toReal_nonneg
  have key (Y : ℝ) (Y0 : 0 < Y) : (sums E n).chance B ≤ ε + 1 / 2 ^ 193 +
      (4095 / 4096 * Y ^ (4095 / 4096 - 1 : ℝ) * (1.04 * R) + (1 - 4095 / 4096) * Y ^ (4095 / 4096 : ℝ)) := by
    have h := lazy_le (Sign.Top.dist engine) _ _ _ (.ofReal (4095 / 4096 * Y ^ (4095 / 4096 - 1 : ℝ) * 1.04))
      (.ofReal ((1 - 4095 / 4096) * Y ^ (4095 / 4096 : ℝ))) fun g => Marked.at_table (E := E) g B n1 n2 sound fun x x1 => by
        lift x to NNReal using ne_top_of_le_ne_top ENNReal.one_ne_top x1
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), mul_assoc _ 1.04]
        exact ENNReal.ofReal_le_ofReal (tangent (by norm_num) (by norm_num) Y0 (by positivity))
    replace h := (congrArg (· true) (Out.lazy_side (Sign.Top.dist engine) Place.law ((sums E n).play B))).symm.trans_le h
    rw [chance_eq]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans ((add_le_add_left (add_le_add_right (missed_le n1 n2 e0 ok) _) _).trans_eq ?_))
    have e : lazy (Sign.Top.dist engine) (sign.play ((Sums.toSign E n).run B)) (fun _ => none) true = .ofReal R :=
      (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm.trans (congrArg _ (chance_eq sign _).symm)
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
end Graupel.Adaptive.Strong

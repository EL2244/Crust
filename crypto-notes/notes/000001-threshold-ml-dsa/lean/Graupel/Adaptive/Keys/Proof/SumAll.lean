import Graupel.Adaptive.Keys.Proof.SumStages
import Graupel.Adaptive.Whole.Proof.SumAll
/-! # After influenced keys: from the game on sums to one ideal signer -/
noncomputable section
namespace Graupel.Falls.Sums.Offset
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Graupel.Adaptive.After (Source blank put)
open Graupel.Tamper (Change above)
open Graupel.Proof.Up (still fixed_still)
open Graupel.Proof.Whole (costs_add costs_le costs_map costs_then costs_call costs_sample costs_drawn costs_each)
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open scoped ENNReal
attribute [local irreducible] each
set_option exponentiation.threshold 1300
variable {S : Source} (g : (z : Top) → z.Ans engine) {E : Evaluator} {n : ℕ} (rel : Bool) (κ : Up.Keys engine)

/-! ## Counts -/
section
variable {Z Z' σ σ' α β : Type} {R : Z → Type} {R' : Z' → Type} {o : Z → Bool} {o' : Z' → Bool}
theorem leaves_via {P : α → Prop} (r : (x : Z) → Prog Z' R' (R x)) {p : Prog Z R α} (l : Leaves P p) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact l
  | draw q k ih => exact fun b => ih b (l b)
  | ask x k ih => exact Hop.leaves_bind (Hop.leaves_true _) fun y _ => ih y (l y)
theorem drops_via {Φ : σ → ℕ} {p : Prog Z R (α × σ)} {m} (h : Drops o Φ p m) {r : (x : Z) → Prog Z' R' (R x)}
    (hr : ∀ x, (r x).Calls o' (1 * (o x).toNat)) : Drops o' Φ (p.via r) m :=
  let ⟨a, l, c, e⟩ := h; ⟨a, l, (c.via hr).mono (one_mul a).le, leaves_via r e⟩
theorem drops_map {Φ : σ → ℕ} {Ψ : σ' → ℕ} {p : Prog Z R (α × σ)} {m} (h : Drops o Φ p m) (f : α × σ → β × σ')
    (e : ∀ r, Ψ (f r).2 = Φ r.2) : Drops o Ψ (f <$> p) m :=
  let ⟨a, l, c, u⟩ := h; ⟨a, l, c.map, Hop.leaves_bind u fun r v => (e r ▸ v : Ψ (f r).2 + a ≤ m)⟩
end
variable (S E n) in
/-- The run over the box, for the first keys κ. -/
def middle (B : Public engine → Prog _ (After.Staged Call.Reply Change S.Choice) Output) : Prog Ask Ask.Reply Bool :=
  (mid S g E n rel κ).run B ()
variable (B : Public engine → Prog _ (After.Staged Call.Reply Change S.Choice) Output)
theorem middle_drops (mark : Ask → Bool) {Φ : Tries (Vec 5 Fq) → ℕ} {a b} (pay : ∀ T, Paying g E n T Φ a b)
    (ha : ∀ k y t, (mark (.close k y t)).toNat = a k) (hb : ∀ i, (mark (.corrupt i)).toNat ≤ b) :
    (middle S g E n rel κ B).Calls mark (Φ .start) := by
  let o : Ask ⊕ Place → Bool := Sum.elim mark fun _ => false
  have one (k y t) : (ask (.close k y t)).Calls o (a k) := (Prog.Calls.call _).mono (ha ..).le
  have step (κ' : Up.Keys engine) := serve_drops (o := o) g E n (pay (.above κ'.table)) (c := boxed g E κ')
    (fun _ _ _ => rfl) (fun _ _ => trivial) (fun _ _ _ _ _ _ => (one ..).bind fun _ => (one ..).bind (b := 0) fun _ => .pure ..)
    (fun _ _ _ _ _ => (one ..).map) (fun _ _ _ _ _ => (one ..).bind (b := 0) fun _ => .sample_bind fun _ => .pure ..)
    (fun _ _ _ _ _ _ _ _ => (one ..).map) (fun i _ => ((Prog.Calls.call (o := o) (.inl (.corrupt i))).mono (hb _)).map) fun z s => by
      simp only [boxed]
      cases s.written z
      · cases (s.string z).bind z.ofKey
        exacts [.call _, trivial]
      · trivial
  have route (key v) (y) : (reroute n key v y).Calls o (1 * (o y).toNat) := by
    rcases y with (⟨k, y, t⟩ | i) | z
    · simp only [reroute]; split_ifs
      exacts [(one ..).mono ((ha ..).symm.trans (one_mul _).symm).le, trivial]
    · exact (Prog.Calls.call _).map.mono (one_mul _).ge
    · exact (Prog.Calls.call _).mono (one_mul _).ge
  let Ψ : (mid S g E n rel κ).σ → ℕ := Sum.elim (fun s => Φ s.2.2.1) fun s => Φ s.2.2.1
  have no {β} {s} {v : β} : Drops (R := Two Ask.Reply Place.Ans) o Ψ (pure (v, s)) (Ψ s) := ⟨0, zero_le, trivial, le_rfl⟩
  have host (x s) : Drops o Ψ ((mid S g E n rel κ).host x s) (Ψ s) := by
    rcases x with (x | d) | c <;> rcases s with ⟨b, t⟩ | ⟨b, t⟩
    · refine drops_map (Φ := fun s => Φ s.2.1) ?_ _ fun _ => rfl
      beta_reduce; split_ifs
      exacts [drops_map (step t.1 x t.2) _ fun _ => rfl, ⟨0, zero_le, trivial, le_rfl⟩]
    · exact drops_map (Φ := fun s => Φ s.2.1) (drops_map (drops_via (step t.1.1 x t.2) (route _ _)) _ fun _ => rfl) _ fun _ => rfl
    · cases b <;> exact ⟨0, zero_le, trivial, le_rfl⟩
    · exact no
    · cases b
      exacts [⟨0, zero_le, fun _ => trivial, fun _ => le_rfl⟩, no]
    · exact no
  let out (r : Output × (mid S g E n rel κ).σ) : Bool := match r.2 with
    | .inr (true, s) => Sign.forgesOf (Up.hashOf g) s.1.1.table.pk r.1 (if rel then s.2.2.freed else s.2.1.mus) | _ => false
  have last : (fun r => pure (out r)) = fun r : Output × (mid S g E n rel κ).σ => (mid S g E n rel κ).last r.1 r.2 := by
    funext ⟨a, s⟩; rcases s with _ | ⟨_ | _, s⟩ <;> rfl
  have all := calls_drop host out (B (blank κ.table.toPublic)) (.inl (false, κ, .start, ⟨fun _ => none, fun _ => none, []⟩))
  erw [last] at all
  refine (Prog.Calls.serve (o := o) (k := 1) (fun x T => ?_) all _).map.mono (one_mul _).le
  rcases x with x | z
  · exact (Prog.Calls.call _).map.mono (one_mul _).ge
  · simp only [keeps]; split
    exacts [trivial, (Prog.Calls.sample _ _).map]
theorem middle_falls : (middle S g E n rel κ B).Calls Ask.falls (n - 1) :=
  middle_drops g rel κ B _ (Φ := fun t => n - 1 - #t.fallen) (a := 0) (b := 1) (fun _ => ⟨fun _ _ => le_rfl, fun _ _ _ _ _ _ => le_rfl,
    fun _ _ _ _ _ _ => le_rfl, fun _ _ _ _ _ _ => le_rfl, fun _ _ _ _ _ _ _ _ => le_rfl,
    fun t i a => by simp only [card_insert_of_notMem a.1]; omega⟩) (fun _ _ _ => rfl) fun _ => le_rfl
theorem middle_sums (k) : (middle S g E n rel κ B).Calls (Ask.is k) (2 ^ 60) := by
  have flip {f : Name → Bool} {τ a} (m : ¬ update f τ true a) : ¬ f a := fun c => m (by
    by_cases e : a = τ; exacts [e ▸ update_self .., (update_of_ne e ..).trans c])
  refine (middle_drops g rel κ B _ (Φ := Tries.left k) (a := fun k' => (decide (k' = k)).toNat) (b := 0) (fun T => ⟨fun _ _ => le_rfl,
    fun x t α w y a => ?_, fun t τ _ _ _ a => left_done (τ := τ) (t := t) (by exact rfl) (fun b m => ⟨m.1, ?_⟩) ?_,
    fun t τ _ _ _ a => left_done (τ := τ) (t := t) (by exact rfl) (fun b m => ⟨m.1, ?_⟩) ?_,
    fun t τ _ _ _ _ _ a => left_done (τ := τ) (t := t) (by exact rfl) (fun b m => ⟨m.1, ?_⟩) ?_, fun _ _ _ => le_rfl⟩)
    (fun _ _ _ => rfl) fun _ => le_rfl).mono ?_
  · refine le_trans (le_of_eq ?_) (left_after g E n a k w y)
    cases k <;> simp
  · cases k <;> first | exact m.2 | exact flip m.2
  · rintro rfl; exact ⟨⟨by rw [a.1]; rfl, a.2.2⟩, fun m => m.2 (update_self ..)⟩
  · cases k <;> first | exact m.2 | skip
    by_cases e : b = τ; exacts [e ▸ a.2.1, (update_of_ne e ..).symm.trans m.2]
  · rintro rfl; exact ⟨⟨by rw [a.1]; rfl, a.2.1⟩, fun m => nomatch (update_self ..).symm.trans m.2⟩
  · cases k <;> first | exact m.2 | exact flip m.2
  · rintro rfl; exact ⟨⟨by rw [a.1]; rfl, a.2.2.2⟩, fun m => m.2 (update_self ..)⟩
  · have : (Tries.start : Tries (Vec 5 Fq)).waits k = ∅ := Set.eq_empty_of_forall_notMem fun _ m => nomatch m.1
    rw [Tries.left, this, Set.ncard_empty]; rfl

/-! ## The hop -/
variable (S E n) in
/-- Some draw and change pass the test and miss the bounds on phases. -/
def Bad (κ : Up.Keys engine) : Prop := ∃ c, ∃ y ∈ (S.draw c (above κ)).support,
  ∃ d : Change, d.passes (put κ y) ∧ ¬ (setup E n 128 ∅).Exact (d.low (put κ y))
variable (S E n) in
def missed : Prog Top (Sign.Top.Ans engine) Bool := (fun κ => decide (Bad S E n κ)) <$> Two.Up.start engine
theorem missed_le {e : ℝ} (rare : After.Rare S E n e) :
    lazy (Sign.Top.dist engine) (missed S E n) (fun _ => none) true ≤ .ofReal e := by
  have rare' : (lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).toOuterMeasure {κ | Bad S E n κ} ≤ .ofReal e := rare
  refine (congrArg (· true) (lazy_map ..)).trans_le (le_trans (le_of_eq ?_) rare')
  refine (PMF.map_apply ..).trans (Eq.trans ?_ (PMF.toOuterMeasure_apply ..).symm)
  exact tsum_congr fun κ => by by_cases h : Bad S E n κ <;> simp [h, Set.indicator]
variable {κ} in
theorem known_run (n1 : 1 ≤ n) (n2 : n ≤ 128) (good : ¬ Bad S E n κ) (pk : κ.k.pk = κ.table.pk)
    (table : Up.Sums.tableOf g κ.table.toPublic = κ.table) :
    val (simBox E n (ringElement κ.x')) (fun b _ => indB b) (middle S g E n rel κ B) .start ≤
      val (staying S g rel).host (staying S g rel).fin ((After.toSign S E n).run B (blank κ.table.toPublic)) (.inl (false, κ)) := by
  refine (val_aside ..).trans_le ((sim_le g rel (fun c y hy d a => by_contra fun u => good ⟨c, y, hy, d, a, u⟩) n1 n2 pk _).trans_eq ?_)
  have e := congrArg (fun t => IdealKeygen.fill 0 (Table.above t)) table
  rw [← e]
  have ora (z k) : val (withCoins (staying S g rel).host) (fun a t => (staying S g rel).fin a t.2) (.ask (.inl (.inl (.inl (.ora z)))) k)
      (fun _ => none, .inl (false, κ)) = val (withCoins (staying S g rel).host) (fun a t => (staying S g rel).fin a t.2) (k (g z))
      (fun _ => none, .inl (false, κ)) :=
    (val_ask ..).trans ((congrArg (avg · _) (staying_ora g rel z _ _)).trans (avg_pure ..))
  exact Eq.symm ((val_aside ..).trans ((ora ..).trans ((ora ..).trans (ora ..))))
theorem at_table (n1 : 1 ≤ n) (n2 : n ≤ 128) {c d : ℝ≥0∞} (line : ∀ x ≤ 1, (.ofReal 1.04 * x) ^ (4095 / 4096 : ℝ) ≤ c * x + d) :
    fixed g (aside Place.law ((After.sums S E n rel).play B)) true ≤
      c * fixed g ((After.sign S rel).play ((After.toSign S E n).run B)) true + fixed g (missed S E n) true + d := by
  have play : (After.sums S E n rel).play B = raise ((After.sums S E n rel).first () >>= fun y =>
      (B y.1).serve (After.sums S E n rel).host y.2 >>= fun r => (After.sums S E n rel).last r.1 r.2) := by
    simp only [Game.play, Hop.play, raise_bind, raise_serve]
  rw [← Hops.Tool.Hyb.avg_ind, fixed_still, ← Hops.Tool.Hyb.avg_ind (fixed g (missed S E n)), missed, play]
  refine ((val_aside ..).trans (val_raise ..)).trans_le (le_of_le_of_eq ?_ (congrArg (c * · + _ + d) (Up.worth_on ..)))
  refine ((val_bind ..).trans ((val_map ..).trans ((val_map ..).trans ((val_lower ..).trans ((val_bind ..).trans
    (Up.val_via (reads_plain g) ..)))))).trans_le (le_of_le_of_eq (b := avg (fixed g (Two.Up.start engine)) fun κ =>
      c * val (staying S g rel).host (staying S g rel).fin ((After.toSign S E n).run B (blank κ.table.toPublic)) (.inl (false, κ)) +
      indB (decide (Bad S E n κ)) + d) (avg_le_avg fun κ hκ => ?_) ?_)
  · obtain ⟨table, pk⟩ := Two.Up.Sums.start_keys g hκ
    by_cases bad : Bad S E n κ
    · exact (mean_le_one _ fun _ => mean_le_one _ fun r => indB_le _).trans (le_add_right (le_add_left (by simp [bad, indB])))
    refine ((val_bind ..).trans (val_sample ..)).trans_le (le_trans (avg_le_avg fun a _ => ?_) ((veiled E n (ringElement κ.x') _
      (middle S g E n rel κ B) indB n1 (middle_falls g rel κ B) (middle_sums g rel κ B) indB_le).trans
      ((line _ (mean_le_one _ fun r => indB_le _)).trans
        (add_le_add_left (le_add_right (mul_le_mul_right (known_run g rel B n1 n2 bad pk table) _)) _))))
    exact (val_pure ..).trans_le ((real_le g rel (fun c y hy d a => by_contra fun u => bad ⟨c, y, hy, d, a, u⟩) n1 n2 pk _ _).trans_eq
      (Eq.symm (val_aside _ _ (fun b _ => indB b) _)))
  · simp only [Common.avg_eq_mean, mean_add, mean_const, mean_mul]
    refine congrArg₂ (c * · + · + d) ?_ ((congrArg (mean · _) (fixed_map ..)).trans (mean_map ..)).symm
    have first : (staying S g rel).first = (fixed g (Two.Up.start engine)).map fun κ => (blank κ.table.toPublic, .inl (false, κ)) :=
      (congrArg _ ((raise_map ..).trans ((congrArg _ ((raise_map ..).trans (congrArg _ (raise_lower _)))).trans
        (Functor.map_map ..)))).trans (fixed_map ..)
    exact Eq.symm ((congrArg (avg · _) first).trans (mean_map ..))
end Graupel.Falls.Sums.Offset
namespace Graupel.Adaptive.After
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Falls.Sums Graupel.Falls.Sums.Offset Graupel.Proof
open Graupel.Proof.Whole (costs_add costs_le costs_map costs_then costs_call costs_sample costs_drawn costs_each)
open scoped ENNReal
attribute [local irreducible] each
set_option exponentiation.threshold 1300
theorem smudged : Smudged := fun S E n ε rel B n1 n2 e0 ok => by
  have := @Up.Sums.top_countable engine
  set R := (sign S rel).chance ((toSign S E n).run B)
  have R0 : 0 ≤ R := ENNReal.toReal_nonneg
  have key (Y : ℝ) (Y0 : 0 < Y) : (sums S E n rel).chance B ≤ ε +
      (4095 / 4096 * Y ^ (4095 / 4096 - 1 : ℝ) * (1.04 * R) + (1 - 4095 / 4096) * Y ^ (4095 / 4096 : ℝ)) := by
    have h := lazy_le (Sign.Top.dist engine) _ _ _ (.ofReal (4095 / 4096 * Y ^ (4095 / 4096 - 1 : ℝ) * 1.04))
      (.ofReal ((1 - 4095 / 4096) * Y ^ (4095 / 4096 : ℝ))) fun g => Offset.at_table (E := E) g rel B n1 n2 fun x x1 => by
        lift x to NNReal using ne_top_of_le_ne_top ENNReal.one_ne_top x1
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), mul_assoc _ 1.04]
        exact ENNReal.ofReal_le_ofReal (tangent (by norm_num) (by norm_num) Y0 (by positivity))
    replace h := (congrArg (· true) (Out.lazy_side (Sign.Top.dist engine) Place.law ((sums S E n rel).play B))).symm.trans_le h
    rw [chance_eq]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans ((add_le_add_left (add_le_add_right (Offset.missed_le ok) _) _).trans_eq ?_))
    have e : lazy (Sign.Top.dist engine) ((sign S rel).play ((toSign S E n).run B)) (fun _ => none) true = .ofReal R :=
      (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm.trans (congrArg _ (chance_eq (sign S rel) _).symm)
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

theorem paid : Paid := fun S E n d s m => by
  have old := Sums.paid E n d s m
  refine pays_through (Nat.le_add_left ..) old.first (fun x ⟨⟨T, v⟩, t, h⟩ => costs_map ?_) fun x t => ?_
  swap
  · exact Whole.costs_ite (fun _ => old.host x t) trivial
  have up (z) : Whole.Costs (Whole.sided (Signer.Call.rate d s m) 0) ((calling E v T).up z) d := costs_call _ le_rfl
  have one (x) (o : Signer.Call.rate d s m x ≤ m) : Whole.Costs (Whole.sided (Signer.Call.rate d s m) 0) (Sums.below x) m := costs_call _ o
  rcases x with z | ⟨pre, nb⟩ | x | ⟨τ, j, x⟩ | ⟨τ, x, keys⟩ | ⟨τ, j, l', x⟩ | i | z <;> simp only [Sums.Code.serve, Sums.Call.rate]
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
    exacts [costs_map (costs_map (costs_drawn fun _ => costs_drawn fun _ => trivial)), trivial]
  · split_ifs
    swap; · trivial
    refine costs_map (Whole.costs_elim ?_ fun _ => trivial)
    obtain ⟨j, w, _ | _ | _ | _ | _ | _ | _ | _, x⟩ := z <;> cases h.string _ <;>
      first | exact costs_call _ zero_le | exact costs_map (costs_call _ le_rfl)
end Graupel.Adaptive.After

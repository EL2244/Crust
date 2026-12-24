import Glaze.Game.Proof.RimeKeys.WritesPlain
/-! # Writing matrix and pair keys into the oracles -/
noncomputable section
namespace Glaze.Game.RimeKeys.Plant.Writing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Generated (PairKeys)
open Generated.Plant (Hash₃ OnHash)
open Generated.Plant.Writing (Anew Host anew_indep leaves_bind leaves_all leaves_map leaves_mono upd upd_self upd_of_ne rare card_seed card_digest)
variable {ρ : Row} {Γ : Setting} {R : ℕ} {σ α β : Type} {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {j : Party Γ.ρ} {n : Numbers} {Qr Q q : ℕ}
  {runs : Party Γ.ρ → ℕ} {μ : PMF (Fin R → Open Γ.ρ)} {ν : PMF (Fin R × Party Γ.ρ → Option Pair)} {m : Mach Γ R} {v : Entries Γ.ρ}

/-! ## The call that hides an image -/
theorem step_hide (i run t salt A) : Step test C j n Qr runs (.act i run (.hide t salt A)) := by
  intro R σ H X₀ Q q F F' m h μ ν N I a
  obtain ⟨r₀, hr⟩ := Option.ne_none_iff_exists'.1 a.2.2.1
  have free : m.made (t.step 1, i) = none := a.2.2.2.1
  have old := I.number _ _ hr
  simp only [machine_of test a, Mach.before, hide_two, hide_three, mean_lawWith_map, mean_lawWith_seq, mean_lawWith_sample, both_mean,
    ← mean_add_const]
  refine mean_mono _ fun r k => ?_
  obtain ⟨S, e, w⟩ := lawWith_leaves (ahead_kept t salt A m) h r k
  have I' : Inv test Q (q + 1) μ ν r.1.2 := Inv.kept (c := 2) I ⟨S, e, w⟩
  rw [w.number, hr]
  simp only [Option.bind_some, both, build]
  rw [show (mean μ fun x => mean ν _) = _ from congrArg _ (funext fun x => I.pieces r₀ i (.inr ⟨_, hr, free⟩) _), mean_comm μ, ← mean_add_const]
  refine mean_mono _ fun p _ => ?_
  simp only [update_self, mean_comm ν (lawWith ..), mean_comm μ (lawWith ..)]
  rw [← mean_add_const]
  refine mean_mono _ fun s k' => ?_
  have k₂ := lawWith_leaves (back_kept (j := j) i run t A p r.1.2) r.2 s k'
  have I₂ := I'.kept k₂
  obtain ⟨_, -, w'⟩ := k₂
  have num : s.1.2.number = m.number := w'.number.trans w.number
  refine (N.le s.1.1 (s.1.2.after (.act i run (.hide t salt A)) s.1.1) s.2 μ (ν.map (upd · (r₀, i) p)) ⟨I₂.number, I₂.size, I₂.deals, fun r' i' c => ?_⟩).trans (le_of_eq ?_)
  · have ne : (r', i') ≠ (r₀, i) := by
      rintro ⟨⟩
      rcases c with c | ⟨v', c, c'⟩
      · exact absurd old.1 (not_lt.2 (w.count ▸ w'.count ▸ c))
      · obtain rfl := old.2 v' (num ▸ c)
        exact nomatch (update_self ..).symm.trans c'
    refine (I₂.pieces r' i' (c.imp_right fun ⟨v', d, d'⟩ => ⟨v', d, ?_⟩)).map ne p
    refine Eq.trans (update_of_ne ?_ ..).symm d'
    rintro ⟨⟩
    exact ne (by rw [Option.some.inj (d.symm.trans ((congrFun num _).trans hr))])
  · rw [both, show (s.1.2.after (.act i run (.hide t salt A)) s.1.1).count = m.count from w'.count.trans w.count]
    simp only [mean_map]; rfl

/-! ## The call that opens the coin of the named party -/
/-- The cells after salt, matrix and pair keys are written. -/
def planted (T : Cells ρ) (v : Entries ρ) (s : Party ρ → B32) (salt : Dig) (x : Open ρ) : Cells ρ
  | .key z => if z.1 = salt ∧ z.2.1 ≤ z.2.2 then some (x.2 z.2.1 z.2.2) else T (.key z)
  | c => update (update T (.ora (.salt v s)) (some (salt, x.1.1))) (.ora (.matrix x.1.1)) (some x.1.2) c
def layKeys (T : Cells ρ) (salt : Dig) (A : Finset (Party ρ × Party ρ)) (b : Party ρ × Party ρ → B32) : Cells ρ
  | .key z => if z.1 = salt ∧ z.2 ∈ A then some (b z.2) else T (.key z)
  | c => T c
theorem fill_keys {W : Cells ρ → ℝ≥0∞} (hW : Fills W) (T : Cells ρ) (salt : Dig) (free : ∀ a b, T (.key (salt, a, b)) = none)
    (A : Finset (Party ρ × Party ρ)) : W T = mean (indep fun _ => Common.unif B32) fun b => W (layKeys T salt A b) := by
  induction A using Finset.induction_on with
  | empty => exact (mean_const ..).symm.trans (congrArg _ (funext fun b => congrArg W (funext fun c => by cases c <;> simp [layKeys])))
  | insert p A hp ih =>
    rw [ih, anew_indep _ p fun b => W (layKeys T salt (insert p A) b), mean_comm (Common.unif B32)]
    refine congrArg _ (funext fun b => ?_)
    rw [hW (.key (salt, p)) _ trivial (by simp [layKeys, hp, free p.1 p.2])]
    refine congrArg _ (funext fun a => congrArg W (funext fun c => ?_))
    rcases c with z | ⟨s, p'⟩
    · exact update_of_ne (by simp) ..
    by_cases e : s = salt ∧ p' = p
    · obtain ⟨rfl, rfl⟩ := e; simp [layKeys]
    rw [update_of_ne (by simpa using e)]
    by_cases e' : s = salt
    · have : p' ≠ p := fun k => e ⟨e', k⟩
      simp [layKeys, this]
    · simp [layKeys, e']
theorem fill_law {W : Cells ρ → ℝ≥0∞} (hW : Fills W) (T : Cells ρ) (v s salt rho) (a : T (.ora (.matrix rho)) = none)
    (free : ∀ a b, T (.key (salt, a, b)) = none) : W (update T (.ora (.salt v s)) (some (salt, rho))) =
      mean (Common.unif Mat) fun A => mean (Common.unif (PairKeys ρ)) fun K => W (planted T v s salt ((rho, A), K)) := by
  rw [hW (.ora (.matrix rho)) _ trivial ((update_of_ne (by simp) ..).trans a)]
  refine congrArg _ (funext fun A => ?_)
  have off (z) : update (update T (.ora (.salt v s)) (some (salt, rho))) (.ora (.matrix rho)) (some A) (.key z) = T (.key z) :=
    (update_of_ne (by simp) ..).trans (update_of_ne (by simp) ..)
  rw [← mean_unif_congr (Equiv.curry ..), ← Seeding.pi_unif, ← Seeding.indep_pi,
    fill_keys hW _ salt (fun a b => (off _).trans (free a b)) {p | p.1 ≤ p.2}]
  refine congrArg _ (funext fun b => congrArg W (funext fun c => ?_))
  rcases c with z | z
  · rfl
  · simp only [planted, layKeys, mem_filter, mem_univ, true_and, off]; rfl
theorem planted_names (T : Cells ρ) (v s salt x) : (names (planted T v s salt x)).encard ≤ (names T).encard + (3 : ℕ) := by
  refine le_trans (Set.encard_le_encard (t := names T ∪ {.inl (v, s), .inr (.inl x.1.1), .inr (.inr salt)}) fun a ⟨c, h, e⟩ => ?_)
    ((Set.encard_union_le ..).trans ?_)
  · rcases c with z | z
    · rcases names_update _ _ _ ⟨.ora z, h, e⟩ with k | k
      · rcases names_update _ _ _ k with k | k
        · exact .inl k
        · cases k; exact .inr (by simp)
      · cases k; exact .inr (by simp)
    · cases e
      by_cases k : z.1 = salt
      · exact .inr (by simp [k])
      · exact .inl ⟨.key z, by simpa [planted, k] using h, rfl⟩
  · gcongr
    exact (Set.encard_insert_le ..).trans (by grw [Set.encard_insert_le, Set.encard_singleton]; rfl)
theorem numbering_three (X : Fin R → Made Γ.ρ) (c) (h : m.count < R) : let s := coinsOf j m.table v c; let x := X ⟨_, h⟩
    numbering j 3 X v c m = (fun salt => (put (counted m v s ⟨_, h⟩) (planted (cells m) v s salt (x.1, x.2.2))).halt
      (¬ Clean m v s x.1.1 salt)) <$> sample (Common.unif Dig) := by
  intro s x
  rw [numbering, dif_pos h]
  refine congrArg (· <$> _) (funext fun salt => congrArg (Mach.halt · _) ?_)
  have e := congrArg (·.table) ((put_ora m _ (.matrix x.1.1) (some x.1.2)).trans (congrArg (fun T => { T with table := update T.table (.matrix x.1.1) (some x.1.2) })
    (put_ora m (cells m) (.salt v s) (some (salt, x.1.1)))))
  exact congrArg (fun T => ({ (put (counted m v s ⟨_, h⟩) (planted (cells m) v s salt (x.1, x.2.2))) with table := T } : Mach Γ R)) e.symm
theorem planted_inv (I : Inv test Q (q + 3) μ ν m) (h : m.count < R) (s salt x o) :
    Inv test Q q (μ.map (upd · ⟨_, h⟩ x)) ν { put (counted m v s ⟨_, h⟩) (planted (cells m) v s salt x) with owner := o } := by
  have old {v' r} (e : update m.number v (some ⟨m.count, h⟩) v' = some r) :
      v' = v ∧ r = ⟨m.count, h⟩ ∨ v' ≠ v ∧ m.number v' = some r ∧ r.1 < m.count := by
    by_cases k : v' = v
    · subst k; exact .inl ⟨rfl, by simpa using e.symm⟩
    · rw [update_of_ne k] at e; exact .inr ⟨k, e, (I.number _ _ e).1⟩
  refine ⟨fun v' r e => ⟨?_, fun w e' => ?_⟩, ?_, fun r hr => ?_, fun r i c => I.pieces r i ?_⟩
  · rcases old e with ⟨-, rfl⟩ | ⟨-, -, k⟩
    exacts [Nat.lt_succ_self _, Nat.lt_succ_of_lt k]
  · rcases old e with ⟨rfl, rfl⟩ | ⟨-, a, k⟩ <;> rcases old e' with ⟨rfl, b⟩ | ⟨-, a', k'⟩
    · rfl
    · exact absurd k' (lt_irrefl _)
    · subst b; exact absurd k (lt_irrefl _)
    · exact (I.number _ _ a).2 _ a'
  · refine le_trans ?_ I.size
    rw [Nat.cast_add, add_comm (q : ℕ∞), ← add_assoc]
    exact add_le_add_left ((congrArg (fun T => (names T).encard) (cells_put ..)).trans_le (planted_names ..)) _
  · have : m.count + 1 ≤ r := hr
    exact (I.deals r (by omega)).map (j' := ⟨m.count, h⟩) (fun e => by simp [e] at this) x
  · rcases c with c | ⟨v', c, c'⟩
    · exact .inl (Nat.le_of_succ_le c)
    · rcases old c with ⟨-, rfl⟩ | ⟨-, a, -⟩
      exacts [.inl le_rfl, .inr ⟨v', a, c'⟩]
/-- The view gets its number. -/
theorem numbered {F F'} (N : Next (β := β) test Q q F F') (H : Host Γ σ) (h : σ) (b : β) (I : Inv test Q (q + 3) μ ν m) (lt : m.count < R) (c o) :
    F ((b, { counted m v (coinsOf j m.table v c) ⟨_, lt⟩ with owner := o }), h) ≤
      both μ ν (fun X => mean (lawWith H (numbering j 3 X v c m) h) fun r => F' X ((b, { r.1 with owner := o }), r.2)) +
      (left Q (m.count + 1) R + (Q / 2 ^ 256 + Q / 2 ^ 256) + ind (.inl (v, coinsOf j m.table v c) ∈ names (cells m))) := by
  set s := coinsOf j m.table v c
  by_cases free : m.table (.salt v s) = none; swap
  · rw [ind_pos ⟨.ora (.salt v s), free, rfl⟩]; exact (N.one _).trans (le_add_self.trans le_add_self)
  set r : Fin R := ⟨m.count, lt⟩
  let G (salt : Dig) (x : Open Γ.ρ) := mean μ fun y => mean ν fun ψ => F' (build (upd y r x) ψ)
    ((b, { (put (counted m v s r) (planted (cells m) v s salt x)).halt (¬ Clean m v s x.1.1 salt) with owner := o }), h)
  have right : both μ ν (fun X => mean (lawWith H (numbering j 3 X v c m) h) fun r => F' X ((b, { r.1 with owner := o }), r.2)) =
      mean (Common.unif Dig) fun salt => mean (Common.unif (Open Γ.ρ)) (G salt) := by
    rw [both, I.deals r le_rfl, mean_comm (Common.unif Dig)]
    refine congrArg _ (funext fun x => ?_)
    change mean μ (fun y => mean ν fun ψ => mean (lawWith H (numbering j 3 (build (upd y r x) ψ) v c m) h) fun r' =>
      F' (build (upd y r x) ψ) ((b, { r'.1 with owner := o }), r'.2)) = _
    simp only [numbering_three (j := j) (v := v) _ c lt, mean_lawWith_map, mean_lawWith_sample, G]
    simp only [mean_comm ν (Common.unif _), mean_comm μ (Common.unif _)]
    refine congrArg _ (funext fun salt => congrArg _ (funext fun y => congrArg _ (funext fun ψ => ?_)))
    have e : build (upd y r x) ψ r = (x.1, fun l => ψ (r, l), x.2) := by rw [build, upd_self]
    exact congrArg (fun z : Made Γ.ρ => F' _ ((b, { (put (counted m v s r) (planted (cells m) v s salt (z.1, z.2.2))).halt
      (¬ Clean m v s z.1.1 salt) with owner := o }), h)) e
  have size : (names (cells m)).encard ≤ Q := le_self_add.trans I.size
  calc F ((b, { counted m v s r with owner := o }), h) = mean (Common.unif (Dig × Rho)) fun y =>
        F ((b, put { counted m v s r with owner := o } (update (cells m) (.ora (.salt v s)) (some y))), h) :=
        N.fills b { counted m v s r with owner := o } h (.ora (.salt v s)) (cells m) trivial free
    _ ≤ mean (Common.unif Dig) fun salt => mean (Common.unif Rho) fun rho => ((mean (Common.unif Mat) fun A =>
          mean (Common.unif (PairKeys Γ.ρ)) fun K => G salt ((rho, A), K)) + left Q (m.count + 1) R) +
          (ind (.inr (.inl rho) ∈ names (cells m)) + ind (.inr (.inr salt) ∈ names (cells m))) := by
        rw [mean_unif_prod]
        refine mean_mono _ fun salt _ => mean_mono _ fun rho _ => ?_
        by_cases a : .inr (.inl rho) ∈ names (cells m)
        · rw [ind_pos a]; exact (N.one _).trans (le_self_add.trans le_add_self)
        by_cases a' : .inr (.inr salt) ∈ names (cells m)
        · rw [ind_pos a']; exact (N.one _).trans (le_add_self.trans le_add_self)
        have clean : Clean m v s rho salt :=
          ⟨free, by_contra fun k => a ⟨.ora (.matrix rho), k, rfl⟩, fun x y => by_contra fun k => a' ⟨.key (salt, x, y), k, rfl⟩⟩
        refine le_trans (le_of_eq_of_le (fill_law (N.fills b { counted m v s r with owner := o } h) (cells m) v s salt rho clean.2.1 clean.2.2) ?_)
          le_self_add
        simp only [← mean_add_const]
        refine mean_mono _ fun A _ => mean_mono _ fun K _ => ?_
        refine (N.le _ _ h _ _ (planted_inv (v := v) I lt s salt ((rho, A), K) o)).trans (le_of_eq (congrArg₂ _ ?_ rfl))
        simp only [both, mean_map, G, halt_of _ (not_not.2 clean)]; rfl
    _ ≤ _ := by
        simp only [mean_add, mean_const, right, mean_unif_prod, add_assoc]
        gcongr
        · exact rare card_seed size fun _ _ e => by simpa using e
        · exact (rare card_digest size fun _ _ e => by simpa using e).trans le_self_add
theorem step_coin (run v) : Step test C j n Qr runs (.act j run (.coin v)) := by
  intro R σ H X₀ Q q F F' m h μ ν N I a
  have lt : m.count < R := a.2.2.2.2 rfl
  have same (c) : names (cells (m.write (.coin j c) (v j).digest)) ⊆ names (cells m) :=
    (Within.write m _ _).names.trans (Set.union_subset le_rfl nofun)
  have I' (c) : Inv test Q (q + 3) μ ν (m.write (.coin j c) (v j).digest) :=
    Inv.kept (c := 1) I (Within.free ⟨rfl, rfl, rfl, (same c).trans Set.subset_union_left⟩)
  simp only [machine_of test a, Mach.before, coin_high test C j run (k := 2) le_rfl, coin_high test C j run (k := 3) (by norm_num), mean_lawWith_map,
    mean_lawWith_sample_seq, both_mean, numbering_two, dif_pos (show (m.write _ _).count < R from lt), mean_lawWith_pure]
  refine (mean_mono _ fun c _ => numbered (j := j) (v := v) N H h c (I' c) lt c (update m.owner (v, j) (some run))).trans ?_
  simp only [mean_add, mean_const]
  refine add_le_add (le_of_eq (congrArg _ (funext fun c => congrArg _ (funext fun X => ?_)))) ?_
  · simp only [numbering_three (j := j) (v := v) (m := m.write (.coin j c) (v j).digest) X c lt, mean_lawWith_map]; rfl
  have := rare card_seed (le_self_add.trans I.size) (f := fun c => .inl (v, coinsOf j (m.write (.coin j c) (v j).digest).table v c)) fun c c' e => by
    simpa [coinsOf] using congrFun (Prod.mk.inj (Sum.inl.inj e)).2 j
  calc _ ≤ (R - (m.count + 1) : ℕ) * (3 * Q / 2 ^ 256 : ℝ≥0∞) + (Q / 2 ^ 256 + Q / 2 ^ 256) + Q / 2 ^ 256 :=
        add_le_add (add_le_add (mean_le _ fun _ _ => le_rfl) le_rfl) ((mean_mono _ fun c _ => ind_mono fun k => same c k).trans this)
    _ = left Q m.count R := by
      rw [left, show R - m.count = R - (m.count + 1) + 1 by omega, Nat.cast_add_one]
      simp only [div_eq_mul_inv]; ring

/-! ## The whole run -/
theorem step (y) : Step test C j n Qr runs y := by
  by_cases o : Other j y
  · exact step_plain y o
  rcases y with _ | _ | _ | ⟨i, run, x⟩ <;> try exact (o trivial).elim
  cases x with
  | coin v => obtain rfl : i = j := not_not.1 o; exact step_coin run v
  | hide t salt A => exact step_hide i run t salt A
  | _ => exact (o trivial).elim
theorem run_le (H : Host Γ σ) (X₀ : Fin R → Made Γ.ρ) {φ : (α × Mach Γ R) × σ → ℝ≥0∞} (f : Final φ)
    (put' : ∀ a m T h, φ ((a, put m T), h) = φ ((a, m), h)) (D : Prog (Inner Γ) Inner.Ans α)
    (paid : Hybrid.Paid cost D q) (I : Inv test Q q μ ν m) (h : σ) : mean (lawWith H (D.serve (machine test C j n Qr runs 2 X₀) m) h) φ ≤
      both μ ν (fun X => mean (lawWith H (D.serve (machine test C j n Qr runs 3 X) m) h) φ) + left Q m.count R := by
  induction D using Prog.induction_do generalizing q μ ν m h with
  | hp a => simp only [serve_pure, mean_lawWith_pure, both, mean_const]; exact le_self_add
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, _root_.bind_map_left, mean_lawWith_sample_seq, both_mean]
    rw [← mean_add_const]
    exact mean_mono _ fun b hb => ih b (paid b hb) I h
  | hc y k ih =>
    simp only [serve_seq, serve_call, mean_lawWith_seq]
    by_cases a : m.Allows C j n Qr runs y
    · refine step y R σ H X₀ Q (q - cost y) _ _ m h μ ν ⟨fun r => mean_le_one _ f.one, fun a m h => ?_,
        fun a m h μ ν I => ih a (paid.2 a) I h⟩ ((Nat.sub_add_cancel paid.1).symm ▸ I) a
      exact run_fills H X₀ (k a) φ (fun a m h c T _ _ => by simp only [put', mean_const]) m h
    · exact (mean_le _ fun r hr => (f.zero H X₀ _ (lawWith_leaves (machine_stop X₀ y (.inr a)) _ r hr) _).le).trans zero_le
theorem mean_draws (G : (Fin R → Made Γ.ρ) → ℝ≥0∞) : mean (draws test R) G =
    both (indep fun _ => Common.unif (Open Γ.ρ)) (indep fun _ => samples.map (piece test)) G := by
  rw [draws, redrawn]
  generalize samples.map (piece test) = p
  have curry : pi (fun _ : Fin R => pi fun _ : Party Γ.ρ => p) = (pi fun _ : Fin R × Party Γ.ρ => p).map (Equiv.curry ..) := by
    ext z; rw [map_equiv_apply]; simp only [pi_apply, Fintype.prod_prod_type]; rfl
  have one : making (indep fun _ : Party Γ.ρ => p) = (Common.unif (Open Γ.ρ)).bind fun x =>
      (Subgaussian.pi fun _ => p).map fun ψ => (x.1, ψ, x.2) := ext_mean fun g => by
    simp only [making, Seeding.indep_pi, mean_bind, mean_bind', mean_pure', mean_map]
    rw [mean_unif_prod (α := Rho × Mat)]
    exact congrArg _ (funext fun _ => mean_comm ..)
  rw [one]
  simp only [← pi_eq_each, pi_bind, pi_map, curry, both, Seeding.indep_pi, mean_bind, mean_map]; rfl
theorem start : Inv test Q Q (indep fun _ => Common.unif (Open Γ.ρ)) (indep fun _ => samples.map (piece test)) ({} : Mach Γ R) :=
  ⟨nofun, by
    have : names (cells ({} : Mach Γ R)) = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨c, h, _⟩ => by cases c <;> exact h rfl
    simp [this], fun r _ => anew_indep _ r, fun r i _ => anew_indep _ (r, i)⟩
theorem _root_.Glaze.Game.RimeKeys.Plant.writes : Writes := by
  intro Γ test C j n Qr runs D Q _ _ paid
  rw [chance_eq, chance_eq]
  have e : (runs j * (3 * Q / 2 ^ 256) : ℝ≥0∞).toReal = 3 * runs j * Q / 2 ^ 256 := by
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    ring
  beta_reduce
  rw [← e]
  refine toReal_le_add (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ final.one) (by finiteness) ?_
  rw [← mean_add_const]
  refine mean_mono _ fun h _ => mean_le _ fun X₀ _ => ?_
  rw [mean_draws]
  exact run_le _ X₀ final (fun _ _ _ _ => rfl) D paid start h

end Glaze.Game.RimeKeys.Plant.Writing

import Ml87.Glaze.Common.Tools.LatticeSum
import Ml87.Glaze.Joined.Proof.Pool.Below
-- A copy of `Glaze.Joined.Proof.Pool.Tossed` at the constants of ML-DSA-87.
/-! # The toss is set when a list is complete -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Glaze.Game.Hybrid (Paid Ends odds)
open Finset hiding image
open scoped ENNReal
open Glaze.Game.Hybrid (early_all)
variable {Γ : Setting} {α : Type} {set : Bool} {s : TossSt Γ}

/-- The cell belongs to a toss that was set. -/
def TossSt.Named (s : TossSt Γ) : Ora₂ Γ → Prop
  | .turn seed _ b => ∃ id, s.tossed seed = some id ∧ b < (s.order id).blocks
  | .shifts seed _ n => ∃ id, s.tossed seed = some id ∧ n < (s.order id).size
  | _ => False
/-- The flag of false ties after a read. -/
def TossSt.tie (s : TossSt Γ) : (z : Ora₂ Γ) → z.Ans → Prop
  | .tie seed l, v => s.tied ∨ s.table (.tie seed l) = none ∧ ∃ id ∈ s.tossed seed, s.Fits id l v
  | _, _ => s.tied
theorem toss_plain {z : Ora₂ Γ} (h : ¬ s.Named z) : tossHost set (.ask z) s =
    (ro Ora₂.law z s.table).map fun r => (r.1, { s with table := r.2, tied := s.tie z r.1 }) := by
  cases z with
  | turn seed l n =>
    rw [tossHost]; split
    · rw [if_neg fun lt => h ⟨_, ‹_›, lt⟩]; rfl
    · rfl
  | shifts seed l n =>
    rw [tossHost]; split
    · rw [if_neg fun lt => h ⟨_, ‹_›, lt⟩]; rfl
    · rfl
  | tie seed l => exact PMF.map_comp ..
  | _ => rfl
theorem toss_turn {seed l b id} (h : s.tossed seed = some id) (lt : b < (s.order id).blocks) :
    tossHost set (.ask (.turn seed l b)) s = (s.spin id b).map fun r => ((r.1 l).1, r.2) := by
  simp only [tossHost, h, lt, if_true]
theorem toss_shifts {seed l n id} (h : s.tossed seed = some id) (lt : n < (s.order id).size) :
    tossHost set (.ask (.shifts seed l n)) s = (s.spin id (n / (s.order id).K)).map fun r => ((r.1 l).2 (n % (s.order id).K), r.2) := by
  simp only [tossHost, h, lt, if_true]
theorem toss_fix {id tr B L sd off} : tossHost true (.fix id tr B L sd off) s =
    if s.tags id = none then (Common.unif (Dig × Columns)).map fun x => ((), s.fixed id tr B L sd off x) else .pure ((), s) := by
  simp only [tossHost, true_and]
theorem mem_spin {id b r} (hr : r ∈ (s.spin id b).support) : r.2 = { s with spins := update s.spins (id, b) (some r.1) } := by
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rw [(mem_ro _ ha).1]; dsimp only; congr!
theorem block_below {B : Order Γ} {n : ℕ} (lt : n < B.size) : n / B.K < B.blocks := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
theorem size_pos {B : Order Γ} {n : ℕ} (lt : n < B.size) : 0 < B.K := Nat.pos_of_ne_zero fun z => by simp [Order.size, z] at lt
/-- The states that one call can leave. -/
theorem toss_cases {x : TossOp Γ} {r} (hr : r ∈ (tossHost true x s).support) :
    (∃ z v, x = .ask z ∧ ¬ s.Named z ∧ r.2 = { s with table := update s.table z (some v), tied := s.tie z v }) ∨
    (∃ seed id b w, (∃ z, x = .ask z) ∧ s.tossed seed = some id ∧ r.2 = { s with spins := update s.spins (id, b) (some w) }) ∨
    (∃ id tr B L sd off y, x = .fix id tr B L sd off ∧ s.tags id = none ∧ r.2 = s.fixed id tr B L sd off y) ∨ r.2 = s := by
  rcases x with z | ⟨id, tr, B, L, sd, off⟩
  · by_cases h : s.Named z
    · cases z <;> try exact h.elim
      all_goals obtain ⟨id, h, lt⟩ := h
      · rw [toss_turn h lt, PMF.mem_support_map_iff] at hr
        obtain ⟨a, ha, rfl⟩ := hr
        exact .inr (.inl ⟨_, _, _, _, ⟨_, rfl⟩, h, mem_spin ha⟩)
      · rw [toss_shifts h lt, PMF.mem_support_map_iff] at hr
        obtain ⟨a, ha, rfl⟩ := hr
        exact .inr (.inl ⟨_, _, _, _, ⟨_, rfl⟩, h, mem_spin ha⟩)
    · rw [toss_plain h, PMF.mem_support_map_iff] at hr
      obtain ⟨a, ha, rfl⟩ := hr
      exact .inl ⟨z, a.1, rfl, h, by rw [← (mem_ro _ ha).1]⟩
  · rw [toss_fix] at hr; split at hr
    · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact .inr (.inr (.inl ⟨_, _, _, _, _, _, a, rfl, ‹_›, rfl⟩))
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      exact .inr (.inr (.inr rfl))
/-- A tag names the pool that holds it, and rotations are stored only under a tag. -/
structure TossSt.Tidy (s : TossSt Γ) : Prop where
  tag : ∀ t id, s.tossed t = some id → s.tags id = some t
  spin : ∀ id n, s.tags id = none → s.spins (id, n) = none
theorem TossSt.Tidy.step (h : s.Tidy) {x : TossOp Γ} {r} (hr : r ∈ (tossHost true x s).support) : r.2.Tidy := by
  obtain ⟨z, v, -, -, e⟩ | ⟨seed, id, n, w, -, o, e⟩ | ⟨id, tr, B, L, sd, off, y, -, o, e⟩ | e := toss_cases hr <;> rw [e]
  · exact ⟨h.1, h.2⟩
  · refine ⟨h.1, fun id' n' e => ?_⟩
    have : (id', n') ≠ (id, n) := fun c => by cases c; rw [h.1 _ _ o] at e; cases e
    exact (update_of_ne this ..).trans (h.2 _ _ e)
  · refine ⟨fun t id' e => ?_, fun id' n e => ?_⟩ <;> simp only [TossSt.fixed, update_apply] at e ⊢ <;> split at e
    · simp_all
    · rw [if_neg fun c => by rw [c] at e; rw [h.1 _ _ e] at o; cases o]; exact h.1 _ _ e
    · cases e
    · exact h.2 _ _ e
  · exact h

/-! ## The plain oracles -/
def plain : (x : TossOp Γ) → Prog (Ora₂ Γ) Ora₂.Ans x.Ans
  | .ask z => call z
  | .fix .. => pure ()
/-- The chance of an event over the plain oracles. -/
def worth (E : α → Prop) (P : Prog (TossOp Γ) TossOp.Ans α) (T : Tab (Ora₂.Ans (Γ := Γ))) : ℝ≥0∞ :=
  mean (lawWith (ro Ora₂.law) (P.via plain) T) fun r => ind (E r.1)
variable {E : α → Prop}
theorem worth_ask (z : Ora₂ Γ) (k) (T) : worth E (.ask (.ask z) k) T = mean (ro Ora₂.law z T) fun r => worth E (k r.1) r.2 := mean_bind ..
theorem worth_early (P) {T : Tab (Ora₂.Ans (Γ := Γ))} {z} (h : T z = none) :
    worth E P T = mean z.law fun v => worth E P (update T z (some v)) := ro_early _ z _ T h fun _ _ _ => rfl
theorem unset_eq (P : Prog (TossOp Γ) TossOp.Ans α) (h : ∀ t, s.tossed t = none) :
    mean (lawWith (tossHost false) P s) (fun r => ind (E r.1)) = worth E P s.table := by
  induction P generalizing s with
  | ret a => exact (mean_pure ..).trans (mean_pure (a, s.table) fun r => ind (E r.1)).symm
  | draw l k ih => exact (mean_bind ..).trans ((mean_congr _ fun b _ => ih b h).trans (mean_bind ..).symm)
  | ask x k ih =>
    rw [lawWith, mean_bind]
    rcases x with z | _
    · rw [toss_plain fun n => by cases z <;> simp [TossSt.Named, h] at n, mean_map, worth_ask]
      exact mean_congr _ fun r _ => ih _ h
    · exact (mean_pure ..).trans (ih () h)

/-! ## The table that the state of the tosses shows -/
def TossSt.view (s : TossSt Γ) : Tab (Ora₂.Ans (Γ := Γ))
  | .turn seed l b => (s.tossed seed).elim (s.table (.turn seed l b)) fun id =>
      if b < (s.order id).blocks then (s.spins (id, b)).map fun w => (w l).1 else s.table (.turn seed l b)
  | .shifts seed l n => (s.tossed seed).elim (s.table (.shifts seed l n)) fun id =>
      if n < (s.order id).size then (s.spins (id, n / (s.order id).K)).map fun w => (w l).2 (n % (s.order id).K) else s.table (.shifts seed l n)
  | z => s.table z
theorem view_other {z : Ora₂ Γ} (h : ¬ s.Named z) : s.view z = s.table z := by
  cases z with
  | turn seed l n =>
    rw [TossSt.view]
    rcases e : s.tossed seed with _ | id
    · rfl
    · exact if_neg fun lt => h ⟨_, e, lt⟩
  | shifts seed l n =>
    rw [TossSt.view]
    rcases e : s.tossed seed with _ | id
    · rfl
    · exact if_neg fun lt => h ⟨_, e, lt⟩
  | _ => rfl
theorem view_turn {seed l b id} (h : s.tossed seed = some id) (lt : b < (s.order id).blocks) :
    s.view (.turn seed l b) = (s.spins (id, b)).map fun w => (w l).1 := by simp only [TossSt.view, h, Option.elim_some, lt, if_true]
theorem view_shifts {seed l n id} (h : s.tossed seed = some id) (lt : n < (s.order id).size) :
    s.view (.shifts seed l n) = (s.spins (id, n / (s.order id).K)).map fun w => (w l).2 (n % (s.order id).K) := by
  simp only [TossSt.view, h, Option.elim_some, lt, if_true]
theorem view_update {z : Ora₂ Γ} (h : ¬ s.Named z) (o t) :
    TossSt.view { s with table := update s.table z o, tied := t } = update s.view z o := by
  funext y
  by_cases n : s.Named y
  · rw [update_of_ne fun c : y = z => h (c ▸ n)]
    cases y <;> try exact n.elim
    all_goals obtain ⟨id, e, lt⟩ := n
    · rw [view_turn e lt]; exact view_turn e lt
    · rw [view_shifts e lt]; exact view_shifts e lt
  · refine (view_other (by cases y <;> exact n)).trans ?_
    by_cases c : y = z
    · subst c; simp
    · simp only [update_of_ne c, view_other n]
/-- The table with the cells of one block under one seed set to `w`. -/
def spread (T : Tab (Ora₂.Ans (Γ := Γ))) (seed : Dig) (B : Order Γ) (b : ℕ) (w : Party Γ.ρ → Option (Spin Γ.R)) : Tab (Ora₂.Ans (Γ := Γ))
  | .turn seed' l b' => if seed' = seed ∧ b' = b then (w l).map (·.1) else T (.turn seed' l b')
  | .shifts seed' l n => if seed' = seed ∧ n < B.size ∧ n / B.K = b then (w l).map (·.2 (n % B.K)) else T (.shifts seed' l n)
  | z => T z
/-- The table with the shifts of one party in one block set to `u`. -/
def fillOne (T : Tab (Ora₂.Ans (Γ := Γ))) (seed : Dig) (B : Order Γ) (b : ℕ) (i : Party Γ.ρ) (u : Fin B.K → Option Shifts) : Tab (Ora₂.Ans (Γ := Γ))
  | .shifts seed' l n => if seed' = seed ∧ l = i ∧ n < B.size ∧ n / B.K = b then padWith none u (n % B.K) else T (.shifts seed' l n)
  | z => T z
theorem indep_unif (K : ℕ) : (indep fun _ : Fin K => Common.unif Shifts) = Common.unif (Fin K → Shifts) := PMF.ext fun x => by
  rw [indep_apply]; simp only [unif_apply, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]
theorem fill_early (P) (T : Tab (Ora₂.Ans (Γ := Γ))) (seed) {B : Order Γ} {b} (lt : b < B.blocks) (w i) (h : w i = none) :
    worth E P (spread T seed B b w) = mean (spinning Γ.R B.K) fun v => worth E P (spread T seed B b (update w i (some v))) := by
  rw [worth_early (z := .turn seed i b) _ (by simp [spread, h])]
  simp only [spinning, mean_bind', mean_pure']
  refine mean_congr _ fun t _ => ?_
  have at' (k : Fin B.K) : B.number b k < B.size ∧ B.number b k / B.K = b ∧ B.number b k % B.K = k := by
    have := k.pos
    refine ⟨?_, ?_, ?_⟩ <;> unfold Order.number
    · exact (Nat.add_lt_add_left k.2 _).trans_le (by rw [← add_one_mul]; exact Nat.mul_le_mul_right _ lt)
    · rw [add_comm, Nat.add_mul_div_right _ _ this, Nat.div_eq_of_lt k.2, zero_add]
    · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.2]
  have := early_all (Common.unif Shifts) (fun u => worth E P (fillOne (update (spread T seed B b w) (.turn seed i b) (some t)) seed B b i u)) fun u k hu => by
    rw [worth_early (z := .shifts seed i (B.number b k)) _ (by simp [fillOne, at' k, padWith, hu])]
    refine mean_congr _ fun v _ => congrArg _ (funext fun y => ?_)
    by_cases c : y = .shifts seed i (B.number b k)
    · subst c; simp [fillOne, at' k, padWith]
    · rw [update_of_ne c]
      cases y <;> try rfl
      rename_i seed' l n
      simp only [fillOne]; split
      · rename_i a; obtain ⟨rfl, rfl, a, rfl⟩ := a
        have m := Nat.mod_lt n (size_pos a)
        simp only [padWith, dif_pos m]
        refine (update_of_ne (fun e => c ?_) ..).symm
        rw [← e, Order.number, Nat.div_add_mod']
      · rfl
  rw [indep_unif] at this
  refine Eq.trans (congrArg _ (funext fun y => ?_)) (this.trans (mean_congr _ fun δ _ => congrArg _ (funext fun y => ?_)))
  · cases y <;> try rfl
    rename_i seed' l n
    simp only [fillOne]; split
    · rename_i a; obtain ⟨rfl, rfl, a, rfl⟩ := a
      simp [spread, h, a, padWith]
    · rfl
  · cases y
    case turn seed' l b' =>
      by_cases c : Ora₂.turn seed' l b' = .turn seed i b
      · cases c; simp [fillOne, spread]
      · simp only [fillOne, update_of_ne c, spread]; split
        · rw [update_of_ne fun e => c (by simp_all)]
        · rfl
    case shifts seed' l n =>
      simp only [fillOne, spread, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
      by_cases c : l = i
      · subst c; simp only [true_and, update_self]; split
        · rename_i a; simp [padWith, Nat.mod_lt n (size_pos a.2.1)]
        · rfl
      · simp only [c, false_and, and_false, if_false, update_of_ne c]
    all_goals simp [fillOne, spread]
theorem view_spins {_ : DecidableEq (Sid × ℕ)} (h : s.Tidy) {seed b id} (e : s.tossed seed = some id) (lt : b < (s.order id).blocks) (w) :
    TossSt.view { s with spins := update s.spins (id, b) w } = spread s.view seed (s.order id) b fun l => w.map (· l) := by
  have one {seed' id'} (e' : s.tossed seed' = some id') : id' = id → seed' = seed := by
    rintro rfl; simpa using (h.1 _ _ e').symm.trans (h.1 _ _ e)
  funext y
  cases y with
  | turn seed' l b' =>
    simp only [spread]; split
    · obtain ⟨rfl, rfl⟩ := ‹_›
      exact (view_turn (by exact e) (by exact lt)).trans (by cases w <;> simp)
    · simp only [TossSt.view]
      rcases e' : s.tossed seed' with _ | id'
      · rfl
      · rw [Option.elim_some, Option.elim_some, update_of_ne fun c => ?_]
        cases c; have := one e' rfl; simp_all
  | shifts seed' l n =>
    simp only [spread]; split
    · obtain ⟨rfl, a, rfl⟩ := ‹_›
      exact (view_shifts (by exact e) (by exact a)).trans (by cases w <;> simp)
    · simp only [TossSt.view]
      rcases e' : s.tossed seed' with _ | id'
      · rfl
      · rw [Option.elim_some, Option.elim_some]; split
        · rw [update_of_ne fun c => ?_]
          cases c; have := one e' rfl; simp_all
        · rfl
  | _ => rfl
theorem view_fixed (h : s.Tidy) {id tr B L sd off y} (o : s.tags id = none) (r : ¬ (s.fixed id tr B L sd off y).reused) :
    (s.fixed id tr B L sd off y).view = update (update s.view (.toss tr B.sn id L sd) (some y.1)) (.link y.1) (some y.2) := by
  simp only [TossSt.fixed, TossSt.used, Set.mem_setOf_eq, not_or, not_not, not_exists] at r
  have other {seed id'} (e : s.tossed seed = some id') : id' ≠ id := fun c => by rw [c] at e; rw [h.1 _ _ e] at o; cases o
  funext z
  cases z with
  | turn seed i n =>
    rw [update_of_ne (by simp), update_of_ne (by simp)]
    simp only [TossSt.view, TossSt.fixed, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
    by_cases c : seed = y.1
    · subst c; simp [r, h.2 _ _ o]
    · rw [update_of_ne c]
      rcases e : s.tossed seed with _ | id'
      · rfl
      · rw [Option.elim_some, Option.elim_some, update_of_ne (other e)]
  | shifts seed i n =>
    rw [update_of_ne (by simp), update_of_ne (by simp)]
    simp only [TossSt.view, TossSt.fixed, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
    by_cases c : seed = y.1
    · subst c; simp [r, h.2 _ _ o]
    · rw [update_of_ne c]
      rcases e : s.tossed seed with _ | id'
      · rfl
      · rw [Option.elim_some, Option.elim_some, update_of_ne (other e)]
  | toss tr' sn' id' l' sd' =>
    by_cases c : Ora₂.toss tr' sn' id' l' sd' = .toss tr B.sn id L sd
    · cases c; simp [TossSt.view, TossSt.fixed]
    · simp only [TossSt.view, TossSt.fixed, update_of_ne c, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
  | link seed =>
    by_cases c : Ora₂.link seed = (.link y.1 : Ora₂ Γ)
    · cases c; simp [TossSt.view, TossSt.fixed]
    · simp only [TossSt.view, TossSt.fixed, update_of_ne c, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
  | _ => simp [TossSt.view, TossSt.fixed]

theorem flagged (P : Prog (TossOp Γ) TossOp.Ans α) (h : s.early ∨ s.reused) :
    1 ≤ mean (lawWith (tossHost true) P s) fun r => ind (E r.1 ∨ r.2.early ∨ r.2.reused) := by
  refine le_mean _ fun r hr => (ind_pos (.inr (lawWith_inv (Inv := fun s => s.early ∨ s.reused) (fun x s h r hr => ?_) P h r hr))).ge
  obtain ⟨z, v, -, -, e⟩ | ⟨seed, id, n, w, -, o, e⟩ | ⟨id, tr, B, L, sd, off, y, -, o, e⟩ | e := toss_cases hr <;> rw [e]
  exacts [h, h, h.imp .inl .inl, h]
/-- A read of the rotations of a block, for a value `f` that the view shows at `z`. -/
theorem worth_spin (h : s.Tidy) {seed id b} (e : s.tossed seed = some id) (lt : b < (s.order id).blocks) {z : Ora₂ Γ} (f : (Party Γ.ρ → Spin Γ.R) → z.Ans)
    (k : z.Ans → Prog (TossOp Γ) TossOp.Ans α) (shows : ∀ w, spread s.view seed (s.order id) b (fun l => some (w l)) z = some (f w)) :
    worth E (.ask (.ask z) k) s.view = mean ((s.spin id b).map fun r => (f r.1, r.2)) fun r => worth E (k r.1) r.2.view := by
  have now := @view_spins Γ s inferInstance h _ _ _ e lt (s.spins (id, b))
  rw [update_eq_self] at now
  rw [mean_map, TossSt.spin, mean_map]
  rcases c : s.spins (id, b) with _ | w
  · rw [c] at now
    rw [ro_none _ c, mean_map, show s.view = _ from now]
    refine (early_all (spinning Γ.R (s.order id).K) (fun w => worth E _ (spread s.view seed (s.order id) b w)) fun w i hw => fill_early _ _ _ lt w i hw).trans
      (mean_congr _ fun w _ => ?_)
    rw [worth_ask, ro_some (v := f w) _ (shows w), mean_pure]
    dsimp only; rw [view_spins h e lt]; rfl
  · rw [c] at now
    rw [ro_some _ c, mean_pure, worth_ask, ro_some (v := f w) _ ((congrFun now z).trans (shows w)), mean_pure]
theorem worth_le (P : Prog (TossOp Γ) TossOp.Ans α) (h : s.Tidy) :
    worth E P s.view ≤ mean (lawWith (tossHost true) P s) fun r => ind (E r.1 ∨ r.2.early ∨ r.2.reused) := by
  induction P generalizing s with
  | ret a => exact (mean_pure ..).le.trans ((ind_mono .inl).trans (Eq.ge (mean_pure ..)))
  | draw l k ih => exact (mean_bind ..).le.trans ((mean_mono _ fun b _ => ih b h).trans (mean_bind ..).ge)
  | ask x k ih =>
    rw [lawWith, mean_bind]
    refine le_trans ?_ (mean_mono (g := fun r => if r.2.early ∨ r.2.reused then 1 else worth E (k r.1) r.2.view) _ fun r hr => by
      split
      · exact flagged _ ‹_›
      · exact ih _ (h.step hr))
    have le (a) (t : TossSt Γ) : worth E (k a) t.view ≤ if t.early ∨ t.reused then 1 else worth E (k a) t.view := by
      split
      · exact mean_ind_le_one ..
      · rfl
    rcases x with z | ⟨id, tr, B, L, sd, off⟩
    · refine le_trans (le_of_eq ?_) (mean_mono _ fun r _ => le r.1 r.2)
      by_cases n : s.Named z
      · cases z <;> try exact n.elim
        all_goals obtain ⟨id, e, lt⟩ := n
        · rw [toss_turn e lt]; exact worth_spin h e lt (z := .turn ..) (fun w => (w _).1) k fun w => by simp [spread]
        · rw [toss_shifts e lt]; exact worth_spin h e (block_below lt) (z := .shifts ..) (fun w => (w _).2 _) k fun w => by simp [spread, lt]
      · rw [toss_plain n, mean_map, worth_ask]
        rcases c : s.table z with _ | v
        · rw [ro_none _ c, ro_none _ ((view_other n).trans c), mean_map, mean_map]
          simp only [view_update n]
        · rw [ro_some _ c, ro_some _ ((view_other n).trans c), mean_pure, mean_pure]; rfl
    · rw [toss_fix]; split
      · rw [mean_map]
        by_cases c : s.table (.toss tr B.sn id L sd) = none
        · rw [mean_unif_prod]
          refine (worth_early (k ()) (T := s.view) (z := .toss tr B.sn id L sd) c).le.trans (mean_mono _ fun tag _ => ?_)
          by_cases d : s.table (.link tag) = none
          · refine (worth_early (k ()) (z := .link tag) (T := update s.view (.toss tr B.sn id L sd) (some tag)) ((update_of_ne (by simp) ..).trans d)).le.trans (mean_mono _ fun lam _ => ?_)
            split
            · exact mean_ind_le_one ..
            · rw [view_fixed h ‹_› (not_or.1 ‹_›).2]
          · exact (mean_ind_le_one ..).trans (le_mean _ fun lam _ => (if_pos (.inr (.inr (.inr (.inl d))))).ge)
        · exact (mean_ind_le_one ..).trans (le_mean _ fun tag _ => (if_pos (.inl (.inr c))).ge)
      · exact (le () s).trans (Eq.ge (mean_pure ..))
theorem tosses : Tosses := fun _ ν C Qa D _ _ _ _ => by
  refine ENNReal.toReal_mono (mean_ind_ne_top _ _) ?_
  rw [mean_above ν C Qa true false false D fun a _ => ind a, mean_above ν C Qa true true false D fun a t => ind (a ∨ t.early ∨ t.reused)]
  refine mean_mono _ fun K _ => (unset_eq (above ν C Qa true false D K) (E := fun a => a.1.1.1) fun _ => rfl).le.trans
    (le_trans (le_of_eq ?_) (worth_le (above ν C Qa true false D K) (E := fun a => a.1.1.1) ⟨fun _ _ e => (by cases e), fun _ _ _ => rfl⟩))
  exact congrArg _ (funext fun z => (view_other fun n => by cases z <;> simp [TossSt.Named] at n).symm)

end Glaze.Game.Joined.Hybrid

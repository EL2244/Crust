import Common.Hops.Main
import Graupel.KeySeed.Proof
import Graupel.KeySeed.StatementQuantum
/-! # The seeded key, against calls in superposition: the proof -/
noncomputable section
namespace Graupel.KeySeed
open Classical Function Common Common.Threshold
open scoped ENNReal
set_option exponentiation.threshold 500

/-! ## Independent tries -/
def put (T : Tab Expand.Ans) (ξ : Key) (y : Key × Digest) (s : Pair) : Tab Expand.Ans :=
  update (update T (.seed ξ) (some y)) (.key y.2) (some s)
def planted : ℕ → Tab Expand.Ans → PMF (Option (Key × Pair) × Tab Expand.Ans)
  | 0, T => .pure (none, T)
  | D + 1, T => Stock.key.bind fun s => (unif Key).bind fun ρ => (unif (Key × Digest)).bind fun a =>
      if KeyTest s then .pure (some (ρ, s), put T a.1 (ρ, a.2) s) else planted D (put T a.1 (ρ, a.2) s)
def tried : ℕ → PMF (Option (Key × Pair))
  | 0 => .pure none
  | D + 1 => Stock.key.bind fun s => (unif Key).bind fun ρ => if KeyTest s then .pure (some (ρ, s)) else tried D
theorem planted_fst (ψ) : ∀ D T, mean (planted D T) (fun r => ψ r.1) = mean (tried D) ψ
  | 0, _ => (mean_pure ..).trans (mean_pure ..).symm
  | D + 1, T => by
    simp only [planted, tried, mean_bind]
    refine congrArg _ (funext fun s => congrArg _ (funext fun ρ => ?_))
    split_ifs <;> simp only [mean_pure, planted_fst ψ D, mean_const]
theorem mass {n : ℕ} (le : 32 ≤ n) (v : Fin n → Fin 256) : unif (Fin n → Fin 256) v ≤ (2 ^ 256)⁻¹ := by
  rw [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact ENNReal.inv_le_inv.2 (by exact_mod_cast (show 2 ^ 256 = 256 ^ 32 by norm_num).trans_le (Nat.pow_le_pow_right (by decide) le))
theorem taken {n m : ℕ} (le : 32 ≤ n) {f : (Fin n → Fin 256) → Expand} (inj : Injective f) {T : Tab Expand.Ans} (h : T.size ≤ m) :
    mean (unif (Fin n → Fin 256)) (fun x => ind (T (f x) ≠ none)) ≤ m * (2 ^ 256)⁻¹ :=
  mean_ind_mem_le _ (mass le) {x | T (f x) ≠ none} m ((Set.encard_le_encard_of_injOn (s := {x | T (f x) ≠ none}) (t := T.dom) (f := f) (fun _ u => u) inj.injOn).trans h)
theorem expand_le {m : ℕ} {T : Tab Expand.Ans} (h : T.size ≤ m) {φ} (one : ∀ r, φ r ≤ 1) : mean (lawWith (ro Expand.dist) expand T) φ ≤
    (mean Stock.key fun s => mean (unif Key) fun ρ => mean (unif (Key × Digest)) fun a =>
      φ (if KeyTest s then some (ρ, s) else none, put T a.1 (ρ, a.2) s)) + 2 * m * (2 ^ 256)⁻¹ := by
  have e : mean (lawWith (ro Expand.dist) expand T) φ ≤ mean (unif Key) fun ξ => ind (T (.seed ξ) ≠ none) +
      mean (unif (Key × Digest)) fun y => ind (T (.key y.2) ≠ none) +
        mean Stock.key fun s => φ (if KeyTest s then some (y.1, s) else none, put T ξ y s) := by
    simp only [expand, mean_lawWith_seq, mean_lawWith_sample, lawWith_call, mean_lawWith_pure]
    refine mean_mono _ fun ξ _ => ?_
    by_cases a : T (.seed ξ) = none
    swap; · rw [ind_pos a]; exact (mean_le_one _ fun _ => mean_le_one _ fun _ => one _).trans le_self_add
    rw [ro_none _ a, mean_map]
    refine le_add_left (mean_mono _ fun y _ => ?_)
    by_cases b : T (.key y.2) = none
    swap; · rw [ind_pos b]; exact (mean_le_one _ fun _ => one _).trans le_self_add
    dsimp only
    rw [ro_none _ (by rw [update_of_ne (show Expand.key y.2 ≠ .seed ξ from nofun), b]), mean_map]
    exact le_add_self
  refine e.trans ?_
  simp only [mean_add, mean_unif_prod, mean_const]
  rw [← add_assoc, add_comm, two_mul, add_mul]
  refine add_le_add (le_of_eq ?_) (add_le_add (taken le_rfl (fun _ _ => Expand.seed.inj) h) (taken (by decide) (fun _ _ => Expand.key.inj) h))
  rw [mean_comm (unif Key), mean_comm Stock.key]
  refine congrArg _ (funext fun ρ => ?_)
  rw [mean_comm Stock.key]
  exact congrArg _ (funext fun ξ => mean_comm ..)
theorem real_le {φ} (one : ∀ r, φ r ≤ 1) (m : ℕ) : ∀ (D n : ℕ) (T : Tab Expand.Ans), T.size ≤ n → n + 2 * D ≤ m →
    mean (lawWith (ro Expand.dist) (firstSome expand D) T) φ ≤ mean (planted D T) φ + D * (2 * m * (2 ^ 256)⁻¹)
  | 0, _, _, _, _ => le_self_add
  | D + 1, n, T, h, le => by
    rw [firstSome_succ, mean_lawWith_seq, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    refine (expand_le (m := m) (h.trans (by exact_mod_cast by omega)) fun _ => mean_le_one _ one).trans (add_le_add ?_ le_rfl)
    simp only [planted, mean_bind, ← mean_add_const]
    refine mean_mono _ fun s _ => mean_mono _ fun ρ _ => mean_mono _ fun a _ => ?_
    split_ifs
    · exact (mean_pure ..).trans_le ((mean_pure ..).ge.trans (mean_mono _ fun _ _ => le_self_add))
    · refine (real_le one m D (n + 2) _ ((Tab.size_update_le ..).trans ((add_le_add (Tab.size_update_le ..) le_rfl).trans ?_))
        (by omega)).trans_eq (mean_add_const ..).symm
      rw [add_assoc]; exact add_le_add h le_rfl
theorem put_le {F : Tab Expand.Ans → ℝ≥0∞} {n} (h : Blind (2 ^ 256)⁻¹ n F) (T ρ s) :
    mean (unif (Key × Digest)) (fun a => F (put T a.1 (ρ, a.2) s)) ≤ F T + n * (2 ^ 256)⁻¹ := by
  refine h.near _ (fun a z => z = .seed a.1 ∨ z = .key a.2) _ _ (fun a z u => ?_) fun z => ?_
  · rw [put, update_of_ne fun e => u (.inr e), update_of_ne fun e => u (.inl e)]
  rcases z with x | x <;> simp only [mean_unif_prod, Expand.seed.injEq, Expand.key.injEq, reduceCtorEq, or_false, false_or, mean_const,
    eq_comm (a := x), mean_ind_eq]
  exacts [mass le_rfl x, mass (by decide) x]
def hitAt (T : Tab Expand.Ans) (o : Option Expand) : ℝ≥0∞ := o.elim 0 fun x => ind (T x ≠ none)
theorem blind_hit (o) : Blind (2 ^ 256)⁻¹ 1 (hitAt · o) := by
  rcases o with _ | x
  · exact .const zero_le_one
  refine ⟨fun _ => ind_le_one _, fun μ B T T' a s => ?_⟩
  rw [Nat.cast_one, one_mul]
  refine le_trans (b := mean μ fun ω => ind (T' x ≠ none) + ind (B ω x)) (mean_mono _ fun ω _ => ?_) ?_
  · by_cases b : B ω x
    · rw [ind_pos b]; exact (ind_le_one _).trans le_add_self
    · exact le_add_right (ind_mono fun u => a ω x b ▸ u)
  · rw [mean_add, mean_const]; exact add_le_add le_rfl (s x)
theorem named_le {r : ℝ≥0∞} (rate : chance Stock.key KeyTest * r = 1) (π : Option (Key × Pair) → PMF (Option Expand)) : ∀ D T,
    mean (planted D T) (fun σ => mean (π σ.1) (hitAt σ.2)) ≤ mean (tried D) (fun k => mean (π k) (hitAt T)) + r * (2 ^ 256)⁻¹
  | 0, _ => (mean_pure ..).trans_le (le_add_right (Eq.ge (mean_pure ..)))
  | D + 1, T => by
    have sum : chance Stock.key KeyTest + mean Stock.key (fun s => ind (¬ KeyTest s)) = 1 := by rw [chance, ← mean_ind, mean_ind_add_not]
    have e : (2 ^ 256)⁻¹ + mean Stock.key (fun s => ind (¬ KeyTest s)) * (r * (2 ^ 256)⁻¹) = r * (2 ^ 256)⁻¹ := by
      rw [← mul_assoc, ← one_add_mul, ← rate, ← add_mul, sum, one_mul]
    have step : mean (planted (D + 1) T) (fun σ => mean (π σ.1) (hitAt σ.2)) ≤ mean Stock.key fun s => (mean (unif Key) fun ρ =>
        mean (if KeyTest s then .pure (some (ρ, s)) else tried D) (fun k => mean (π k) (hitAt T)) +
          (2 ^ 256)⁻¹) + ind (¬ KeyTest s) * (r * (2 ^ 256)⁻¹) := by
      simp only [planted, mean_bind]
      refine mean_mono _ fun s _ => ?_
      rw [← mean_add_const]
      refine mean_mono _ fun ρ _ => ?_
      split_ifs with c
      · simp only [mean_pure]
        exact (put_le (.draw (π _) fun o _ => blind_hit o) T ρ s).trans (by simp)
      · refine (mean_mono _ fun a _ => named_le rate π D _).trans ?_
        rw [mean_add_const, ind_pos c, one_mul]
        exact add_le_add ((put_le (.draw (tried D) fun k _ => .draw (π k) fun o _ => blind_hit o) T ρ s).trans (by simp)) le_rfl
    refine step.trans_eq ?_
    simp only [mean_add, mean_const, mean_mul_const, tried, mean_bind]
    rw [add_assoc, e]
theorem tried_le (ψ : Key × Pair → ℝ≥0∞) : ∀ D, mean (tried D) (fun k => k.elim 1 ψ) ≤
    mean (unif Key) (fun ρ => mean testedKey fun s => ψ (ρ, s)) + Stock.key.toOuterMeasure {s | ¬ KeyTest s} ^ D
  | 0 => (mean_pure ..).trans_le (by rw [pow_zero]; exact le_add_self)
  | D + 1 => by
    have ih := tried_le ψ D
    rw [mean_comm] at ih ⊢
    set g := mean testedKey fun s => mean (unif Key) fun ρ => ψ (ρ, s) with hg
    set p' := Stock.key.toOuterMeasure {s | ¬ KeyTest s} with hp'
    have sum : Stock.key.toOuterMeasure {s | KeyTest s} + p' = 1 := by rw [hp', ← mean_ind, ← mean_ind, mean_ind_add_not]
    have step : mean (tried (D + 1)) (fun k => k.elim 1 ψ) ≤ mean Stock.key fun s =>
        (if KeyTest s then mean (unif Key) fun ρ => ψ (ρ, s) else 0) + ind (¬ KeyTest s) * (g + p' ^ D) := by
      simp only [tried, mean_bind]
      refine mean_mono _ fun s _ => ?_
      split_ifs with c
      · simp only [mean_pure]; exact le_self_add
      · rw [ind_pos c, one_mul, zero_add, mean_const]; exact ih
    refine step.trans_eq ?_
    rw [mean_add, ← mul_mean_given, mean_mul_const, mean_ind, ← testedKey, ← hg, ← hp', mul_add, ← add_assoc, ← add_mul, sum, one_mul, pow_succ']

/-! ## The game Hide -/
abbrev Told : Unit → Type := fun _ => Option (Key × Pair)
@[reducible] def hider (D : ℕ) : Hide.Host Told Expand.Ans Expand.Ans where
  σ := Option (Key × Pair) × Tab Expand.Ans
  ν := Expand.dist
  start := sample (planted D fun _ => none)
  send _ s := pure (s.1, s)
  read b s z := if b then (s.2 z).elim (call z) pure else call z
  hit s z := pure (s.2 z).isSome
def merge (b : Bool) (T U : Tab Expand.Ans) : Tab Expand.Ans := fun z => if b then (T z).or (U z) else U z
theorem ro_merge (D b) (σ : (hider D).σ) (U z φ) : mean (ro Expand.dist z (merge b σ.2 U)) φ =
    mean (lawWith (ro Expand.dist) ((hider D).read b σ z) U) fun r => φ (r.1, merge b σ.2 r.2) := by
  have fresh (h : b = true → σ.2 z = none) : mean (ro Expand.dist z (merge b σ.2 U)) φ =
      mean (ro Expand.dist z U) fun r => φ (r.1, merge b σ.2 r.2) := by
    have e : merge b σ.2 U z = U z := by unfold merge; split_ifs with c; exacts [by rw [h c]; rfl, rfl]
    rcases u : U z with _ | v
    · rw [ro_none _ u, ro_none _ (e.trans u), mean_map, mean_map]
      refine congrArg _ (funext fun v => congrArg φ (Prod.ext rfl (funext fun y => ?_)))
      by_cases c : y = z
      · subst c; simp only [merge, update_self]; split_ifs with c; exacts [by rw [h c]; rfl, rfl]
      · simp only [merge, update_of_ne c]
    · rw [ro_some _ u, ro_some _ (e.trans u), mean_pure, mean_pure]
  cases b
  · exact (fresh nofun).trans (by simp only [hider, Bool.false_eq_true, if_false, lawWith_call])
  rcases t : σ.2 z with _ | v
  · exact (fresh fun _ => t).trans (by simp only [hider, if_true, t, Option.elim_none, lawWith_call])
  · rw [ro_some _ (show merge true σ.2 U z = some v by simp [merge, t]), mean_pure]
    simp only [hider, if_true, t, Option.elim_some, mean_lawWith_pure]
theorem hider_ok (D) : (hider D).Ok := by
  refine ⟨fun b s z => ?_, fun _ _ => trivial, fun g s z h => ?_⟩
  · rcases t : s.2 z with _ | v <;> cases b <;> simp only [hider, t] <;> first | exact fun _ => trivial | trivial
  · rcases t : s.2 z with _ | v
    · simp only [hider, t]; rfl
    · have := congrArg (· false) (show PMF.pure (s.2 z).isSome = PMF.pure false from h)
      simp [t] at this
theorem rate_inv : chance Stock.key KeyTest * (chance Stock.key KeyTest)⁻¹ = 1 ∧ ((chance Stock.key KeyTest)⁻¹ * (2 ^ 256)⁻¹).toReal = share ∧
    chance Stock.key KeyTest ≠ 0 := by
  have rate := Proof.Sign.Stock.rate
  have pos : chance Stock.key KeyTest ≠ 0 := fun e => by rw [keyTestRate, e] at rate; norm_num at rate
  refine ⟨ENNReal.mul_inv_cancel pos (ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [chance, ← mean_ind]; exact mean_ind_le_one ..)), ?_, pos⟩
  simp only [share, keyTestRate, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  ring
theorem chance_mean {β : Type} (D b) (P : Hide.Player Told Expand.Ans β) (out) : Hide.chance (hider D) b P out =
    (mean (planted D fun _ => none) fun σ => mean (lawWith (under (ro Expand.dist) ((hider D).answer b)) P (σ, fun _ => none)) fun r =>
      mean (lawWith (ro Expand.dist) (out r.1 r.2.1) r.2.2) fun y => ind (y.1 = true)).toReal := by
  refine congrArg ENNReal.toReal ?_
  rw [← mean_ind_eq, lazy_eq_lawWith, mean_map]
  refine (mean_lawWith_seq _ _ (sample (planted D fun _ => none)) ..).trans ((mean_lawWith_sample ..).trans (congrArg _ (funext fun σ => ?_)))
  exact (mean_lawWith_seq ..).trans (mean_lawWith_serve ..)
theorem hider_hidden (D) : Hide.Hidden (hider D) share := fun P => by
  let h (k : Option (Key × Pair)) : (x : Hide.Call Unit Expand) → Tab Expand.Ans → PMF (x.Reply Told Expand.Ans × Tab Expand.Ans)
    | .send _, U => .pure (k, U)
    | .ask z, U | .look z, U => ro Expand.dist z U
  have same (σ : (hider D).σ) (ψ : Option Expand → (hider D).σ → ℝ≥0∞) (P : Hide.Player Told Expand.Ans (Option Expand)) : ∀ U,
      mean (lawWith (under (ro Expand.dist) ((hider D).answer false)) P (σ, U)) (fun r => ψ r.1 r.2.1) =
        mean (lawWith (h σ.1) P U) fun r => ψ r.1 σ := by
    induction P with
    | ret a => exact fun U => (mean_pure ..).trans (mean_pure (a, U) fun r => ψ r.1 σ).symm
    | draw l k ih => exact fun U => by simp only [lawWith, mean_bind, ih]
    | ask x k ih =>
      intro U
      refine (mean_bind ..).trans (((mean_map ..).trans ?_).trans (mean_bind ..).symm)
      rcases x with x | z | z
      · exact ((mean_pure ((σ.1, σ), U) _).trans (ih _ U)).trans (mean_pure (σ.1, U) fun r => mean (lawWith (h σ.1) (k r.1) r.2) fun r => ψ r.1 σ).symm
      all_goals exact ((mean_lawWith_map ..).trans (congrArg (mean · _) (lawWith_call ..))).trans (congrArg _ (funext fun r => ih r.1 r.2))
  rw [Hide.names, chance_mean, ← rate_inv.2.1]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 rate_inv.2.2) (by simp)) (le_trans (mean_mono _ fun σ _ => ?_)
    ((named_le rate_inv.1 (fun k => (lawWith (h k) P fun _ => none).map Prod.fst) D fun _ => none).trans_eq ?_))
  · rw [mean_map, ← same σ (fun o σ => hitAt σ.2 o)]
    refine mean_mono _ fun ⟨o, s, U⟩ _ => ?_
    rcases o with _ | x
    · exact (mean_pure ..).trans_le (by simp)
    · exact (mean_pure ..).trans_le (ind_mono fun u => Option.isSome_iff_ne_none.1 u)
  · have : hitAt (fun _ => none) = fun _ => 0 := funext fun o => by cases o <;> simp [hitAt]
    simp only [this, mean_const, zero_add]

/-! ## The layer between the adversary and Hide -/
section
variable {Q Q' Z I I' α α' β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
def side (p : Prog Z V β) : Prog (Q' ⊕ Z) (Two R' V) β := p.via fun z => call (Sum.inr z)
theorem side_none (c : Q' → Bool) (p : Prog Z V β) : Law.Calls (onBelow c) (side (R' := R') p) 0 := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask z k ih => exact ⟨le_rfl, ih⟩
theorem side_weigh (o' : Q' → Bool) (k) {p : Prog Z V β} : ∀ {j m}, Law.Plain (fun _ => true) p j → j ≤ m → Hop.Weigh o' k (side (R' := R') p) m := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw l k ih => exact fun h => h.elim
  | ask z f ih => exact fun h le => ⟨by have := h.2.1; omega, fun r => ih r (h.2.2 r) (by omega)⟩
theorem zero_bind {c : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} (h : Law.Calls c p 0) (h' : ∀ a, Law.Calls c (f a) 0) :
    Law.Calls c (p >>= f) 0 := by
  induction p with
  | ret a => exact h' a
  | draw l k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact ⟨h.1, fun r => by have := h.2 r; rw [Nat.zero_sub] at this ⊢; exact ih r this⟩
theorem zero_spends {c : Q → Bool} {p : Prog Q R α} {P} (h : Law.Calls c p 0) (h' : ∀ a, P a 0) : Law.Spends c p 0 P := by
  induction p with
  | ret a => exact h' a
  | draw l k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact ⟨h.1, fun r => by have := h.2 r; rw [Nat.zero_sub] at this ⊢; exact ih r this⟩
variable (L : Layer I R α I' R' α') {o : Q → Bool} {c : Q' ⊕ L.Z → Bool}
theorem own_zero (first : ∀ i, Law.Calls c (L.first i) 0) (host : ∀ x s, ¬ o x → Law.Calls c (L.host x s) 0)
    (last : ∀ a s, Law.Calls c (L.last a s) 0) (A) : L.Own o c A 0 := fun i => zero_spends (first i) fun y => by
  generalize A y.1 = p, y.2 = s
  induction p generalizing s with
  | ret a => exact last a s
  | draw l k ih => exact fun b _ => ih b s
  | ask x k ih =>
    unfold Layer.Mine
    split_ifs with u
    exacts [fun r => ih r s, zero_spends (host x s u) fun r => ih r.1 r.2]
theorem kept_calls (ν : (z : Z) → PMF (V z)) (c : Q → Bool) (p : Prog (Q ⊕ Z) (Two R V) β) : ∀ T,
    Law.Calls (onBelow c) p 0 → Law.Calls c (p.serve (keeps ν) T) 0 := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw l k ih => exact fun T h b m => ih b T (h b m)
  | ask x k ih =>
    intro T h
    have next r T := ih r T (by have := h.2 r; rwa [Nat.zero_sub] at this)
    rcases x with x | z
    · exact ⟨h.1, fun r => by rw [Nat.zero_sub]; exact next r T⟩
    · show Law.Calls c (keeps ν (.inr z) T >>= fun r => (k r.1).serve (keeps ν) r.2) 0
      rcases e : T z with _ | v <;> simp only [keeps, e]
      exacts [fun b _ => next b _, next v T]
theorem run_zero {c : Q' → Bool} (first : ∀ i, Law.Calls (onBelow c) (L.first i) 0) (host : ∀ x s, Law.Calls (onBelow c) (L.host x s) 0)
    (last : ∀ a s, Law.Calls (onBelow c) (L.last a s) 0) (A i) : Law.Calls c (L.run A i) 0 := by
  refine Law.calls_map.2 (kept_calls _ _ _ _ (zero_bind (first i) fun y => zero_bind ?_ fun r => last r.1 r.2))
  generalize A y.1 = p, y.2 = s
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b s
  | ask x k ih => exact zero_bind (host x s) fun r => ih r.1 r.2
theorem some_leaf (ν : (z : Z) → PMF (V z)) (p : Prog Z V β) : Nonempty β := ⟨(lazy ν p fun _ => none).support_nonempty.choose⟩
end
variable {O Q I α : Type} {RO : O → Type} {R : Q → Type} (G : Keyed RO R I α)
def upward (x : Hide.Call Unit Expand) : Prog (Hide.Call Unit Expand ⊕ O) (Two (Hide.Call.Reply Told Expand.Ans) RO) (x.Reply Told Expand.Ans) :=
  call (Sum.inl x)
@[reducible] def toHide : Layer I (Two R Expand.Ans) α Unit (Hide.Call.Reply Told Expand.Ans) Bool where
  σ := Bool × G.σ
  Z := O
  V := RO
  ν := G.ν
  first _ := upward (.send ()) >>= fun k : Option (Key × Pair) =>
    (fun y => (y.1, k.isNone, y.2)) <$> side ((keyFrom (k.getD 0).1 (k.getD 0).2).via G.up >>= G.start)
  host
    | .inl x, s => (fun r => (r.1, s.1, r.2)) <$> side (G.answer x s.2)
    | .inr z, s => (·, s) <$> upward (.ask z)
  last a s := (fun b => s.1 || decide b) <$> side (G.win a s.2)
theorem world (D b) (σ : (hider D).σ) (f : Bool) {β : Type} (Ψ : β → Bool × G.σ → Tab RO → ℝ≥0∞) (p : Prog (Q ⊕ Expand) (Two R Expand.Ans) β) :
    ∀ s u U, mean (lawWith (under (ro Expand.dist) ((hider D).answer b)) ((p.serve (toHide G).host (f, s)).serve (keeps G.ν) u) (σ, U))
      (fun r => Ψ r.1.1.1 r.1.1.2 r.1.2) = mean (lawWith (under (ro G.ν) G.answer) (p.serve (keeps Expand.dist) (merge b σ.2 U)) (s, u))
        fun r => Ψ r.1.1 (f, r.2.1) r.2.2 := by
  induction p with
  | ret a => exact fun s u U => (mean_pure ..).trans (mean_pure ((a, merge b σ.2 U), s, u) fun r => Ψ r.1.1 (f, r.2.1) r.2.2).symm
  | draw l k ih => exact fun s u U => by simp only [Prog.serve, lawWith, mean_bind, ih]
  | ask x k ih =>
    intro s u U
    show mean (lawWith _ (((toHide G).host x (f, s) >>= fun r => (k r.1).serve (toHide G).host r.2).serve _ u) _) _ =
      mean (lawWith _ (keeps Expand.dist x (merge b σ.2 U) >>= fun r => (k r.1).serve (keeps Expand.dist) r.2) _) _
    rw [serve_seq, mean_lawWith_seq, mean_lawWith_seq]
    rcases x with x | z
    · simp only [toHide, serve_map, mean_lawWith_map, side, keeps, lawWith_call]
      refine (mean_high ..).trans (Eq.trans ?_ (mean_map ..).symm)
      exact congrArg _ (funext fun r => ih r.1.1 r.1.2 r.2 U)
    · rw [mean_cell, ro_merge D]
      simp only [toHide, upward, serve_map, mean_lawWith_map]
      erw [serve_call, keeps, mean_lawWith_map, lawWith_call]
      exact (mean_map ..).trans ((mean_lawWith_map ..).trans (congrArg _ (funext fun r => ih r.1 s u r.2)))
theorem hide_chance (A : Searcher R I α) (D b) : Hide.chance (hider D) b ((toHide G).run A ()) (fun a _ => pure a) =
    (mean (planted D fun _ => none) fun σ => σ.1.elim 1 fun k => after G A k (merge b σ.2 fun _ => none)).toReal := by
  rw [chance_mean]
  refine congrArg _ (congrArg _ (funext fun ⟨k, T⟩ => ?_))
  have last (a) (s : Bool × G.σ) (u v) : mean (lawWith (under (ro Expand.dist) ((hider D).answer b)) (((toHide G).last a s).serve (keeps G.ν) u) v)
      (fun r => ind (r.1.1 = true)) = mean (lawWith (ro G.ν) (G.win a s.2) u) fun y => ind (s.1 = true ∨ y.1) := by
    simp only [toHide, serve_map, mean_lawWith_map, side]
    exact (mean_high ..).trans (congrArg _ (funext fun y => ind_congr (by simp)))
  have first (φ) : mean (lawWith (under (ro Expand.dist) ((hider D).answer b)) (((toHide G).first ()).serve (keeps G.ν) fun _ => none)
      ((k, T), fun _ => none)) φ = mean (lawWith (ro G.ν) ((keyFrom (k.getD 0).1 (k.getD 0).2).via G.up >>= G.start) fun _ => none) fun y =>
        φ (((y.1.1, k.isNone, y.1.2), y.2), (k, T), fun _ => none) := by
    simp only [toHide, upward, serve_seq]
    erw [mean_lawWith_seq, serve_call, keeps, mean_lawWith_map, lawWith_call]
    refine (mean_map ..).trans ((mean_pure ((k, (k, T)), fun _ => none) _).trans ?_)
    simp only [serve_map, side]
    exact (mean_lawWith_map ..).trans (mean_high ..)
  simp only [mean_lawWith_pure]
  rw [Layer.run, aside, mean_lawWith_map, serve_seq, mean_lawWith_seq, first]
  refine Eq.trans (congrArg _ (funext fun y : (I × G.σ) × Tab RO => ((congrArg (fun p => mean (lawWith _ p _) _) (serve_seq ..)).trans
    (mean_lawWith_seq ..)).trans (congrArg _ (funext fun r => last ..)))) ?_
  refine (congrArg _ (funext fun y : (I × G.σ) × Tab RO => world G D b (k, T) k.isNone (fun a s u => mean (lawWith (ro G.ν) (G.win a s.2) u) fun y =>
    ind (s.1 = true ∨ y.1)) (A y.1.1) y.1.2 y.2 _)).trans ?_
  rcases k with _ | k
  · simp only [Option.isNone_none, true_or, ind_true, mean_const, Option.elim_none]
  · simp only [Option.isNone_some, Bool.false_eq_true, false_or, Option.elim_some, Option.getD_some, after]
    exact congrArg _ (funext fun y => by rw [mean_lawWith_serve (ro G.ν) G.answer])
set_option maxRecDepth 2000 in
theorem quantumTransfer : QuantumTransfer := fun O Q I α RO R G o B q d h D point caps => by
  have one k T : after G B.shadow k T ≤ 1 := mean_le_one _ fun _ => mean_le_one _ fun _ => mean_ind_le_one ..
  have one' (σ : Option (Key × Pair)) T : σ.elim 1 (after G B.shadow · T) ≤ 1 := by cases σ; exacts [le_rfl, one ..]
  have top {μ : PMF (Option (Key × Pair) × Tab Expand.Ans)} {f : _ → Tab Expand.Ans} :
      mean μ (fun σ => σ.1.elim 1 fun k => after G B.shadow k (f σ)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => one' ..)
  have gains := (Hop.passes _ _ _ _ _ _ _ _ (toHide G) (Sum.elim o fun _ => true) (fun x : Hide.Call Unit Expand => x matches .ask _) (max · 1) (by
      rintro (x | z) s u
      · obtain ⟨f, plain, e⟩ := point x s.2 u
        exact ⟨side f, by simp only [toHide, e, side, via_map, Functor.map_map], fun k => side_weigh _ k plain (le_max_right ..)⟩
      · exact ⟨upward (.ask z), rfl, fun k => ⟨rfl, le_max_left .., fun _ => trivial⟩⟩)).1
    ((some_leaf G.ν (keyGen.via G.up >>= G.start)).map fun y => (true, y.2)) B.shadow _ 0
    (own_zero (toHide G) (fun _ => ⟨le_rfl, fun _ => Law.calls_map.2 (side_none ..)⟩) (fun | .inl _, _, _ => Law.calls_map.2 (side_none ..) | .inr _, _, u => (u rfl).elim)
      (fun _ _ => Law.calls_map.2 (side_none ..)) _) ((Hop.meets _ _ _ _ _).2 B q d h caps)
  have pos : 0 ≤ share := by unfold share keyTestRate; positivity
  have near := Hop.hides _ _ _ _ ((toHide G).run B.shadow) _ 0 share pos (by convert gains using 2; rename_i x; cases x <;> rfl) (run_zero (toHide G) (fun _ => ⟨le_rfl, fun _ => Law.calls_map.2 (side_none ..)⟩)
    (fun | .inl _, _ => Law.calls_map.2 (side_none ..) | .inr _, _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => Law.calls_map.2 (side_none ..)) _ _)
    _ _ (hider D) (fun a _ => pure a) (hider_ok D) (hider_hidden D)
  rw [hide_chance, hide_chance] at near
  have real : G.seeded D B.shadow ≤ (mean (planted D fun _ => none) fun σ => σ.1.elim 1 fun k =>
      after G B.shadow k (merge true σ.2 fun _ => none)).toReal + 4 * D ^ 2 / 2 ^ 256 := by
    have m (T : Tab Expand.Ans) : merge true T (fun _ => none) = T := funext fun z => by simp [merge]
    simp only [m]
    rw [seeded_eq]
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨top, by finiteness⟩) (real_le (fun _ => one' ..) (2 * D) D 0 _
      (by simp [Tab.size, Tab.dom]) (by omega))).trans_eq ?_
    rw [ENNReal.toReal_add top (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    push_cast
    ring
  have ideal : (mean (planted D fun _ => none) fun σ => σ.1.elim 1 fun k => after G B.shadow k (merge false σ.2 fun _ => none)).toReal ≤
      G.chance (unseeded B.shadow) + (1 - keyTestRate) ^ D := by
    have fin : Stock.key.toOuterMeasure {s | ¬ KeyTest s} ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [← mean_ind]; exact mean_ind_le_one ..)
    have a : mean (unif Key) (fun ρ => mean testedKey fun s => after G B.shadow (ρ, s) fun _ => none) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun ρ => mean_le_one _ fun s => one ..)
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨a, ENNReal.pow_ne_top fin⟩) ((planted_fst (fun k => k.elim 1 fun k =>
      after G B.shadow k fun _ => none) D _).trans_le (tried_le _ D))).trans_eq ?_
    rw [ENNReal.toReal_add a (ENNReal.pow_ne_top fin), ENNReal.toReal_pow, chance_eq]
    exact congrArg (_ + · ^ D) (toReal_event_compl Stock.key {s | KeyTest s})
  refine real.trans (add_le_add ?_ le_rfl)
  refine (Real.sq_sqrt ENNReal.toReal_nonneg).ge.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (near.trans ?_) 2)
  simp only [Gains.under, Gains.quantum, max_self, Nat.cast_one, one_mul, mul_zero, add_zero, Nat.cast_zero, zero_add]
  exact add_le_add (Real.sqrt_le_sqrt (by linarith)) le_rfl
/-- The adversary for direct draws, as a layer whose run is equal to it. -/
@[reducible] def apart (I α : Type) {Q : Type} (R : Q → Type) : Layer I (Two R Expand.Ans) α I R α :=
  ⟨Unit, Expand, Expand.Ans, Expand.dist, fun i => pure (i, ()), fun x s => (·, s) <$> call x, fun a _ => pure a⟩
theorem apart_run (A : Searcher R I α) : (apart I α R).run A = unseeded A := funext fun i => by
  have e (p : Prog (Q ⊕ Expand) (Two R Expand.Ans) α) : (p.serve (apart I α R).host () >>= fun r => pure r.1) = p := by
    induction p with
    | ret a => rfl
    | draw l k ih => exact congrArg _ (funext ih)
    | ask x k ih => exact congrArg _ (funext ih)
  exact congrArg (aside _) (e (A i))
open Proof in
/-- The counts of the adversary for direct draws. -/
theorem apart_meets {o : Q → Bool} {B : Quantum.Attacker I (Q ⊕ Expand) (Two R Expand.Ans) α} {q d h : ℕ}
    (caps : B.Caps (Sum.elim o fun _ => true) 1 q d h) : ((Mixed.mixed q d h).under (max · 1) 0).Bounds o (unseeded B.shadow) ∧
      Commit.Parts o (unseeded B.shadow) (fun k n => Mixed.part q d h (max k 1) (n + k * 0)) fun _ _ => 0 := by
  have profile : (apart I α R).Profile (Sum.elim o fun _ => true) o (max · 1) := by
    rintro (x | z) s u
    exacts [⟨call (Sum.inl x), rfl, fun k => ⟨u, le_max_left .., fun _ => trivial⟩⟩,
      ⟨call (Sum.inr z), rfl, fun k => ⟨le_max_right .., fun _ => trivial⟩⟩]
  have own := own_zero (apart I α R) (o := Sum.elim o fun _ => true)
    (c := onBelow o) (fun _ => trivial) (fun | .inl x, _, u => ⟨by simpa using u, fun _ => trivial⟩ | .inr _, _, u => (u rfl).elim)
    (fun _ _ => trivial) B.shadow
  obtain ⟨gains, parts⟩ := Mixed.meets _ _ _ _ _ B q d h caps
  exact ⟨apart_run B.shadow ▸ (Hop.passes _ _ _ _ _ _ _ _ _ _ _ _ profile).1 ⟨()⟩ _ _ 0 own gains,
    apart_run B.shadow ▸ (Commit.parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ _ _ _ _ ⟨()⟩ profile own parts⟩
theorem raised_mono {q d h D : ℕ} {p p' : ℝ} (u : p ≤ p') : raised q d h D p ≤ raised q d h D p' := by
  unfold raised; gcongr
open Proof Proof.Two in
theorem quantumUnforgeable : QuantumUnforgeable := fun E F T N C ε B q d h M D tn most few pos right caps sends => by
  intro A
  obtain ⟨gains, parts⟩ := apart_meets caps
  have main := Release.le_gained Release.hops F T N C A tn most few pos right gains parts
    (fun i => (transfer _ _ _ _ _ _ (atRelease F T N C) B.shadow).2 _ M i (sends i))
    (fun _ _ _ _ _ => by simp only [Gains.under, Mixed.mixed, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity)
    fun _ _ => ⟨by unfold Mixed.part Mixed.factor; positivity, le_rfl⟩
  have wide : atWide ((Mixed.mixed q d h).under (max · 1) 0) M = atWide (Mixed.mixed q d h) M := by
    simp only [atWide, Gains.under, max_assoc, max_self, mul_zero, add_zero]
  have sign : atSign ((Mixed.mixed q d h).under (max · 1) 0) M = atSign (Mixed.mixed q d h) M := by rw [atSign, wide, atSign]
  have shift (x : ℕ → ℕ → ℝ) : shifted (fun k n => x (max k 1) (n + k * 0)) M = shifted x M := by
    funext k n; simp only [shifted, max_assoc, max_self, mul_zero, add_zero]
  simp only [OneMore.gained, LastMessage.beside, Graupel.looping, wide, sign, shift (Mixed.part q d h)] at main
  obtain ⟨o, r, l, s, c⟩ := Release.signs F T N C A
  have bound := OneMore.quantum_fold (Release.forge_le_one F T N C A) o most pos r l s c (LastMessage.mixed_beside q d _ M) main
  have n0 : 0 ≤ d * q + calls (q + h) M := add_nonneg (by positivity) (Top.calls_nonneg _ M)
  have all {m c} (u : Release.forge F T N C A ≤ quantumBound (d * q + calls (q + h) M) ε
      (Release.advPrf F T N C A + advCollision F T N C A) m (2 ^ (1.21 : ℝ) * c)) : Raised C ε B q d h M D m c := by
    obtain ⟨e, e'⟩ := tied E F T N C A
    have near := sub_le_iff_le_add'.1 (abs_le.1 ((release_in_clear E F T N C A).2 ε (by omega) pos right)).2
    have u' := near.trans ((add_le_add_left u ε).trans (Release.quantum_step _ _ _ _ _ n0 pos))
    refine ⟨u, u', (quantumTransfer _ _ _ _ _ _ (atRelease F T N C) Move.isOracle B q d h D (fun x s u => ?_) caps).trans
      (raised_mono (e.trans_le u)), (quantumTransfer _ _ _ _ _ _ (inClear F T N C) Move.isOracle B q d h D (fun x s u => ?_) caps).trans
      (raised_mono (e'.trans_le u'))⟩
    all_goals
      rcases x with z | _ | _ | _ <;> first | cases u | skip
      exact ⟨call z, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  exact ⟨all bound, fun x u y v => let ⟨m, g, k⟩ := Release.terms F T N C A u
    all (bound.trans (Top.rises n0 pos m ENNReal.toReal_nonneg g (k.trans_le (Top.key_term v _))).2)⟩
theorem quantumFigure : QuantumFigure := fun q d h p hq hh hp => by
  have low := Proof.Sign.Stock.rate
  have high : keyTestRate ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [chance, ← mean_ind, ENNReal.ofReal_one]; exact mean_ind_le_one ..)
  have s0 : 0 ≤ share := by unfold share; positivity
  have s1 : share ≤ 1 / 2 ^ 256 / (3 / 4) := by unfold share; gcongr
  have c : (1 - keyTestRate) ^ 128 ≤ (1 / 4) ^ 128 := pow_le_pow_left₀ (by linarith) (by linarith) _
  have c0 : 0 ≤ (1 - keyTestRate) ^ 128 := pow_nonneg (by linarith) _
  have a : (h : ℝ) * share ≤ 2 ^ 120 * (1 / 2 ^ 256 / (3 / 4)) := mul_le_mul (by exact_mod_cast hh) s1 s0 (by positivity)
  have b : (d : ℝ) * q * share ≤ 2 ^ 128 * (1 / 2 ^ 256 / (3 / 4)) := mul_le_mul (by exact_mod_cast hq) s1 s0 (by positivity)
  have t : 1.51 / 2 ^ 125 ≤ (2 : ℝ) ^ (-124.4 : ℝ) := by
    rw [show (-124.4 : ℝ) = -125 + 3 / 5 by norm_num, Real.rpow_add two_pos, Real.rpow_neg zero_le_two, div_eq_mul_inv, mul_comm]
    refine mul_le_mul (by norm_num) (le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity) ?_) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul zero_le_two]; norm_num
  have x := Real.sq_sqrt (add_nonneg (add_nonneg hp c0) (mul_nonneg h.cast_nonneg s0))
  have y := Real.sq_sqrt (show 0 ≤ (d : ℝ) * q * share by positivity)
  unfold raised
  generalize √(p + (1 - keyTestRate) ^ 128 + h * share) = u at *
  generalize √((d : ℝ) * q * share) = w at *
  norm_num at a b c t ⊢
  nlinarith [sq_nonneg (u - 2 * w)]
end Graupel.KeySeed

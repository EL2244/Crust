import Ml87.Glaze.Common.Ladder.Statement.OneOracle
import Ml87.Glaze.Common.Ladder.Proof.Law
import Ml87.Glaze.Common.Ladder.Proof.Ring
import Ml87.Glaze.Common.Tools.Mean
-- A copy of `Common.Ladder.Proof.Merge` at the constants of ML-DSA-87.
/-! # The table that merges the two hash calls simulates the hash exactly

The host `merged` draws the answer at `c~` early, from the challenge that the one oracle gives. Drawing early does not
change the distribution, and the challenge agrees with the oracle unless `c~` was in the table already. -/
noncomputable section
namespace Common.Ladder
open Classical Function
open scoped ENNReal
variable {α β : Type}

/-- Drawing the image first and then a preimage gives the distribution back. -/
theorem map_bind_given (p : PMF α) (f : α → β) : (p.map f).bind (fun c => given p (f · = c)) = p := by
  ext x
  rw [PMF.bind_apply, tsum_eq_single (f x)]
  · by_cases hx : p x = 0
    · by_cases h : ∃ y ∈ {y | f y = f x}, y ∈ p.support
      · rw [given, dif_pos h, PMF.filter_apply, Set.indicator_of_mem (by simp), hx, zero_mul, mul_zero]
      · rw [given, dif_neg h, hx, mul_zero]
    · have h : ∃ y ∈ {y | f y = f x}, y ∈ p.support := ⟨x, rfl, hx⟩
      have e : (p.map f) (f x) = ∑' y, Set.indicator {y | f y = f x} p y := by
        rw [PMF.map_apply]; exact tsum_congr fun y => by simp [Set.indicator, eq_comm]
      have h0 : (p.map f) (f x) ≠ 0 := (PMF.mem_support_iff _ _).1 ((PMF.mem_support_map_iff _ _ _).2 ⟨x, hx, rfl⟩)
      rw [given, dif_pos h, PMF.filter_apply, Set.indicator_of_mem (by simp), ← e, mul_comm, mul_assoc,
        ENNReal.inv_mul_cancel h0 (PMF.apply_ne_top _ _), mul_one]
  · intro c hc
    by_cases h : ∃ y ∈ {y | f y = c}, y ∈ p.support
    · rw [given, dif_pos h, PMF.filter_apply, Set.indicator_of_notMem (by simpa using hc.symm), zero_mul, mul_zero]
    · have : (p.map f) c = 0 := by
        rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]; rintro ⟨y, hy, e⟩; exact h ⟨y, e, hy⟩
      rw [this, zero_mul]
theorem given_spec (p : PMF α) (f : α → β) {c : β} (hc : c ∈ (p.map f).support) {x : α}
    (hx : x ∈ (given p (f · = c)).support) : f x = c := by
  obtain ⟨y, hy, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
  rw [given, dif_pos ⟨y, e, hy⟩, PMF.mem_support_filter_iff] at hx
  exact hx.1

/-- The value at a point that nobody has read may be drawn at once. -/
theorem lazy_early {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : (z : Z) → Option (V z))
    (y : Z) (hy : T y = none) : lazy ν p T = (ν y).bind fun v => lazy ν p (update T y (some v)) := by
  induction p generalizing T with
  | ret a => simp [lazy]
  | draw p k ih => simp only [lazy]; rw [PMF.bind_comm]; exact congrArg _ (funext fun b => ih b T hy)
  | ask x k ih =>
    by_cases e : x = y
    · subst e; simp only [lazy, hy, update_self]
    · simp only [lazy, update_of_ne e]
      cases hx : T x with
      | some v => exact ih v T hy
      | none =>
        simp only
        rw [PMF.bind_comm]
        refine congrArg _ (funext fun v => ?_)
        rw [ih v _ ((update_of_ne (Ne.symm e) _ _).trans hy)]
        simp only [update_comm e]
theorem lazy_early' {Z : Type} {V : Z → Type} [DecidableEq Z] (ν : (z : Z) → PMF (V z)) (p : Prog Z V α)
    (T : (z : Z) → Option (V z)) (y : Z) (hy : T y = none) :
    lazy ν p T = (ν y).bind fun v => lazy ν p (update T y (some v)) := by
  convert lazy_early ν p T y hy
theorem lazy_ask_none {Z : Type} {V : Z → Type} [DecidableEq Z] (ν : (z : Z) → PMF (V z)) {x : Z} (k : V x → Prog Z V α)
    {T : (z : Z) → Option (V z)} (h : T x = none) :
    lazy ν (.ask x k) T = (ν x).bind fun v => lazy ν (k v) (update T x (some v)) := by
  rw [lazy]; simp only [h]; congr!
theorem lazy_ask_some {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {x : Z} (k : V x → Prog Z V α)
    {T : (z : Z) → Option (V z)} {v : V x} (h : T x = some v) : lazy ν (.ask x k) T = lazy ν (k v) T := by
  rw [lazy]; simp only [h]

abbrev Tab := Bytes → Option Out
abbrev Point := Bytes × Vec 8 Fq
abbrev Chal := Fin 256 → ℤ
abbrev Tab' := Point → Option Chal
/-- The host of the one oracle. -/
def oneHost (κ : PMF Chal) : (x : Point) → Tab' → PMF (Chal × Tab') := (Env.random fun _ : Point => κ).answer
theorem oneHost_none (κ : PMF Chal) {x : Point} {U : Tab'} (h : U x = none) :
    oneHost κ x U = κ.map fun c => (c, update U x (some c)) := by
  simp only [oneHost, Env.random, h]; congr!
theorem oneHost_some (κ : PMF Chal) {x : Point} {U : Tab'} {c : Chal} (h : U x = some c) : oneHost κ x U = .pure (c, U) := by
  simp only [oneHost, Env.random, h]
/-- `merged` over the one oracle, as one host on both tables. -/
def both (x : Bytes) (s : Tab × Tab') : PMF (Out × Tab × Tab') :=
  (lawWith (oneHost ballLaw) (merged x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
def planted (T : Tab) (x : Bytes) (o o' : Out) : Tab := update (update T (take 64 o) ((T (take 64 o)).getD o')) x o

theorem parse_spec {x : Bytes} {y : Bytes × Vec 8 (ZMod 16)} (h : parse x = some y) :
    y.1.length = 64 ∧ x = y.1 ++ w1Encode y.2 := by
  unfold parse at h
  split_ifs at h with e
  exact Option.some.inj h ▸ choose_spec e
theorem w1Encode_len (w1 : Vec 8 (ZMod 16)) : (w1Encode w1).length = 1024 := by
  rw [w1Encode_form, bitPack, List.length_ofFn]
theorem take_len (o : Out) : (take 64 o).length = 64 := by rw [take, List.length_take, List.length_ofFn]; rfl
theorem parse_len {x : Bytes} {y : Bytes × Vec 8 (ZMod 16)} (h : parse x = some y) : x.length = 1088 := by
  obtain ⟨h1, h2⟩ := parse_spec h
  rw [h2, List.length_append, h1, w1Encode_len]
theorem spread_inj : Injective spread := fun w w' e => funext fun k => by
  have h := congrFun e k
  have hw := ZMod.val_lt (w k); have hw' := ZMod.val_lt (w' k)
  simp only [spread] at h
  have h2 : ((523776 * (w k).val : ℕ) : Fq) = ((523776 * (w' k).val : ℕ) : Fq) := by push_cast; exact h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by simp only [q]; omega), Nat.mod_eq_of_lt (by simp only [q]; omega)] at h2
  exact ZMod.val_injective _ (by omega)

theorem both_known {x : Bytes} {T : Tab} {o : Out} (U : Tab') (h : T x = some o) : both x (T, U) = .pure (o, T, U) := by
  simp only [both, merged, h, lawWith_pure, PMF.pure_map]
theorem both_other {x : Bytes} {T : Tab} (U : Tab') (h : T x = none) (hp : parse x = none) :
    both x (T, U) = (unif Out).map fun o : Out => (o, update T x (some o), U) := by
  simp only [both, merged, h, hp, lawWith_sample_bind, lawWith_pure, PMF.map_bind, PMF.pure_map]; rfl
theorem both_new {x : Bytes} {T : Tab} {U : Tab'} {y : Bytes × Vec 8 (ZMod 16)} (h : T x = none) (hp : parse x = some y)
    (hU : U (y.1, spread y.2) = none) : both x (T, U) = (unif Out).bind fun o => ballLaw.bind fun c =>
      (given (unif Out) (sampleInBall · = c)).map fun o' => (o, planted T x o o', update U (y.1, spread y.2) c) := by
  obtain ⟨mu, w1⟩ := y
  simp only [both, merged, h, hp, lawWith_sample_bind, PMF.map_bind]
  refine congrArg _ (funext fun o => ?_)
  rw [lawWith_bind, lawWith_call, oneHost_none _ hU]
  simp only [PMF.bind_map, PMF.map_bind, comp_def, lawWith_sample_bind, lawWith_pure, PMF.pure_map]
  rfl

/-- Each input that the table lacks has a point that the oracle has not answered. -/
def Fresh (s : Tab × Tab') : Prop := ∀ x y, parse x = some y → s.1 x = none → s.2 (y.1, spread y.2) = none
theorem planted_some {T : Tab} {x z : Bytes} {o o' v : Out} (hx : T x = none) (h : T z = some v) :
    planted T x o o' z = some v := by
  have : z ≠ x := fun e => by rw [e, hx] at h; cases h
  rw [planted, update_of_ne this]
  by_cases e : z = take 64 o
  · rw [← e, update_self, h]; rfl
  · rw [update_of_ne e, h]
theorem planted_none {T : Tab} {x z : Bytes} {o o' : Out} (h : planted T x o o' z = none) : z ≠ x ∧ T z = none := by
  have : z ≠ x := fun e => by rw [e, planted, update_self] at h; cases h
  rw [planted, update_of_ne this] at h
  by_cases e : z = take 64 o
  · rw [← e, update_self] at h; cases h
  · exact ⟨this, by rwa [update_of_ne e] at h⟩
theorem Fresh.planted {T : Tab} {U : Tab'} (hs : Fresh (T, U)) {x : Bytes} {y : Bytes × Vec 8 (ZMod 16)}
    (hp : parse x = some y) (o o' : Out) (c : Chal) : Fresh (planted T x o o', update U (y.1, spread y.2) c) := by
  intro x' y' hp' h
  obtain ⟨h1, h2⟩ := planted_none h
  have : (y'.1, spread y'.2) ≠ (y.1, spread y.2) := fun e => h1 (by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [(parse_spec hp).2, (parse_spec hp').2, e1, spread_inj e2])
  simp only [update_of_ne this]
  exact hs x' y' hp' h2
theorem Fresh.other {T : Tab} {U : Tab'} (hs : Fresh (T, U)) (x : Bytes) (o : Out) : Fresh (update T x o, U) := by
  intro x' y' hp' h
  have : x' ≠ x := fun e => by simp [e] at h
  exact hs x' y' hp' (by simpa [update_of_ne this] using h)

/-- What a step does, in each of its three cases. -/
theorem both_cases {x : Bytes} {T : Tab} {U : Tab'} (hs : Fresh (T, U)) {r : Out × Tab × Tab'}
    (hr : r ∈ (both x (T, U)).support) : (T x = some r.1 ∧ r.2 = (T, U)) ∨
      (T x = none ∧ parse x = none ∧ r.2 = (update T x r.1, U)) ∨
      T x = none ∧ ∃ y o', parse x = some y ∧
        r.2 = (planted T x r.1 o', update U (y.1, spread y.2) (sampleInBall o')) := by
  cases h : T x with
  | some o =>
    rw [both_known U h, PMF.mem_support_pure_iff] at hr
    subst hr; exact .inl ⟨rfl, rfl⟩
  | none =>
    cases hp : parse x with
    | none =>
      rw [both_other U h hp, PMF.mem_support_map_iff] at hr
      obtain ⟨o, -, rfl⟩ := hr
      exact .inr (.inl ⟨rfl, rfl, rfl⟩)
    | some y =>
      rw [both_new h hp (hs x y hp h)] at hr
      simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
      obtain ⟨o, -, c, hc, o', ho', rfl⟩ := hr
      obtain rfl := given_spec (unif Out) sampleInBall hc ho'
      exact .inr (.inr ⟨rfl, y, o', rfl, rfl⟩)
theorem both_step {x : Bytes} {s : Tab × Tab'} (hs : Fresh s) {r : Out × Tab × Tab'} (hr : r ∈ (both x s).support) :
    Fresh r.2 ∧ r.2.1 x = some r.1 ∧ ∀ z v, s.1 z = some v → r.2.1 z = some v := by
  obtain ⟨T, U⟩ := s
  rcases both_cases hs hr with ⟨h, e⟩ | ⟨h, -, e⟩ | ⟨h, y, o', hp, e⟩ <;> rw [e]
  · exact ⟨hs, h, fun _ _ => id⟩
  · refine ⟨hs.other _ _, update_self .., fun z v hz => ?_⟩
    have : z ≠ x := fun e => by simp only [e, h] at hz; cases hz
    exact (update_of_ne this _ _).trans hz
  · exact ⟨hs.planted hp _ _ _, update_self .., fun z v hz => planted_some h hz⟩
theorem fresh_end (p : P α) {s : Tab × Tab'} (hs : Fresh s) : ∀ r ∈ (lawWith both p s).support, Fresh r.2 := by
  induction p generalizing s with
  | ret a => intro r hr; rw [lawWith, PMF.mem_support_pure_iff] at hr; exact hr ▸ hs
  | draw p k ih =>
    intro r hr; rw [lawWith, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, -, hr⟩ := hr; exact ih b hs r hr
  | ask x k ih =>
    intro r hr; rw [lawWith, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, hb, hr⟩ := hr; exact ih b.1 (both_step hs hb).1 r hr

/-- The simulation is exact. -/
theorem both_exact (p : P α) {T : Tab} {U : Tab'} (hs : Fresh (T, U)) :
    (lawWith both p (T, U)).map Prod.fst = lazy (fun _ => unif Out) p T := by
  induction p generalizing T U with
  | ret a => simp [lawWith, lazy, PMF.pure_map]
  | draw p k ih => simp only [lawWith, lazy, PMF.map_bind, ih _ hs]
  | ask x k ih =>
    rw [lawWith, PMF.map_bind]
    cases h : T x with
    | some o => rw [lazy_ask_some _ _ h, both_known U h, PMF.pure_bind]; exact ih o hs
    | none =>
      rw [lazy_ask_none _ _ h]
      cases hp : parse x with
      | none => rw [both_other U h hp, PMF.bind_map]; exact congrArg _ (funext fun o => ih o (hs.other x o))
      | some y =>
        rw [both_new h hp (hs x y hp h), PMF.bind_bind]
        refine congrArg _ (funext fun o => ?_)
        simp only [PMF.bind_bind, PMF.bind_map, comp_def, ih _ (hs.planted hp _ _ _)]
        rw [← PMF.bind_bind, ballLaw]
        erw [map_bind_given]
        have hne : take 64 o ≠ x := fun e => by
          have := congrArg List.length e; rw [take_len, parse_len hp] at this; omega
        cases hc : T (take 64 o) with
        | some v =>
          simp only [planted, hc, Option.getD_some, PMF.bind_const]
          rw [← hc, update_eq_self]
        | none =>
          rw [lazy_early' _ (k o) _ (take 64 o) ((update_of_ne hne _ _).trans hc)]
          simp only [planted, hc, Option.getD_none, update_comm hne]

/-! ## The challenge agrees with the oracle, but for a collision -/
/-- At each input `μ ‖ w₁` in the table, the oracle's challenge is the one that the two calls give. -/
def Good (s : Tab × Tab') : Prop := ∀ x y o, parse x = some y → s.1 x = some o →
  ∃ o', s.1 (take 64 o) = some o' ∧ s.2 (y.1, spread y.2) = some (sampleInBall o')
/-- The table holds at most `j` inputs of 64 bytes. -/
def Few (T : Tab) (j : ℕ) : Prop := {z | z.length = 64 ∧ T z ≠ none}.encard ≤ j
theorem Few.add {T T' : Tab} {j : ℕ} (h : Few T j) (a : Bytes) (e : ∀ z, z.length = 64 → T' z ≠ none → z = a ∨ T z ≠ none) :
    Few T' (j + 1) := by
  refine (Set.encard_le_encard (t := insert a {z | z.length = 64 ∧ T z ≠ none}) fun z hz => ?_).trans
    ((Set.encard_insert_le _ _).trans (by push_cast; gcongr; exact h))
  exact (e z hz.1 hz.2).imp id fun h => ⟨hz.1, h⟩
theorem good_step {x : Bytes} {T : Tab} {U : Tab'} {j : ℕ} (hs : Fresh (T, U)) (hg : Good (T, U)) (hj : Few T j)
    {r : Out × Tab × Tab'} (hr : r ∈ (both x (T, U)).support) :
    Few r.2.1 (j + 1) ∧ (T x ≠ none ∨ T (take 64 r.1) = none → Good r.2) := by
  rcases both_cases hs hr with ⟨h, e⟩ | ⟨h, hp, e⟩ | ⟨h, y, o', hp, e⟩ <;> rw [e]
  · exact ⟨hj.add x fun z _ hz => .inr hz, fun _ => hg⟩
  · refine ⟨hj.add x fun z _ hz => ?_, fun _ x' y' o hp' hx' => ?_⟩
    · by_cases e : z = x
      · exact .inl e
      · exact .inr (by simpa [update_of_ne e] using hz)
    · have : x' ≠ x := fun e => by rw [e, hp] at hp'; cases hp'
      obtain ⟨o', h1, h2⟩ := hg x' y' o hp' (by simpa [update_of_ne this] using hx')
      have : take 64 o ≠ x := fun e => by simp only [e, h] at h1; cases h1
      exact ⟨o', (update_of_ne this _ _).trans h1, h2⟩
  · refine ⟨hj.add (take 64 r.1) fun z hl hz => ?_, fun hc x' y' o hp' hx' => ?_⟩
    · have : z ≠ x := fun e => by rw [e, parse_len hp] at hl; omega
      by_cases e : z = take 64 r.1
      · exact .inl e
      · exact .inr (by simpa [planted, update_of_ne this, update_of_ne e] using hz)
    · replace hc := hc.resolve_left (by simp [h])
      have hne : take 64 r.1 ≠ x := fun e => by
        have := congrArg List.length e; rw [take_len, parse_len hp] at this; omega
      by_cases e : x' = x
      · subst e
        obtain rfl : y' = y := Option.some.inj (hp'.symm.trans hp)
        obtain rfl : r.1 = o := by simpa [planted] using hx'
        exact ⟨o', by simp [planted, update_of_ne hne, hc], update_self ..⟩
      · have h48 : x' ≠ take 64 r.1 := fun e => by
          have := congrArg List.length e; rw [take_len, parse_len hp'] at this; omega
        obtain ⟨o'', h1, h2⟩ := hg x' y' o hp' (by simpa [planted, update_of_ne e, update_of_ne h48] using hx')
        have : (y'.1, spread y'.2) ≠ (y.1, spread y.2) := fun e' => by
          have := hs x y hp h
          simp only [e'] at h2 this; rw [this] at h2; cases h2
        exact ⟨o'', planted_some h h1, (update_of_ne this _ _).trans h2⟩
theorem clash_le {x : Bytes} {T : Tab} {U : Tab'} {j : ℕ} (hs : Fresh (T, U)) (hj : Few T j) :
    mean (both x (T, U)) (fun r => ind (T x = none ∧ T (take 64 r.1) ≠ none)) ≤ j / 2 ^ 512 := by
  have key : mean (unif Out) (fun o => ind (T (take 64 o) ≠ none)) ≤ j / 2 ^ 512 :=
    le_trans (mean_ind_mono _ fun o _ h => ⟨take_len o, h⟩) (mean_take_set 64 (by norm_num) _ j hj)
  cases h : T x with
  | some o => simp
  | none =>
    cases hp : parse x with
    | none => simpa [both_other U h hp] using key
    | some y => simpa [both_new h hp (hs x y hp h)] using key
theorem bad_le (p : P α) {n j : ℕ} {T : Tab} {U : Tab'} (hp : Law.Calls (fun _ => true) p n) (hs : Fresh (T, U))
    (hg : Good (T, U)) (hj : Few T j) :
    mean (lawWith both p (T, U)) (fun r => ind (¬ Good r.2)) ≤ (n * (j + n) : ℕ) / 2 ^ 512 := by
  induction p generalizing n j T U with
  | ret a => simp [lawWith, ind_neg (not_not.2 hg)]
  | draw p k ih => rw [lawWith, mean_bind]; exact mean_le _ fun b hb => ih b (hp b hb) hs hg hj
  | ask x k ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hp.1; simp at this; omega⟩
    rw [lawWith, mean_bind]
    refine (mean_le_add_bad _ (g' := fun _ => (n * (j + 1 + n) : ℕ) / 2 ^ 512)
      (B := fun r => T x = none ∧ T (take 64 r.1) ≠ none) (fun _ => mean_ind_le_one _ _) fun r hr hb => ?_).trans ?_
    · obtain ⟨h1, h2⟩ := good_step hs hg hj hr
      exact ih r.1 (by simpa using hp.2 r.1) (both_step hs hr).1 (h2 (by tauto)) h1
    · rw [mean_const]
      refine (add_le_add le_rfl (clash_le hs hj)).trans ?_
      rw [← ENNReal.add_div]
      gcongr
      exact_mod_cast (by nlinarith : n * (j + 1 + n) + j ≤ (n + 1) * (j + (n + 1)))
end Common.Ladder

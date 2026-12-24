import NunatakCores.Entries.Proof.Top
import NunatakCores.Proof.Numbers
import Common.KeyOnly.Proof.Many
/-! # Counts, many keys, and the theorem with all entries -/
noncomputable section
namespace NunatakCores.Entries
open Common Common.KeyOnly Function Classical
open scoped ENNReal
variable {p : Profile} {Γ : Parties} {α : Type} (e : Extra Γ) (Q : ℕ) {K : ℕ}

/-- One key, with the hash beside it. -/
def oneHost (key : Key) : (x : Bytes ⊕ Move p Γ) → State p Γ → P (Two (fun _ => Out) Move.Reply x × State p Γ)
  | .inl x, s => (·, s) <$> call x
  | .inr x, s => move e Q key x s
/-- All keys. -/
def anyHost (key : Fin K → Key) : (x : Bytes ⊕ Fin K × Move p Γ) → (Fin K → State p Γ) →
    P (Two (fun _ => Out) (fun x => x.2.Reply) x × (Fin K → State p Γ))
  | .inl x, st => (·, st) <$> call x
  | .inr x, st => (fun r => (r.1, update st x.1 r.2)) <$> move e Q (key x.1) x.2 (st x.1)
/-- All keys but the one at the place `k`. -/
def restHost (k : Fin K) (key : Fin K → Key) : (x : Bytes ⊕ Fin K × Move p Γ) → (Fin K → State p Γ) →
    Network p Γ (Two (fun _ => Out) (fun x => x.2.Reply) x × (Fin K → State p Γ))
  | .inl x, st => (·, st) <$> call (R := Two (fun _ => Out) Move.Reply) (.inl x)
  | .inr x, st => if x.1 = k then (·, st) <$> call (R := Two (fun _ => Out) Move.Reply) (.inr x.2) else
      (fun r => (r.1, update st x.1 r.2)) <$> (move e Q (key x.1) x.2 (st x.1)).via fun y =>
        call (R := Two (fun _ => Out) Move.Reply) (.inl y)
def won (key : Key) (a : Bytes × Sig) (s : State p Γ) : P Prop := do
  pure ((← accepts call 55 key.pub.pk a.1 a.2) ∧ a.1 ∉ s.2.1.signed)

theorem signing_whole (A : Network p Γ (Bytes × Sig)) : signing e Q A = (do
    let key ← sample (ideal Stock.key); let r ← A.serve (oneHost e Q key) ({}, {}, {}, 0); won key r.1 r.2) := by
  unfold signing
  refine congrArg _ (funext fun key => ?_)
  congr 2
theorem signingMany_eq (A : AnyNetwork p Γ K) : signingMany e Q A = (do
    let key ← sample (each K fun _ => ideal Stock.key); let r ← A.serve (anyHost e Q key) fun _ => ({}, {}, {}, 0)
    won (key r.1.1) r.1.2 (r.2 r.1.1)) := by
  unfold signingMany
  refine congrArg _ (funext fun key => ?_)
  congr 2
theorem anyKey_eq [NeZero K] (A : AnyNetwork p Γ K) : anyKey e Q A = (do
    let k ← sample (unif (Fin K)); let key ← sample (each K fun _ => ideal Stock.key)
    (·.1.2) <$> A.serve (restHost e Q k key) fun _ => ({}, {}, {}, 0)) := by
  unfold anyKey
  refine congrArg _ (funext fun g => congrArg _ (funext fun key => ?_))
  congr 2
theorem passes (k : Key) (x : P α) (s) : (x.via fun y => call (R := Two (fun _ => Out) (Move.Reply (p := p) (Γ := Γ))) (.inl y)).serve
    (oneHost e Q k) s = (·, s) <$> x := by
  induction x with
  | ret a => rfl
  | draw x f ih => exact congrArg _ (funext ih)
  | ask x f ih => exact congrArg _ (funext ih)

variable (H : Bytes → Out) (A : AnyNetwork p Γ K)
/-- The run of the guessing adversary at the place `g` is the run with many keys. -/
theorem run_place (g : Fin K) (k : Fin K → Key) (k₀ : Key) :
    (fixed (V := fun _ => Out) H ((A.serve (restHost e Q g k) fun _ => ({}, {}, {}, 0)).serve (oneHost e Q k₀) ({}, {}, {}, 0))).map
      (fun r => (r.1.1, update r.1.2 g r.2)) =
    fixed (V := fun _ => Out) H (A.serve (anyHost e Q (update k g k₀)) fun _ => ({}, {}, {}, 0)) := by
  rw [fixed_lawWith]
  refine (serve_onto (g := H) _ (restHost e Q g k) (anyHost e Q (update k g k₀)) (fun s t => update s g t)
    (fun _ _ => True) ?_ A _ ({}, {}, {}, 0) trivial).1.trans (by rw [update_eq_self])
  rintro (x | c) s t -
  · rw [← fixed_lawWith]
    exact ⟨PMF.pure_map .., fun _ _ => trivial⟩
  · refine ⟨?_, fun _ _ => trivial⟩
    rw [← fixed_lawWith, restHost, anyHost, fixed_map]
    by_cases z : c.1 = g
    · obtain ⟨j, c⟩ := c
      obtain rfl : j = g := z
      rw [if_pos rfl, update_self, update_self, serve_map, serve_call, fixed_map, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun r => by simp only [comp_apply, update_idem])
    · rw [if_neg z, update_of_ne z, update_of_ne z, ← via_map, passes, fixed_map, fixed_map, PMF.map_comp, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun r => by simp only [comp_apply, update_comm z])

variable [NeZero K]
theorem fixed_places : fixed (V := fun _ => Out) H (signingMany e Q A) True ≤
    K * fixed (V := fun _ => Out) H (signing e Q (anyKey e Q A)) True := by
  have one (k₀ : Key) : mean (fixed (V := fun _ => Out) H ((anyKey e Q A).serve (oneHost e Q k₀) ({}, {}, {}, 0)))
      (fun r => fixed (V := fun _ => Out) H (won k₀ r.1 r.2) True) =
      mean (unif (Fin K)) fun g => mean (each K fun _ => ideal Stock.key) fun k =>
        mean (fixed (V := fun _ => Out) H (A.serve (anyHost e Q (update k g k₀)) fun _ => ({}, {}, {}, 0))) fun r =>
          fixed (V := fun _ => Out) H (won k₀ r.1.2 (r.2 g)) True := by
    rw [anyKey_eq]
    show mean (PMF.bind _ fun g => PMF.bind _ fun k => fixed H (Prog.serve _ ((·.1.2) <$> A.serve (restHost e Q g k) _) _)) _ = _
    simp only [mean_bind]
    refine mean_congr _ fun g _ => mean_congr _ fun k _ => ?_
    rw [← run_place, KeyOnly.mean_map', serve_map, fixed_map, KeyOnly.mean_map']
    simp only [update_self]
  rw [signingMany_eq, signing_whole]
  simp only [fixed_bind, fixed_sample, bind_true, one]
  rw [mean_comm, mean_unif, Fintype.card_fin, ENNReal.mul_div_cancel (by exact_mod_cast NeZero.ne K) (ENNReal.natCast_ne_top K)]
  refine le_trans (mean_mono _ fun k _ => mean_mono _ fun r _ => Finset.single_le_sum
    (f := fun g => fixed (V := fun _ => Out) H (won (k g) r.1.2 (r.2 g)) True) (fun _ _ => zero_le) (Finset.mem_univ r.1.1)) ?_
  simp only [mean_sum]
  refine Finset.sum_le_sum fun g _ => le_of_eq ?_
  rw [mean_each_update _ g]; simp only [update_self]

omit [NeZero K] in
/-- A call under one key makes at most four calls of the hash. -/
theorem costs_move (key : Key) (x : Move p Γ) (s : State p Γ) : MoulinCores.Costs (fun _ => 1) (move e Q key x s) 4 := by
  obtain ⟨N, B, s⟩ := s
  cases x with
  | old x h =>
    refine (MoulinCores.Costs.serve (c := Sum.elim (fun _ => 1) fun _ => 4) ?_
      (costs_step (j := 1) (fun _ => le_rfl) le_rfl (fun _ => le_rfl) x B) _).map
    rintro (y | y) ⟨X, U⟩
    · exact (MoulinCores.Costs.call le_rfl).map
    · cases y with
      | block => exact .map (.sample _ _)
      | settle => exact ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩
      | _ => trivial
  | step n x =>
    simp only [move]; split
    exacts [.ite (.map (.sample _ _)) trivial, trivial]
omit [NeZero K] in
theorem costs_relay {c : Bytes ⊕ Ask p → ℕ} {j n : ℕ} (four : ∀ x, c (.inl x) ≤ j) (hj : 4 * j ≤ n) (one : ∀ x, c (.inr x) ≤ n)
    (x : Move p Γ) (s) : MoulinCores.Costs c (relay e Q x s) n := by
  obtain ⟨N, B, W⟩ := s
  have act (m) (y : Act p Γ) (B) : MoulinCores.Costs c (act Q m y B) n := costs_step four hj one _ B
  cases x with
  | old x h => exact (costs_step four hj one x B).map
  | step m x =>
    simp only [relay]; split
    · refine .ite (.map ?_) trivial
      have fetch {r y alone} (h : MoulinCores.Costs c alone n) : MoulinCores.Costs c (fetch Q m r y alone (B, W)) n := by
        unfold Entries.fetch; split_ifs
        exacts [trivial, (act ..).map, h]
      cases x with
      | nonce => exact fun _ _ => (act ..).map
      | start => exact .map (.sample _ _)
      | enter =>
        have hid {r A i R} : MoulinCores.Costs c (hidden Q m r A i R (B, W)) n := .ite (.map (.sample _ _)) (act ..)
        refine .ite (.bind (a := 0) (b := n) (.sample _ _) (fun _ => ?_) (by omega)) fun _ _ _ _ => trivial
        exact MoulinCores.Costs.bind (b := 0) hid (fun _ => trivial) le_rfl
      | round => exact (act ..).map
      | showNonce | showBlock => exact (fetch (act ..).map).map
      | showDither => exact .map (.ite trivial (.ite (act ..).map (.map (.sample _ _))))
    · trivial
omit [NeZero K] in
theorem hide_calls {A : Network p Γ (Bytes × Sig)} {h m : ℕ} (hl : Law.Calls Sum.isLeft A h) (hr : Law.Calls Sum.isRight A m) :
    (hide e Q A).Calls (h + 4 * m) m := by
  have both {c : Bytes ⊕ Ask p → ℕ} {j n : ℕ} (four : ∀ x, c (.inl x) ≤ j) (hj : 4 * j ≤ n) (one : ∀ x, c (.inr x) ≤ n) :
      MoulinCores.Costs c (hide e Q A) (j * h + n * m) := by
    refine (MoulinCores.Costs.serve ?_ (.two hl hr j n) _).map
    rintro (x | x) s
    exacts [.map (.call (four x)), costs_relay e Q four hj one x s]
  exact ⟨MoulinCores.costs_iff.1 ((both (j := 1) (n := 4) (fun _ => le_rfl) le_rfl fun _ => Nat.zero_le _).le (by omega)),
    MoulinCores.costs_iff.1 ((both (j := 0) (n := 1) (fun _ => le_rfl) (by omega) fun _ => le_rfl).le (by omega))⟩
theorem hides : Hides := fun _ _ e Q A ok => ⟨pr_le _ _ (fixed_le ok A), fun _ _ => hide_calls e Q⟩

theorem many : Pr (signingMany e Q A) ≤ K * Pr (signing e Q (anyKey e Q A)) := by
  have h := Whole.lift (fun _ : Bytes => unif Out) _ _ (pure False) (pure False) K 0 fun g => by
    simpa only [fixed_false, add_zero] using fixed_places e Q g A
  rw [show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero, add_zero] at h
  simp only [← law_eq_lazy] at h
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top K) (PMF.apply_ne_top _ _)) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
theorem any_calls {h m : ℕ} (hl : Law.Calls Sum.isLeft A h) (hr : Law.Calls Sum.isRight A m) :
    (hide e Q (anyKey e Q A)).Calls (h + 8 * m) m := by
  rw [show h + 8 * m = h + 4 * m + 4 * m by omega]
  refine hide_calls e Q ?_ ?_ <;> rw [anyKey_eq]
  · refine MoulinCores.costs_iff.1 fun g _ key _ => (MoulinCores.Costs.serve ?_ (MoulinCores.Costs.two hl hr 1 4) _).map.le (by omega)
    rintro (x | x) st
    · exact (MoulinCores.Costs.call le_rfl).map
    · exact .ite (.map (.call (Nat.zero_le _))) (.map (.via (fun _ => .call le_rfl) (costs_move e Q _ _ _)))
  · refine MoulinCores.costs_iff.1 fun g _ key _ => (MoulinCores.Costs.serve ?_ (MoulinCores.Costs.two hl hr 0 1) _).map.le (by omega)
    rintro (x | x) st
    · exact (MoulinCores.Costs.call le_rfl).map
    · refine .ite (.map (.call ?_)) (.map (.via (fun _ => .call ?_) (.zero _ _))) <;> exact le_rfl
theorem to_game (ok : e.Ok) : Pr (signingMany e Q A) ≤ K * Pr (game Q (hide e Q (anyKey e Q A))) :=
  (many e Q A).trans (mul_le_mul_of_nonneg_left (hides p Γ e Q _ ok).1 (Nat.cast_nonneg _))
theorem unforgeable (core : NunatakCores.Unforgeable) : Unforgeable := fun p _ e Q _ _ A _ _ ok ok' hl hr =>
  (to_game e Q A ok').trans (mul_le_mul_of_nonneg_left (core p Q _ _ _ ok (any_calls e Q A hl hr)) (Nat.cast_nonneg _))
theorem inNumbers (core : NunatakCores.InNumbers) : InNumbers := fun p _ e Q _ _ A _ _ hl hr =>
  ⟨any_calls e Q A hl hr, fun ε ok ok' a b c d => (to_game e Q A ok').trans
    (mul_le_mul_of_nonneg_left (core p Q _ _ _ ε ok (any_calls e Q A hl hr) a b c d) (Nat.cast_nonneg _))⟩
end NunatakCores.Entries

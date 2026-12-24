import Ml87.Glaze.Game.Proof.Generated.RunsRush
import Ml87.Glaze.Game.Rate.Main
-- A copy of `Glaze.Game.Proof.Generated.Runs` at the constants of ML-DSA-87.
/-! # Key generation: the honest run, and the controls without the check of the openings -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
namespace Runs
variable {Γ : Setting} {test : ℕ → Pair → Prop} {binds : Prop} {u α : Type} {i : Party Γ.ρ} {H : (x : Below Γ) → u → PMF (Hashes₃ Γ x × u)}
  {bad : Party Γ.ρ → Prop} {w : Around Γ u} {R₀ Qa Qs Qr : ℕ} {z : Outer Γ test binds u} {r : Turn Γ test binds}
  {e₁ e₂ e₃ e₄ : Entries Γ.ρ} {sec : Party Γ.ρ → Secrets Γ.ρ} {x : PieceSet Γ.ρ → B32}
variable {y : Drawn Γ.ρ}

theorem anyOf_eq {P : α → Prop} {a : α} (h : P a) (one : ∀ b, P b → b = a) : anyOf P = some a := by
  have e : ∃ a, P a := ⟨a, h⟩
  rw [anyOf, dif_pos e, one _ e.choose_spec]
/-- The states at the end, for the draws `y`. -/
def outcome (test : ℕ → Pair → Prop) (y : Drawn Γ.ρ) : Option (Party Γ.ρ → (scheme₃ Γ).State) := let u := y.2.1.estimate ∅
  if ∀ i, Clear Γ.Δ test y.2.1 i then some (begun₃ y (centredPair (modPair u) - u)).2.1 else none
/-- Step 8 and the last delivery. -/
def finish (r : Turn Γ test binds) : Net Γ test binds (Held₅ Γ test binds) := do
  (·.2) <$> everyone (.inr .last) (← everyone (.inr (.next (bodies r.1))) r.2).2
theorem relay_eq : relay (Γ := Γ) (test := test) (binds := binds) = fun x => relayed x.2 6 >>= finish := funext fun x => by
  rw [relay, relayed, bind_assoc]
  simp only [Nat.succ_ne_zero, if_false, bind_pure]; rfl
theorem sat_finish (un : Unweighted Γ.Δ) (h : Shown bad y r z) :
    Sat (net H (model₅ Γ test binds R₀ Qa Qs Qr)) (finish r) z fun st z' => ended st z'.1 = outcome test y := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, sec, salt, a, b, c⟩ := h
  rw [finish, a.bodies]
  refine (eighth_step un a b e₇ a.signed fun _ l => by rw [(c l).1, (c l).2]; exact b.commit l).bind fun r₂ z₂ ⟨s₂, ends⟩ => sat_map.2 ?_
  let X := identOf e₁ salt y.1 e₇
  let v := y.2.1.estimate ∅
  refine (round (x := .inr .last) (fun _ => False) (fun i _ s _ => (∀ l, Clear Γ.Δ test y.2.1 l) →
    s.2 X = some ((begun₃ y (centredPair (modPair v) - v)).2.1 i)) s₂.tied (fun _ => ⟨trivial, nofun⟩) (fun _ _ _ _ _ _ _ => ⟨trivial, nofun⟩)
    (fun i => only_step (only_elim only_pure fun _ => only_bind (only_each fun _ => only_call trivial) fun _ =>
      only_ite (only_bind (only_call trivial) fun _ => only_pure) only_pure)) (fun _ _ _ _ _ _ _ _ => id) fun i bad w g _ => ?_).mono
    fun r₃ z₃ ⟨s₃, p⟩ => ?_
  · by_cases clear : ∀ l, Clear Γ.Δ test y.2.1 l
    swap
    · exact sat_true.mono fun _ _ _ c => (clear c).elim
    have pass (l) := (ends l).pass rfl (clear l)
    refine sat_turn (P := fun _ _ ld _ => (∀ l, Clear Γ.Δ test y.2.1 l) → ld X = some ((begun₃ y (centredPair (modPair v) - v)).2.1 i)) ?_
    change Does H test bad i (Option.elim _ _ _) _ _ _
    rw [(pass i).2.1, (pass i).2.2.1]
    refine does_bind (does_checks ?_)
    dsimp only
    rw [if_pos fun l => g.signed l (pass l).2.2.2]
    refine does_bind (does_op (sat_pure.2 (sat_pure.2 fun _ => ?_)))
    change update _ X _ X = _
    rw [update_self]
    have sum : ∑ l, trim Γ.ρ (e₇ l).part = _ := (sum_congr rfl fun l _ => by rw [(c l).1]).trans b.sum
    simp only [identOf, sum, b.key, b.pair, shift_own, begun₃, begun, dealt, Deal.secret, shift, update_self, add_sub_cancel, image_sub, v]
    rw [← shift, shift_own, shift, add_sub_cancel]
  have only (x) (m : z₃.1.shared.Certified x) (i) := (ends i).only x (s₃.grows.unsigned id i x (m i))
  unfold ended outcome
  dsimp only
  split
  · next clear =>
    refine anyOf_eq ⟨X, fun l => s₃.grows.signed l ((ends l).pass rfl (clear l)).2.2.2, fun i => p i clear⟩ fun s ⟨x, m, e⟩ => funext fun i => ?_
    obtain rfl := (only x m i).1
    exact Option.some.inj ((e i).symm.trans (p i clear))
  · next fail => exact dif_neg fun ⟨_, x, m, _⟩ => fail fun i => (only x m i).2
theorem pass_eq (un : Unweighted Γ.Δ) :
    passRate Γ test = (mean (drawing (summed Γ.ρ Γ.ρ.N)) fun y => ind (∀ i, Clear Γ.Δ test y.2.1 i)).toReal := by
  rw [passRate, ← mean_ind, mean_summed]
  simp only [widen, Clear, rest_congr un, mean_const, drawing, mean_bind', mean_pure']
theorem two_le (row : Γ.ρ ∈ rows) (lt : Γ.ρ.T < Γ.ρ.N) : 2 ≤ Γ.ρ.N := by have := (rows_share _ row).1; omega
/-- A network that wins whenever all rests pass. -/
theorem pass_le (C : Finset (Party Γ.ρ)) (lt : Γ.ρ.T < Γ.ρ.N) (pos : 0 < R₀) (un : Unweighted Γ.Δ) (tail : Turn Γ test binds → Net Γ test binds α)
    (win : Goal (scheme₅ Γ test binds) α) (h : ∀ y r z, Shown (· ∈ C) y r z → (∀ i, Clear Γ.Δ test y.2.1 i) →
      Sat (net (world₃ Γ).env.answer (model₅ Γ test binds R₀ Qa Qs Qr)) (tail r) z fun a z' =>
        Sat (base Ora₅.law (world₃ Γ).env.answer) (win a z'.1) z'.2 fun b _ => b) :
    passRate Γ test ≤ (world₃ Γ).Pr (aside Ora₅.law ((model₅ Γ test binds R₀ Qa Qs Qr).game C win fun x => relayed x.2 6 >>= tail)) := by
  rw [pass_eq un, World.Pr, Env.Pr, ← mean_ind_true]
  refine ENNReal.toReal_mono (mean_ind_ne_top _ id) (le_of_not (E := id) ?_)
  rw [Env.mean_law]
  refine mean_le _ fun s _ => frame C lt pos tail (fun r => win r.1 r.2) (fun y b => (∀ i, Clear Γ.Δ test y.2.1 i) → b) (fun y r z a => ?_) s
    (fun b => ind ¬ b) _ fun y b c => ind_mono (mt c)
  by_cases clear : ∀ i, Clear Γ.Δ test y.2.1 i
  · exact (h y r z a clear).mono fun _ _ c => c.mono fun _ _ c _ => c
  · exact sat_true.mono fun _ _ _ => sat_true.mono fun _ _ _ c => (clear c).elim
theorem rate (ρ : Row) (h : ρ ∈ rows) (L) : 1 / 1.1 ≤ passRate (ρ.written L) (tried ρ) := by
  obtain ⟨x, m, le⟩ : ∃ x, (ρ, x) ∈ rows.zip keyRates ∧ x ≤ 1.1 := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    have hi' : i < keyRates.length := hi
    refine ⟨keyRates[i], List.mem_iff_getElem.2 ⟨i, by simpa using ⟨hi, hi'⟩, List.getElem_zip⟩, ?_⟩
    have : ∀ x ∈ keyRates, x ≤ 1.1 := by simp only [keyRates, List.forall_mem_cons]; norm_num
    exact this _ (List.getElem_mem _)
  obtain ⟨R, hR, sound⟩ := rateFamily _ m L
  have e : passRate (ρ.written L) (tried ρ) * R = 1 := by
    rw [← sound.rate, passRate]
    congr 3
    exact Set.ext fun d => ⟨fun c S a b i m => c i S a b m, fun c i S a b m => c S a b i m⟩
  have : 0 ≤ passRate (ρ.written L) (tried ρ) := ENNReal.toReal_nonneg
  rw [div_le_iff₀ (by norm_num), ← e]
  exact mul_le_mul_of_nonneg_left (hR.trans le) this
end Runs
open Runs

theorem completes : Completes := by
  refine ⟨fun Γ test C R₀ Qa Qs Qr _ lt un pos => pmf_eq fun a => ?_, rate⟩
  rw [← mean_ind_eq, ← mean_ind_eq, mean_map, Env.mean_law, relay_eq]
  exact mean_le _ fun s _ => frame C lt pos finish (fun r => pure (ended r.1 r.2)) (fun y b => b = outcome test y)
    (fun y r z h => (sat_finish un h).mono fun _ _ e => sat_pure.2 e) s (fun b => ind (b = a)) _ fun y b e => e ▸ le_rfl
theorem rushes : Rushes := fun Γ test R₀ Qa Qs Qr l τ row lt un pos => by
  rw [rush_eq]
  exact pass_le _ lt pos un _ _ fun y r z h clear => (sat_rushed (two_le row lt) un h clear).mono fun _ _ ⟨X, c⟩ => sat_pure.2 ⟨X, c.1, c.2.1⟩
theorem usurps : Usurps := fun Γ test R₀ Qa Qs Qr l M row lt un pos => by
  unfold usurp
  simp only [rush_eq, bind_assoc]
  refine pass_le _ lt pos un _ _ fun y r z h clear => (sat_rushed (two_le row lt) un h clear).bind fun o z₁ ⟨X, cert, t, any, one, v, log⟩ => ?_
  rw [Runs.anyOf_eq (P := fun z => ∃ i, o i = .signed (.inr z)) any fun x ⟨i, e⟩ => one i x e, Option.getD_some]
  have look (b) (s : (world₃ Γ).env.σ × Table Γ) : Sat (base Ora₅.law (world₃ Γ).env.answer) (call (.inl (.inl b))) s
      fun o s' => True ∧ Runs.Keeps s.1 s'.1 ∧ s'.1 (.inl b) = some o :=
    sat_under.2 fun r hr => by
      obtain ⟨hr, e⟩ := mem_lawWith_sample.1 hr
      exact ⟨trivial, (ro_keeps hr).1, (ro_keeps hr).2.1⟩
  refine sat_forge (Γ := Γ) (tab := fun z : Outer Γ test False _ => z.2.1) (I := fun z => z.1 = z₁.1)
    (fun b s i => sat_under.2 (sat_map.2 ((look b s.2).mono fun _ _ c => ⟨i, c.2⟩))) rfl fun c z₂ e zero => sat_pure.2 ?_
  rw [e, forged, onOracles]
  erw [via_accepts']
  refine (sat_accepts (Γ := Γ) (tab := fun s : (world₃ Γ).env.σ × Table Γ => s.1) (I := fun _ => True) (fun b s _ => look b s) trivial ?_ zero).bind
    fun _ _ ok => sat_pure.2 ⟨ok, cert, numbered_le log, fun i run q ⟨_, _, m⟩ => ((log _ _ _ _ _ m).1 q rfl).elim⟩
  rw [Public.pk, PK.of, t]
  funext i; simp [high_form, modpm]

end Glaze.Game.Generated

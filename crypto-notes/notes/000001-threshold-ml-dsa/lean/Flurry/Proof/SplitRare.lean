import Flurry.Proof.SplitRisk
import Flurry.Proof.SplitSum
import Common.Dist
import Common.Prog
import Common.Tools.Mean
import Common.Oracle
import Common.MLDSA
import Common.Basic
import Common.Laws
/-! # Split: equal own keys, a repeated digest beside an apart log, and a repeated invitation are rare -/
noncomputable section
open Common
namespace Flurry.Cut
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q Z σ α β : Type} {R : Q → Type} {V : Z → Type}

/-- A value of the state that each marked call raises by d at most, in the mean, while a count runs down. -/
theorem worth_risk {h : Kernel R σ} {fin : α → σ → ℝ≥0∞} (I : ℕ → σ → Prop) (Φ : σ → ℝ≥0∞) (o : Q → Bool) (d : ℝ≥0∞)
    (last : ∀ a n s, I n s → fin a s ≤ Φ s)
    (step : ∀ x n s, (o x).toNat ≤ n → I n s → (∀ r ∈ (h x s).support, I (n - (o x).toNat) r.2) ∧
      mean (h x s) (fun r => Φ r.2) ≤ Φ s + (o x).toNat * d) (p : Prog Q R α) :
    ∀ n s, p.Calls o n → I n s → worth h fin p s ≤ Φ s + n * d := by
  induction p with
  | ret a => intro n s _ i; rw [worth_ret]; exact (last a n s i).trans le_self_add
  | draw q k ih => intro n s hn i; rw [worth_draw]; exact mean_le q fun b _ => ih b n s (hn b) i
  | ask x k ih =>
    intro n s hn i
    obtain ⟨h1, h2⟩ := step x n s hn.1 i
    rw [worth_ask]
    refine (mean_mono _ fun r hr => ih r.1 _ r.2 (hn.2 r.1) (h1 r hr)).trans ?_
    rw [mean_add, mean_const]
    refine (add_le_add h2 le_rfl).trans (le_of_eq ?_)
    rw [add_assoc, ← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hn.1]

/-! ## Invitations -/
theorem tail_leaves {P : β → Prop} {q : Act σ R α} {f : α → Act σ R β}
    (h : ∀ a, ALeaves (fun _ => True) (f a) fun r _ => ∀ v ∈ r, P v) :
    ALeaves (fun _ => True) (q >>= f) fun r _ => ∀ v ∈ r, P v :=
  (ALeaves.any q).bind h fun _ _ _ h => by cases h
theorem pure_leaves {P : β → Prop} {a : β} (h : P a) :
    ALeaves (σ := σ) (R := R) (fun _ => True) (pure a) fun r _ => ∀ v ∈ r, P v := .pure _ fun _ _ => by rintro _ ⟨⟩; exact h
def entering : Call G → Bool | .enter .. => true | _ => false
/-- Enter adds its invitation, and no other step changes the list. -/
theorem inner_invited (c : Code G σ R) (rho A m) (x : Call G) : ALeaves (fun _ => True) (inner c rho A m x) fun r _ =>
    ∀ v ∈ r, v.2.invited.length ≤ m.invited.length + (entering x).toNat ∧ (entering x = false → v.2.invited = m.invited) := by
  cases x with
  | g x => rw [inner_h]; exact tail_leaves fun _ => pure_leaves ⟨le_rfl, fun _ => rfl⟩
  | h y => rw [inner_f]; exact tail_leaves fun _ => pure_leaves ⟨le_rfl, fun _ => rfl⟩
  | finish κ sp sum =>
    refine tail_leaves fun k => ?_
    cases k.done with
    | none => exact tail_leaves fun _ => tail_leaves fun _ => tail_leaves fun _ => pure_leaves ⟨le_rfl, fun _ => rfl⟩
    | some d => exact pure_leaves ⟨le_rfl, fun _ => rfl⟩
  | enter grp i r ds sum v =>
    exact tail_leaves fun _ => tail_leaves fun _ => tail_leaves fun _ => pure_leaves ⟨le_rfl, fun h => by cases h⟩
  | _ => unfold inner; repeat first | exact pure_leaves ⟨le_rfl, fun _ => rfl⟩ | refine tail_leaves fun _ => ?_
theorem refused_invited (m : Mem G) (x : Call G) : (m.refused x).invited = m.invited := by
  cases x <;> simp only [Mem.refused]
  split_ifs <;> rfl
/-- The act gives a value in B with probability δ at most. -/
def Seldom (g : (z : Z) → V z) (δ : ℝ≥0∞) (q : Act σ V α) (B : α → Prop) : Prop :=
  ∀ s, mean (Common.fixed g (q.run s)) (fun r => ind (∃ v ∈ r.1, B v)) ≤ δ
theorem Seldom.tail {g : (z : Z) → V z} {δ} {q : Act σ V α} {f : α → Act σ V β} {B : β → Prop}
    (h : ∀ a, Seldom g δ (f a) B) : Seldom g δ (q >>= f) B := fun s => by
  rw [act_run_bind, fx_bind, mean_bind]
  refine mean_le _ ?_
  rintro ⟨_ | a, s'⟩ _
  · simp [ind]
  · exact h a s'
theorem Seldom.back {g : (z : Z) → V z} {δ} {q : Act σ V α} {e : α → β} {B : β → Prop}
    (h : Seldom g δ q fun a => B (e a)) : Seldom g δ (q >>= fun a => pure (e a)) B := fun s => by
  rw [← map_eq_pure_bind, act_run_map, fx_map, mean_map]
  refine le_trans (mean_mono _ fun r _ => ind_mono ?_) (h s)
  rcases r with ⟨_ | a, s'⟩ <;> simp
theorem card_dig : (2 : ℝ≥0∞) ^ 384 ≤ Fintype.card Dig := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (256 : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
  exact pow_le_pow_right₀ one_le_two (by norm_num)
variable (g : (z : Bytes ⊕ Own G) → Plain G z) (p : Party G → Party G → PairKey) (M : ℕ) (rho : Rho) (A : Mat)
theorem enter_seldom (m : Mem G) (hn : m.invited.Nodup) (hM : m.invited.length ≤ M) (grp i r ds sum v) :
    Seldom g (M / 2 ^ 384) (inner (logged A) rho A m (.enter grp i r ds sum v)) fun v => ¬ v.2.invited.Nodup := by
  refine .tail fun _ => .tail fun w => .back (.tail fun _ => .tail fun _ s => ?_)
  rw [up_run, fx_map, fx_sample, mean_map]
  refine le_trans (mean_mono _ fun nu _ => ind_mono ?_)
    (mean_listed card_dig m.invited (fun d a => a = d) (fun _ _ _ a b => a.trans b.symm) hM)
  rintro ⟨_, ⟨⟩, h⟩
  exact ⟨nu, not_not.1 fun e => h (List.nodup_cons.2 ⟨e, hn⟩), rfl⟩

/-! ## The run -/
/-- With n draws to come, the lists stay within M. -/
def Fits (n : ℕ) (s : Mem G × Mid G) : Prop := Sane p s.2 ∧ s.2.fresh.length + n ≤ M ∧ s.1.invited.length + n ≤ M
def gone (s : Mem G × Mid G) : ℝ≥0∞ := ind (Twice s.2) + ind (¬ s.1.invited.Nodup)
theorem step_risk (x : Call G) (n : ℕ) (s : Mem G × Mid G) (hx : x.isDraw.toNat ≤ n) (hs : Fits p M n s) :
    (∀ r ∈ (atFixed g (logged A) rho A x s).support, Fits p M (n - x.isDraw.toNat) r.2) ∧
    mean (atFixed g (logged A) rho A x s) (fun r => gone r.2) ≤ gone s + x.isDraw.toNat * (M / 2 ^ 384) := by
  obtain ⟨m, K⟩ := s; obtain ⟨h1, h2, h3⟩ := hs
  dsimp only at h1 h2 h3
  have split : Costs.step (G := G) ⟨0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0⟩ x + (entering x).toNat = x.isDraw.toNat := by
    cases x <;> simp [Costs.step, entering, Call.isDraw]
  obtain ⟨k1, k2⟩ := (graded_risk g p M).inner (risk_parts A m) rho A x K h1 (by omega)
  have k3 := (inner_invited (logged A) rho A m x).fixed g K trivial
  simp only [atFixed, step_run, fx_map, mean_map, gone]
  refine ⟨fun r hr => ?_, ?_⟩
  · obtain ⟨r, hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    refine ⟨(k1 r hr').1, by have := (k1 r hr').2; dsimp only; omega, ?_⟩
    have := k3 r hr'
    clear hr hr'
    rcases r with ⟨_ | v, K'⟩
    · simp only [Option.elim, refused_invited]; omega
    · have := (this v rfl).1; simp only [Option.elim]; omega
  · rw [mean_add, ← split, Nat.cast_add, add_mul, add_add_add_comm]
    refine add_le_add k2 ?_
    by_cases hn : m.invited.Nodup
    swap
    · exact (mean_le _ fun _ _ => ind_le_one _).trans (le_trans (by simp [ind, hn]) le_self_add)
    cases he : entering x with
    | false =>
      refine le_trans (mean_le _ fun r hr => ?_) le_self_add
      have := k3 r hr
      rcases r with ⟨_ | v, K'⟩
      · simp only [Option.elim, refused_invited, le_refl]
      · simp only [Option.elim, (this v rfl).2 he, le_refl]
    | true =>
      cases x with
      | enter grp i r ds sum v =>
        refine le_trans (mean_mono _ fun r _ => ind_mono ?_)
          ((enter_seldom g M rho A m hn (by omega) grp i r ds sum v K).trans (by simp))
        rcases r with ⟨_ | v, K'⟩
        · simp only [Option.elim, refused_invited]; exact fun h => (h hn).elim
        · exact fun h => ⟨v, rfl, h⟩
      | _ => cases he
/-- What a run may be beside a clash and the sharp event. -/
def Rest (m : Mem G) (K : Mid G) : Prop := ¬ K.Apart ∨ Twice K ∨ ¬ m.invited.Nodup ∨ K.dead
theorem rest_le (𝒜 : Attacker G) {qS qD v : ℕ} (h : Sends 𝒜 qS qD v) :
    keyedGame (fun _ _ _ m K => Rest m K) 𝒜 ≤ (qD : ℝ≥0∞) ^ 2 / 2 ^ 384 + (G.N : ℝ≥0∞) ^ 2 / 2 ^ 256 := by
  refine le_trans (chance_le (p' := pure False) 0 _ fun g => ?_) (by rw [zero_mul, zero_add])
  rw [zero_mul, zero_add, mean_game]
  refine mean_le _ fun A _ => ?_
  rw [mean_map', add_comm]
  refine le_trans (mean_mono _ (g' := fun p => ind (¬ ∀ i ∉ G.C, ∀ j ∉ G.C, p i i = p j j → i = j) +
    (qD : ℝ≥0∞) ^ 2 / 2 ^ 384) fun p _ => mean_le _ fun rho _ => ?_) ?_
  swap
  · rw [mean_add, mean_const]; exact add_le_add (keys_apart_le G) le_rfl
  refine (worth_risk (Fits p qD) (fun s => ind (¬ ∀ i ∉ G.C, ∀ j ∉ G.C, p i i = p j j → i = j) + gone s) Call.isDraw
    (qD / 2 ^ 384) (fun f n s hs => ?_) (fun x n s hx hs => ?_) _ qD _ (h rho A).2.1
    ⟨⟨fun _ h => (List.not_mem_nil h).elim, rfl, id⟩, by simp [Mid.empty, Kept.empty], by simp [Mem.empty]⟩).trans (le_of_eq ?_)
  · refine mean_le _ fun r hr => ?_
    obtain ⟨hq, ok, x, e⟩ := fx_leaves g (reading_frame (I := Quiet s.2) (c := logged A) (fun _ _ _ h => h.note _) A _ rho f
      s.2 (.refl _)) r hr
    rw [e]
    refine le_trans (ind_mono fun hr => ?_) ((ind_or_le _ _).trans (add_le_add le_rfl (ind_or_le _ _)))
    rcases hr with hr | hr | hr | hr
    · exact .inl (by rwa [Mid.Apart, (hq.sane hs.1).pair] at hr)
    · exact .inr (.inl (hq.twice hr))
    · exact .inr (.inr hr)
    · exact ((hq.sane hs.1).live hr).elim
  · obtain ⟨k1, k2⟩ := step_risk g p qD rho A x n s hx hs
    exact ⟨k1, by rw [mean_add, mean_const, add_assoc]; exact add_le_add le_rfl k2⟩
  · simp [gone, Twice, ind, Mid.empty, Kept.empty, Mem.empty, pow_two, mul_div_assoc]
end Flurry.Cut

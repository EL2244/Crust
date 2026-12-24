import Freshet.Proof.Views.Plain
import Freshet.Proof.Views.Target
/-! # Two locks: the moves that do not touch the target's votes

Instances of `obl_plain`: calls of `H` and `G`, the keys and tables of other keys, tables of parties, and the dealing of
polynomials. -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

theorem AgreeK.refl (κ : ℕ) (s : State St) : AgreeK κ s s :=
  ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- Every vote stands on its party's table and on its view's polynomials. -/
def VotesStand (s : State St) : Prop := ∀ i v, Voted s i v → s.tabs i (v / St.L) ≠ none ∧ s.locks v ≠ none

theorem step1Pre_eq (a : Rho × Mat) (κ : ℕ) (b : Pair) (x : Move St) (s : State St)
    (hx : ∀ i v M, x ≠ .notarize i v M) (hk : ∀ r o, x ≠ .key κ r o) : step1Pre St a κ b x s = step St a x s := by
  have he : ∀ r, extra a x r = pure () := by
    intro r; cases x with
    | notarize i v M => exact absurd rfl (hx i v M)
    | _ => rfl
  have hs : stepPre St a κ b x s = step St a x s := by
    cases x with
    | key κ' r o =>
      simp only [stepPre]; rw [if_neg]; rintro rfl; exact hk r o rfl
    | _ => rfl
  simp only [step1Pre, he, hs, LawfulMonad.pure_bind, bind_pure]

theorem lawWith_leaves_step {P : State St → Prop} {a : Rho × Mat} {x : Move St} {s : State St}
    (h : Leaves (fun r => P r.2) (step St a x s)) (T : PTab St) :
    ∀ r ∈ (lawWith (ro Point.law) (step St a x s) T).support, P r.1.2 := fun r hr => lawWith_leaves h T r hr

theorem agree_hash (κ : ℕ) (a : Rho × Mat) (y : Bytes) (s : State St) :
    Leaves (fun r => AgreeK κ s r.2) (step St a (.hash y) s) := leaves_map _ fun _ => AgreeK.refl κ s
theorem agree_oracle (κ : ℕ) (a : Rho × Mat) (z : GIn St) (s : State St) :
    Leaves (fun r => AgreeK κ s r.2) (step St a (.oracle z) s) := leaves_map _ fun _ => AgreeK.refl κ s

theorem agree_key (κ κ' : ℕ) (hk : κ' ≠ κ) (a : Rho × Mat) (r : ZMod 512) (o : Vec 6 Fq) (s : State St) :
    Leaves (fun r => AgreeK κ s r.2) (step St a (.key κ' r o) s) := by
  simp only [step]
  split_ifs
  · refine leaves_bind_all _ fun sh => leaves_bind_all _ fun co => leaves_pure ?_
    exact ⟨by simp [update_of_ne (Ne.symm hk)], rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ _ => rfl⟩
  · exact leaves_pure (AgreeK.refl κ s)

theorem agree_table (κ κ' : ℕ) (hk : κ' ≠ κ) (a : Rho × Mat) (g : Fin St.L → ZMod 512) (s : State St) :
    Leaves (fun r => AgreeK κ s r.2) (step St a (.table κ' g) s) := by
  simp only [step]
  split_ifs
  · refine leaves_bind_all _ fun ys => leaves_bind_all _ fun co => leaves_pure ?_
    exact ⟨rfl, by simp [update_of_ne (Ne.symm hk)], fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ _ => rfl⟩
  · exact leaves_pure (AgreeK.refl κ s)

theorem agree_entry (κ : ℕ) (a : Rho × Mat) (i : Fin St.N) (κ' : ℕ) (e : Bytes)
    (ent : ℕ → Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))) (s : State St) (hV : VotesStand s) :
    Leaves (fun r => AgreeK κ s r.2) (step St a (.entry i κ' e ent) s) := by
  simp only [step]
  split_ifs with hc
  · refine leaves_bind_all _ fun tab => leaves_pure ?_
    refine ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun j v hv hvt => ?_, fun _ _ _ => rfl⟩
    by_cases hj : j = i
    · subst hj
      by_cases hk : κ' = κ
      · subst hk; exact absurd hc.2.2.1 (hv ▸ (hV j v hvt).1)
      · simp [update_of_ne (Ne.symm hk)]
    · simp [update_of_ne hj]
  · exact leaves_pure (AgreeK.refl κ s)

theorem agree_deal (κ : ℕ) (a : Rho × Mat) (v : ℕ) (ψ : Fin 4 → Fin (St.N - St.f) → Fin (St.f + 1) → St.F) (s : State St)
    (hV : VotesStand s) : Leaves (fun r => AgreeK κ s r.2) (step St a (.deal v ψ) s) := by
  simp only [step]
  split_ifs with hc
  · refine leaves_bind_all _ fun φ => leaves_pure ?_
    refine ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun w hw ⟨j, hvt⟩ => ?_⟩
    by_cases e : w = v
    · subst e; exact absurd hc (hV j w hvt).2
    · simp [update_of_ne e]
  · exact leaves_pure (AgreeK.refl κ s)

theorem targetPending_pad {κ : ℕ} {s : State St} {T : PTab St} {z : GIn St} (h : TargetPending St κ s T z) :
    ∃ dig i e, z = .pad dig i e := by
  obtain ⟨i, v, M, -, -, -, -, hp⟩ := h
  simp only [padPoint] at hp
  split at hp
  · obtain ⟨dig, -, rfl⟩ := Option.map_eq_some_iff.1 hp; exact ⟨dig, _, _, rfl⟩
  · cases hp

theorem protCall_g_nonpad {κ : ℕ} {s : State St} {T : PTab St} {w : GIn St} (hw : ∀ dig i e, w ≠ .pad dig i e) :
    protCall {z | TargetPending St κ s T z} (.g w) = false := by
  simp only [protCall, decide_eq_false_iff_not]
  rintro ⟨w', e, hw'⟩
  cases e
  obtain ⟨dig, i, e, rfl⟩ := targetPending_pad hw'
  exact hw dig i e rfl

theorem noflag_of_calls {κ : ℕ} {s : State St} {T : PTab St} {β : Type} {p : O St β}
    (hp : p.Calls (protCall {z | TargetPending St κ s T z}) 0) (bs : (r : β × PTab St × Prop) → Prop) :
    ∀ r ∈ (lawWith (hostR {z | TargetPending St κ s T z}) p (T, False)).support, r.2.2 → bs r := fun r hr h =>
  absurd ((hostR_noflag _ p hp T False r hr).1 h) id

theorem calls_call_bind {Q β : Type} {R : Q → Type} {o : Q → Bool} {x : Q} (h : o x = false) {f : R x → Prog Q R β}
    {m : ℕ} (hf : ∀ r, (f r).Calls o m) : (call x >>= f).Calls o m := by
  simpa using Prog.Calls.bind (Prog.Calls.call_zero h 0) hf

variable (a : Rho × Mat) (κ : ℕ) (b : Pair)

theorem obl_key_other (κ' : ℕ) (hk : κ' ≠ κ) (r : ZMod 512) (o : Vec 6 Fq) (j : J1 St) (hb : ¬ j.2.2)
    (hS : Settled a κ j.1 j.2.1) (F : (Move.key (St := St) κ' r o).Reply × RAll St → ℝ≥0∞) :
    mean (hostPre St a κ b (.key κ' r o) j) (fun r' => ind (¬ r'.2.2.2) * F (r'.1, absR St a κ b r'.2)) ≤
      mean (hostC St a κ (.key κ' r o) (absR St a κ b j)) F := by
  refine obl_plain a κ b _ j hb hS ?_ (step_erase a κ (.key κ' r o) hk _)
    (step1Pre_eq a κ b _ _ (fun _ _ _ => by simp) (fun _ _ => by simp [hk])) (lawWith_leaves_step (agree_key κ κ' hk a r o j.1) j.2.1)
    (noflag_of_calls ?_ _) F
  · simp only [redStep, ne_eq, hk, not_false_eq_true, if_true]
  · simp only [step]; split_ifs
    · exact Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _

theorem obl_table_other (κ' : ℕ) (hk : κ' ≠ κ) (g : Fin St.L → ZMod 512) (j : J1 St) (hb : ¬ j.2.2)
    (hS : Settled a κ j.1 j.2.1) (F : (Move.table (St := St) κ' g).Reply × RAll St → ℝ≥0∞) :
    mean (hostPre St a κ b (.table κ' g) j) (fun r' => ind (¬ r'.2.2.2) * F (r'.1, absR St a κ b r'.2)) ≤
      mean (hostC St a κ (.table κ' g) (absR St a κ b j)) F := by
  refine obl_plain a κ b _ j hb hS ?_ (step_erase a κ (.table κ' g) hk _)
    (step1Pre_eq a κ b _ _ (fun _ _ _ => by simp) (fun _ _ => by simp)) (lawWith_leaves_step (agree_table κ κ' hk a g j.1) j.2.1)
    (noflag_of_calls ?_ _) F
  · simp only [redStep, ne_eq, hk, not_false_eq_true, if_true]
  · simp only [step]; split_ifs
    · exact Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _

theorem obl_entry (i : Fin St.N) (κ' : ℕ) (e : Bytes) (ent : ℕ → Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))) (j : J1 St)
    (hb : ¬ j.2.2) (hS : Settled a κ j.1 j.2.1) (hV : VotesStand j.1)
    (F : (Move.entry (St := St) i κ' e ent).Reply × RAll St → ℝ≥0∞) :
    mean (hostPre St a κ b (.entry i κ' e ent) j) (fun r' => ind (¬ r'.2.2.2) * F (r'.1, absR St a κ b r'.2)) ≤
      mean (hostC St a κ (.entry i κ' e ent) (absR St a κ b j)) F := by
  refine obl_plain a κ b _ j hb hS rfl (step_erase a κ (.entry i κ' e ent) trivial _)
    (step1Pre_eq a κ b _ _ (fun _ _ _ => by simp) (fun _ _ => by simp))
    (lawWith_leaves_step (agree_entry κ a i κ' e ent j.1 hV) j.2.1) (noflag_of_calls ?_ _) F
  simp only [step]; split_ifs
  · exact calls_call_bind (protCall_g_nonpad fun _ _ _ => by simp) fun _ => Prog.Calls.pure _ _
  · exact Prog.Calls.pure _ _

theorem obl_deal (v : ℕ) (ψ : Fin 4 → Fin (St.N - St.f) → Fin (St.f + 1) → St.F) (j : J1 St) (hb : ¬ j.2.2)
    (hS : Settled a κ j.1 j.2.1) (hV : VotesStand j.1) (F : (Move.deal (St := St) v ψ).Reply × RAll St → ℝ≥0∞) :
    mean (hostPre St a κ b (.deal v ψ) j) (fun r' => ind (¬ r'.2.2.2) * F (r'.1, absR St a κ b r'.2)) ≤
      mean (hostC St a κ (.deal v ψ) (absR St a κ b j)) F := by
  refine obl_plain a κ b _ j hb hS rfl (step_erase a κ (.deal v ψ) trivial _)
    (step1Pre_eq a κ b _ _ (fun _ _ _ => by simp) (fun _ _ => by simp))
    (lawWith_leaves_step (agree_deal κ a v ψ j.1 hV) j.2.1) (noflag_of_calls ?_ _) F
  simp only [step]; split_ifs
  · exact Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _
  · exact Prog.Calls.pure _ _

theorem obl_hash (y : Bytes) (j : J1 St) (hb : ¬ j.2.2) (hS : Settled a κ j.1 j.2.1)
    (F : (Move.hash (St := St) y).Reply × RAll St → ℝ≥0∞) :
    mean (hostPre St a κ b (.hash y) j) (fun r' => ind (¬ r'.2.2.2) * F (r'.1, absR St a κ b r'.2)) ≤
      mean (hostC St a κ (.hash y) (absR St a κ b j)) F :=
  obl_plain a κ b _ j hb hS rfl (step_erase a κ (.hash y) trivial _)
    (step1Pre_eq a κ b _ _ (fun _ _ _ => by simp) (fun _ _ => by simp))
    (lawWith_leaves_step (agree_hash κ a y j.1) j.2.1)
    (noflag_of_calls (Prog.Calls.map (Prog.Calls.call_zero (by simp [protCall]) 0)) _) F

theorem obl_oracle (z : GIn St) (j : J1 St) (hb : ¬ j.2.2) (hS : Settled a κ j.1 j.2.1)
    (F : (Move.oracle (St := St) z).Reply × RAll St → ℝ≥0∞) :
    mean (hostPre St a κ b (.oracle z) j) (fun r' => ind (¬ r'.2.2.2) * F (r'.1, absR St a κ b r'.2)) ≤
      mean (hostC St a κ (.oracle z) (absR St a κ b j)) F := by
  refine obl_plain a κ b _ j hb hS rfl (step_erase a κ (.oracle z) trivial _)
    (step1Pre_eq a κ b _ _ (fun _ _ _ => by simp) (fun _ _ => by simp))
    (lawWith_leaves_step (agree_oracle κ a z j.1) j.2.1) (fun r hr hfl => ?_) F
  have hr' : r ∈ (lawWith (hostR {z | TargetPending St κ j.1 j.2.1 z})
      ((·, j.1) <$> (call (Point.g z) : O St z.Ans)) (j.2.1, False)).support := hr
  rw [lawWith_map, PMF.mem_support_map_iff] at hr'
  obtain ⟨y, hy, rfl⟩ := hr'
  rw [lawWith_call, hostR, PMF.mem_support_map_iff] at hy
  obtain ⟨y', -, rfl⟩ := hy
  simp only [false_or] at hfl
  obtain ⟨w, e, hw⟩ := hfl
  cases e
  obtain ⟨i, v, M, -, hi, h3, ho, hp⟩ := hw
  exact ⟨i, v, M, hi, h3, ho, hp⟩
end Freshet.Views

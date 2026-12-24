import RobustTools.Statement.BatchFamily
import Common.Tools.StatDistBind
/-! Environments side by side: one at a time. -/
noncomputable section
namespace RobustTools.Proof
open Finset Function Classical Common
open SeedEngine (Setting)
open SeedEngine.Setting
open scoped ENNReal

namespace Apart
variable {K α : Type} {Q : K → Type} {R : ∀ k, Q k → Type}
abbrev All (Q : K → Type) (R : ∀ k, Q k → Type) := Prog (Σ k, Q k) fun x => R x.1 x.2

/-- The answers of environments side by side. -/
def ans (W : ∀ k, Env (Q k) (R k)) (x : Σ j, Q j) (s : ∀ j, Option (W j).σ) : PMF (R x.1 x.2 × ∀ j, Option (W j).σ) :=
  ((s x.1).elim (W x.1).start .pure).bind fun t => ((W x.1).answer x.2 t).map fun r => (r.1, update s x.1 (some r.2))
/-- The caller answers the calls of all environments but one. -/
def others (W : ∀ k, Env (Q k) (R k)) (k : K) :
    (x : Σ j, Q j) → (∀ j, Option (W j).σ) → Prog (Q k) (R k) (R x.1 x.2 × ∀ j, Option (W j).σ)
  | ⟨j, c⟩, s => if h : j = k then (by subst h; exact (·, s) <$> call c) else sample (ans W ⟨j, c⟩ s)
theorem others_self (W : ∀ k, Env (Q k) (R k)) (k : K) (c : Q k) (s) : others W k ⟨k, c⟩ s = (·, s) <$> call c := by
  simp only [others, dif_pos]
theorem others_ne (W : ∀ k, Env (Q k) (R k)) {j k : K} (h : j ≠ k) (c : Q j) (s) :
    others W k ⟨j, c⟩ s = sample (ans W ⟨j, c⟩ s) := by simp only [others, dif_neg h]

theorem run_one (W : ∀ k, Env (Q k) (R k)) (k : K) (A : All Q R α) (φ : α → ℝ≥0∞) (s s' : ∀ j, Option (W j).σ) (e : ∀ j ≠ k, s j = s' j) :
    mean (lawWith (ans W) A s) (fun r => φ r.1) =
      mean ((s k).elim (W k).start .pure) fun t => mean (lawWith (W k).answer (A.serve (others W k) s') t) fun r => φ r.1.1 := by
  induction A using Prog.induction_do generalizing s s' with
  | hp a => simp only [serve_pure, mean_lawWith_pure, mean_const]
  | hs β l f ih =>
    simp only [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq]
    rw [mean_comm]
    exact mean_congr _ fun b _ => ih b s s' e
  | hc x f ih =>
    obtain ⟨j, c⟩ := x
    simp only [serve_seq, serve_call, mean_lawWith_call_seq]
    by_cases h : j = k
    · subst h
      simp only [others_self, bind_map_left, mean_lawWith_call_seq, ans, mean_bind, mean_map]
      refine mean_congr _ fun t _ => mean_congr _ fun r _ => ?_
      refine (ih r.1 (update s j (some r.2)) s' fun l hl => (update_of_ne hl _ _).trans (e l hl)).trans ?_
      rw [update_self]; exact mean_pure ..
    · simp only [others_ne W h, mean_lawWith_sample_seq]
      rw [mean_comm]
      simp only [ans, mean_bind, mean_map, e j h]
      refine mean_congr _ fun t _ => mean_congr _ fun r _ => ?_
      refine (ih r.1 (update s j (some r.2)) (update s' j (some r.2)) fun l hl => ?_).trans ?_
      · by_cases q : l = j
        · subst q; simp only [update_self]
        · simp only [update_of_ne q, e l hl]
      · rw [update_of_ne (Ne.symm h)]

theorem law_one (W : ∀ k, Env (Q k) (R k)) (k : K) (A : All Q R α) :
    (family W).law A = (W k).law (Prod.fst <$> A.serve (others W k) fun _ => none) := ext_mean fun φ => by
  rw [Env.mean_law, Env.mean_law]
  simp only [mean_lawWith_map]
  exact (mean_pure ..).trans (run_one W k A φ _ _ fun _ _ => rfl)

theorem calls_one (W : ∀ k, Env (Q k) (R k)) (k : K) {o : Q k → Bool} {A : All Q R α} {n : ℕ} (h : A.Calls (markAt k o) n) (s) :
    (A.serve (others W k) s).Calls o n := by
  induction A generalizing n s with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b (h b) s
  | ask x f ih =>
    obtain ⟨j, c⟩ := x
    show (others W k ⟨j, c⟩ s >>= fun r => (f r.1).serve (others W k) r.2).Calls o n
    by_cases q : j = k
    · subst q
      have m : markAt j o ⟨j, c⟩ = o c := by simp [markAt]
      rw [others_self]
      exact ⟨m ▸ h.1, fun a => ih a (m ▸ h.2 a) s⟩
    · have m : markAt k o ⟨j, c⟩ = false := by simp [markAt, q]
      rw [others_ne W q]
      exact fun r => ih r.1 (by simpa [m] using h.2 r.1) r.2

theorem few_one {β : Type} (W : ∀ k, Env (Q k) (R k)) (k : K) {φ : (c : Q k) → R k c → Option β} {A : All Q R α} {n : ℕ} {S : Finset β}
    (h : Few (readOf k φ) n A S) (s) : Few φ n (Prod.fst <$> A.serve (others W k) s) S := by
  induction A generalizing S s with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b) s
  | ask x f ih =>
    obtain ⟨j, c⟩ := x
    show Few φ n (Prod.fst <$> (others W k ⟨j, c⟩ s >>= fun r => (f r.1).serve (others W k) r.2)) S
    by_cases q : j = k
    · subst q
      rw [others_self]
      exact fun a => ih a (by simpa [readOf] using h a) s
    · rw [others_ne W q]
      exact fun r => ih r.1 (by simpa [readOf, q] using h r.1) r.2

/-- One of two environments, on a common type of states. -/
def either {Q : Type} {R : Q → Type} (b : Prop) (V W : Env Q R) : Env Q R where
  σ := V.σ ⊕ W.σ
  start := if b then W.start.map .inr else V.start.map .inl
  answer x
    | .inl s => (V.answer x s).map fun r => (r.1, .inl r.2)
    | .inr s => (W.answer x s).map fun r => (r.1, .inr r.2)

theorem law_map {Q : Type} {R : Q → Type} {V W : Env Q R} (f : V.σ → W.σ) (e : W.start = V.start.map f)
    (k : ∀ x s, W.answer x (f s) = (V.answer x s).map fun r => (r.1, f r.2)) (A : Prog Q R α) : W.law A = V.law A := ext_mean fun φ => by
  rw [Env.mean_law, Env.mean_law, e, mean_map]
  refine mean_congr _ fun s _ => ?_
  rw [← lawWith_abs f (fun x s => (k x s).symm) A s, mean_map]

theorem family_map {V W : ∀ k, Env (Q k) (R k)} (f : ∀ k, (V k).σ → (W k).σ) (e : ∀ k, (W k).start = (V k).start.map (f k))
    (a : ∀ k x s, (W k).answer x (f k s) = ((V k).answer x s).map fun r => (r.1, f k r.2)) (A : All Q R α) : (family W).law A = (family V).law A :=
  have key (j) (c : Q j) (s : ∀ k, Option (V k).σ) : ans W ⟨j, c⟩ (fun k => (s k).map (f k)) =
      (ans V ⟨j, c⟩ s).map fun r => (r.1, fun k => (r.2 k).map (f k)) := by
    have st : ((s j).map (f j)).elim (W j).start .pure = ((s j).elim (V j).start .pure).map (f j) := by
      cases s j
      exacts [e j, (PMF.pure_map _ _).symm]
    refine ext_mean fun ψ => ?_
    simp only [ans, st, a, mean_bind, mean_map]
    refine mean_congr _ fun t _ => mean_congr _ fun r _ => congrArg ψ (Prod.ext rfl (funext fun l => ?_))
    exact (apply_update (fun k => Option.map (f k)) s j (some r.2) l).symm
  law_map (V := family V) (W := family W) (fun (s : ∀ k, Option (V k).σ) k => (s k).map (f k))
    (PMF.pure_map (fun (s : ∀ k, Option (V k).σ) k => (s k).map (f k)) fun _ => none).symm (fun x s => key x.1 x.2 s) A

variable (V W : ∀ k, Env (Q k) (R k))
theorem family_left (A : All Q R α) : (family fun k => either False (V k) (W k)).law A = (family V).law A :=
  family_map (W := fun k => either False (V k) (W k)) (fun _ => .inl) (fun _ => if_neg id) (fun _ _ _ => rfl) A
theorem family_right (A : All Q R α) : (family fun k => either True (V k) (W k)).law A = (family W).law A :=
  family_map (W := fun k => either True (V k) (W k)) (fun _ => .inr) (fun _ => if_pos trivial) (fun _ _ _ => rfl) A

theorem apart [Fintype K] (A : All Q R α) (ε : K → ℝ)
    (h : ∀ k (U : ∀ k, Env (Q k) (R k)), statDist ((V k).law (Prod.fst <$> A.serve (others U k) fun _ => none))
      ((W k).law (Prod.fst <$> A.serve (others U k) fun _ => none)) ≤ ε k) :
    statDist ((family V).law A) ((family W).law A) ≤ ∑ k, ε k := by
  have step (S : Finset K) : statDist ((family V).law A) ((family fun k => either (k ∈ S) (V k) (W k)).law A) ≤ ∑ k ∈ S, ε k := by
    induction S using Finset.induction_on with
    | empty => simp only [notMem_empty, family_left, statDist_self, sum_empty, le_refl]
    | insert k S hk ih =>
      rw [sum_insert hk, add_comm]
      refine (statDist_triangle _ _ _).trans (add_le_add ih ?_)
      have same : others (fun j => either (j ∈ insert k S) (V j) (W j)) k = others (fun j => either (j ∈ S) (V j) (W j)) k := by
        funext ⟨j, c⟩ s
        by_cases q : j = k
        · subst q; exact (others_self _ _ c s).trans (others_self (fun l => either (l ∈ S) (V l) (W l)) _ c s).symm
        · refine (others_ne _ q c s).trans (Eq.trans (congrArg sample ?_) (others_ne (fun l => either (l ∈ S) (V l) (W l)) q c s).symm)
          have e : (either (j ∈ insert k S) (V j) (W j)).start = (either (j ∈ S) (V j) (W j)).start := by
            simp only [either, mem_insert, q, false_or]
            congr
          exact congrArg (fun p => PMF.bind (Option.elim (s j) p .pure) _) e
      rw [law_one _ k, law_one _ k, same, law_map (V := V k) (W := either (k ∈ S) (V k) (W k)) .inl (if_neg hk) (fun _ _ => rfl),
        law_map (V := W k) (W := either (k ∈ insert k S) (V k) (W k)) .inr (if_pos (mem_insert_self ..)) fun _ _ => rfl]
      exact h k _
  simpa only [mem_univ, family_right] using step univ
end Apart

theorem batchWorlds : BatchWorlds := fun G _ E X M α A => by
  refine ⟨ext_mean fun φ => ?_, (Env.law_serve ..).symm⟩
  simp only [Extra.realWorld, Extra.real, Env.mean_law, mean_bind, mean_map, mean_lawWith_map, mean_lawWith_serve]

theorem bound_of {G : Setting} [G.Chosen] {E : Extra G} {N : Extra.Counts} {α : Type} {A : Prog E.Call (Extra.Call.Ans E) α}
    (calls : ∀ y ∈ N.kinds E, A.Calls y.1 y.2) (few : Few Extra.Call.taken N.names A ∅) : N.Bound A := by
  simp only [Extra.Counts.kinds, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at calls
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₀⟩ := calls
  exact ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₀, few⟩

theorem batchesApart_of (h : Batches) : BatchesApart := by
  intro K _ G _ _ _ E X M link ok α A N hN
  refine Apart.apart (R := fun k => Extra.Call.Ans (E k)) (fun k => (E k).realWorld (X k)) (fun k => (E k).idealWorld (X k) (M k)) A _ fun k U => ?_
  rw [(batchWorlds _ (E k) (X k) (M k) _ _).1, (batchWorlds _ (E k) (X k) (M k) _ _).2]
  obtain ⟨a, b, c, d, e, f⟩ := ok k
  exact h (G k) (E k) a (X k) (M k) b c d e (link k) f α _ (N k)
    (bound_of (fun y hy => (Apart.calls_one U k ((hN k).1 y hy) _).map) (Apart.few_one U k (hN k).2 _))

end RobustTools.Proof

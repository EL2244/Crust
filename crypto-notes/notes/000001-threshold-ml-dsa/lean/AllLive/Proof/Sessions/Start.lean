import AllLive.Proof.Sessions.StartStep
/-! # The proof of Starts -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function
open scoped ENNReal
variable {G : Setting} {seeds : G.Party → Dig} {v : Vals G} {M : Mat} {g : (z : Low G) → z.Ans}

theorem leaves_at_table {Z α : Type} {V : Z → Type} {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) (g : (z : Z) → V z) :
    ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; rw [(PMF.mem_support_pure_iff _ _).1 hb]; exact h
  | draw q k ih => intro b hb; obtain ⟨c, -, hc⟩ := (PMF.mem_support_bind_iff ..).1 hb; exact ih c (h c) b hc
  | ask z k ih => exact ih _ (h _)
/-- With a dealer that never deals, nothing is dealt. -/
theorem answer_undealt (ek : G.Party → G.κ.EK) {d} (hd : ∀ ek, d ek = pure none) (l) (x : Req G) (s : State G) (hs : s.dealt = none) :
    Leaves (fun r : x.Rep × State G => r.2.dealt = none) (answer ek d l x s) := by
  cases x with
  | deal ek' => rw [answer, hd]; split_ifs <;> [exact hs; exact rfl]
  | load i p => rw [answer, hs]; exact hs
  | commit i =>
    rw [answer]; split
    · split_ifs
      · exact leaves_bind' fun _ => leaves_bind' fun _ => hs
      · exact hs
    · exact hs
  | reveal n ctx msg cms sum =>
    rw [answer]; split
    · split_ifs
      · exact leaves_map' _ fun r => by cases r <;> exact hs
      · exact hs
    · exact hs
  | flag n sds => rw [answer]; split <;> [exact leaves_map' _ fun _ => hs; exact hs]
  | respond n want => rw [answer]; split <;> [exact leaves_map' _ fun _ => hs; exact hs]
theorem verdict_le (whole : ∀ i, (v.x i).isSome) (o : Output) {fr : Front G} (tidy : Tidy v M fr) (K : Kept G) :
    fixed (gL v M g) (verdict o (toState seeds v M g fr)) true ≤ fixed g (final mK false o (fixB seeds v M, fr, K)) true := by
  obtain ⟨asked, dealt, loaded, states, bound⟩ := fr
  cases dealt with
  | none => exact (PMF.pure_apply_of_ne _ _ (by simp)).trans_le bot_le
  | some d =>
    obtain ⟨h1, h2, -⟩ := Head.mk.inj (show Head.mk d.1.rho d.1.t1 d.1.t0 = _ from tidy.head d rfl)
    have lost : ¬ (startOf v M).lost := by
      simp only [startOf, decide_eq_true_eq, not_exists]
      exact fun i e => by simpa [e] using whole i
    have e := Tr.onF (v := v) (M := M) (g := g) (accepts call 55 (startOf v M).pk (format o.1 o.2.1) o.2.2) K
    rw [via_accepts'] at e
    refine le_of_eq (congrArg (fun p : PMF Bool => p true) ?_)
    show fixed (gL v M g) (accepts fips 55 ⟨d.1.rho, if d.1.rho = v.rho then M else _, d.1.t1⟩ _ _ >>= _) = _
    rw [if_pos h1, h1, h2, final, fix_map]
    refine (fix_map ..).trans ((congrArg (PMF.map _) (Eq.trans (by simp only [Common.via_call]; rfl) e.symm)).trans ?_)
    rw [PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun y => decide_eq_decide.2 (by simp [fixB, lost, toState]))
theorem run_le (A : Adversary G) : fixed g ((earlyRun A seeds v M).via toLow) true ≤ fixed g (storedRun A seeds v M) true := by
  rw [earlyRun, via_via, fix_via g _ (gL v M g) (fix_route v M g), storedRun]
  refine (fixed_run (gL v M g) (hostWith (dealVals v)) (fun o s => verdict o s.2) _ _).trans_le
    (le_of_le_of_eq ?_ (fixed_run g (reply mK) (final mK false) _ _).symm)
  by_cases whole : ∀ i, (v.x i).isSome
  · refine val_le_rel (fun s t => s = (seeds, toState seeds v M g t.2.1) ∧ t.1 = fixB seeds v M ∧ Tidy v M t.2.1) ?_ ?_ _ _ _
      ⟨rfl, rfl, nofun, fun _ => rfl, nofun, nofun⟩
    · rintro o _ ⟨_, fr, K⟩ ⟨rfl, rfl, tidy⟩; exact verdict_le whole o tidy K
    · rintro x _ ⟨_, fr, K⟩ F F' ⟨rfl, rfl, tidy⟩ h
      rcases x with (y | x) | x
      · exact (avg_pure ..).trans_le ((h _ _ _ ⟨rfl, rfl, tidy⟩).trans_eq (avg_pure ..).symm)
      · rw [reply, fix_map, show fixed g (mK.h _ _ x) = _ from fix_planted seeds v M g x, PMF.pure_map, avg_pure]
        exact (avg_pure ..).trans_le (h _ _ _ ⟨rfl, rfl, tidy⟩)
      · rw [reply, hostWith, fix_map, fix_map, ← matched whole x tidy K, avg_map, avg_map, avg_map]
        exact avg_le_avg fun y hy => h _ _ _ ⟨rfl, rfl, leaves_at_table ((tidy_step x tidy).run K) g y hy⟩
  · refine (Rime.Share.val_dead (fun s => s.2.dealt = none) (fun o s d => ?_) (fun x s d => leaves_at_table ?_ _) _ _ rfl).trans_le bot_le
    · rw [verdict, d]; exact PMF.pure_apply_of_ne _ _ (by simp)
    · rcases x with z | x
      · exact leaves_map' _ fun _ => d
      · refine leaves_then (answer_undealt _ (fun ek => ?_) _ x s.2 d) fun _ h => h
        rw [dealVals, if_neg whole, ite_self]
theorem starts : Starts := fun G A _ _ => by
  dsimp only
  rw [← ENNReal.ofReal_le_ofReal_iff (chance_nonneg _ _), drawn_chance, stored_chance]
  refine avg_le_avg fun seeds _ => avg_le_avg fun v _ => avg_le_avg fun M _ => ?_
  rw [← lazy_low]
  simpa [lazy_pure] using lazy_le (Low.law false) _ (storedRun A seeds v M) (pure false) 1 0 fun g =>
    (run_le A).trans (by rw [one_mul, add_zero]; exact le_self_add)
end AllLive.Proof

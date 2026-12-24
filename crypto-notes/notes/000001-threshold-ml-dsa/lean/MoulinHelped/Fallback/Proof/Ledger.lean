import MoulinHelped.Fallback.Ledger
import MoulinHelped.Fallback.Proof.TrueVerdicts
/-! The log is tied to the kept phases, the failed sets and the verifier. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback
open Classical Finset Shared.Games Moulin.Proof Common Correct Find Common.Hop
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {N : ℕ} {key : KeyInfo}

def Holds (g : Oracles) (N : ℕ) (key : KeyInfo) (failed : ℕ) (M : Memory G) : Prop :=
  M.limit = N ∧ Tied key failed M ∧ ∀ v ∈ M.ended ++ M.short, v.2 ∈ (fixed g (validSignatures v.1)).support
theorem Holds.more {f f' : ℕ} {M : Memory G} (h : Holds g N key f M) (le : f ≤ f') : Holds g N key f' M :=
  ⟨h.1, ⟨h.2.1.1, h.2.1.2.1, h.2.1.2.2.1, h.2.1.2.2.2.1, h.2.1.2.2.2.2.trans le⟩, h.2.2⟩
theorem onePhase_names (t : Task G) (b : BatchSeen G) (i S c p ts m a k) :
    HAlways (fun y => (y.2 0).attempts = ts ∧ (y.2 0).msg = m ∧ (y.2 0).key = b.key ∧ (y.2 0).d.task = b.task.afterCommit) (onePhase t b i S c p ts m a k) :=
  hAlways_ite (hAlways_map _ _ fun _ => ⟨rfl, rfl, rfl, Transcript.after_t _⟩) (hAlways_map _ _ fun _ => ⟨rfl, rfl, rfl, Transcript.after_t _⟩)
theorem phases_tied (t : Task G) (b : BatchSeen G) (ht : b.task.afterCommit = t) (i S c) (n : ℕ) {f : ℕ} : ∀ p signed M m (z : St (later G g)), Holds g N b.key f M →
    Gives (strict G g) (phases t b i S c n p signed M) m z fun y _ _ => Holds g N b.key (f + y.1.1.toList.length) y.2 := by
  induction n with
  | zero => exact fun _ _ _ _ _ h => Gives.pure h
  | succ n ih =>
    intro p signed M m z h
    rw [phases_succ]
    refine Gives.bind (gives_all _ _ _ fun a m₁ z₁ => ?_)
    split
    · refine Gives.bind ((gives_of_always (onePhase_names t b i S c _ _ _ a _) m₁ z₁).mono fun y m₂ z₂ ⟨e1, e2, e3, e4⟩ => ?_)
      obtain ⟨rfl, ⟨h1, h2, h3, h4, h5⟩, h6⟩ := h
      by_cases e : y.1.isSome
      · rw [if_pos e]
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 e
        exact Gives.pure ⟨rfl, ⟨by simpa [spent, entries, List.filter_cons, e] using h1, by simpa [spent, entries, List.filter_cons, e] using h2, h3, by simpa [spent, entries, List.filter_cons, e] using h4,
          by simpa [spent, entries, List.filter_cons, hx] using h5⟩, h6⟩
      rw [if_neg e]
      refine Gives.bind ((Link.oracles_mem _).mono fun s m₃ z₃ hs => ih _ _ _ _ _ ?_)
      split_ifs with k
      all_goals
        refine ⟨rfl, ⟨by simpa [spent, entries, List.filter_cons, kept, e, k, e1, e2, e4, ht] using h1, by simpa [spent, entries, List.filter_cons, kept, e, k, e1, e2, e4, ht] using h2, fun v hv => ?_,
          by simpa [spent, entries, List.filter_cons, e] using h4, by simpa [spent, entries, List.filter_cons, e] using h5⟩, fun v hv => ?_⟩
        · have : v = (y.2, s) ∨ v ∈ M.ended ++ M.short := by simp only [List.mem_append, List.mem_cons] at hv ⊢; tauto
          exact this.elim (fun e => e ▸ e3) (h3 v)
        · have : v = (y.2, s) ∨ v ∈ M.ended ++ M.short := by simp only [List.mem_append, List.mem_cons] at hv ⊢; tauto
          exact this.elim (fun e => e ▸ hs) (h6 v)
    · exact Gives.pure h
theorem batch_tied (S : List (Party G)) (i K n M m) (z : St (later G g)) {f : ℕ} (h : Holds g N key f M) :
    Gives (strict G g) (batch S i key K n M) m z fun y _ _ => Holds g N key (f + y.1.1.toList.length) y.2 := by
  rw [Fallback.batch_eq]
  refine Gives.bind (gives_all _ _ _ fun y m₁ z₁ => ?_)
  rcases y with y | ⟨κ, h', c⟩
  · exact Gives.pure (h.more (Nat.le_add_right ..))
  refine Gives.bind (gives_all _ _ _ fun y' m₂ z₂ => ?_)
  split
  · exact phases_tied _ ⟨_, key, _, _, _⟩ rfl i _ _ n _ _ _ _ _ h
  · exact Gives.pure (h.more (Nat.le_add_right ..))
theorem life_tied (K n : ℕ) : ∀ {f : ℕ} (p : Selector G) M m (z : St (later G g)), Holds g N key f M →
    Gives (strict G g) (lifetime key K n p M) m z fun y _ _ => Holds g N key (f + y.1.2.length) y.2 := by
  induction n with
  | zero => exact fun _ _ _ _ h => Gives.pure h
  | succ n ih =>
    intro f p M m z h
    rw [lifetime]
    refine Gives.bind (gives_all _ _ _ fun a m₁ z₁ => ?_)
    split
    · refine Gives.bind ((batch_tied _ _ _ n M m₁ z₁ h).mono fun ⟨⟨y, s⟩, M'⟩ m₂ z₂ h' => Gives.bind ((ih (f := f + y.toList.length) _ _ m₂ z₂ ?_).mono
        fun r _ _ h => Gives.pure (h.more (le_of_eq (by rw [List.length_append, add_assoc]; cases y <;> rfl)))))
      cases y <;> exact h'
    · exact Gives.pure h
theorem beside_tied (B : Cheaters G) (n : ℕ) : ∀ r ∈ (lawWith (step Task.plan (strict G g)) (beside B n N ()) (.empty, GameState.init.2, false)).support,
    Holds g N r.1.1.1 r.1.1.2.2.1.length r.1.2 := fun r hr => by
  rw [beside, lawWith_map, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  have rule : Gives (strict G g) (do
      let a ← askCorrupt {}; pure (a.key, ← lifetime a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {} { limit := N })) {}
      (.empty, GameState.init.2, false) fun y _ _ => Holds g N y.1 y.2.1.2.length y.2.2 := Gives.bind (gives_all _ _ _ fun a m z => Gives.bind
    ((life_tied (f := 0) _ n {} { limit := N } m z ⟨rfl, ⟨rfl, rfl, nofun, nofun, le_rfl⟩, nofun⟩).mono fun _ _ _ h => Gives.pure (h.more (zero_add _).le)))
  exact Wp.sound B rule B.first y hy
theorem watched_zero {α : Type} (last : α → GameState G → X Bool) (A : Adversary G α) (h : ∀ g, ∀ r ∈ (lawWith (step Task.plan (strict G g)) (A ())
    (.empty, GameState.init.2, false)).support, fixed g (last r.1 (drop r.2)) true = 0) : (watched last).chance A = 0 := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  have l := lazy_le Ora.law ((watched last).play A) (pure false) (pure false) 0 0 fun g => by
    rw [play_strict]; exact ((avg_le_avg (h g · · |>.le)).trans_eq (Shared.Gauss.Tool.Hyb.avg_const _ 0)).trans zero_le
  rw [show lazy Ora.law (pure false : X Bool) (fun _ => none) = PMF.pure false from rfl, PMF.pure_apply, if_neg (show ¬ true = false from nofun)] at l
  rw [chance_eq]
  exact (congrArg ENNReal.toReal (le_antisymm (l.trans_eq (by simp)) zero_le)).trans ENNReal.toReal_zero
theorem logTied : LogTied := fun G B n N => watched_zero _ _ fun g r hr => by
  rw [fixed_pure, PMF.pure_apply, decide_eq_false (not_not.2 (beside_tied B n r hr).2.1), if_neg nofun]
theorem valid_verified {v : ℕ → Phase G} {s} (hs : s ∈ (fixed g (validSignatures v)).support) :
    fixed g ((fun k => decide (k ≠ s)) <$> verified v) = .pure false := by
  let test (A : Mat) (l : Fin 32 → Option Pick) (τ : Fin 32) : X Prop := let pick (τ : ℕ) := if h : τ < 32 then l ⟨τ, h⟩ else none
    match pick τ, (v 0).digits A τ with
    | some p, some wt => KeyOnly.accepts hash 55 ((v 0).key.pk A) (v 0).msg (assemble ((v 0).key.pk A) wt p ((v τ).z pick p))
    | _, _ => pure False
  obtain ⟨l, pk, e⟩ := Link.picks_eq (g := g) (v 0) fun A l => do
    let ok ← each 32 (test A l); pure (((v 0).taken fun τ => if h : τ < 32 then l ⟨τ, h⟩ else none).countP fun τ => ∃ h : τ < 32, ok ⟨τ, h⟩)
  obtain ⟨l', pk', e'⟩ := Link.picks_eq (g := g) (v 0) fun A l => do
    let ok ← each 32 (test A l); pure (((v 0).taken fun τ => if h : τ < 32 then l ⟨τ, h⟩ else none).countP fun τ => ∃ h : τ < 32, ok ⟨τ, h⟩)
  obtain rfl : l' = l := funext fun τ => by simpa using congrFun (pk'.trans pk.symm) τ
  have one (τ : Fin 32) : ∃ ok : Prop, fixed g (test (g (.a (v 0).key.rho)) l' τ) = .pure ok := by
    dsimp only [test]
    split
    exacts [⟨_, accepts_eq ..⟩, ⟨False, rfl⟩]
  choose ok hok using one
  rw [show fixed g (validSignatures v) = _ from e, fixed_bind, Up.fixed_each_pure g hok, PMF.pure_bind, fixed_pure, PMF.mem_support_pure_iff] at hs
  rw [map_eq_pure_bind, fixed_bind, show fixed g (verified v) = _ from e', fixed_bind, Up.fixed_each_pure g hok, PMF.pure_bind, fixed_pure, PMF.pure_bind, fixed_pure, hs]
  exact congrArg PMF.pure (decide_eq_false (not_not.2 rfl))
theorem countsVerified : CountsVerified := fun G B n N => watched_zero _ _ fun g r hr => by
  rw [fixed_bind, Link.fixed_mapM (y := false) _ fun v hv => valid_verified ((beside_tied B n r hr).2.2 v hv), PMF.pure_bind, fixed_pure, PMF.pure_apply, if_neg (by simp)]
end MoulinHelped.Fallback

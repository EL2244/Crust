import RobustTables.Proof.Joined.Whole.Shared

/-! # All tools on messages: the steps joined -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
open RobustTables.Sworn (run_until under_inv law_byFun ind_four)
namespace Joining
variable {Z : Setup E J} {g g' : Fns E J} {ε : ℝ}

theorem inner_stays (t : PairKeys Y.firm) (z) (u : Note C J × Inside E J.toJoint × Unit) (e : Bad t u.1) : ∀ r ∈ (inner Z g z u).support, Bad t r.2.1 := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rcases z with z | z | z <;> obtain ⟨v, -, rfl⟩ := mem_lawWith_map.1 hy
  exacts [e, e.mono (subset_noted ..), e]
theorem right_stays (t : PairKeys Y.firm) (x) (u : Right E J) (e : Bad t u.2.2.2.1) : ∀ r ∈ (right Z g x u).support, Bad t r.2.2.2.2.1 :=
  under_inv (P := fun u : Acts C J × Keys J.Y × Note C J × Inside E J.toJoint × Unit => Bad t u.2.2.1)
    (under_inv (P := fun u : Keys J.Y × Note C J × Inside E J.toJoint × Unit => Bad t u.2.1) (under_inv (inner_stays t) _) _) _ x u e
/-- Code that calls the hash alone runs alike in both games. -/
theorem fixed_hashing (k : Linked g g') {α : Type} (c : P α) : fixed g (hashing c) = fixed g' (hashing c) := by
  rw [hashing, fixed_via g _ (fun z => (mid g).low (.inl (.inl (.inl z)))) (fun _ => rfl) c, fixed_via g' _ (fun z => (mid g').low (.inl (.inl (.inl z)))) (fun _ => rfl) c]
  congr 1
  exact funext fun z => k.base _ (by rintro ⟨l, e | e⟩ <;> cases e)
/-- Under linked functions. -/
theorem fixed_le {e : Hid E} (start : Kept Z (mid g') (first J e) {}) (all : ∀ x, Matches Z g g' x) (k : Linked g g') (A : Player E J (Bytes × Sig)) :
    mean (fixed g (realRun Z e A)) ind ≤ mean (fixed g' (simRun Z e A)) fun r => ind (r.1 ∨ Bad (keysIn g') r.2) := by
  rw [After.mean_fixed, After.mean_fixed, realRun, simRun, mean_lawWith_sample_seq, mean_lawWith_seq, mean_lawWith_serve, mean_lawWith_serve, core,
    mean_lawWith_sample_seq]
  refine mean_mono _ fun b hb => ?_
  obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
  simp only [mean_lawWith_seq, lowered, mean_lawWith_serve, mean_lawWith_pure, mean_lawWith_map]
  simp only [law_byFun, mean_map, fixed_hashing k]
  have := run_until (B := fun u : Right E J => Bad (keysIn g') u.2.2.2.1) (right_stays _) all A
    (s := ((first J e, {}, {}), .start, ⟨v, [], ∅⟩, ())) (t := (({}, {}), .start, ⟨v, [], ∅⟩, [], first J e, ()))
    ⟨rfl, rfl, rfl, rfl, rfl, start, id, nofun, nofun, fun _ _ e => (e rfl).elim, nofun⟩
  refine (this _ _ (fun _ => mean_ind_le_one _ _) ?_).trans_eq ((add_zero _).trans (one_mul _))
  rintro r r' (c | ⟨c, d⟩)
  · exact (mean_ind_le_one _ _).trans (by simp [c])
  · rw [c, d.state]
    exact mean_mono _ fun t _ => ind_mono fun e => .inl (e.resolve_left d.books.fair)
theorem overAll_le {X : Rules F C C'} {N many code} {f f' : KeyShown → Setup E J → Hid E → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ v key υ w t e, f v ⟨X, N, many, code, key, υ, w, t⟩ e ≤ f' v ⟨X, N, many, code, key, υ, w, t⟩ e + c) :
    overAll X N many code f ≤ overAll X N many code f' + c := by
  simp only [overAll, ← mean_add_const]
  exact mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun _ _ => h ..
end Joining
open Joining

theorem logs_of (early : Early) (tables : Tables) (clashes : Clashes) (guesses : Guesses) (start : KeepsBatch)
    (a₁ : OnMove) (a₂ : OnSmall) (a₃ : OnProve) (a₄ : OnAnswer) (a₅ : OnSign) (a₆ : OnPoint) : Logs := by
  intro p F Y C C' E J _ _ Z ε good ν e A h h' h'' m b a n calls
  have all (g g') (k : Linked g g') (x : Bytes ⊕ Deed E J) : Matches Z g g' x := by
    rcases x with z | x
    · exact a₁ p F Y C C' E J Z ε good g g' _ k (.inl ⟨z, rfl⟩)
    cases x with
    | move y => exact a₁ p F Y C C' E J Z ε good g g' _ k (.inr ⟨y, rfl⟩)
    | prove => exact a₃ p F Y C C' E J Z ε good g g' _ k ⟨_, _, rfl⟩
    | answer => exact a₄ p F Y C C' E J Z ε good g g' _ k ⟨_, _, _, rfl⟩
    | sign => exact a₅ p F Y C C' E J Z ε good g g' _ k ⟨_, _, _, _, _, rfl⟩
    | point => exact a₆ p F Y C C' E J Z ε good g g' _ k ⟨_, _, _, _, _, _, _, _, rfl⟩
    | _ => exact a₂ p F Y C C' E J Z ε good g g' _ k (by simp)
  have back (φ : Prop × Note C J → ℝ≥0∞) : (mean (unif (PairKeys Y.firm)) fun t => mean (drawn ν ((simRun Z e A).via (plant t))) φ) =
      mean (drawn ν (simRun Z e A)) φ := by rw [early p F Y C C' E J Z ε good ν _ (simRun Z e A), mean_bind]
  obtain ⟨d₁, d₂⟩ := clashes p F Y C C' E J Z ε good ν e A h h' h'' m b a n calls
  rw [← mean_ind_true]
  refine (tables p F Y C C' E J Z ε good ν _ _ _ (simRun Z e A) _ (fun t r => ind (r.1 ∨ Bad t r.2))
    fun g g' k => fixed_le ((start p F Y C C' E J Z ε good).1 _ e) (all g g' k) k A).trans ?_
  calc _ ≤ mean (unif (PairKeys Y.firm)) fun t => mean (drawn ν ((simRun Z e A).via (plant t))) fun r =>
        ind r.1 + (ind (Guess t r.2) + ind (Clash digestOf r.2) + ind (Clash summaryOf r.2)) :=
      mean_mono _ fun t _ => mean_mono _ fun r _ => ind_four ..
    _ ≤ _ := by
      simp only [mean_add, back]
      exact add_le_add le_rfl (add_le_add (add_le_add (guesses p F Y C C' E J Z ε good ν e A h h' h'' m b a n calls) d₁) d₂)

theorem wholeStep_of (real : Real) (feigned : Feigned) (logs : Logs) (counts : Counts) : JoinedWholeStep := by
  intro p F Y C C' E J _ _ X code N many ε tied ok ν A h h' h'' m b a n calls
  refine ⟨?_, counts p F Y C C' E J X code N many ε tied ok A h h' h'' m b a n calls⟩
  have one := (real p F Y C C' E J X code N many ε tied ok ν A).trans
    (overAll_le (f' := fun v Z e => mean (drawn ν (simRun Z e (A v))) fun r => ind r.1) fun v key υ w t e => logs p F Y C C' E J ⟨X, N, many, code, key, υ, w, t⟩ ε ⟨tied, ok⟩ ν e (A v) h h' h'' m b a n (calls v))
  rw [feigned p F Y C C' E J X code N many ε tied ok ν A] at one
  have two := Sworn.slack_le (Y := J.Y) tied.joined.fine h' m (PMF.apply_ne_top _ _) one
  have three := (Adaptive.Records.logged _ _ J.Y.Γ p.N (oracles E J ν)).1 (whole X N many code A)
  simp only [chance, price, Chain.onMessages, Env.Pr] at three ⊢
  linarith
end Hop

/-- The bound with all tools on messages, from the step on accounts and the bound below it. -/
theorem onWhole_of (step : JoinedWholeStep) (chain : Chain.OnChain) : OnJoinedWhole := by
  intro p F Y C C' E J _ _ X code N many ε tied ok d A h h' h'' m b a g x fit dev cap calls
  obtain ⟨s, c, -⟩ := step p F Y C C' E J X code N many ε tied ok (MoulinTables.drawn 17 d) A h h' h'' m b a g calls
  have below := chain p F Y C C' E J.R X code N ε tied d (fun k => unsworn X many (A k)) h (h' + m) h'' _ _ a x fit dev cap c
  have add {c q o t₁ t₂ t₃ t₄ : ℝ} (s : c ≤ q + o) (u : o ≤ t₁ + t₂ + t₃ + t₄) : c ≤ q + t₁ + t₂ + t₃ + t₄ := by linarith
  dsimp only at below ⊢
  refine ⟨?_, ?_, ?_⟩
  · with_reducible exact add s below.1
  · with_reducible exact add s below.2.1
  · with_reducible exact below.2.2

end RobustTables.Whole.Knit

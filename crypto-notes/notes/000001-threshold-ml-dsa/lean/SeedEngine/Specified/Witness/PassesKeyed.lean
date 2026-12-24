import SeedEngine.Specified.Witness.PassesBatch
import SeedEngine.Specified.Proof.ClockTools
import Common.Tools.CoupledDist
/-! # An honest batch passes in the specified engine on keys, and in the ideal world -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Common Finset Function Classical Setting Streaming
open SeedEngine.Proof.Honest hiding asks
open Keyed.Proof
open Keyed (answering)
open scoped ENNReal
variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {X : G.Profile} {I : Intake G} {p : G.Plan}
  {wrap : G.H → ℕ → G.Msg → G.Str} {C : Finset G.Sets}

variable (S) in
/-- Calls of the engine as calls of the environment. Party `i` hashes `z i` beside its fresh bytes. -/
def lifted (z : G.H → Y.Beside) : (c : G.Call) → S.Holder (Call.Ans G c)
  | .draw i => call (R := Act.Ans) (.draw i (z i))
  | c => call (R := Act.Ans) (.run c)

variable (X p wrap) in
/-- The coordinator names the keys `k` and runs the honest batch. -/
def keyedRun (F : S.short.Fn) (k : S.short.Named) (z : G.H → Y.Beside) : S.Holder (Outcome G) := do
  call (R := Act.Ans) (.fix k)
  batch X p wrap (lifted S z) (fun w => call (R := Act.Ans) (.hash w)) (k.at F)

omit [G.Chosen] in
theorem not_hidden (hC : ∀ U ∈ C, G.corrupt ⊆ U.1) {j} (hj : j ∈ G.corrupt) {a} (h : Has j a) : a ∉ hiddenKeys C := fun c => by
  rcases a with U | a | B <;> simp only [hiddenKeys, mem_filter, mem_univ, true_and] at c
  exacts [h (hC U c hj), c.1 j h.1 hj, disjoint_left.1 c.1 h.1 hj]

omit [G.Chosen] in
theorem one_le_calls : 1 ≤ p.calls := by unfold Plan.calls; dsimp only; omega

theorem keyedRun_count (hP : p.prog.Shape X) (F k z) {o : S.Act → Bool} {b m : ℕ} (hh : ∀ κ n, (o (.hash (.inr (.page κ n)))).toNat ≤ b)
    (hm : b = 0 ∨ ∀ l, ∑ i, (S.reach l).count i ≤ m) : (keyedRun X p wrap F k z).Calls o (p.calls + b * (Fintype.card G.Sets * m)) :=
  .bind_le (.call_one _) (fun _ => batch_count (a := 1) hP (fun c => by cases c <;> exact .call_one _)
    (fun κ n => (Prog.Calls.call _).mono (hh κ n)) hm) (by have := one_le_calls (p := p); omega)

theorem exposed_chain (hP : p.prog.Shape X) (F : S.short.Fn) (k z) :
    (exposed X I C F (keyedRun X p wrap F k z)).Calls (Sum.elim rawChain fun _ => false) p.calls := by
  have a := keyedRun_count (wrap := wrap) hP F k z (o := fun | .hash w => rawChain w | _ => true) (b := 0) (m := 0)
    (fun _ _ => le_rfl) (.inl rfl)
  refine (Prog.Calls.serve (k := 1) (fun c s => ?_) a _).map.mono (by simp)
  have hh (w : Y.Raw) : (call (R := Two Y.Ans S.short.Ans) (.inl w)).Calls (Sum.elim rawChain fun _ => false) (rawChain w).toNat := .call _
  have hu (l : S.short.Label) (v) : (if S.short.keyOf l ∈ hiddenKeys C then call (R := Two Y.Ans S.short.Ans) (.inr l) else pure v).Calls
    (Sum.elim rawChain fun _ => false) 0 := .ite (.call _) trivial
  rcases c with c | _ | _ | _ | w | _
  · cases c <;> first | exact trivial | exact .map (step_chain hh (fun _ _ => hu ..) ..)
  · exact .map ((salted_chain hh ..).mono zero_le_one)
  · trivial
  · exact .map (.bind_le (b := 0) (hu ..) (fun _ => code_chain hh (lengthen_chain ..)) zero_le_one)
  · exact .map ((hh w).mono (one_mul _).ge)
  · exact .map (Proof.clocked_calls (.bind_le (b := 0) (hu ..) (fun _ => code_chain hh (lengthen_chain ..)) zero_le_one))

theorem exposed_all {N : G.Matching} (ok : G.Ok) (good : p.prog.Good N X) (fits : p.Fits X) (no : ∀ t a, ¬ p.Refused t a)
    (hw : Wraps p wrap I) (hC : ∀ U ∈ C, G.corrupt ⊆ U.1) (F : S.short.Fn) (k z) {g : (z : Y.Raw) → Y.Ans z} {hid : S.short.Streams}
    (miss : ∀ r d e, ¬ Hits p.prog r (p.prog.coins r (0, (g (.inr (.chain r d e))).2)))
    {h : (c : Y.Raw ⊕ S.short.Label) → Unit → PMF (Two Y.Ans S.short.Ans c × Unit)} (h₁ : ∀ w, h (.inl w) () = .pure (g w, ()))
    (h₂ : ∀ l, h (.inr l) () = .pure (hid l, ())) :
    ∀ r ∈ (lawWith h (exposed X I C F (keyedRun X p wrap F k z)) ()).support, Done p r.1 := by
  intro r hr
  have hash (w : Y.Raw) : lawWith h (call (R := Two Y.Ans S.short.Ans) (.inl w)) () = .pure (g w, ()) := (lawWith_call ..).trans (h₁ w)
  let val : S.short.Streams := fun l => if S.short.keyOf l ∈ hiddenKeys C then hid l else k.at F l
  let und (l : S.short.Label) : S.Solving (S.short.Ans l) :=
    if S.short.keyOf l ∈ hiddenKeys C then call (R := Two Y.Ans S.short.Ans) (.inr l) else pure (k.at F l)
  have under (l : S.short.Label) : lawWith h (und l) () = .pure (val l, ()) := by
    simp only [val, und]
    split_ifs
    exacts [(lawWith_call ..).trans (h₂ l), rfl]
  obtain ⟨r₁, h1, rfl⟩ := mem_lawWith_map.1 hr
  rw [lawWith_serve, PMF.mem_support_map_iff] at h1
  obtain ⟨r₂, h2, rfl⟩ := h1
  let K := Common.under h (opened X I C F)
  let e (x : G.Real) : (G.Real × Option S.short.Named) × Unit := ((x, some k), ())
  have e₀ : K (.fix k) ((Real.first (Classical.arbitrary _), none), ()) = .pure ((),
      e { Real.first (Classical.arbitrary _) with known := some fun _ => Classical.arbitrary _ }) := PMF.pure_map ..
  have h3 : r₂ ∈ (lawWith K (batch X p wrap (lifted S z) (fun w => call (R := Act.Ans) (.hash w)) (k.at F))
      (e { Real.first (Classical.arbitrary _) with known := some fun _ => Classical.arbitrary _ })).support := by
    obtain ⟨y, hy, h2⟩ := (PMF.mem_support_bind_iff _ _ _).1 h2
    have hy : y ∈ (K (.fix k) ((Real.first (Classical.arbitrary _), none), ())).support := hy
    rw [e₀, PMF.mem_support_pure_iff] at hy
    rw [hy] at h2
    exact h2
  have lift {β : Type} {q : S.Solving (β × G.Real)} {l : PMF (β × G.Real)} (k' : lawWith h q () = l.map (·, ())) :
      (lawWith h ((fun o => (o.1, o.2, some k)) <$> q) ()).map (fun r => (r.1.1, r.1.2, r.2)) = l.map fun r => (r.1, e r.2) := by
    rw [lawWith_map, k', PMF.map_comp, PMF.map_comp]; rfl
  generalize Classical.arbitrary G.Table = t₀ at h3
  have i₀ : Inv X { Real.first t₀ with known := some fun _ => t₀ } := (Inv.first t₀).dressed t₀ fun _ => rfl
  refine batch_all (h := K) (val := val) ok good fits hw no (acts_of g val good.shape z e (·.1.1) (fun _ => rfl) fun c x hx => ?_)
    ?_ (fun j hj w has => (if_neg (not_hidden hC hj has)).symm) miss ⟨_, ⟨i₀, rfl⟩, rfl⟩ rfl r₂ h3
  · have st := lift (step_still (X := X) (I := I) val hash (under := fun _ => und) (fun _ _ _ _ => under _) c hx)
    cases c
    case fix => exact (lawWith_call ..).trans ((PMF.pure_map ..).trans (PMF.pure_map (fun r : Unit × G.Real => (r.1, e r.2)) ((), x)).symm)
    case draw => exact (lawWith_call ..).trans (lift (salted_still hash ..))
    all_goals exact (lawWith_call ..).trans st
  · rintro _ ⟨x, -, rfl⟩ w
    refine (lawWith_call ..).trans ?_
    show (lawWith h ((·, (x, some k)) <$> call (R := Two Y.Ans S.short.Ans) (.inl w)) ()).map _ = _
    rw [lawWith_map, hash, PMF.pure_map, PMF.pure_map]

/-- **An honest batch passes in the specified engine on keys.** Take any keyed function, any named keys, and any set `T` of keys that are random
functions. Corrupt targets run honest code. Let no replies of honest code be refused, and let each party find its reply and its private
replies in its string. Then the batch passes, but for the chance of a node or of a short stream at each call. -/
theorem keyed_passes {N : G.Matching} (ok : G.Ok) (good : p.prog.Good N X) (fits : p.Fits X) (no : ∀ t a, ¬ p.Refused t a)
    (hw : Wraps p wrap I) {η : ℝ} (hη : Suffices X η) (hC : ∀ U ∈ C, G.corrupt ⊆ U.1) (F : S.short.Fn) (T k z) :
    mean (keyed X I C F T (keyedRun X p wrap F k z)) (fun r => ind (¬ Done p r)) ≤ p.calls * (p.prog.nodeChance + .ofReal η) := by
  simp only [keyed, mean_bind]
  refine mean_le _ fun κ _ => mean_le _ fun ρ _ => ?_
  generalize (fun l => if S.short.keyOf l ∈ T then ρ l else F (κ (S.short.keyOf l)) l) = hid
  let h₀ : (x : Empty) → Unit → PMF (Unit × Unit) := fun x => x.elim
  refine (random_aside _ h₀ _ () _).trans_le (fails_le _ h₀ _ () (¬ Done p ·) _ rawChain
    (hits_rare hη (fits.parse p.salt fun _ _ => rfl) good.shape.fair) ?_ one_le_calls fun g hg r hr => not_not.2 ?_)
  · refine code_chain (hash := fun z => call (R := Two (fun _ : Empty => Unit) Y.Ans) (.inr z)) (fun w => .call _)
      ((Prog.Calls.via (k := 1) (fun y => ?_) (exposed_chain good.shape F k z)).mono (one_mul _).le)
    cases y
    exacts [(Prog.Calls.call _).mono (one_mul _).ge, trivial]
  · rw [lawWith_via, lawWith_via, lawWith_via] at hr
    exact exposed_all (hid := hid) ok good fits no hw hC F k z (fun r d e => hg (.inr (.chain r d e)))
      (fun w => (lawWith_call ..).trans (lawWith_call ..)) (fun _ => rfl) r hr

variable (p) in
/-- The counts of the run. -/
abbrev counts : Counts := ⟨p.calls, p.calls, p.calls, p.calls, p.calls⟩

/-- The run keeps to these counts, where a label has at most `b` pages. -/
theorem keyedRun_keeps (hP : p.prog.Shape X) (F : S.short.Fn) (k z) {b : ℕ} (hb : ∀ l, ∑ i, (S.reach l).count i ≤ b) :
    Keeps (keyedRun X p wrap F k z) (counts p) (p.calls + Fintype.card G.Sets * b) p.calls := by
  have all {o : S.Act → Bool} (h : ∀ w, o (.hash w) = false) : (keyedRun X p wrap F k z).Calls o p.calls := by
    simpa using keyedRun_count (wrap := wrap) hP F k z (o := o) (b := 0) (m := 0) (fun _ _ => by simp [h]) (.inl rfl)
  refine ⟨⟨all fun _ => rfl, all fun _ => rfl, all fun _ => rfl, all fun _ => rfl, ?_⟩,
    by simpa using keyedRun_count (wrap := wrap) hP F k z (o := Act.hashes) (b := 1) (fun _ _ => le_rfl) (.inr hb), all fun _ => rfl⟩
  simpa using Few.of_calls (f := Act.taken) (o := fun | .hash _ => false | _ => true) (fun c r h => by cases c <;> first | rfl | cases h)
    (all fun _ => rfl) ∅

omit [G.Chosen] in
theorem under_mono {Q α : Type} {R : Q → Type} {e : (G.Call → Bool) → Q → Bool} {t} {A : Prog Q R α} {N N' : Counts} (h : N.Under e t A)
    (le : N.hashes ≤ N'.hashes ∧ N.steps ≤ N'.steps ∧ N.salts ≤ N'.salts ∧ N.tests ≤ N'.tests ∧ N.names ≤ N'.names) : N'.Under e t A :=
  ⟨h.1.mono le.1, h.2.1.mono le.2.1, h.2.2.1.mono le.2.2.1, h.2.2.2.1.mono le.2.2.2.1, h.2.2.2.2.mono Subset.rfl le.2.2.2.2⟩

/-- **The honest batch passes in the ideal world too,** but for the same chances and the price of the claim on random functions. -/
theorem ideal_passes (h : RealizesUnkeyed) {M : G.Program → G.Matching} {s : Sizes} (pre : Premises S X M C s) (fits : p.Fits X)
    (no : ∀ t a, ¬ p.Refused t a) (hw : Wraps p wrap I) (hC : ∀ U ∈ C, G.corrupt ⊆ U.1) (F : S.short.Fn) (k z) {N n m}
    (keeps : Keeps (keyedRun X p wrap F k z) N n m) :
    mean (ideal X I C F M (keyedRun X p wrap F k z)) (fun r => ind (¬ Done p r)) ≤ p.calls * (p.prog.nodeChance + .ofReal s.η) +
      .ofReal (price Y X s N n m) := by
  have good := (pre.profile.good _ _ (fits.parse p.salt fun _ _ => rfl)).1
  have d := h G Y S X M C s pre I F _ _ _ _ _ keeps
  rw [statDist_comm] at d
  refine ((Coupled.of_statDist d).mean_le' fun _ => ind_le_one _).trans (add_le_add_left ?_ _)
  rw [one_mul]
  exact keyed_passes pre.setting good fits no hw pre.suffices' hC F _ k z

/-- **With no level the batch always passes,** however the program reads its coins. -/
theorem keyed_sure {N : G.Matching} (ok : G.Ok) (good : p.prog.Good N X) (fits : p.Fits X) (no : ∀ t a, ¬ p.Refused t a)
    (hw : Wraps p wrap I) (flat : ∀ c, p.prog.blocks c = []) (hC : ∀ U ∈ C, G.corrupt ⊆ U.1) (F : S.short.Fn) (T k z) :
    ∀ r ∈ (keyed X I C F T (keyedRun X p wrap F k z)).support, Done p r := by
  refine fun r hr => not_not.1 ((mean_ind_eq_zero _ (¬ Done p ·)).1 (le_antisymm ?_ zero_le) r hr)
  simp only [keyed, mean_bind]
  refine mean_le _ fun κ _ => mean_le _ fun ρ _ => ?_
  generalize (fun l => if S.short.keyOf l ∈ T then ρ l else F (κ (S.short.keyOf l)) l) = hid
  let h₀ : (x : Empty) → Unit → PMF (Unit × Unit) := fun x => x.elim
  refine (random_aside _ h₀ _ () _).trans_le ((fails_le _ h₀ _ () (¬ Done p ·) (fun _ _ => False) (fun _ => false) (ε := 0) (n := 1)
    (fun _ => by simp) ((Prog.Calls.none _ 1).of_le (by rintro (_ | _) h <;> exact h)) le_rfl fun g _ r hr => not_not.2 ?_).trans (by simp))
  rw [lawWith_via, lawWith_via, lawWith_via] at hr
  exact exposed_all (hid := hid) ok good fits no hw hC F k z (fun r d e ⟨c, i, hi, _⟩ => by simp [flat c] at hi)
    (fun w => (lawWith_call ..).trans (lawWith_call ..)) (fun _ => rfl) r hr

end SeedEngine.Specified.Witness

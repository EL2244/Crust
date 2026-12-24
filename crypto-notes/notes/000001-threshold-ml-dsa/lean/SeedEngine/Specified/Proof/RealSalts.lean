import SeedEngine.Specified.Proof.RealBase
import SeedEngine.Specified.Proof.RealSaltsCore
import SeedEngine.Keyed.Proof.PartsBase
/-! Salts that are hashed from fresh bytes lie near uniform salts. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {α β : Type}
variable {X : G.Profile} {I : Intake G} {C : Finset G.Sets} {F : S.short.Fn}

/-- The parties ask only for answers under hidden keys. -/
theorem realSalts_opened_congr {g g' : S.short.Streams} (e : ∀ l, S.short.keyOf l ∈ hiddenKeys C → g l = g' l) (c : S.Act)
    (s : G.Real × Option S.short.Named) :
    (opened X I C F c s).via (Keyed.answering g) = (opened X I C F c s).via (Keyed.answering g') := by
  have under (l : S.short.Label) (v : S.short.Ans l) :
      (if S.short.keyOf l ∈ hiddenKeys C then call (R := Two Y.Ans S.short.Ans) (.inr l) else pure v : S.Solving _).via
          (Keyed.answering g) =
        (if S.short.keyOf l ∈ hiddenKeys C then call (R := Two Y.Ans S.short.Ans) (.inr l) else pure v : S.Solving _).via
          (Keyed.answering g') := by
    split_ifs with h
    · simp only [via_call, Keyed.answering, e l h]
    · rfl
  have str (l : S.short.Label) (v : S.short.Ans l) :
      ((if S.short.keyOf l ∈ hiddenKeys C then call (R := Two Y.Ans S.short.Ans) (.inr l) else pure v : S.Solving _) >>= fun a =>
          (S.lengthen l a).via fun z => call (R := Two Y.Ans S.short.Ans) (.inl z)).via (Keyed.answering g) =
        ((if S.short.keyOf l ∈ hiddenKeys C then call (R := Two Y.Ans S.short.Ans) (.inr l) else pure v : S.Solving _) >>= fun a =>
          (S.lengthen l a).via fun z => call (R := Two Y.Ans S.short.Ans) (.inl z)).via (Keyed.answering g') := by
    simp only [via_bind, via_via, via_call, Keyed.answering, under]
  have run (c : G.Call) (t : G.Real) (v : (l : S.short.Label) → S.short.Ans l) :
      (step X I S (fun z => call (R := Two Y.Ans S.short.Ans) (.inl z)) (fun _ l =>
          if S.short.keyOf l ∈ hiddenKeys C then call (R := Two Y.Ans S.short.Ans) (.inr l) else pure (v l)) c t).via
          (Keyed.answering g) =
        (step X I S (fun z => call (R := Two Y.Ans S.short.Ans) (.inl z)) (fun _ l =>
          if S.short.keyOf l ∈ hiddenKeys C then call (R := Two Y.Ans S.short.Ans) (.inr l) else pure (v l)) c t).via
          (Keyed.answering g') := by
    simp only [step, via_via]
    congr 1
    funext q
    rcases q with z | ⟨j, P, u⟩
    · simp only [via_via, via_call, Keyed.answering]
    · exact (via_map ..).trans ((congrArg (S.read P u <$> ·) (str (.inl u) _)).trans (via_map ..).symm)
  rcases c with c | ⟨i, z⟩ | k | ⟨a, x⟩ | z | ⟨i, n, u⟩
  · cases c <;> first | rfl | simp only [opened, via_map, run]
  · simp only [opened, salted, via_map, via_ite, via_bind, via_sample, via_call, via_pure, Keyed.answering]
  · rfl
  · simp only [opened, via_map, via_bind, via_via, via_call, Keyed.answering, under]
  · rfl
  · simp only [opened, via_map, clocked_via]
    exact congrArg (fun p => _ <$> clocked S _ i u p) (str (.inl u) _)

theorem realSalts_keyed (A : S.Holder α) : keyed X I C F (hiddenKeys C) A =
    (unif S.short.Streams).bind fun r => Y.oracle.law ((exposed X I C F A).via (Keyed.answering r)) := by
  have e (k : S.short.Keys) (r : S.short.Streams) : (exposed X I C F A).via
      (Keyed.answering fun l => if S.short.keyOf l ∈ hiddenKeys C then r l else F (k (S.short.keyOf l)) l) =
        (exposed X I C F A).via (Keyed.answering r) := by
    simp only [exposed, via_map, via_serve]
    congr 2
    funext c s
    exact realSalts_opened_congr (fun l h => if_pos h) c s
  simp only [keyed, e, PMF.bind_const]

/-- The call hashes a salt. -/
def realSaltsMark : Y.Raw → Bool
  | .inr (.salt ..) => true
  | _ => false

theorem realSalts_pages (r : Reach Y.No) (κ : Fin r.keys → G.Dg) : (Y.pages r κ).Calls realSaltsMark 0 := by
  have one (k p) : (Y.ask (.page (κ k) (r.number k p))).Calls realSaltsMark 0 := .call_zero rfl _
  have all (k) : (each (r.count k) fun p => Y.ask (.page (κ k) (r.number k p))).Calls realSaltsMark 0 := .each (a := 0) (one k)
  exact Keyed.Proof.calls_every (a := 0) r.keys all

theorem realSalts_expand (z : G.Hash) : (Y.expand z).Calls realSaltsMark 0 := by
  rcases z with x | ⟨r, g, e⟩ | ⟨rid, _ | _, o⟩ | ⟨g, j, i, h, b⟩
  · exact .call_zero rfl _
  · exact .map (.call_zero rfl _)
  · exact .bind (a := 0) (b := 0) (.call_zero rfl _) fun _ => .map (realSalts_pages ..)
  · exact .map (.call_zero rfl _)
  · exact .call_zero rfl _

theorem realSalts_lengthen (l : S.short.Label) (a : S.short.Ans l) : (S.lengthen l a).Calls realSaltsMark 0 := by
  rcases l with u | y <;> exact .map (realSalts_pages ..)

variable (X I C F) in
/-- The parties with each honest draw of a salt as a call. -/
def realSaltsHost (r : S.short.Streams) : (c : S.Act) → G.Real × Option S.short.Named →
    Prog (Y.Raw ⊕ Y.Beside) (Two Y.Ans fun _ => G.Dg) (c.Ans × G.Real × Option S.short.Named)
  | .draw i z, s => if i ∉ G.corrupt ∧ s.1.known.isSome then
      (fun a : G.Dg => (some a, { s.1 with
        count := update s.1.count i (s.1.count i + 1), salt := update s.1.salt i (some a), stood := update s.1.stood i s.1.store },
        s.2)) <$> call (R := Two Y.Ans fun _ => G.Dg) (.inr z)
    else pure (none, s)
  | c, s => ((opened X I C F c s).via (Keyed.answering r)).via fun z => call (R := Two Y.Ans fun _ => G.Dg) (.inl z)

/-- Only the calls of the hash by the environment reach salts. -/
theorem realSalts_opened_calls (r : S.short.Streams) (c : S.Act) (hc : ∀ i z, c ≠ .draw i z) (s : G.Real × Option S.short.Named) :
    ((opened X I C F c s).via (Keyed.answering r)).Calls realSaltsMark c.hashes.toNat := by
  let o : Y.Raw ⊕ S.short.Label → Bool := Sum.elim realSaltsMark fun _ => false
  have up {γ : Type} {p : Y.Code γ} (h : p.Calls realSaltsMark 0) :
      (p.via fun z => call (R := Two Y.Ans S.short.Ans) (.inl z)).Calls o 0 :=
    Prog.Calls.via (k := 1) (fun z => (Prog.Calls.call (R := Two Y.Ans S.short.Ans) (o := o) (.inl z)).mono (one_mul _).ge) h
  have under (l : S.short.Label) (v : S.short.Ans l) :
      (if S.short.keyOf l ∈ hiddenKeys C then call (R := Two Y.Ans S.short.Ans) (.inr l) else pure v : S.Solving _).Calls o 0 :=
    .ite (.call_zero rfl _) trivial
  refine (Prog.Calls.via (o := o) (k := 1) (fun q => ?_) ?_).mono (one_mul _).le
  · rcases q with z | l
    exacts [(Prog.Calls.call z).mono (one_mul _).ge, trivial]
  have run (c : G.Call) (t : G.Real) (v : (l : S.short.Label) → S.short.Ans l) :
      (step X I S (fun z => call (R := Two Y.Ans S.short.Ans) (.inl z)) (fun _ l =>
          if S.short.keyOf l ∈ hiddenKeys C then call (R := Two Y.Ans S.short.Ans) (.inr l) else pure (v l)) c t).Calls o 0 := by
    refine Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun q => ?_) (.none _ _)
    rcases q with z | ⟨j, P, u⟩
    · exact up (realSalts_expand z)
    · exact .map (.bind (a := 0) (b := 0) (under ..) fun _ => up (realSalts_lengthen ..))
  rcases c with c | ⟨i, z⟩ | k | ⟨a, x⟩ | z | ⟨i, n, u⟩
  · cases c <;> first | trivial | exact .map (run ..)
  · exact absurd rfl (hc i z)
  · trivial
  · exact .map (.bind (a := 0) (b := 0) (under ..) fun _ => up (realSalts_lengthen ..))
  · exact .map (.call_one _)
  · exact .map (clocked_calls (.bind (a := 0) (b := 0) (under ..) fun _ => up (realSalts_lengthen ..)))

theorem realSalts_host_other (r : S.short.Streams) {c : S.Act} (hc : ∀ i z, c ≠ .draw i z) (s : G.Real × Option S.short.Named) :
    realSaltsHost X I C F r c s =
      ((opened X I C F c s).via (Keyed.answering r)).via fun z => call (R := Two Y.Ans fun _ => G.Dg) (.inl z) := by
  cases c <;> first | rfl | exact absurd rfl (hc _ _)

theorem realSalts : RealSalts := by
  intro G _ Y S X I C F α A N p m hA
  have card : (0 : ℝ) < Fintype.card Y.Fresh := by exact_mod_cast Fintype.card_pos
  rw [realSalts_keyed, realUnsaltedWorld]
  refine statDist_bind_right _ fun r _ => ?_
  refine (statDist_le_iff (by positivity)).2 (excess_le_of_means fun φ hφ => ?_)
  let D := Prod.fst <$> A.serve (realSaltsHost X I C F r) (.first (Classical.arbitrary _), none)
  let pt (b : Y.Fresh) (z : Y.Beside) : Y.Raw := .inr (.salt b z)
  have left : (exposed X I C F A).via (Keyed.answering r) = D.via (realSaltsHashed pt fun _ _ a => a) := by
    simp only [D, exposed, via_map, via_serve]
    congr 2
    funext c s
    by_cases hc : ∃ i z, c = .draw i z
    · obtain ⟨i, z, rfl⟩ := hc
      simp only [opened, salted, realSaltsHost]
      split_ifs
      · rfl
      · rfl
    · rw [realSalts_host_other r (fun i z e => hc ⟨i, z, e⟩), via_via]
      exact (via_self _).symm
  have right : (Prod.fst <$> A.serve (realUnsalted X I C F) (.first (Classical.arbitrary _), none)).via (Keyed.answering r) =
      D.via (realSaltsDrawn (unif G.Dg)) := by
    simp only [D, via_map, via_serve]
    congr 2
    funext c s
    by_cases hc : ∃ i z, c = .draw i z
    · obtain ⟨i, z, rfl⟩ := hc
      simp only [realUnsalted, realSaltsHost]
      split_ifs
      · rfl
      · rfl
    · rw [realSalts_host_other r (fun i z e => hc ⟨i, z, e⟩), via_via]
      refine Eq.trans ?_ (via_self _).symm
      cases c <;> first | rfl | exact absurd ⟨_, _, rfl⟩ hc
  have hp : D.Calls (Sum.elim realSaltsMark fun _ => false) p := by
    refine .map ((Prog.Calls.serve (k := 1) (fun c s => ?_) hA.2.1 _).mono (one_mul _).le)
    by_cases hc : ∃ i z, c = .draw i z
    · obtain ⟨i, z, rfl⟩ := hc
      exact .ite (.map (.call_zero rfl _)) trivial
    · rw [realSalts_host_other r fun i z e => hc ⟨i, z, e⟩]
      exact Prog.Calls.via (k := 1) (fun z => (Prog.Calls.call (R := Two Y.Ans fun _ => G.Dg)
        (o := Sum.elim realSaltsMark fun _ => false) (.inl z)).mono (one_mul _).ge)
        (realSalts_opened_calls r c (fun i z e => hc ⟨i, z, e⟩) s)
  have hs : D.Calls Sum.isRight N.salts := by
    refine .map ((Prog.Calls.serve (k := 1) (fun c s => ?_) hA.1.2.2.1 _).mono (one_mul _).le)
    by_cases hc : ∃ i z, c = .draw i z
    · obtain ⟨i, z, rfl⟩ := hc
      exact .ite (.map (.call_one _)) trivial
    · rw [realSalts_host_other r fun i z e => hc ⟨i, z, e⟩]
      exact (Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun z => .call_zero rfl _) (.none _ _)).mono zero_le
  have main := realSalts_run (ν := Y.law) (pt := pt) (out := fun _ _ a => a) (μ := unif G.Dg) (o := realSaltsMark)
    (fun _ _ => rfl) (fun z b b' e => by cases e; rfl) (fun _ _ => PMF.map_id _) hφ hp hs (q := p + N.salts) (T := fun _ => none)
    (by simp [realSaltsHeld])
  rw [left, right, Env.mean_law, Env.mean_law]
  refine (le_of_eq (mean_pure ..)).trans (main.trans (add_le_add (ge_of_eq (mean_pure ..)) (le_of_eq ?_)))
  rw [ENNReal.ofReal_div_of_pos card, ENNReal.ofReal_mul (by positivity), ← Nat.cast_add, mul_div_assoc]
  simp only [ENNReal.ofReal_natCast]

end SeedEngine.Specified.Proof

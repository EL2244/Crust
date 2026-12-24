import Seed.Proof.PhaseFamily
import Seed.Witness.EpochRun
import Seed.Witness.EpochGoes
/-! # An honest batch through step 9, with the root that it makes final -/
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1024
noncomputable section
namespace Seed.Phase.Game
open Seed.Witness Core Classical Finset Common
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] [Fintype F] [Fintype K] [Fintype G]
  [Nonempty G] [Fintype I] [Fintype Tl] {z : w.Draws} {σ : w.State} [hk : Fact (∀ r i j s s', w.Opens r i j s s')]
  {n : w.τ.Name} {j : F} {α : Type}
open Seed.Epoch.Frame (Only)

/-- Makes the root that j shows final, and gives it. -/
def closeKeys {c : Core F A K G Col I V Dg Tl Root k f} (j : F) (P : F → Option (Post F c.τ)) :
    Prog c.Call Core.Call.Reply (Option Root) :=
  match P j with | some (_, .show t, _) => .ask (.fix t) fun _ => .ret (some t) | _ => .ret none
/-- All sign go, j follows and then the others, all open the keys and sign the root, and the root becomes final. -/
def wholeKeys (n : w.τ.Name) (j : F) : w.Adversary (Option Root) :=
  chain n toGo (fun _ => none) fun P => relay {j} .decide P (fun _ => none) fun P₁ =>
    relay ((w.act n).erase j) .decide P P₁ fun P₂ =>
      chain n [.digits, .spreadKeys, .gatherKeys] P₂ (closeKeys (c := w.toCore) j)
omit hk in
theorem whole_eq (a t b) : wholeKeys (w := ⟨w.toCore, a, t, b⟩) n j = wholeKeys n j := by
  have st : ∀ (x : F → Inbox F w.τ) L P (c : w.Board → w.Adversary (Option Root)),
      stage (w := ⟨w.toCore, a, t, b⟩) x L P c = stage x L P c := fun x L P c => by
    induction L generalizing P with
    | nil => rfl
    | cons j L ih => exact congrArg (Prog.ask _) (funext fun _ => ih _)
  have ch : ∀ ss P (c : w.Board → w.Adversary (Option Root)),
      chain (w := ⟨w.toCore, a, t, b⟩) n ss P c = chain n ss P c := fun ss P c => by
    induction ss generalizing P with
    | nil => rfl
    | cons s ss ih => exact (st _ _ _ _).trans (congrArg (stage _ _ _) (funext ih))
  exact (ch _ _ _).trans (congrArg (chain n _ _) (funext fun P => (st _ _ _ _).trans (congrArg (stage _ _ _)
    (funext fun P₁ => (st _ _ _ _).trans (congrArg (stage _ _ _) (funext fun P₂ => ch _ _ _))))))
omit hk in
theorem only_stage' {o : w.Call → Prop} (ho : ∀ j y, o (.round j y)) {c : w.Board → w.Adversary α}
    (hc : ∀ P, Only o (c P)) (x L P) : Only o (stage x L P c) := by
  induction L generalizing P with
  | nil => exact hc P
  | cons j L ih => exact ⟨ho _ _, fun _ => ih _⟩
omit hk in
theorem only_chain'' {o : w.Call → Prop} (ho : ∀ j y, o (.round j y)) {c : w.Board → w.Adversary α}
    (hc : ∀ P, Only o (c P)) (ss P) : Only o (chain n ss P c) := by
  induction ss generalizing P with
  | nil => exact hc P
  | cons s ss ih => exact only_stage' ho ih _ _ _
omit hk in
theorem only_whole {o : w.Call → Prop} (ho : ∀ j y, o (.round j y)) (hf : ∀ t, o (.fix t)) : Only o (wholeKeys n j) :=
  only_chain'' ho (fun _ => only_stage' ho (fun _ => only_stage' ho (fun _ => only_chain'' ho (fun P => by
    unfold closeKeys
    split
    · exact ⟨hf _, fun _ => trivial⟩
    · trivial) _ _) _ _ _) _ _ _) _ _
omit hk in
theorem runs_secret {q : w.Adversary α} (hq : Only (fun _ => True) q) {r} (h : Runs (host true z) q σ r)
    (hs : σ.secret ≠ none) : r.2.secret = σ.secret := by
  induction q generalizing σ with
  | ret b => rw [Epoch.Frame.Runs.of_ret h]
  | draw => exact hq.elim
  | ask x k ih =>
    have := secret_step (z := z) true x hs
    exact (ih _ (hq.2 _) (Epoch.Frame.Runs.of_ask h) (this ▸ hs)).trans this
theorem first_goes (hl : w.Live) (hn : #n.2 ≤ f) (hT : w.base.T ≤ #(w.act n)) (hj : j ∈ w.act n)
    (hs : Stand z n (squaresN z n) .decide (w.act n) σ)
    (po : ∀ i ∈ w.act n, (i, (pDecide z n (some (squaresN z n)) i).1, (pDecide z n (some (squaresN z n)) i).2.1) ∈
        σ.log)
    (h0 : σ.secret = none) (hp : #(n.2 ∪ σ.exposed) ≤ f) (ho : ∀ i ∉ w.act n, (σ.mem i).values = none) :
    (step z σ true (.round j (give .decide (on n (pDecide z n (some (squaresN z n)))) j))).secret =
      some (some (valuesN z n 0)) := by
  obtain ⟨f1, h1⟩ := hs.2 j hj
  obtain ⟨M, e1, q1⟩ := goes_digits hl hT h1
  have e2 := (out_eq (z := z) hs.1 f1 (give .decide (on n (pDecide z n (some (squaresN z n)))) j)).trans
    ((congrArg _ (filtered_give (σ := σ) (fun i u e => by
      by_cases hi : i ∈ w.act n
      · obtain rfl := Option.some.inj ((on_pos _ hi).symm.trans e)
        exact ⟨rfl, .inr (po i hi)⟩
      · cases (on_neg _ hi).symm.trans e) σ (List.Subset.refl _) rfl)).trans e1)
  have lv := low_values (z := z) hl hn
  have th : Through σ M (valuesN z n) := ⟨lv, fun i y hy _ => by
    by_cases hi : i ∈ w.act n
    · exact Option.some.inj (hy.symm.trans ((hs.2 i hi).2.values (by decide)))
    · rw [ho i hi] at hy; cases hy⟩
  have fam : family σ M = valuesN z n := by
    refine th.family_eq (J := w.act n) sdiff_subset (by have := hl.card hn; omega) fun i hi => ?_
    have q := (hs.2 i hi).2
    exact ⟨by rw [q.values (by decide)]; rfl, (q.counted (by decide)).trans (q1.counted (by decide)).symm⟩
  refine (secret_record _ _).trans ?_
  rw [before, e2]
  dsimp only
  rw [if_pos ⟨q1.went.2 le_rfl, h0⟩, goOn, if_neg (by rw [q1.out]; exact not_lt.2 hp), if_pos rfl, fam]
theorem wholeKeys_runs (hl : w.Live) (h : Ready n σ) (h0 : σ.secret = none) (hT : w.base.T ≤ #(w.act n))
    (hh : w.act n ⊆ w.holds) (hj : j ∈ w.act n) (he : #(n.2 ∪ σ.exposed) ≤ f)
    (hp : #(n.2 ∪ {i ∈ w.base.committee | i ∈ σ.corrupt}) ≤ f)
    (ho : ∀ i ∉ w.act n, (σ.mem i).out ⊆ n.2 ∧ (σ.mem i).values = none) :
    ∃ τ, Runs (host true z) (wholeKeys n j) σ (some (rootN z n (squaresN z n)), τ) ∧
      (rootN z n (squaresN z n), true) ∈ τ.fixed ∧ τ.secret = some (some (valuesN z n 0)) := by
  obtain ⟨σ₀, l0, s0, p0, -, k0, r0⟩ := leads_decide (z := z) (α := Option Root) hl true h
  have sg : ∀ {τ : w.State}, σ₀.log ⊆ τ.log → ∀ i u, on n (pDecide z n (some (squaresN z n))) i = some u →
      u.2.1.step = .decide ∧ Sig τ i u.1 u.2.1 := fun a i u e => by
    by_cases hi : i ∈ w.act n
    · obtain rfl := Option.some.inj ((on_pos _ hi).symm.trans e)
      exact ⟨rfl, .inr (a (p0 i hi))⟩
    · cases (on_neg _ hi).symm.trans e
  obtain ⟨σ₁, l1, s1, p1, -, -, r1⟩ := relay_runs (α := Option Root) (S := {j}) (s' := .digits) true
    ⟨s0.1, fun i hi => s0.2 i (mem_singleton.1 hi ▸ hj)⟩ (fun _ _ => sg (List.Subset.refl _))
    (fun _ _ _ => goes_digits hl hT) (.inl rfl)
  have v1 : σ₁.secret = some (some (valuesN z n 0)) := by
    have := r1 (fun _ => none) (fun _ => .ret none) _ (Runs.ret _ _ _)
    rw [relay, toList_singleton] at this
    rw [(Prod.mk.inj (Epoch.Frame.Runs.of_ret (a := none) (Epoch.Frame.Runs.of_ask this))).2]
    exact first_goes hl h.2.2.1 hT hj s0 p0 ((k0 (by decide)).trans h0) (l0.same.2.2.1 ▸ he)
      fun i hi => by rw [l0.mem i hi]; exact (ho i hi).2
  obtain ⟨σ₂, l2, s2, p2, -, -, r2⟩ := relay_runs (α := Option Root) (S := (w.act n).erase j) (s' := .digits) true
    (σ := σ₁) ⟨s1.1, fun i hi => by
      rw [l1.mem i (by simpa using ne_of_mem_erase hi), Free, l1.same.1, l1.same.2.1]
      exact s0.2 i (mem_of_mem_erase hi)⟩ (fun _ _ => sg l1.log) (fun _ _ _ => goes_digits hl hT) (.inl rfl)
  have ld : Leads true z n σ₂ [] (on n (pDigits z n (squaresN z n))) (squaresN z n) .digits
      (pDigits z n (squaresN z n)) (Option Root) := by
    refine ⟨σ₂, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, List.Subset.refl _, fun _ _ => rfl, fun _ a => a, id⟩, ⟨s2.1, fun i hi =>
        ?_⟩,
      fun i hi => ?_, fun _ _ => l2.set (by simp [v1]), nofun, fun _ _ _ a => a⟩
    · by_cases e : i = j
      · rw [e, l2.mem j (notMem_erase _ _), Free, l2.same.1, l2.same.2.1]
        exact s1.2 j (mem_singleton_self j)
      · exact s2.2 i (mem_erase.2 ⟨e, hi⟩)
    · by_cases e : i = j
      · exact e ▸ l2.log (p1 j (mem_singleton_self j))
      · exact p2 i (mem_erase.2 ⟨e, hi⟩)
  obtain ⟨σ₃, l3, s3, p3, -, -, r3⟩ := ((ld.step (by decide) (fun _ => ⟨rfl, fun _ _ a => a.go (by decide)⟩)
    (fun _ hj _ => goes_keys hl h.2.2.1 hj (hh hj)) (.inl rfl)).step (by decide)
    (fun _ => ⟨rfl, fun _ _ a => a.go (by decide)⟩) (fun _ hj _ => goes_result hl h.2.2.1 hj) (.inl rfl)).step
    (by decide) (fun _ => ⟨rfl, fun _ _ a => a.go (by decide)⟩) (fun _ hj _ => goes_show hl h.2.2.1 hj) (.inl rfl)
  have e : step z σ₃ true (.fix (rootN z n (squaresN z n))) =
      { σ₃ with fixed := (rootN z n (squaresN z n), true) :: σ₃.fixed } := by
    simp only [step]
    rw [if_pos (hT.trans (card_le_card fun i hi => mem_filter.2 ⟨(mem_sdiff.1 hi).1, .inr (p3 i hi)⟩)),
      @decide_eq_true _ (propDecidable _)]
    intro i
    refine le_trans (card_le_card ?_) hp
    rw [l3.same.1, l2.same.1, l1.same.1, l0.same.1]
    by_cases hi : i ∈ w.act n
    · rw [(s3.2 i hi).2.out]
    · rw [l3.mem i hi, l2.mem i fun a => hi (mem_of_mem_erase a), l1.mem i fun a => hi (mem_singleton.1 a ▸ hj),
        l0.mem i hi]
      exact union_subset_union_left (ho i hi).1
  have last : Runs (host true z) (relay ((w.act n).erase j) .decide (on n (pDecide z n (some (squaresN z n))))
      (fun i => if i ∈ ({j} : Finset F) then some (pDigits z n (squaresN z n) i) else none) fun P₂ =>
        chain n [.digits, .spreadKeys, .gatherKeys] P₂ (closeKeys (c := w.toCore) j)) σ₁
      (some (rootN z n (squaresN z n)), { σ₃ with fixed := (rootN z n (squaresN z n), true) :: σ₃.fixed }) := by
    refine r2 _ _ _ ?_
    rw [show (fun i => if i ∈ (w.act n).erase j then some (pDigits z n (squaresN z n) i) else
        if i ∈ ({j} : Finset F) then some (pDigits z n (squaresN z n) i) else none) = on n (pDigits z n (squaresN z n))
      from funext fun i => by by_cases a : i = j <;> simp [on, a, hj]]
    refine r3 [] _ _ ?_
    simp only [chain, closeKeys, on_pos _ hj, pShow, lone]
    refine Runs.ask ?_
    dsimp only [host]
    rw [e]
    exact Runs.ret ..
  refine ⟨_, r0 [] _ _ (r1 _ _ _ last), List.mem_cons_self, (runs_secret ?_ last (by simp [v1])).trans v1⟩
  exact only_stage' (fun _ _ => trivial) (fun _ => only_chain'' (fun _ _ => trivial) (fun P => by
    unfold closeKeys
    split
    · exact ⟨trivial, fun _ => trivial⟩
    · trivial) _ _) _ _ _
end Seed.Phase.Game

import Refine.Rime.Statement.Reasons
import Refine.Rime.Proof.AdaptiveTop
/-! # Reasons add to the games and change nothing else -/
noncomputable section
namespace Rime.Tie.Told
variable [Form]
set_option linter.unusedSectionVars false
open Classical Function Aeneas Aeneas.Std Result Rust rime Rime.Encoding Common.Hop
open Common hiding fixed
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α β : Type}

omit [Form] in
theorem ok_of_bind {x : Result α} {k : α → Result β} {z} (h : x >>= k = ok z) : ∃ a, x = ok a ∧ k a = ok z := by
  cases x using Result.cases with
  | _ => first
    | exact ⟨_, rfl, (bind_tc_ok ..).symm.trans h⟩
    | (have := congrArg Result.match h; simp only [bind_tc_vis, bind_tc_div, Result.match.ok, Result.match.vis, Result.match.div] at this; cases this)
omit [Form] in
theorem not_fail {e} {z : α} : (fail e : Result α) ≠ ok z := fun h => by
  have := congrArg Result.match h
  rw [Result.fail_eq_vis, Result.match.vis, Result.match.ok] at this; cases this
theorem agrees : Agrees := fun φ ρ κ O r f y s z h => by
  have last {γ : Type} {x : Result (Res γ)} {K : Res γ → Result (Option Bytes × State φ κ)} {P : Prop} (h : x >>= K = ok z) (p : P)
      (no : ∀ a, ∃ s', K (.Err a) = ok (none, s')) (yes : ∀ a, K (.Ok a) = ok z → z.1.isSome) :
      ∃ w, fault <$> x = ok w ∧ (w.isSome ↔ z.1 = none ∧ P) := by
    obtain ⟨a | a, rfl, h'⟩ := ok_of_bind h
    · exact ⟨_, map_ok .., by have := yes a h'; simp only [fault, Option.isSome_none, Bool.false_eq_true, false_iff, not_and]; intro e; simp [e] at this⟩
    · obtain ⟨s', e⟩ := no a
      exact ⟨_, map_ok .., by rw [← Result.ok_injective (e.symm.trans h')]; simp [fault, p]⟩
  have mapped {γ δ : Type} {x : Result (Res γ)} {F : Res γ → δ} {K : δ → Result (Option Bytes × State φ κ)} {P : Prop}
      (h : (F <$> x) >>= K = ok z) (p : P) (no : ∀ a, ∃ s', K (F (.Err a)) = ok (none, s')) (yes : ∀ a, K (F (.Ok a)) = ok z → z.1.isSome) :
      ∃ w, fault <$> x = ok w ∧ (w.isSome ↔ z.1 = none ∧ P) := by
    obtain ⟨_, e, h'⟩ := ok_of_bind h
    obtain ⟨v, rfl, e'⟩ := ok_of_bind (k := fun v => ok (F v)) e
    exact last (K := fun v => K (F v)) (by rw [bind_tc_ok, Result.ok_injective e']; exact h') p no yes
  have nil {P : Prop} (n : ¬ P) : ∃ w : Option Why, (ok none : Result _) = ok w ∧ (w.isSome ↔ z.1 = none ∧ P) := ⟨none, rfl, by simp [n]⟩
  have early {P : Prop} {s'} (a : Why) (e : (ok (none, s') : Result (Option Bytes × State φ κ)) = ok z) (p : P) :
      ∃ w, (ok (some a) : Result (Option Why)) = ok w ∧ (w.isSome ↔ z.1 = none ∧ P) := ⟨_, rfl, by rw [← Result.ok_injective e]; simp [p]⟩
  have said {b : Bytes} {s'} (e : (ok (some b, s') : Result (Option Bytes × State φ κ)) = ok z) : z.1.isSome := by
    rw [← Result.ok_injective e]; rfl
  cases y <;> simp only [serve, reason, Finds] at h ⊢
  case «name» | offer => exact ⟨none, rfl, by simp⟩
  case start =>
    cases e : s.description <;> simp only [e, Option.elim_none, Option.elim_some] at h ⊢
    · exact nil (by simp)
    split
    · exact nil (by simp [*])
    rw [if_neg ‹_›] at h
    obtain ⟨d, e, h⟩ := ok_of_bind h
    rw [e, bind_tc_ok]; exact last h ⟨rfl, ‹_›⟩ (fun _ => ⟨_, rfl⟩) fun _ => said
  case recover =>
    cases e : s.description <;> simp only [e, Option.elim_none, Option.elim_some] at h ⊢
    · exact nil (by simp)
    split
    · exact nil (by simp [*])
    rw [if_neg ‹_›] at h
    obtain ⟨d, e, h⟩ := ok_of_bind h
    rw [e, bind_tc_ok]
    refine last h ⟨rfl, ‹_›⟩ (fun _ => ⟨_, rfl⟩) fun _ e => ?_
    dsimp only at e
    generalize Option.bind _ _ = o at e
    cases o
    exacts [absurd e not_fail, said e]
  case deliver =>
    split
    · rename_i e; simp only [e] at h
      exact last h ⟨_, _, e⟩ (fun _ => ⟨_, rfl⟩) fun a e => by cases a <;> exact said e
    · rename_i e; exact nil fun ⟨_, _, a⟩ => e _ _ a
  case ack =>
    split
    · exact nil (by simp [*])
    rw [if_neg ‹_›] at h
    obtain ⟨c, e, h⟩ := ok_of_bind h
    obtain ⟨m, e', h⟩ := ok_of_bind h
    rw [e, bind_tc_ok, e', bind_tc_ok]; exact last h ‹_› (fun _ => ⟨_, rfl⟩) fun _ => said
  case commit m b =>
    cases e : s.processes[m]? <;> cases e' : (s.kept m).offered (handle b) <;> simp only [e, e', Option.elim_none, Option.elim_some] at h ⊢
    exacts [nil (by simp), nil (by simp), nil (by simp), last h ⟨rfl, rfl⟩ (fun _ => ⟨_, rfl⟩) fun _ => said]
  case respond m b =>
    cases e : s.processes[m]? <;> cases e' : (s.kept m).flagged (handle b) <;> simp only [e, e', Option.elim_none, Option.elim_some] at h ⊢
    refine ?_ <;> first | exact nil (by simp) | exact last h ⟨rfl, rfl⟩ (fun _ => ⟨_, rfl⟩) fun _ => said
    all_goals first | exact nil (by simp) | exact last h ⟨rfl, rfl⟩ (fun _ => ⟨_, rfl⟩) fun _ => said
  case sign m b =>
    cases e : s.processes[m]? <;> cases e' : (s.kept m).revealed (handle b) <;> simp only [e, e', Option.elim_none, Option.elim_some] at h ⊢
    iterate 3 exact nil (by simp)
    unfold signing at h
    split at h <;> rename_i em <;> simp only [em] <;> refine mapped h ⟨rfl, rfl⟩ (fun _ => ⟨_, rfl⟩) fun _ e => ?_
    all_goals
      dsimp only at e
      generalize decode _ = o at e
      cases o
      exacts [absurd e not_fail, said e]
  case reveal m b u c e =>
    cases e : s.processes[m]? <;> cases e' : (s.kept m).committed (handle b) <;> simp only [e, e', Option.elim_none, Option.elim_some] at h ⊢
    iterate 3 exact nil (by simp)
    obtain ⟨y, ey, h⟩ := ok_of_bind h
    rw [ey, bind_tc_ok]
    split at h
    exacts [last h ⟨rfl, rfl⟩ (fun _ => ⟨_, rfl⟩) fun _ => said, absurd h not_fail, early _ h ⟨rfl, rfl⟩]
  case pair m b u c e =>
    cases e : s.processes[m]? <;> cases e' : (s.kept m).committed (handle b) <;> simp only [e, e', Option.elim_none, Option.elim_some] at h ⊢
    iterate 3 exact nil (by simp)
    obtain ⟨y, ey, h⟩ := ok_of_bind h
    rw [ey, bind_tc_ok]
    split at h
    · unfold pairing at h; dsimp only
      split <;> rename_i em
      · rw [if_pos em] at h; exact mapped h ⟨rfl, rfl⟩ (fun _ => ⟨_, rfl⟩) fun _ => said
      · rw [if_neg em] at h; exact mapped h ⟨rfl, rfl⟩ (fun _ => ⟨_, rfl⟩) fun _ => said
    exacts [absurd h not_fail, early _ h ⟨rfl, rfl⟩]
theorem returned_bind {x : Result α} {w : Result β} {γ : Type} (F : α → β → γ) (h : ∀ a, x = ok a → ∃ b, w = ok b) (d : γ) (d' : α) (G : γ → α)
    (h1 : ∀ a b, G (F a b) = a) (h2 : G d = d') : G ((returned (do let a ← x; let b ← w; ok (F a b))).getD d) = (returned x).getD d' := by
  by_cases c : ∃ a, x = ok a
  · obtain ⟨a, rfl⟩ := c
    obtain ⟨b, rfl⟩ := h a rfl
    simp only [bind_tc_ok, returned_ok, Option.getD_some, h1]
  · rw [returned, returned, decode, decode, dif_neg c, dif_neg fun ⟨_, e⟩ => c ((ok_of_bind e).imp fun _ a => a.1)]; exact h2
omit [Form] in
theorem law_dropped {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q') → σ → PMF (R' x × σ))
    (d : (x : Q) → Prog Q' R' (R x)) (e : ∀ x s, ∃ y, ∃ F : R' y → R x, d x = .ask y (fun r => .ret (F r)) ∧ (h' y s).map (fun r => (F r.1, r.2)) = h x s) :
    ∀ (p : Prog Q R α) s, lawWith h' (p.via d) s = lawWith h p s
  | .ret _, _ => rfl
  | .draw p k, s => congrArg p.bind (funext fun b => law_dropped h h' d e (k b) s)
  | .ask x k, s => by
    obtain ⟨y, F, e1, e2⟩ := e x s
    show lawWith h' (Prog.bind (d x) _) s = (h x s).bind _
    rw [e1, ← e2, PMF.bind_map]
    exact congrArg (h' y s).bind (funext fun r => law_dropped h h' d e (k (F r.1)) r.2)
omit [Form] in
theorem law_mapped {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (F : α → β) :
    ∀ (p : Prog Q R α) s, lawWith h (F <$> p) s = (lawWith h p s).map fun r => (F r.1, r.2)
  | .ret a, s => (PMF.pure_map (fun r : α × σ => (F r.1, r.2)) (a, s)).symm
  | .draw p k, s => (congrArg p.bind (funext fun b => law_mapped h F (k b) s)).trans (PMF.map_bind ..).symm
  | .ask x k, s => (congrArg (h x s).bind (funext fun r => law_mapped h F (k r.1) r.2)).trans (PMF.map_bind ..).symm
theorem forgets : Forgets := fun φ ρ κ code k least weak A => by
  refine congrArg mean (funext fun g => ?_)
  have same (vk) (s) : lawWith (host code g) (forget A vk) s = lawWith (Tie.host code g) (A vk) s := law_dropped _ _ _ (by
    rintro (o | y) s
    · exact ⟨.inl o, id, rfl, PMF.map_id _⟩
    · refine ⟨.inr y, Prod.fst, rfl, (PMF.map_comp ..).trans (congrArg (PMF.map · _) (funext fun τ => ?_))⟩
      exact returned_bind (fun z w => ((z.1, w), z.2)) (fun z e => (@agrees _ (code g) φ ρ κ _ _ _ y s z e).imp fun _ a => a.1) _ _
        (fun r => (r.1.1, r.2)) (fun _ _ => rfl) rfl) _ _
  simp only [wins, Tie.wins, same, law_mapped, PMF.map_comp, comp_def]
theorem Seizing.forgets : Seizing.Forgets := fun φ ρ κ code c k least weak A => by
  refine congrArg mean (funext fun g => ?_)
  have same (vk) (s) : lawWith (Seizing.host code g) (Seizing.forget A vk) s = lawWith (Adaptive.host code g) (A vk) s := law_dropped _ _ _ (by
    rintro (o | y | i) ⟨s, B⟩
    · exact ⟨.inl o, id, rfl, PMF.map_id _⟩
    · refine ⟨.inr (.call y), Prod.fst, rfl, (PMF.map_comp ..).trans (congrArg (PMF.map · _) (funext fun τ => ?_))⟩
      let _ := code g
      have one (z) (e : Adaptive.serve g.oracles τ.1 τ.2 y (s, B) = ok z) : ∃ w, (if ∃ j ∈ Adaptive.party (s.runs.map (·.1))
          (s.processes.map (·.2.1)) y, j ∈ B.bad then ok none else reason τ.1 τ.2 y s) = ok w := by
        split
        · exact ⟨_, rfl⟩
        by_cases hn : ∃ p, y = .name p
        · obtain ⟨p, rfl⟩ := hn; exact ⟨_, rfl⟩
        rw [Adaptive.serve_eq _ _ _ fun p e => hn ⟨p, e⟩, if_neg ‹_›] at e
        obtain ⟨x, e, -⟩ := ok_of_bind e
        exact (agrees φ κ _ _ _ y s x e).imp fun _ a => a.1
      refine Eq.trans ?_ (returned_bind (fun z w => ((z.1, w), z.2)) one ((none, none), { s with crashed := true }, B) _
        (fun r => (r.1.1, r.2)) (fun _ _ => rfl) rfl)
      simp only [comp_def]
    · exact ⟨.inr (.corrupt i), id, rfl, PMF.map_id _⟩) _ _
  simp only [Seizing.wins, Adaptive.wins, same]
end Rime.Tie.Told

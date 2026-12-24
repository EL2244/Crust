import ExactSeeds.Robust.Proof.ProgressDefs
/-! Progress: asks that let no batch go on keep digests, values and requests. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress.Flat
open Classical Finset Function Common Engine Setup
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_map leaves_mono)
variable {X : Setup} {μ : X.G.Streams} {st st' st'' : X.St} {m : X.Mem} {s s' s'' : Real X}

/-- The values and the requests stay, and so do batches that have gone on. -/
def Same (st st' : X.St) : Prop :=
  st'.values = st.values ∧ st'.batches.map (·.req) = st.batches.map (·.req) ∧ ∀ b, Going st b → Going st' b
theorem Same.refl (st : X.St) : Same st st := ⟨rfl, rfl, fun _ => id⟩
theorem Same.trans (h : Same st st') (h' : Same st' st'') : Same st st'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, fun b g => h'.2.2 b (h.2.2 b g)⟩
theorem same_of (b : st'.batches = st.batches) (v : st'.values = st.values) : Same st st' := ⟨v, by rw [b], fun _ g => by unfold Going; rwa [b]⟩
theorem same_set {b B B'} (e : st.batches[b]? = some B) (q : B'.req = B.req) (g : B'.going = B.going)
    (k : st'.batches = st.batches.set b B') (v : st'.values = st.values) : Same st st' := by
  have lt := (List.getElem?_eq_some_iff.1 e).1
  refine ⟨v, ?_, fun c ⟨D, hD, d⟩ => ?_⟩
  · rw [k, List.map_set, q]
    refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_set]
    split_ifs with c c'
    · subst c; simp [e]
    · simp [lt] at c'
    · rfl
  · by_cases n : b = c
    · subst n
      obtain rfl : D = B := Option.some.inj (hD.symm.trans e)
      exact ⟨B', k ▸ List.getElem?_set_self lt, g.trans d⟩
    · exact ⟨D, by rw [k, List.getElem?_set_ne n]; exact hD, d⟩
/-- The asks to the rules other than names and the step by which a batch goes on. -/
def Light : Robust.Ask X.Γ X.ρ → Prop
  | .go .. | .name _ | .top _ | .look .. | .audited .. => False
  | _ => True
theorem rules_same {y} (q : Light y) (x : X.St × X.G.tallies.State) : Leaves (fun r => Same x.1 r.2.1) ((holders X μ).rules y x) := by
  refine leaves_map (P := fun r => Same x.1 r.2) ?_ fun _ k => k
  cases y
  case go | name | top | look | audited => exact q.elim
  case join =>
    simp only [memory, host]; split
    · split_ifs <;> exact same_of rfl rfl
    · exact .refl _
  case spoil =>
    simp only [memory, host]; split
    · rename_i e
      exact same_set e (by rfl) (by rfl) rfl rfl
    · exact .refl _
  case verdict =>
    simp only [memory, host]; split
    · rename_i e
      split_ifs
      · exact same_set e (by rfl) (by rfl) rfl rfl
      · exact .refl _
    · exact .refl _
  all_goals exact leaves_mono (Acc.calm_memory (by trivial) _) fun _ k => same_of k.1 k.2.1

/-- Digests and requests stay, and no offer is added. -/
def Still (m : X.Mem) (st : X.St) (r : X.G.Answer X.ρ × Real X) : Prop := r.2.1.digest = m.digest ∧ r.2.1.reqs = m.reqs ∧
  (∀ g y, r.2.1.offers g = some y → m.offers g = some y) ∧ Same st r.2.2.1
theorem closes_still {x : X.St × X.G.tallies.State} (k : Same st x.1) (i au n) : Leaves (Still m st) (closes (holders X μ) m i au n x) := by
  refine leaves_map (P := fun y => Same st y.1) ?_ fun _ e => ⟨rfl, rfl, fun _ _ => id, e⟩
  split_ifs
  · exact k
  · exact leaves_map (rules_same (by trivial) x) fun _ e => k.trans e
theorem speaks_still {x : X.St × X.G.tallies.State} (k : Same st x.1) (i n u last root) :
    Leaves (Still m st) (speaks X.pk (holders X μ) m i n u last root x) := by
  refine leaves_bind (P := fun r : X.G.Packet × X.St × X.G.tallies.State => r.2.1 = x.1) (by exact rfl) ?_
  rintro ⟨y, x₀⟩ e₀
  replace k : Same st x₀.1 := (show x₀.1 = x.1 from e₀) ▸ k
  clear e₀ x
  rename' x₀ => x
  dsimp only
  by_cases c : u.Reveals X.pk.2
  · rw [if_pos c]
    refine leaves_bind (P := fun r : Option X.G.Shown × X.St × X.G.tallies.State => r.2.1 = x.1) (by exact rfl) ?_
    rintro ⟨_ | z, x'⟩ e
    · exact closes_still ((show x'.1 = x.1 from e) ▸ k) ..
    · exact ⟨rfl, rfl, fun _ _ => id, (show x'.1 = x.1 from e) ▸ k⟩
  · rw [if_neg c]
    refine leaves_bind (P := fun r : Option X.G.Dg × X.St × X.G.tallies.State => r.2.1 = x.1) ?_ fun r e => ?_
    swap
    · exact ⟨rfl, rfl, fun _ _ => id, (show r.2.1 = x.1 from e) ▸ k⟩
    cases u.check X.pk.2
    · rfl
    · simp only [Option.elim, parties]
      split_ifs
      · exact leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => rfl
      · rfl
theorem replies_same (i n) (l : List Reply) (a) {x : X.St × X.G.tallies.State} (k : Same st x.1) :
    Leaves (fun r => Same st r.2.1) (l.foldlM (fun s z => (holders X μ).rules (.reply i n z) s.2) (a, x)) := by
  induction l generalizing a x with
  | nil => exact k
  | cons z l ih => rw [List.foldlM_cons]; exact leaves_bind (rules_same (by trivial) x) fun r e => ih r.1 (k.trans e)
theorem takes_still {x : X.St × X.G.tallies.State} (k : Same st x.1) (i n u e root) :
    Leaves (Still m st) (takes (fun z => call (R := Hash.Ans) z) (fun y => pure (X.H y)) X.pk (holders X μ) m i n u e root x) := by
  refine leaves_then fun y => ?_
  split_ifs
  · exact closes_still k ..
  split
  · dsimp only
    split_ifs
    exacts [closes_still k .., speaks_still k ..]
  · refine leaves_then fun ch => ?_
    dsimp only
    split_ifs
    · exact closes_still k ..
    · exact leaves_bind (replies_same _ _ _ _ k) fun r e => And.intro rfl ⟨rfl, fun _ _ => id, e⟩
    · exact leaves_bind (replies_same _ _ _ _ k) fun r e => leaves_mono (speaks_still e _ _ _ _ _) fun _ => id
/-- The asks other than names, offers and the step by which a batch goes on. -/
def Plain : X.G.Ask X.ρ → Prop
  | .go _ | .offer _ | .plain (.name _) => False
  | _ => True
theorem real_still {q} (p : Plain q) (tl) : Leaves (Still m st) (real X μ (.inr q) (m, st, tl)) := by
  have no {y tl} : Still m st (y, m, st, tl) := ⟨rfl, rfl, fun _ _ => id, .refl _⟩
  have any {α : Type} (P : Prog X.G.Hash Hash.Ans α) : Leaves (fun _ => True) P := leaves_all (fun _ => trivial) _
  cases q
  case go | offer => exact p.elim
  case fix =>
    simp only [real, front]
    split_ifs <;> exact ⟨rfl, rfl, fun _ _ => id, .refl _⟩
  case plain y =>
    cases y
    case name => exact p.elim
    case join =>
      exact leaves_map (rules_same (by trivial) _) fun _ e => ⟨rfl, rfl, fun _ _ h => (Option.filter_eq_some_iff.1 h).1, e⟩
    case go | verdict | start | top | look | reply | audit | audited => exact no
    all_goals exact leaves_map (rules_same (by trivial) _) fun _ e => ⟨rfl, rfl, fun _ _ => id, e⟩
  case verdict =>
    refine leaves_bind (rules_same (by trivial) _) ?_
    rintro ⟨z, x⟩ e
    cases z
    case done =>
      refine ⟨?_, ?_, ?_, e⟩ <;> dsimp only <;> split_ifs <;> first | rfl | exact fun _ _ => id
    all_goals exact ⟨rfl, rfl, fun _ _ => id, e⟩
  case start =>
    simp only [real, front]
    split_ifs
    · refine leaves_bind (rules_same (by trivial) _) ?_
      rintro ⟨z, x⟩ e
      cases z
      case done => exact leaves_then fun _ => speaks_still (m := m.add false _) e ..
      all_goals exact ⟨rfl, rfl, fun _ _ => id, e⟩
    · exact no
  case audit =>
    simp only [real, front]
    split
    · refine leaves_bind (rules_same (by trivial) _) ?_
      rintro ⟨z, x⟩ e
      cases z
      case done => exact leaves_then fun _ => speaks_still (m := m.add true _) e ..
      all_goals exact ⟨rfl, rfl, fun _ _ => id, e⟩
    · exact no
  case reply i au n e root list =>
    simp only [real, front]
    split
    · split_ifs
      · refine leaves_bind (P := fun r : Option Prop × X.St × X.G.tallies.State => r.2.1 = st) ?_ fun r k => ?_
        · cases list
          exacts [rfl, leaves_map (any _) fun _ _ => rfl]
        have k : Same st r.2.1 := k ▸ .refl _
        split_ifs
        exacts [closes_still k .., ⟨rfl, rfl, fun _ _ => id, k⟩]
      · refine leaves_bind (P := fun r : Option Prop × X.St × X.G.tallies.State => r.2.1 = st) ?_ fun r k => ?_
        · cases list
          exacts [rfl, leaves_map (any _) fun _ _ => rfl]
        have k : Same st r.2.1 := k ▸ .refl _
        split_ifs
        exacts [closes_still k .., takes_still k _ _ _ _ _]
      · exact takes_still (x := (st, tl)) (.refl _) _ _ _ _ _
    · exact no
  case account =>
    simp only [real, front]
    split_ifs
    · refine leaves_then fun _ => ?_
      split
      · exact no
      · refine leaves_bind (P := fun r : Option X.G.accounts.Talk × X.St × X.G.tallies.State => r.2 = (st, tl)) (leaves_map (any _) fun _ _ => rfl) ?_
        rintro ⟨_ | t, _⟩ rfl
        exacts [⟨rfl, rfl, fun _ _ => id, .refl _⟩, leaves_then fun _ => And.intro rfl ⟨rfl, fun _ _ => id, .refl _⟩]
    · exact no
  case answer =>
    simp only [real, front]
    split_ifs
    · refine leaves_then fun _ => ?_
      split_ifs <;> exact no
    · exact no
end ExactSeeds.Robust.Proof.Progress.Flat

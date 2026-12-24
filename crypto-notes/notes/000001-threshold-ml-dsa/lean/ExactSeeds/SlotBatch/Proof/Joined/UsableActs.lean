import ExactSeeds.SlotBatch.Proof.Joined.UsableFade
import ExactSeeds.SlotBatch.Proof.Joined.RelabelReads
/-! # How an ask on items and runs moves one party -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SlotRuns.Engine (front closes speaks)
open Protocol (Local MayStart)
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_mono leaves_map startAt)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair}
  {streams : J.State → G.H → G.Streams} {st : J.State} {i : G.H} {E : RunReq Γ.N → Option Reply → ℕ → Vec 6 ℤ}
  {p p' : Local Γ.N} {l : List (Option (Bool × G.Sight))}

/-- Each open view has the request of the run with its number. -/
def Tied (l : List (Option (Bool × G.Sight))) (p : Local Γ.N) : Prop :=
  l.length = p.runs.length ∧ ∀ (n : ℕ) b (u : G.Sight), l[n]? = some (some (b, u)) → ∃ x ∈ p.runs[n]?, x.req = u.req
theorem Fades.forward (h : Fades E p p') {n : ℕ} {u} (e : p.runs[n]? = some u) :
    ∃ u', p'.runs[n]? = some u' ∧ u'.req = u.req ∧ (u.live = false → u' = u) := by
  have l : n < p'.runs.length := h.length ▸ (List.getElem?_eq_some_iff.1 e).1
  obtain ⟨w, hw, r, d, -⟩ := h.runs n _ (List.getElem?_eq_getElem l)
  obtain rfl := Option.some.inj (e.symm.trans hw)
  exact ⟨_, List.getElem?_eq_getElem l, r, d⟩
theorem Tied.fades (t : Tied l p) (h : Fades E p p') : Tied l p' :=
  ⟨t.1.trans h.length.symm, fun n b u e =>
    let ⟨_, hx, r⟩ := t.2 n b u e
    let ⟨y, hy, r', _⟩ := h.forward hx
    ⟨y, hy, r'.trans r⟩⟩
theorem Tied.set (t : Tied l p) {n : ℕ} {o : Option (Bool × G.Sight)} (h : ∀ y ∈ o, ∃ x ∈ p.runs[n]?, x.req = y.2.req) :
    Tied (l.set n o) p := by
  refine ⟨by rw [List.length_set, t.1], fun m b u e => ?_⟩
  rw [List.getElem?_set] at e
  split_ifs at e with c d
  · subst c; exact h _ (Option.some.inj e)
  · exact t.2 m b u e
theorem Tied.shut (t : Tied l p) (n : ℕ) : Tied (l.set n none) p := t.set fun _ h => nomatch h

variable (C) in
/-- The party starts the run `r`. -/
def Opens (i : G.H) (reqs : List (BatchReq Γ.N)) (p p' : Local Γ.N) : Prop :=
  ∃ r, i ∉ C ∧ MayStart Γ (alone reqs p) i r ∧ (∀ y ∈ r.attempts ++ r.gates, y.2 < 2 ^ 16) ∧ p' = startAt Γ p r
/-- The asks that a party takes by the order of acts of runs. -/
def Acting (i : G.H) : G.Ask noRule → Prop
  | .plain (.approve j _) | .plain (.closeRun j _) | .plain (.closeAttempt j _) | .plain (.drop j ..) | .plain (.restart j)
  | .start j .. | .approved j .. | .reply j .. => j = i
  | _ => False
/-- The ask starts a run, and the party takes it. -/
def Begins (x : G.Ask noRule) (p p' : Local Γ.N) : Prop := ∃ j r l, x = .start j r l ∧ p' = startAt Γ p r

section Front
variable {m : G.Mem noRule} {n : ℕ} {q : Local Γ.N}
theorem put_runs (x) : (m.put i n x).runs i = (m.runs i).set n x := update_self ..
theorem leaves_closes (f : Fades (hints H a s) p q) (t : Tied l p → Tied (m.runs i) q) :
    Leaves (fun y => Fades (hints H a s) p y.2.2 ∧ (Tied l p → Tied (y.2.1.runs i) y.2.2)) (closes (side H C a s streams st i) m i n q) :=
  leaves_map (rules_fades (x := .closeRun i n) rfl) fun _ h => ⟨f.trans h, fun k => by
    show Tied ((m.put i n none).runs i) _
    rw [put_runs]; exact ((t k).fades h).shut n⟩
theorem leaves_speaks {P : Local Γ.N → Prop} {T : Prop} {pk u last} (f : P q) (t : T → Tied (m.runs i) q)
    (r : T → ∃ x ∈ q.runs[n]?, x.req = u.req) :
    Leaves (fun y => P y.2.2 ∧ (T → Tied (y.2.1.runs i) y.2.2)) (speaks pk (side H C a s streams st i) m i n u last q) :=
  ⟨f, fun k => by
    show Tied ((m.put i n _).runs i) _
    rw [put_runs]
    refine (t k).set fun y h => ?_
    split_ifs at h
    · cases h; exact r k
    · cases h⟩
theorem leaves_fold (zs : List Reply) {y : Protocol.Answer noRule × Local Γ.N} (f : Fades (hints H a s) p y.2) :
    Leaves (fun y => Fades (hints H a s) p y.2)
      (zs.foldlM (fun y z => (side H C a s streams st i).rules (.reply i n z) y.2) y) := by
  induction zs generalizing y with
  | nil => exact f
  | cons z zs ih => rw [List.foldlM_cons]; exact leaves_bind (rules_fades (x := .reply i n z) rfl) fun _ h => ih (f.trans h)

theorem leaves_front {x : G.Ask noRule} (hx : Acting i x) (m : G.Mem noRule) (p : Local Γ.N) :
    Leaves (fun y => (Fades (hints H a s) p y.2.2 ∨ Opens C i (st.party i).mem.reqs p y.2.2 ∧ Begins x p y.2.2) ∧
      (Tied (m.runs i) p → Tied (y.2.1.runs i) y.2.2))
      (front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) oracle (fun z => pure (H z)) (a, image a.2 s)
        (side H C a s streams st i) (.inr x) (m, p)) := by
  have same {o : G.Answer noRule} : Leaves (fun y : G.Answer noRule × G.Mem noRule × Local Γ.N =>
      (Fades (hints H a s) p y.2.2 ∨ Opens C i (st.party i).mem.reqs p y.2.2 ∧ Begins x p y.2.2) ∧
      (Tied (m.runs i) p → Tied (y.2.1.runs i) y.2.2)) (pure (o, m, p) : J.Code _) := ⟨.inl (.refl p), id⟩
  have weak {g : J.Code (G.Answer noRule × G.Mem noRule × Local Γ.N)}
      (h : Leaves (fun y => Fades (hints H a s) p y.2.2 ∧ (Tied (m.runs i) p → Tied (y.2.1.runs i) y.2.2)) g) :=
    leaves_mono (P' := fun y => (Fades (hints H a s) p y.2.2 ∨ Opens C i (st.party i).mem.reqs p y.2.2 ∧ Begins x p y.2.2) ∧
      (Tied (m.runs i) p → Tied (y.2.1.runs i) y.2.2)) h fun _ k => ⟨.inl k.1, k.2⟩
  cases x with
  | plain y =>
    cases y <;> simp only [Acting] at hx <;> subst hx <;> simp only [front]
    case closeRun n =>
      exact leaves_map (rules_fades (x := .closeRun _ n) rfl) fun _ h => ⟨.inl h, fun k => by
        show Tied ((m.put _ n none).runs _) _
        rw [put_runs]; exact (k.fades h).shut n⟩
    case restart j =>
      refine leaves_map (rules_fades (x := .restart j) rfl) fun _ h => ⟨.inl h, fun k => ?_⟩
      show Tied (update m.runs j _ j) _
      rw [update_self]
      exact ⟨by rw [List.length_map]; exact (k.fades h).1, fun n b u e => by simp [List.getElem?_replicate] at e⟩
    all_goals exact leaves_map (rules_fades (by exact rfl)) fun _ h => ⟨.inl h, fun k => k.fades h⟩
  | start j r l =>
    obtain rfl : j = i := hx
    simp only [front]
    by_cases c : r.attempts.length ≤ G.most ∧ r.gates.length ≤ G.most ∧ ∀ y ∈ r.attempts ++ r.gates, y.2 < 2 ^ 16
    · rw [if_pos c]
      refine leaves_bind (rules_start r) ?_
      rintro ⟨o, q⟩ (⟨rfl, hc, may, rfl⟩ | ⟨rfl, rfl⟩)
      · refine leaves_then fun g => ?_
        have o : Fades (hints H a s) p (startAt Γ p r) ∨
            Opens C j (st.party j).mem.reqs p (startAt Γ p r) ∧ Begins (.start j r l) p (startAt Γ p r) :=
          .inr ⟨⟨r, hc, may, c.2.2, rfl⟩, j, r, l, rfl, rfl⟩
        have last (k : Tied (m.runs j) p) : ∃ x ∈ (startAt Γ p r).runs[(m.runs j).length]?, x.req = r :=
          ⟨_, by rw [k.1]; exact List.getElem?_concat_length, rfl⟩
        have t (k : Tied (m.runs j) p) : Tied (update m.runs j (m.runs j ++ [some (false, m.first r l g)]) j) (startAt Γ p r) := by
          rw [update_self]
          refine ⟨by simp [startAt, k.1], fun n b u e => ?_⟩
          rcases lt_or_ge n (m.runs j).length with d | d
          · rw [List.getElem?_append_left d] at e
            obtain ⟨x, hx, e⟩ := k.2 n b u e
            exact ⟨x, by rw [Option.mem_def, ← hx]; exact List.getElem?_append_left (k.1 ▸ d), e⟩
          · rw [List.getElem?_append_right d] at e
            obtain ⟨z, e⟩ := List.getElem?_eq_some_iff.1 e
            obtain rfl : n = (m.runs j).length := by simp at z; omega
            simp only [List.getElem_singleton, Option.some.injEq, Prod.mk.injEq] at e
            exact e.2 ▸ last k
        split_ifs
        · exact ⟨o, t⟩
        · exact leaves_speaks (P := fun q => Fades (hints H a s) p q ∨
            Opens C j (st.party j).mem.reqs p q ∧ Begins (.start j r l) p q) o t last
      · exact same
    · rw [if_neg c]; exact same
  | approved j n y =>
    obtain rfl : j = i := hx
    simp only [front]; split
    · rename_i u hu
      refine weak (leaves_bind (P := fun y : Prop × Local Γ.N => y.2 = p) (show p = p from rfl) ?_)
      rintro ⟨ok, q⟩ rfl
      dsimp only
      split_ifs
      · refine leaves_bind (rules_fades (x := .approved j n) rfl) fun y h => ?_
        exact leaves_speaks (P := Fades (hints H a s) q) h (fun k => k.fades h) fun k => (k.fades h).2 n _ u hu
      · exact leaves_closes (.refl _) id
    · exact same
  | reply j n e y =>
    obtain rfl : j = i := hx
    simp only [front]; split
    · rename_i u hu
      have rest (ok : Prop) : Leaves (fun y => Fades (hints H a s) p y.2.2 ∧ (Tied (m.runs j) p → Tied (y.2.1.runs j) y.2.2))
          (if ¬ ok then closes (side H C a s streams st j) m j n p else do
          let y : G.Dg × G.Coins ← oracle (.chain (u.round + 1) u.g (u.keep (image a.2 s) e))
          if u.Stops (image a.2 s) y.2 then closes (side H C a s streams st j) m j n p else do
            let ch ← Protocol.challenges Γ (fun z => pure (H z)) (a, image a.2 s) u.req
              (u.view ++ [u.said (image a.2 s) (u.keep (image a.2 s) e)])
            let l ← (u.replies (image a.2 s) (u.keep (image a.2 s) e) ch).foldlM
              (fun y z => (side H C a s streams st j).rules (.reply j n z) y.2) (.done, p)
            let v := u.next (image a.2 s) (u.keep (image a.2 s) e) ch y
            if v.step (image a.2 s) = .stop then pure (.stopped, m.put j n none, l.2)
            else speaks (a, image a.2 s) (side H C a s streams st j) m j n v l.1 l.2) := by
        split_ifs
        · refine leaves_then fun y => ?_
          split_ifs
          · exact leaves_closes (.refl _) id
          · refine leaves_then fun ch => leaves_bind (leaves_fold _ (.refl p)) fun l h => ?_
            dsimp only
            split_ifs
            · exact ⟨h, fun k => by
                show Tied ((m.put j n none).runs j) _
                rw [put_runs]; exact (k.fades h).shut n⟩
            · exact leaves_speaks (P := Fades (hints H a s) p) h (fun k => k.fades h) fun k => (k.fades h).2 n _ u hu
        · exact leaves_closes (.refl _) id
      refine weak ?_
      split_ifs
      · exact rest True
      · cases y with
        | none => exact rest False
        | some y => exact rest _
    · exact same
  | _ => exact hx.elim
end Front

/-- After such an ask only party `i` has moved, and its books stand. -/
theorem leaves_acts {x : G.Ask noRule} (hx : Acting i x) : Leaves (fun y => ∃ mind sights,
    y.2 = st.put i { st.party i with mind := mind, sights := sights } ∧
    (Fades (hints H a s) (st.party i).mind mind ∨ Opens C i (st.party i).mem.reqs (st.party i).mind mind) ∧
    (Tied (st.party i).sights (st.party i).mind → Tied sights mind)) (acts H C a s streams st i x) :=
  leaves_map (leaves_front hx _ _) fun _ h => ⟨_, _, rfl, h.1.imp_right And.left, h.2⟩
/-- Open views and runs have slots that the party admits. -/
def Planned (books : List J.Book) (l : List (Option (Bool × G.Sight))) (p : Local Γ.N) : Prop :=
  (∀ o ∈ l, ∀ y ∈ o, Admits books y.2.req y.2.plan) ∧ ∀ u ∈ p.runs, ∃ l, Admits books u.req l
theorem leaves_planned {x : G.Ask noRule} (hx : Acting i x) (ok : ∀ j r l, x = .start j r l → Admits (st.party i).books r l) :
    Leaves (fun y => Planned (st.party i).books (st.party i).sights (st.party i).mind →
      Planned (st.party i).books (y.2.party i).sights (y.2.party i).mind) (acts H C a s streams st i x) := by
  by_cases k : Planned (st.party i).books (st.party i).sights (st.party i).mind
  swap
  · exact leaves_all (fun _ c => (k c).elim) _
  have plain : Label.Plain (fun u => Admits (st.party i).books u.req u.plan) (st.party i).mem i x := by
    cases x with
    | plain y => cases y <;> first | exact hx.elim | exact hx | trivial
    | start j r l => exact ⟨hx, fun _ => ok _ _ _ rfl⟩
    | approved | reply => exact hx
    | _ => exact hx.elim
  have stable : Label.Stable fun u : G.Sight => Admits (st.party i).books u.req u.plan := fun u v e e' o => by
    dsimp only at o ⊢
    rwa [e, e'.2]
  have old : Label.Open (fun u => Admits (st.party i).books u.req u.plan) ((st.party i).mem.runs i) :=
    fun b u m => k.1 _ m (b, u) rfl
  refine leaves_map (Label.leaves_and (leaves_front hx _ _) (Label.front_open _ _ _ _ stable old plain _)) fun y ⟨⟨f, _⟩, o⟩ _ => ?_
  simp only [State.put, update_self]
  refine ⟨fun z m w e => o w.1 w.2 (e ▸ m), fun u m => ?_⟩
  rcases f with f | ⟨-, j, r, l, e, q⟩
  · obtain ⟨n, e⟩ := List.getElem?_of_mem m
    obtain ⟨w, e', q, -⟩ := f.runs n u e
    exact q ▸ k.2 w (List.mem_of_getElem? e')
  · rw [q] at m
    rcases List.mem_append.1 m with m | m
    · exact k.2 u m
    · rw [List.mem_singleton.1 m]; exact ⟨l, ok j r l e⟩
end ExactSeeds.SlotBatch.Joined.Proof

import ExactSeeds.Joined.Witness.ControlsUnused
/-! # Control: in play, no run names an attempt that gave no output -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common Setup Proof
open Shares (Engine)
open Protocol (Local)
open ExactSeeds.Proof (leaves_mono leaves_map leaves_then leaves_bind joinAt startAt)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair}

variable (C) in
/-- Ready attempts and those of runs gave output, a batch that waits has no result, and corrupt parties keep no books. -/
structure Clean (i : G.H) (p : J.Party) : Prop where
  ready : ∀ x, p.mind.ready x = true → Gave p.books .low x
  runs : ∀ u ∈ p.mind.runs, ∀ x ∈ u.req.attempts, Gave p.books .low x
  waits : ∀ (n : ℕ) (B : J.Book), p.books[n]? = some B → p.mind.joined n = some true → B.out = none
  honest : i ∈ C → p.books = []

theorem fades_runs {E} {p p' : Local Γ.N} (f : Fades E p p') {u'} (h : u' ∈ p'.runs) : ∃ u ∈ p.runs, u'.req = u.req := by
  obtain ⟨n, hn⟩ := List.getElem?_of_mem h
  obtain ⟨u, hu, e, -⟩ := f.runs n u' hn
  exact ⟨u, List.mem_of_getElem? hu, e⟩

theorem clean_moved {st st' : J.State} (m : Moved H C a s st st') (h : ∀ i, Clean C i (st.party i)) (j) : Clean C j (st'.party j) := by
  cases m with
  | same => exact h j
  | fix => exact h j
  | salt i n =>
    refine put_all (P := Clean C) h ?_ j
    exact ⟨(h i).1, (h i).2, (h i).3, (h i).4⟩
  | start i x r rid _ hi _ =>
    have keep {y} (g : Gave (st.party i).books .low y) :
        Gave ((st.party i).books ++ [⟨x, (st.party i).salts, rid, r, none⟩]) .low y := by
      obtain ⟨B, hB, g⟩ := g
      exact ⟨B, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hB).1).trans hB, g⟩
    refine put_all (P := Clean C) h ?_ j
    refine ⟨fun y e => keep ((h i).ready y e), fun u hu y hy => keep ((h i).runs u hu y hy), fun n B hB w => ?_, fun c => (hi c).elim⟩
    by_cases c : n < (st.party i).books.length
    · exact (h i).waits n B ((List.getElem?_append_left c).symm.trans hB) (by simpa [joinAt, update_of_ne c.ne] using w)
    · obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 hB
      simp [List.getElem_append, c]
  | ends i b B out w e =>
    have hi : i ∉ C := fun c => by simp [(h i).honest c] at e
    have l := (List.getElem?_eq_some_iff.1 e).1
    have keep {y} (g : Gave (st.party i).books .low y) : Gave ((st.party i).books.set b { B with out := out }) .low y := by
      obtain ⟨B', hB', o, ho, g⟩ := g
      have ne : b ≠ y.1 := fun c => by
        subst c
        obtain rfl : B' = B := Option.some.inj (Eq.trans (Eq.symm hB') e)
        simp [(h i).waits _ _ e w] at ho
      exact ⟨B', (List.getElem?_set_ne ne).trans hB', o, ho, g⟩
    have f : Fades 0 ((st.party i).mind.verdict b B.req out.isSome) (ended C i (st.party i).mind b B out) := by
      unfold ended; rw [if_pos hi]; exact fades_sweeps _ _
    refine put_all (P := Clean C) h ⟨fun y r => ?_, fun u hu y hy => ?_, fun n B' hB' w' => ?_, fun c => (hi c).elim⟩ j
    · have v := f.ready y r
      simp only [Local.verdict] at v
      split_ifs at v with c
      · obtain ⟨y₁, n⟩ := y
        obtain ⟨pass, rfl, lt⟩ := c
        obtain ⟨o, rfl⟩ := Option.isSome_iff_exists.1 pass
        refine ⟨{ B with out := some o }, List.getElem?_set_self l, o, rfl, unused_ready (i := i) (b := y₁) (p := (st.party i).mind) lt ?_⟩
        simpa [ended, hi] using r
      · exact keep ((h i).ready y v)
    · obtain ⟨u₀, h₀, q⟩ := fades_runs f hu
      exact keep ((h i).runs u₀ h₀ y (q ▸ hy))
    · have v := f.joined n w'
      have ne : n ≠ b := fun c => by simp [Local.verdict, c] at v
      exact (h i).waits n B' ((List.getElem?_set_ne ne.symm).symm.trans hB') (by simpa [Local.verdict, update_of_ne ne] using v)
  | acts i mind sights m _ =>
    refine put_all (P := Clean C) h ?_ j
    rcases m with f | ⟨r, -, may, -, rfl⟩
    · refine ⟨fun y r => (h i).ready y (f.ready y r), fun u hu y hy => ?_, fun n B hB w => (h i).waits n B hB (f.joined n w), (h i).4⟩
      obtain ⟨u₀, h₀, q⟩ := fades_runs f hu
      exact (h i).runs u₀ h₀ y (q ▸ hy)
    · refine ⟨fun y e => (h i).ready y ?_, fun u hu y hy => ?_, (h i).3, (h i).4⟩
      · simp only [startAt] at e
        split_ifs at e
        exact e
      · rcases List.mem_append.1 hu with hu | hu
        · exact (h i).runs u hu y hy
        · obtain rfl := List.mem_singleton.1 hu
          exact (h i).ready y (may.2.2.2.2.2.2.2.2.1 y hy)

theorem clean_serve {α : Type} (streams) (B : J.Caller α) {st : J.State} (h : ∀ i, Clean C i (st.party i)) :
    Leaves (fun r => ∀ i, Clean C i (r.2.party i)) (B.serve (host H C a s streams) st) := by
  induction B generalizing st with
  | ret => exact h
  | draw _ _ ih => exact fun b => ih b h
  | ask c k ih => exact leaves_bind (host_moved c st) fun r m => ih r.1 (clean_moved m h)
theorem leaves_aside {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z') → PMF (V' z)} {P : α → Prop}
    {p : Prog (Z ⊕ Z') (Two V V') α} (h : Leaves P p) : Leaves P (aside ν p) := by
  refine leaves_map (P := fun r => P r.1) ?_ fun _ h => h
  generalize (fun _ => none : (z : Z') → Option (V' z)) = T
  induction p generalizing T with
  | ret => exact h
  | draw _ _ ih => exact fun b => ih b (h b) T
  | ask c k ih => exact leaves_then fun r => ih r.1 (h r.1) r.2

/-- **In play, each run is on attempts that gave output,** for each program against the parties and on all answers of the engine and
the oracles. -/
theorem runs_gave (H : Bytes → Out) (C : Finset G.H) (a : Rho × Mat) (s : Pair) {α : Type} (B : J.Caller α) :
    Leaves (fun r : α × J.State => ∀ i, ∀ u ∈ (r.2.party i).mind.runs, ∀ x ∈ u.req.attempts,
      ∃ K ∈ (r.2.party i).books[x.1]?, ∃ o ∈ K.out, J.gives K.x o.shown .low x.2) (play H C a s B) :=
  leaves_then fun _ => leaves_mono (leaves_aside (clean_serve _ B fun _ =>
    ⟨fun _ e => (nomatch e), fun _ e => (nomatch e), fun _ _ e => (nomatch e), fun _ => rfl⟩)) fun _ h i => (h i).runs
end ExactSeeds.Joined.Witness

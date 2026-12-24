import ExactSeeds.Robust.Proof.Join.UsableMoved
import ExactSeeds.Robust.Proof.Join.UsableMarks
/-! # Books and runs only grow, and a run that has sent Release is closed -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Classical Finset Function Common Setup
open ExactSeeds.Proof (leaves_mono)
open Robust.Proof (challenges_eq)

section One
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {a : Rho × Mat} {s : Pair}
  {st st' : J.State} {E : Request Γ → Option Reply → ℕ → Vec 6 ℤ} {p p' : Local Γ}
theorem keeps_of_eq (e : p'.runs = p.runs) : KeepsRuns p p' := fun u hu => ⟨u, e ▸ hu, rfl, fun _ => rfl⟩
theorem Fades.quiet (h : Fades E p p') (q : ∀ u ∈ p.runs, Ceased E u) : ∀ u ∈ p'.runs, Ceased E u := fun _ hu =>
  let ⟨_, e⟩ := List.getElem?_of_mem hu
  let ⟨u, e', _, _, k⟩ := h.runs _ _ e
  k (q u (List.mem_of_getElem? e'))
/-- Each step keeps the runs of each party. -/
theorem Moved.runs (m : Moved H a s st st') (j) : KeepsRuns (st.party j).mind (st'.party j).mind := by
  have r (q : J.Party) : KeepsRuns q.mind q.mind := keeps_of_eq rfl
  cases m with
  | same | fix => exact r _
  | salt | start | hears => exact put_rel (P := fun q q' => KeepsRuns q.mind q'.mind) r (by exact keeps_of_eq rfl) j
  | ends i b B out =>
    obtain ⟨q, e, f⟩ := ended_runs (E := hints H a s) (i := i) (st.party i).mind b B out
    exact put_rel (P := fun q q' => KeepsRuns q.mind q'.mind) r (fun u hu => f.keeps u (e ▸ hu)) j
  | acts i mind notes tally h =>
    refine put_rel (P := fun q q' => KeepsRuns q.mind q'.mind) r ?_ j
    rcases h with h | ⟨r, -, -, -, rfl⟩
    exacts [h.keeps, fun u hu => ⟨u, List.mem_append_left _ hu, rfl, fun _ => rfl⟩]
/-- Each step keeps the inputs and requests in the books, and only a batch on which the party waits gets a result. -/
theorem Moved.books (m : Moved H a s st st') (j) : ∀ (n : ℕ) (B : J.Book), (st.party j).books[n]? = some B →
    ∃ B' ∈ (st'.party j).books[n]?, B'.x = B.x ∧ B'.req = B.req ∧ ((st.party j).mind.joined n ≠ some true → B'.out = B.out) := by
  let P (q q' : J.Party) := ∀ (n : ℕ) (B : J.Book), q.books[n]? = some B →
    ∃ B' ∈ q'.books[n]?, B'.x = B.x ∧ B'.req = B.req ∧ (q.mind.joined n ≠ some true → B'.out = B.out)
  have r (q : J.Party) : P q q := fun _ B e => ⟨B, e, rfl, rfl, fun _ => rfl⟩
  cases m with
  | same | fix => exact r _
  | salt i | acts i => exact put_rel (P := P) r (by exact r (st.party i)) j
  | start i =>
    exact put_rel (P := P) r (fun n B e => ⟨B, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e, rfl, rfl,
      fun _ => rfl⟩) j
  | hears i b B _ w e | ends i b B _ w e =>
    refine put_rel (P := P) r (fun n B' e' => ?_) j
    by_cases c : b = n
    · subst c
      obtain rfl := Option.some.inj (e.symm.trans e')
      exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1, rfl, rfl, fun k => (k w).elim⟩
    · exact ⟨B', (List.getElem?_set_ne c).trans e', rfl, rfl, fun _ => rfl⟩
theorem Moved.known (m : Moved H a s st st') (k : st.known ≠ none) : st'.known = st.known := by
  cases m with
  | fix _ h => exact (k h).elim
  | _ => rfl
theorem Moved.quiet (m : Moved H a s st st') (q : ∀ j, ∀ u ∈ (st.party j).mind.runs, Ceased (hints H a s) u) (j) :
    ∀ u ∈ (st'.party j).mind.runs, Ceased (hints H a s) u := by
  let P (_ : G.H) (q : J.Party) := ∀ u ∈ q.mind.runs, Ceased (hints H a s) u
  cases m with
  | same | fix => exact q j
  | salt i | start i | hears i => exact put_all (P := P) q (by exact q i) j
  | ends i b B out =>
    obtain ⟨q', e, f⟩ := ended_runs (E := hints H a s) (i := i) (st.party i).mind b B out
    exact put_all (P := P) q (f.quiet (e ▸ q i)) j
  | acts i mind notes tally h =>
    refine put_all (P := P) q ?_ j
    rcases h with h | ⟨r, -, -, -, rfl⟩
    · exact h.quiet (q i)
    · intro u hu
      rcases List.mem_append.1 hu with k | k
      · exact q i u k
      · rw [List.mem_singleton.1 k]
        intro _ b e
        cases e
theorem Moved.attempts (m : Moved H a s st st') : st.attempts ≤ st'.attempts :=
  attempts_mono fun j _ hB =>
    let ⟨n, e⟩ := List.getElem?_of_mem hB
    let ⟨B', e', x, _⟩ := m.books j n _ e
    ⟨B', List.mem_of_getElem? e', x⟩
end One

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {st st' : (J a.2).State}
theorem closed_iff {p : (J a.2).Party} : Closed H a s p ↔ ∀ u ∈ p.mind.runs, Ceased (hints H a s) u := by
  refine forall₂_congr fun u _ => forall_congr' fun _ => ⟨fun h b => h _ b (challenges_eq (hH := fun _ => rfl) ..), ?_⟩
  intro h c b e
  cases (challenges_eq (H := H) (hH := fun _ => rfl) ..).symm.trans e
  exact h b
theorem Moved.grows (m : Moved H a s st st')
    (w : ∀ i (n : ℕ) (B : (J a.2).Book), (st.party i).books[n]? = some B → (st.party i).mind.joined n = some true → B.out = none) :
    Grows st st' :=
  ⟨m.known, fun i n B e =>
    let ⟨B', e', x, r, o⟩ := m.books i n B e
    ⟨B', e', x, r, fun k => o fun j => k (w i n B e j)⟩, m.runs⟩
theorem Moved.closed (m : Moved H a s st st') (h : ∀ i, Closed H a s (st.party i)) (i) : Closed H a s (st'.party i) :=
  closed_iff.2 (m.quiet (fun j => closed_iff.1 (h j)) i)
/-- Each call keeps books, runs and the known streams, on all answers of the batches and the oracles. -/
theorem hostGrows (hid streams) (c : (J a.2).Calls)
    (w : ∀ i (n : ℕ) (B : (J a.2).Book), (st.party i).books[n]? = some B → (st.party i).mind.joined n = some true → B.out = none) :
    Leaves (fun r => Grows st r.2) (Setup.host H a s hid streams c st) := leaves_mono (host_moved c st) fun _ m => m.grows w
/-- Each call keeps the runs that have sent Release closed. -/
theorem hostClosed (hid streams) (c : (J a.2).Calls) (h : ∀ i, Closed H a s (st.party i)) :
    Leaves (fun r => ∀ i, Closed H a s (r.2.party i)) (Setup.host H a s hid streams c st) :=
  leaves_mono (host_moved c st) fun _ m => m.closed h

theorem bad_stays (T : TidyStays) : Stays := by
  intro Γ G J h H E cap a s hid S F c u bad r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have flags {F : Flags (J a.2) → Prop} (keep : ∀ c (w : (J a.2).Inner' (h a.2) × Flags (J a.2)),
      ∀ r ∈ (LowerBounds.Exact.law (watch c w)).support, F w.2 → F r.2.2)
      (f : F u.2.2.2) : F y.2.2.2 := by
    refine lawWith_inv (Inv := fun v : Tapes (J a.2) × (J a.2).Inner' (h a.2) × Flags (J a.2) => F v.2.2) (fun x v hv z hz => ?_) _ f y hy
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    exact lawWith_inv (Inv := fun v : (J a.2).Inner' (h a.2) × Flags (J a.2) => F v.2) (fun x v hv z hz => keep x v z hz hv) _ hv w hw
  rcases bad with b | b | b
  · exact .inl (flags (F := (·.clash)) (fun c w r hr => (T _ _ _ _ _ S c w r hr).1) b)
  · exact .inr (.inl (flags (F := (·.missed)) (fun c w r hr => (T _ _ _ _ _ S c w r hr).2.1) b))
  · exact .inr (.inr (b.trans_le (lawWith_leaves (quiet_moved c u.1) _ y hy).attempts))
end ExactSeeds.Robust.Join.Proof

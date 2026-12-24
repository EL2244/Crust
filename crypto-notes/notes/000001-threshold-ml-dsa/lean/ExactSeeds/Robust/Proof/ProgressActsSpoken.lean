import ExactSeeds.Robust.Proof.ProgressActsDefs
/-! Progress: a party that sends a round stays mirrored, and has spoken on the view. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
variable {Y : Scene} {m : Y.X.Mem} {w w' : Desk Y} {u v : Y.G.Sight} {e : Y.G.Msg} {y : Y.G.Dg × Y.G.Coins} {j : Y.G.H} {n : ℕ}
  {z : Y.G.Answer Y.ρ} {root : Option Y.G.Dg} {list : Option (Y.G.H → Y.G.Shown)} {E : Y.G.H → Y.G.Shown} {r : Request Y.Γ}
variable {p p' : Own Y} {b : ℕ} {ρ : Y.G.Dg} {o : Y.G.H → Y.G.Answer Y.ρ} {h : Pledge Y}
theorem Speaks.length (S : Speaks n v ρ z j p p') (au : Bool) : (p'.tasks au).length = (p.tasks au).length := by
  rw [S.tasks]
  by_cases e : au = v.au
  · rw [e, update_self, List.length_set]
  · rw [update_of_ne e]
theorem Mirror.note_out (k : Mirror m b j p) (hj : j ∉ v.O) : Mirror (m.note v o) b j p :=
  ⟨⟨k.counted.tasks, k.counted.runs, k.counted.opened⟩, k.trail.trans (if_pos hj).symm, k.seats, k.audits⟩
theorem Speaks.mirror (S : Speaks n v ρ (o j) j p p') (k : Mirror m b j p) (hn : n = newest m v.au j) (hj : j ∈ v.O) :
    Mirror (m.note v o) b j p' := by
  refine ⟨⟨fun au => (S.length au).trans (k.counted.tasks au), S.party ▸ k.counted.runs, S.opened ▸ k.counted.opened⟩, ?_, ?_,
    S.party ▸ k.audits⟩
  · by_cases q : v.Reveals Y.X.t
    · obtain ⟨s, full, -, e, tr, -⟩ := S.reveal q
      simp only [Mem.note, if_neg (not_not.2 hj), e, tr, k.trail, hn]
    · obtain ⟨x, d, e, tr, -⟩ := S.send q
      simp only [Mem.note, if_neg (not_not.2 hj), e, tr, k.trail, hn]
  · intro g hg
    by_cases q : v.Reveals Y.X.t
    · obtain ⟨s, full, hs, -, tr, st⟩ := S.reveal q
      have old : p.seat g ≠ none := by
        by_cases e : g = v.prev
        · rw [e, hs]; nofun
        · rwa [st, update_of_ne e] at hg
      obtain ⟨w, hw, e⟩ := k.seats g old
      refine ⟨_, tr ▸ List.mem_append_left _ (List.mem_map_of_mem hw), ?_⟩
      split_ifs <;> exact e
    · obtain ⟨x, d, -, tr, no, yes⟩ := S.send q
      by_cases e : g = v.g
      · exact ⟨⟨n, v, x, none⟩, tr ▸ by simp, e.symm⟩
      have old : p.seat g ≠ none := by
        rcases c : v.check Y.X.t with _ | c'
        · rwa [no c] at hg
        · obtain ⟨_, _, st, -⟩ := yes c' c
          rwa [st, update_of_ne e] at hg
      obtain ⟨w, hw, e⟩ := k.seats g old
      exact ⟨w, tr ▸ List.mem_append_left _ hw, e⟩
theorem Speaks.spoken (S : Speaks n v ρ z j p p') (lt : n < (p.tasks v.au).length)
    (run : ∀ r, v.key = .inl r → ∃ live : Bool, p.party.runs[n]? = some ⟨r, v.view, live⟩ ∧ (live ↔ v.Goes Y.X.t))
    (list : ∀ l, v.key = .inr l → p.opened[n]? = some (l.map (·.name)))
    (rev : v.Reveals Y.X.t → ∀ s, p.seat v.prev = some s → s.frame.P = v.O ∧ (∀ c, c ∈ s.frame.rings ↔ ∃ x ∈ h.1, x.Uses c) ∧
      ¬ s.listed ∧ ¬ s.gone ∧ Y.T (.tally (.root v.prev h.2)) = some ρ ∧ h.2 j ≠ none ∧
      Y.T (.tally (.commit v.prev j s.m s.salt)) = h.2 j) : Spoken n v z h j p' where
  task := by rw [S.tasks, update_self, List.getElem?_set_self lt]
  run := S.party ▸ run
  list := S.opened ▸ list
  reveal q := by
    obtain ⟨s, full, hs, e, -, st⟩ := S.reveal q
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := rev q s hs
    exact ⟨_, { s with root := some ρ, full := full }, ρ, e, by rw [st, update_self], a₁, a₂, rfl, rfl, a₃, a₄, a₅, a₆, a₇⟩
  send q := by
    obtain ⟨k, d, e, -, -, yes⟩ := S.send q
    refine ⟨k, d, e, fun x c => ?_⟩
    obtain ⟨en, salt, st, a₁, a₂⟩ := yes x c
    exact ⟨_, by rw [st, update_self], rfl, rfl, id, id, a₁, a₂⟩
theorem after_round (a : Y.X.After u v) : u.round ≤ v.round := by
  induction a with
  | refl => exact le_rfl
  | tail _ f ih => rw [follows_round f]; omega
/-- One request to each member of a set with an honest member, where each act gives a fact on the desk. -/
theorem toAll_last {S : Finset Y.G.H} {x} (I M : Desk Y → Prop) (K : Y.G.H → Y.G.Answer Y.ρ → Own Y → Prop)
    (step : ∀ j ∈ S \ Y.X.C, ∀ w₁ y w₂, I w₁ → Apart univ w w₁ → w₁.own j = w.own j → Asks (x j) w₁ y w₂ →
      I w₂ ∧ Apart {j} w₁ w₂ ∧ K j y (w₂.own j) ∧ M w₂)
    (start : I w) (run : Runs (toAll Y.H Y.E S x) w o w') (ne : (S \ Y.X.C).Nonempty) :
    I w' ∧ Apart (S \ Y.X.C) w w' ∧ (∀ j ∈ S \ Y.X.C, K j (o j) (w'.own j)) ∧ M w' := by
  obtain ⟨⟨a, b, c⟩, k, -⟩ := runs_toAll (fun D w₁ => I w₁ ∧ Apart D w w₁ ∧ (D.Nonempty → M w₁)) (fun j y w₁ => K j y (w₁.own j))
    (fun D j w₁ y w₂ _ hj nj ⟨i, ap, _⟩ a => by
      obtain ⟨i', ap', k, mm⟩ := step j hj w₁ y w₂ i (ap.mono (subset_univ _)) (ap.others j nj) a
      refine ⟨⟨i', (ap.mono (subset_insert _ _)).trans (ap'.mono (by simp)), fun _ => mm⟩, k, fun l hl y' kl => ?_⟩
      rwa [ap'.others l (by simpa using fun e : l = j => nj (e ▸ hl))]) ⟨start, .refl _ _, by simp⟩ run
  exact ⟨a, b, k, c ne⟩
end ExactSeeds.Robust.Proof.Progress

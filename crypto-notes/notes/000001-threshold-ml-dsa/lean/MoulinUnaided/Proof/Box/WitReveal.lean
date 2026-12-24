import MoulinUnaided.Proof.Box.WitBase
open Moulin
noncomputable section
namespace MoulinUnaided.Box.Wit
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {O : Table} {s s' s'' : State G} {r : ℕ} {j h : Party G} {u : Run G} {P D : Finset (Party G)}
  {L : Seen G} {y : Ln → F} {yq : Listed G} {σ : Party G → F} {k : Party G → Then G}
  {A A' : Party G → PartyRun G} {T T' : Party G → List (Tag G)} {R R' Q Q' : Party G → List (Party G × StoredShare)}

abbrev nil {γ : Type} : Party G → List γ := fun _ => []
theorem Next.trans (a : Next s s' r D A T R Q) (b : Next s' s'' r D A' T' R' Q') :
    Next s s'' r D A' (fun j => T' j ++ T j) (fun j => R' j ++ R j) fun j => Q' j ++ Q j := by
  have join {γ : Type} {l l' l'' : List γ} {t t' : Party G → List γ} (e : ∀ x, x ∈ l' ↔ x ∈ l ∨ ∃ j ∈ D, x ∈ t j)
      (e' : ∀ x, x ∈ l'' ↔ x ∈ l' ∨ ∃ j ∈ D, x ∈ t' j) (x : γ) : x ∈ l'' ↔ x ∈ l ∨ ∃ i ∈ D, x ∈ t' i ++ t i := by
    simp only [e', e, List.mem_append, and_or_left, exists_or]; rw [or_assoc, or_comm (a := ∃ j ∈ D, x ∈ t j)]
  refine ⟨a.same.trans b.same, fun j => ?_, join a.tags b.tags, join a.recs b.recs, join a.reports b.reports⟩
  rw [b.member, a.member]; split_ifs <;> rfl
theorem Fresh.run (f : Fresh s s' r D j) (hu : s.runs[r]? = some u) : s'.runs[r]? = some u := f.same.runs ▸ hu
theorem Next.run (f : Next s s' r D A T R Q) {r' : ℕ} (hu : s.runs[r']? = some u) : s'.runs[r']? = some u := f.same.runs ▸ hu
theorem round_net {x : Item G} (hu : s.runs[r]? = some u) (m : Party G → Msg) (step : ∀ j ∈ P \ G.C, ∀ s',
      Fresh s s' r (P \ G.C) j → fixed O (s'.step r j u x) = PMF.pure (some (m j, mv s' r j (A j) (T j) (R j) (Q j)))) :
    ∃ s', Runs O (round P (net r x)) s (some (gather P m)) s' ∧ Next s s' r (P \ G.C) A T R Q :=
  round_next m fun j hj s' f => runs_net (f.run hu) (step j hj s' f)

theorem step_opened {ls σ k} (e : s.place r j = ⟨L, .sums ls σ k⟩) : s.step r j u (.opened y yq) =
    pure (some (.quiet, s.echo r j ⟨.opened y yq :: L, .coms y (σ + ls.sigma y) (k.took yq)⟩)) := by
  simp only [State.step, e]
theorem step_coms {σ k} (l) (e : s.place r j = ⟨L, .coms y σ k⟩) (t : s.Tagged u.parties r L) :
    s.step r j u (.coms l) = pure (some (.opening σ, s.echo r j ⟨.coms l :: L, .opens y l k⟩ σ)) := by
  simp only [State.step, e, if_pos t]
theorem step_opens {c k} (l : Listing G) (e : s.place r j = ⟨L, .opens y c k⟩) : s.step r j u (.opens l yq) =
    if s.Tagged u.parties r L (l ·) ∧ (∀ i ∈ u.parties ∩ G.C, l i = c i) ∧ ∑ i ∈ u.parties, l i = 0 then
      s.after r j u (.opens l yq :: L) y yq k else pure none := by
  simp only [State.step, e]
theorem step_echo {key} (e : s.place r j = ⟨L, .stored key⟩) (t : s.Tagged (G.on u.home) r L) :
    s.step r j u .echo = pure (some (.quiet, mv s r j ⟨.echo :: L, .done⟩ [] [] [(j, key)])) := by
  simp only [State.step, e, if_pos t]; rfl

def openings (P : Finset (Party G)) (σ : Party G → F) : Party G → F := sigmaOf ∘ gather P fun j => .opening (σ j)
theorem openings_at (hj : j ∈ P \ G.C) : openings P σ j = σ j := congrArg sigmaOf (if_pos hj)
theorem openings_off (hj : j ∉ P \ G.C) : openings P σ j = 0 := congrArg sigmaOf (if_neg hj)
theorem sum_openings : ∑ i ∈ P, openings P σ i = ∑ i ∈ P \ G.C, σ i :=
  (sum_subset sdiff_subset fun _ _ => openings_off).symm.trans (sum_congr rfl fun _ => openings_at)
theorem runs_coms (hu : s.runs[r]? = some u) (hP : u.parties = P)
    (hm : ∀ j ∈ P \ G.C, s.place r j = ⟨L, .coms y (σ j) (k j)⟩) (ht : s.Tagged P r L) :
    ∃ s', Runs O (round P (net r (.coms {val := 0}))) s (some (gather P fun j => .opening (σ j))) s' ∧
      Next s s' r (P \ G.C) (fun j => ⟨.coms {val := 0} :: L, .opens y {val := 0} (k j)⟩) (fun j => [(j, r, .coms {val := 0} :: L, some (σ j))]) nil nil :=
  round_net hu _ fun j hj _ f => congrArg (fixed O) (step_coms _ (f.self.trans (hm j hj)) (hP ▸ f.tagged ht))
abbrev closed (P : Finset (Party G)) (σ : Party G → F) (yq : Listed G) (L : Seen G) : Seen G :=
  .opens {val := openings P σ} yq :: .coms {val := 0} :: L
theorem runs_check (hu : s.runs[r]? = some u) (hP : u.parties = P)
    (hm : ∀ j ∈ P \ G.C, s.place r j = ⟨L, .coms y (σ j) (k j)⟩) (ht : s.Tagged P r L) (hσ : ∑ j ∈ P \ G.C, σ j = 0)
    (m : Party G → Msg) (after : ∀ j ∈ P \ G.C, ∀ s' : State G, s'.held = s.held →
      fixed O (s'.after r j u (closed P σ yq L) y yq (k j)) = PMF.pure (some (m j, mv s' r j (A j) (T j) (R j) []))) :
    ∃ s', Runs O (check P r yq) s (some (gather P m)) s' ∧
      Next s s' r (P \ G.C) A (fun j => T j ++ [(j, r, .coms {val := 0} :: L, some (σ j))]) R nil := by
  obtain ⟨s₁, a₁, n₁⟩ := runs_coms (O := O) hu hP hm ht
  obtain ⟨s₂, a₂, n₂⟩ := round_net (O := O) (x := .opens {val := openings P σ} yq) (Q := nil) (n₁.run hu) m fun j hj s' f => by
    rw [step_opens _ (f.self.trans (n₁.at hj)), hP, if_pos ⟨f.tagged (n₁.tagged fun i hi => by
      dsimp only; rw [openings_at hi]; exact List.mem_singleton_self _), fun i hi => openings_off fun e =>
        (mem_sdiff.1 e).2 (mem_inter.1 hi).2, sum_openings.trans hσ⟩]
    exact after j hj s' (f.same.held.trans n₁.same.held)
  exact ⟨s₂, a₁.bind a₂, by simpa only [List.append_nil] using n₁.trans n₂⟩

variable {ls : Party G → Lines} {δ : Ln → F} {v : Party G → Msg} {yc yq' : Listed G}
theorem runs_opened (hu : s.runs[r]? = some u) (hm : ∀ j ∈ P \ G.C, s.place r j = ⟨L, .sums (ls j) (σ j) (k j)⟩) :
    ∃ s', Runs O (round P (net r (.opened y yq))) s (some (gather P fun _ => .quiet)) s' ∧
      Next s s' r (P \ G.C) (fun j => ⟨.opened y yq :: L, .coms y (σ j + (ls j).sigma y) ((k j).took yq)⟩)
        (fun j => [(j, r, .opened y yq :: L, none)]) nil nil :=
  round_net hu _ fun j hj _ f => congrArg (fixed O) (step_opened (f.self.trans (hm j hj)))
theorem runs_reveal (hu : s.runs[r]? = some u) (hP : u.parties = P)
    (hm : ∀ j ∈ P \ G.C, s.place r j = ⟨L, .sums (ls j) (σ j) (k j)⟩) (hy : ∑ j, rowsOf (v j) + δ = y)
    (hq : listOf ∘ v + yc = yq') (hσ : ∑ j ∈ P \ G.C, (σ j + (ls j).sigma y) = 0) (m : Party G → Msg)
    {A : Seen G → Party G → PartyRun G} {T : Seen G → Party G → List (Tag G)}
    (after : ∀ L', ∀ j ∈ P \ G.C, ∀ s' : State G, s'.held = s.held → fixed O (s'.after r j u L' y yq ((k j).took yq')) =
      PMF.pure (some (m j, mv s' r j (A L' j) (T L' j) (R j) []))) :
    ∃ l, ∃ T' : Party G → List (Tag G), let L' := .opens l yq :: .coms {val := 0} :: .opened y yq' :: L
      (∀ j, ∀ x ∈ T' j, x.2.1 = r) ∧ ∃ s', Runs O (reveal P r δ v yc yq) s (some (gather P m)) s' ∧
      Next s s' r (P \ G.C) (A L') (fun j => T L' j ++ T' j) R nil := by
  subst hy hq
  obtain ⟨s₁, a₁, n₁⟩ := runs_opened (O := O) (y := ∑ j, rowsOf (v j) + δ) (yq := listOf ∘ v + yc) hu hm
  obtain ⟨s₂, a₂, n₂⟩ := runs_check (O := O) (yq := yq) (n₁.run hu) hP (fun j hj => n₁.at hj)
    (n₁.tagged fun _ _ => List.mem_singleton_self _) hσ m fun j hj s' e => after _ j hj s' (e.trans n₁.same.held)
  refine ⟨_, _, ?_, s₂, a₁.discard.bind a₂, by simpa only [List.append_nil, List.append_assoc] using n₁.trans n₂⟩
  intro j x hx
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with rfl | rfl <;> rfl
theorem runs_echo {key : StoredShare} (hu : s.runs[r]? = some u) (hP : G.on u.home = P)
    (hm : ∀ j ∈ P \ G.C, s.place r j = ⟨L, .stored key⟩) (ht : s.Tagged P r L) :
    ∃ s', Runs O (round P (net r .echo)) s (some (gather P fun _ => .quiet)) s' ∧
      Next s s' r (P \ G.C) (fun _ => ⟨.echo :: L, .done⟩) nil nil fun j => [(j, key)] :=
  round_net hu _ fun j hj _ f => congrArg (fixed O) (step_echo (f.self.trans (hm j hj)) (hP ▸ f.tagged ht))
end MoulinUnaided.Box.Wit

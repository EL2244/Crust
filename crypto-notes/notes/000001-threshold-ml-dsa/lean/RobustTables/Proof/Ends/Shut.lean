import RobustTables.Proof.Ends.Real.Defs

/-! # Beside the strict board, a key that must be shut is never named -/
noncomputable section
namespace RobustTables.Ends
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinTables.Wire.Ends (State Inv)
open MoulinTables.Wire.Ends.Real (low)
open Firm Boards
namespace Shut
variable {p : Profile} {X : Firm p} (g : Bytes → Out) (N : Drawing X.R) (C C' : Finset p.Party) (Q : ℕ) (key : Key)

/-- The invariant of the caller and the board. -/
def Good (s : Spare × Seen p × State X.R) (B : Board X.R) : Prop :=
  Inv C g key s.2.2 B ∧ B.set = (fun _ => none) ∧ Side key g s.1 s.2.1 s.2.2
variable {g C C'} (gt : Board X.R → Probe X → Prop)
/-- A showing leaves the board as it is. -/
theorem show_still {j v i k} {B : Board X.R} {T : Cells X} {r}
    (h : r ∈ (lawWith (belowOf g (Boards.probing C' gt (realBoard C C'))) (post' (.inr (.inl (.show j v i k)))) (B, T)).support) : r.2.1 = B := by
  rw [below_post] at h
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  simp only [realBoard, board] at ha
  split_ifs at ha
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 ha; rfl
  · rw [mem_lawWith_pure.1 ha]
/-- A test leaves all states but the tables as they are, and a yes needs the gate. -/
theorem probe_still {v i j k} {s : Spare × Seen p × State X.R} {B : Board X.R} {T : Cells X} {r}
    (h : r ∈ (lawWith (belowOf g (Boards.probing C' gt (realBoard C C'))) (outerLow N C C' Q key (.probe v i j k) s) (B, T)).support) :
    r.1.2 = s ∧ r.2.1 = B ∧ (r.1.1 → gt B ⟨v, i, j, k⟩) := by
  obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 h
  rw [below_probe] at ha
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
  exact ⟨rfl, rfl, fun e => e.2⟩
variable {N Q key}
theorem keeps (k : Real.PartKeeps) (sd : PartSide) (x : Bytes ⊕ X.Low) (s : Spare × Seen p × State X.R) (t : Board X.R × Cells X)
    (h : Good g C key s t.1) : ∀ r ∈ (lawWith (belowOf g (Boards.probing C' gt (realBoard C C'))) (outerHost N C C' Q key x s) t).support,
      Good g C key r.1.2 r.2.1 := by
  obtain ⟨U, S, s⟩ := s
  obtain ⟨B, T⟩ := t
  intro r hr
  rcases x with z | x
  · obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hr
    rw [below_hash] at ha
    rw [(PMF.mem_support_pure_iff ..).1 ha]; exact h
  cases x with
  | wire x =>
    simp only [outerHost, outerLow] at hr
    split_ifs at hr with l
    · obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hr
      rw [below_raise] at ha
      have i := k p X g N C C' Q key x s B T h.1 h.2.1 a ha
      exact ⟨i.1, i.2, sd p X N C C' Q key g _ _ (Wire.Ends.Real.below_hash g C C') x U S s (B, T) h.1.1 h.2.2 l a ha i.1.1⟩
    · rw [mem_lawWith_pure.1 hr]; exact h
  | probe v i j c =>
    obtain ⟨a, b, -⟩ := probe_still N Q key gt hr
    rw [a, b]; exact h
  | core => rw [mem_lawWith_pure.1 hr]; exact h
  | peek j n i c =>
    obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hr
    suffices a.2.1 = B by rw [this]; exact h
    cases e : S j n with
    | none => rw [e] at ha; rw [mem_lawWith_pure.1 ha]
    | some o =>
      rw [e, Option.elim] at ha
      split_ifs at ha
      · cases e' : s.body j n i with
        | none => rw [e'] at ha; rw [mem_lawWith_pure.1 ha]
        | some v =>
          rw [e', Option.elim] at ha
          obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 ha
          exact show_still gt hb
      · rw [mem_lawWith_pure.1 ha]
  | reveal y => rw [mem_lawWith_pure.1 hr]; exact ⟨h.1, h.2.1, h.2.2.reveal ..⟩
omit gt in
/-- The last tests leave the states as they are, and each yes needs open keys. -/
theorem probes_still (l : List (Named' X)) (u : (Spare × Seen p × State X.R) × Board X.R × Cells X) :
    ∀ r ∈ (lawWith (aboveOf g N C C' Q key (strict C C' (realBoard C C'))) (probes l) u).support, r.2.1 = u.1 ∧ r.2.2.1 = u.2.1 ∧
      ∀ y ∈ r.1, y.2 → ∀ c ∈ Probe.keys ⟨y.1.1, y.1.2.1, y.1.2.2.1, y.1.2.2.2⟩, Opened C u.2.1 c := by
  induction l generalizing u with
  | nil => intro r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨rfl, rfl, nofun⟩
  | cons y l ih =>
    intro r hr
    rw [probes, List.mapM_cons] at hr
    obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hb
    rw [lawWith_call] at ha
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    obtain ⟨e₁, e₂, e₃⟩ := probe_still N Q key _ hw
    obtain ⟨c, hc, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨f₁, f₂, f₃⟩ := ih _ c hc
    rw [mem_lawWith_pure.1 hr]
    refine ⟨f₁.trans e₁, f₂.trans e₂, fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact e₃
    · exact e₂ ▸ f₃ z hz
end Shut

theorem partShut (k : Real.PartKeeps) (s : PartSide) (o : PartShows) : PartShut := fun p X N C C' Q key g A => by
  rw [run_outer]
  refine le_antisymm (mean_le _ fun r hr => ?_) zero_le
  obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
  have good : Shut.Good g C key a.2.1 a.2.2.1 := lawWith_inv (Inv := fun u => Shut.Good g C key u.1 u.2.1) (fun x u hu r hr => by
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact Shut.keeps _ k s x u.1 u.2 hu w hw) A ⟨(Wire.Ends.partKeeps p X.R C C' Q g key).first, rfl, Side.first g key⟩ a ha
  obtain ⟨e₁, -, e₃⟩ := Shut.probes_still a.1 a.2 r hr
  refine ((pure_true _).trans (ind_neg fun ⟨y, hy, hit⟩ => ?_)).le
  rw [e₁] at hit
  exact o p X C key g _ _ _ _ y.1 good.1 good.2.2 (e₃ y hy hit.1) ⟨trivial, hit.2⟩

end RobustTables.Ends

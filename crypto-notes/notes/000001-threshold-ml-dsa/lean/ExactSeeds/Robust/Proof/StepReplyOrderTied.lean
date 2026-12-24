import ExactSeeds.Robust.Proof.StepReplyDefs
/-! The values after a party has moved or closed a task. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup.Taking
open Classical Finset Function Common Engine Relation
variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st st' st₁ st₁' : X.St} {s : X.Party} {L : X.BoxLog} {T T' : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G} {p : X.Pub} {pend : X.Pend} {u v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {i j : X.G.H} {n a g : ℕ}
  {k : Check} {r : Request X.Γ} {au : Bool}

section Moved
variable {r' : Request X.Γ} {w w₀ w' : List Reply} {live : Bool} {n' : ℕ} (mv : Moved st st₁ i n r w₀ w live)
include mv
theorem Moved.other (h : ¬ (j = i ∧ n' = n)) : (st₁.party j).runs[n']? = (st.party j).runs[n']? := by
  rw [mv.runs]; split_ifs with e
  · subst e; exact List.getElem?_set_ne fun k => h ⟨rfl, k.symm⟩
  · rfl
theorem Moved.placed : (st₁.party i).runs[n]? = some ⟨r, w, live⟩ := by
  rw [mv.runs, if_pos rfl, List.getElem?_set_self (List.getElem?_eq_some_iff.1 mv.old).1]
theorem Moved.length (j) : (st₁.party j).runs.length = (st.party j).runs.length := by
  rw [mv.runs]; split_ifs with e
  · subst e; exact List.length_set
  · rfl
theorem Moved.back {z} (h : z ∈ (st₁.party j).runs) : z ∈ (st.party j).runs ∨ (j = i ∧ z = ⟨r, w, live⟩) := by
  rw [mv.runs] at h; split_ifs at h with e
  · subst e; exact (List.mem_or_eq_of_mem_set h).imp_right fun k => ⟨rfl, k⟩
  · exact .inl h
theorem Moved.request {z} (h : z ∈ (st₁.party j).runs) : ∃ z' ∈ (st.party j).runs, z'.req = z.req := by
  rcases mv.back h with h | ⟨rfl, rfl⟩
  · exact ⟨z, h, rfl⟩
  · exact ⟨_, List.mem_of_getElem? mv.old, rfl⟩
/-- A view on which a party has now sent, and had not before, lies in the stretch that the move added. -/
theorem Moved.sent_back (h : HasSent st₁ j r' w') (o : ¬ HasSent st j r' w') : r' = r ∧ w' <+: w ∧ ¬ w' <+: w₀ := by
  obtain ⟨z, h, e⟩ := h
  rcases mv.back h with h | ⟨rfl, rfl⟩
  · exact (o ⟨z, h, e⟩).elim
  · exact ⟨e.1.symm, e.2, fun k => o ⟨_, List.mem_of_getElem? mv.old, e.1, k⟩⟩
end Moved

/-- The values do not read tasks and closed attempts. -/
theorem tied_noted (t : Tied μ p s L x W) (R E) : Tied μ { p with m := { p.m with tasks := R, ended := E } } s L x W :=
  ⟨t.same, t.tally, t.answers, t.filled, t.safe, t.fair, t.sent, t.stray, t.made, t.data, t.closed, t.sound, t.record, t.blank, t.vault,
    t.errors, t.shift, t.mark, t.low, t.band⟩
theorem tied_moved {w₀ w live} (t : Tied μ p s L x W) (mv : Moved p.st st₁' i n r w₀ w live) (z : Same st₁ st₁') :
    Tied μ { p with st := st₁' } (withSt s st₁) L x W := by
  have V : X.vals μ p.m st₁' = X.vals μ p.m p.st := by unfold vals; rw [mv.values]
  have P (j) : X.points μ p.m st₁' j = X.points μ p.m p.st j := by unfold points; rw [mv.values]
  have O (u j) : X.own μ p.m st₁' u j = X.own μ p.m p.st u j := by unfold own; rw [P]
  have O' (u z j) : X.ownEntry μ p.m st₁' u z j = X.ownEntry μ p.m p.st u z j := by unfold ownEntry; rw [P]
  have go {b} (h : Going st₁' b) : Going p.st b := by
    unfold Going at h ⊢; rwa [mv.batches] at h
  refine ⟨z, t.tally, t.answers, ⟨fun y r g q => ?_, fun y P j g => ?_⟩, ?_, t.fair, fun u j h q => ?_, t.stray, t.made,
    fun u z j w h q b => ?_, t.closed, fun u z c h q b d => ?_, fun u a y h => ?_, t.blank, t.vault,
    fun n side h => t.errors n side (mv.errors ▸ h), fun u r a side h k s e l => ?_,
    fun u r a side h k s l => mv.keeps.seen (t.mark u r a side h k s l), fun r' v a g j s hj h => ?_, fun r' v a g D j s hj h => ?_⟩
  · change st₁'.values.parts y = _
    rw [mv.values]
    refine t.filled.parts y r (go g) ?_
    unfold reqOf at q ⊢; rwa [← mv.batches]
  · change ∃ l < 32, (st₁'.values.slot y P j).B = _
    rw [mv.values]; exact t.filled.hot y P j (go g)
  · change X.Safe p.m p.T (X.vals μ p.m st₁')
    rw [V]; exact t.safe
  · obtain ⟨w, z, a, b, c, d, e⟩ := t.sent u j h q
    exact ⟨w, z, a, b, c, by rw [d, ← O], e⟩
  · change _ = X.ownEntry μ p.m st₁' u z j
    rw [O']; exact t.data u z j w h q b
  · change (X.vals μ p.m st₁').True z c
    rw [V]; exact t.sound u z c h q b d
  · change _ = (X.vals μ p.m st₁').truth _ _ _
    rw [V]; exact t.record u a y h
  · exact let ⟨b, c⟩ := t.shift u r a side h k s e l; ⟨mv.keeps.errors b, mv.keeps.seen c⟩
  · change (_, _, _, Protocol.Val.residues (lowOf st₁'.values r' v a g)) ∈ st₁'.seen
    rw [mv.values]
    by_cases o : HasSent p.st j r' v
    · exact mv.keeps.seen (t.low r' v a g j s hj o)
    · obtain ⟨rfl, b, c⟩ := mv.sent_back h o
      exact mv.low v a g b c s
  · change (_, _, _, Protocol.Val.residues fun k => if k ∈ D then ((st₁'.values.gate _ k : ℤ) : Fq) else 0) ∈ st₁'.seen
    rw [mv.values]
    by_cases o : HasSent p.st j r' v
    · exact mv.keeps.seen (t.band r' v a g D j s hj o)
    · obtain ⟨rfl, b, c⟩ := mv.sent_back h o
      exact mv.band v a g D b c s
end ExactSeeds.Robust.Proof.Setup.Taking

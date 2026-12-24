import Moulin.Proof.Majority.Link.FullFirm
noncomputable section
namespace Moulin.Engine.Maj.Full
open Classical Finset Moulin.Engine.Maj.Dig
open _root_.Common (ofCoins Two Tab lazyT Leaves laws)
variable {G : Setup} {F : Face G} {It Pad Share Long α β : Type} [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share]
  [Fintype Long] [Nonempty Long] {ρ : Rules G}

attribute [local irreducible] answer MoulinUnaided.Whole.LatticeCommit.comKeys

def digs (w : World G) : List (Party G × Digest G) := w.runs.map fun a => (a.seat, a.dg)
theorem digs_redeal (w : World G) (c π) : digs (w.redeal ρ c π).2 = digs w := redeal_view _ (fun _ _ => rfl) π
theorem digs_settle (w : World G) (c b p) : digs (w.settle ρ c b p).2 = (digs w).set c (b.seat, b.dg) := by
  cases p <;> exact List.map_set ..
def Is {F : Face G} : Deed G It Empty → Move F → Prop
  | .start j t, y => y = .start j t | .reply c r p, y => y = .reply c r p | _, _ => False
theorem post_reply {F : Face G} (w : World G) (c r p z) : let y := Maj.post ρ (.reply c r p : Move F) w z
    y.1 = none ∧ digs y.2 = digs w ∨ ∃ a e k g, ∃ w₁ : World G, ∃ lo, w.runs[c]? = some a ∧ a.wait = some (e, k) ∧ w.Admits c a e r ∧
      w₁.runs = w.runs ∧ y = w₁.settle ρ c { a.took r p with lo := lo } (k ⟨r.body, g⟩) := by
  simp only [Maj.post]
  split
  · exact .inl ⟨rfl, rfl⟩
  · rename_i a ha
    split
    · exact .inl ⟨rfl, rfl⟩
    · rename_i e k hw
      split
      · rename_i hA
        have k1 := (coinFor_keeps (w := w) (a := a) e z.1).1
        split
        · exact .inl ⟨rfl, rfl⟩
        · rename_i g w₁ hc
          rw [hc] at k1
          exact .inr ⟨a, e, k, g, _, _, ha, hw, hA, (noteTable_keeps _).1.trans k1, rfl⟩
      · exact .inl ⟨rfl, map_set_same ha rfl⟩
theorem digs_paired {F : Face G} {y : Move F} {w : World G} {r} (h : Paired ρ y w r) :
    ((y matches .start .. | .reply ..) = false → digs r.2 = digs w) ∧ ∀ x : Deed G It Empty, Is x y → Dig.Shifts (digs w) (digs r.2) x := by
  cases y with
  | start j t =>
    refine ⟨nofun, fun d hd => ?_⟩
    cases d <;> cases hd
    obtain ⟨z, rfl⟩ := h
    simp only [Maj.post]
    split
    · refine .inr ?_
      rw [digs_settle, digs, List.map_append]
      simp [digs, newRun]
    · exact .inl rfl
  | reply c x p =>
    refine ⟨nofun, fun d hd => ?_⟩
    cases d <;> cases hd
    have k (z) : Dig.Shifts (It := It) (O := Empty) (digs w) (digs (Maj.post ρ (.reply c x p : Move F) w z).2) (.reply c x p) := by
      rcases post_reply (ρ := ρ) (F := F) w c x p z with ⟨-, e⟩ | ⟨a, e, k, g, w₁, lo, ha, -, -, h1, e'⟩
      · exact .inl e
      · exact .inr ⟨(a.seat, a.dg), by simp [digs, ha], by rw [e', digs_settle, digs, h1]; rfl⟩
    obtain ⟨z, rfl | ⟨a, -, -, -, T, rfl⟩⟩ := h
    · exact k z
    · rw [digs_redeal]; exact k z
  | base | look => obtain ⟨z, rfl⟩ := h; exact ⟨fun _ => rfl, fun d hd => by cases d <;> cases hd⟩
  | audit c =>
    obtain ⟨z, rfl⟩ := h
    refine ⟨fun _ => ?_, fun d hd => by cases d <;> cases hd⟩
    simp only [Maj.post]
    rcases ha : w.runs[c]? with _ | a
    · rfl
    · rw [Option.filter_some]; split; exacts [map_set_same ha rfl, rfl]
  | coin d =>
    obtain ⟨z, rfl⟩ := h
    refine ⟨fun _ => ?_, fun d hd => by cases d <;> cases hd⟩
    simp only [Maj.post, World.noteFour]
    split
    · split
      · rfl
      · cases z <;> rfl
    · rfl
  | gate c l v =>
    obtain ⟨z, rfl⟩ := h
    refine ⟨fun _ => ?_, fun d hd => by cases d <;> cases hd⟩
    simp only [Maj.post]
    repeat' first | rfl | split

end Moulin.Engine.Maj.Full

import MoulinCores.Proof.Engine.Wired.Truth
import MoulinCores.Statement.Engine.Translator

/-! # What reads the sources alone, and loose places under zero keys -/
noncomputable section
namespace MoulinCores.Run.TauRight
open Common Finset Function Classical SeedEngine SeedEngine.Setting Frame Wired
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {o : F.Order} {L : F.Layout C C'}

/-- The tag keys are zero. -/
def Bare (t : (F.setting C C').Lass) : Prop := (∀ l, t .low l = 0) ∧ ∀ l, t .high l = 0
theorem truth_bare {h : (F.setting C C').Hand} (z : Bare h.las) {y} (hy : (o.program' L).Loose y) (x e) :
    (o.program' L).truth h x e y = -∑ U, (h.t U).2 y := by
  obtain ⟨u, c⟩ := loose_iff.1 hy
  cases y <;> first | cases c | skip
  · rw [truth_tagLow x e h u]; simp only [z.1, zero_mul, sum_const_zero, zero_sub]; rfl
  · rw [truth_tagTop x e h u]; simp only [z.2, zero_mul, sum_const_zero, zero_sub]; rfl

theorem sum_terms {z S a ws c b} (e : (o.program' L).role z = .sum S a ws c b) : ∃ a, z = .terms a ∧ o.Has .attempts a := by
  have h' : o.role L z = .sum S a ws c b := e
  cases z <;> simp only [Order.role] at h' <;> split_ifs at h' with c
  exact ⟨_, rfl, c⟩

/-- The streams have the same sources, and differ in the stream of `C⁺` alone. -/
def Src (C' : Sets p.Party p.f) (t t' : F.Streams) : Prop := (∀ U, (t U).1 = (t' U).1) ∧ ∀ U, U ≠ C' → t U = t' U
variable {t t' : F.Streams} (h : Src C' t t')
include h
theorem others_src (T a i) : o.others (C' := C') t T a i = o.others (C' := C') t' T a i := by simp only [Order.others, h.1]
theorem dealt_src (a) : o.dealt (C' := C') t a none = o.dealt (C' := C') t' a none := by simp only [Order.dealt, h.1, Option.elim]
variable {B : (F.setting C C').Record} (hr : B.req.prog = o.program' L)
include hr
theorem privately_src (i x e y) : B.req.prog.privately i (B.req.prog.own i (B.hand t) x) e y =
    B.req.prog.privately i (B.req.prog.own i (B.hand t') x) e y := funext fun z => by
  rw [hr]
  by_cases u : ∃ a, z = .terms a ∧ o.Has .attempts a
  · obtain ⟨a, rfl, u⟩ := u
    rw [privately_terms u, privately_terms u, ownTerm_own, ownTerm_own]; simp only [Wired.part, Record.hand, h.1]
  · unfold Program.privately; split
    · exact absurd (sum_terms ‹_›) u
    · rfl
theorem summed_src (e e' z) : B.req.prog.summed (B.hand t) e z = B.req.prog.summed (B.hand t') e' z := by
  rw [hr]
  by_cases u : ∃ a, z = .terms a ∧ o.Has .attempts a
  · obtain ⟨a, rfl, u⟩ := u
    rw [summed_terms _ _ u, summed_terms _ _ u]; simp only [coreValue, Wired.part, Record.hand, h.1]
  · unfold Program.summed; split
    · exact absurd (sum_terms ‹_›) u
    · rfl
theorem shownTerms_src (x i r a offset u) : B.shownTerms t x i r a offset u = B.shownTerms t' x i r a offset u := funext fun z => by
  unfold Record.shownTerms
  dsimp only
  rw [summed_src h hr _ (B.run t' x)]
theorem enter_src (x i r v y offset u) : B.enter t x i r v y offset u = B.enter t' x i r v y offset u := by
  have truth (z : F.Spot) (value) (hz : B.req.prog.role z = .input i value) (hi : i ∈ C'.1) :
      B.req.prog.truth (B.hand t) (fun _ => x) v z = B.req.prog.truth (B.hand t') (fun _ => x) v z := by
    have a : Program.held (G := F.setting C C') i t = Program.held i t' := funext fun U => by
      unfold Program.held; split_ifs with c
      · rfl
      · rw [h.2 U fun h => c (h ▸ hi)]
    have b : (without i fun U => (F.kind z.sort).up (B.req.prog.mask z (t U))) =
        without i fun U => (F.kind z.sort).up (B.req.prog.mask z (t' U)) := funext fun U => by
      unfold without; split_ifs with c
      · rfl
      · dsimp only; rw [h.2 U fun h => c (h ▸ hi)]
    simp only [Program.truth, Program.masked, hz, Program.own, Record.hand, a, b, Program.mine]
  have note (z : F.Spot) (j value) (hz : B.req.prog.role z = .note j value) (a b c d) : value a c d = value b c d := by
    rw [hr] at hz
    have u := uses_of_role (o := o) (L := L) (x := z) (by rw [hz]; nofun)
    have k := class_role (L := L) u
    rw [hz] at k
    cases z <;> first | cases k | skip
    cases (role_void u).symm.trans hz
    rfl
  unfold Record.enter
  dsimp only
  simp only [privately_src h hr, shownTerms_src h hr]
  refine Prod.ext (funext fun z => ?_) ?_
  · dsimp only
    split
    · rfl
    · congr 1
      split_ifs
      · split
        · rename_i j value e
          split_ifs with c
          · rw [truth z value (c.1 ▸ e) c.2]
          · rfl
        · rename_i j value e
          rw [note z j value e _ (B.req.prog.own i (B.hand t') x)]
        · rfl
      · rfl
  · dsimp only
    congr 1
    funext z
    congr 1
    split_ifs
    · split
      · rename_i j value e
        split_ifs with c
        · rw [truth z value (c.1 ▸ e) c.2]
        · rfl
      · rename_i j value e
        rw [note z j value e _ (B.req.prog.own i (B.hand t') x)]
      · rfl
    · rfl

end MoulinCores.Run.TauRight

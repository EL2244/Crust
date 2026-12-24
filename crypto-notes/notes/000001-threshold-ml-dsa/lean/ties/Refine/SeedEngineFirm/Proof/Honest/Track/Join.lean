import Refine.SeedEngineFirm.Proof.Honest.Track.Words
import Refine.SeedEngineFirm.Proof.Honest.Pair.Codes
/-! # The entries of a commit cancel -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Track
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Tallied)
open Slots (Claims head TestOk LineOk)
open Finset hiding fold
variable {R T : Type} [CommRing R] {C : Field R T} {pt slot : ℕ → R} {P : Plan} {t : Test}

theorem fold_add {wrap : List R → Vec} (add : ∀ a b, (wrap [a]).add (wrap [b]) = wrap [a + b]) (l : List ℕ) {g : ℕ → Vec} {e : ℕ → R}
    (h : ∀ j ∈ l, g j = wrap [e j]) (a : R) : l.foldl (fun sum j => sum.add (g j)) (wrap [a]) = wrap [a + (l.map e).sum] := by
  induction l generalizing a with
  | nil => simp
  | cons j l ih => rw [List.foldl_cons, h j (by simp), add, ih fun k m => h k (by simp [m]), List.map_cons, List.sum_cons, add_assoc]
theorem sum_listed (U : ℕ) (e : ℕ → R) : ((listed U).map e).sum = ∑ j ∈ members U, e j := by
  rw [← List.sum_toFinset _ (listed_nodup U)]
  exact sum_congr (by ext j; simp [listed, SeedEngine.members]) fun _ _ => rfl
theorem need_then {α : Type} {p : Prop} {f : Unit → Halts α} {a} (e : (need p >>= f) = .ok a) : p ∧ f () = .ok a := by
  unfold need at e
  split at e
  exacts [⟨‹_›, e⟩, nomatch e]
/-- The element of a ring comes from the claims in work. -/
theorem sums_at {aes k c w s} {x y : Member} (e : x.sums aes k c w = .ok (s, y)) : s.length = (ringsOf x.plan c).length ∧
    ∀ i < (ringsOf x.plan c).length, ∀ l σ, ⟨c, i, l, σ⟩ ∈ x.works → s[i]! = σ.total x.plan (testAt x.plan c i) y.mem x.me (y.gap c i) w[i]! := by
  obtain ⟨h, e⟩ := need_then e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e)
  have : Nonempty Work := ⟨⟨0, 0, 0, .k []⟩⟩
  choose! u hu using fun i hi => (h.2 i hi).1
  rw [List.flatMap_congr (g := fun i => [_]) fun i hi => by rw [(hu i (List.mem_range.1 hi)).1, List.map_singleton], ← List.map_eq_flatMap]
  refine ⟨by simp, fun i hi l σ m => ?_⟩
  have : (⟨c, i, l, σ⟩ : Work) = u i := List.eq_of_mem_singleton ((hu i hi).1 ▸ List.mem_filter.2 ⟨m, by simp⟩)
  rw [getElem!_pos _ i (by simpa using hi), List.getElem_map, List.getElem_range, ← this]

theorem entries_cancel : EntriesCancel := fun aes P k c x y w s label n hP hc hx h => by
  have one : ∀ i < (ringsOf P c).length, (Pair.Free (ringsOf P c)[i]! ∧ (ringsOf P c)[i]! ≠ .Residue ∧ (ringsOf P c)[i]! ≠ .Short) ∧
      (∀ j ∈ members (preparers P), (s j)[i]!.Has (ringsOf P c)[i]! 1) ∧
      (listed (preparers P)).foldl (fun sum j => Vec.add sum (s j)[i]!) (.zero (ringsOf P c)[i]! 1) = .zero (ringsOf P c)[i]! 1 := fun i hi => by
    have r := rules hP ((hP.tallies.2 _ (List.getElem_mem hc)).tests (testAt P c i) (by
      rw [testAt, getElem!_pos (tallies P) c hc, getElem!_pos _ i (by simpa [ringsOf, hc] using hi)]; exact List.getElem_mem _))
    have a := h i hi
    have s' (j) (hj : j ∈ members (preparers P)) := ((sums_at (hx j hj).2.2).2 i ((hx j hj).1 ▸ hi))
    have go {R T : Type} [CommRing R] {C : Field R T} {mk} (wrap : List R → Vec) (a : SumsIn P c x y w i C mk)
        (add : ∀ a b, (wrap [a]).add (wrap [b]) = wrap [a + b]) (tot : ∀ P' t m j g u σ, P' = P → (mk σ).total P' t m j g u =
          wrap [Spread.totalIn P' t m C σ j g u]) : (∀ j ∈ members (preparers P), ∃ e, (s j)[i]! = wrap [e]) ∧
        (listed (preparers P)).foldl (fun sum j => Vec.add sum (s j)[i]!) (wrap [0]) = wrap [0] := by
      obtain ⟨σ, a1, a2⟩ := a
      have e (j) (hj : j ∈ members (preparers P)) :
          (s j)[i]! = wrap [Spread.totalIn P (testAt P c i) (y j).mem C (σ j) j ((y j).gap c i) (w j)[i]!] := by
        obtain ⟨l, m⟩ := a1 j hj
        rw [s' j hj l _ m, tot _ _ _ _ _ _ _ (hx j hj).1, (hx j hj).1, (hx j hj).2.1]
      exact ⟨fun j hj => ⟨_, e j hj⟩, by
        rw [fold_add add _ fun j hj => e j (by simpa [listed, SeedEngine.members] using hj), sum_listed, a2, add_zero]⟩
    rw [ring_of hi]
    unfold AddUp at a
    have p : (testAt P c i).ring = .K ∨ (testAt P c i).ring = .F ∨ (testAt P c i).ring = .P26 ∨ ∃ n, (testAt P c i).ring = .L n := by
      generalize e : (testAt P c i).ring = ring at r
      cases ring <;> first | (simp; done) | exact absurd (e.symm.trans r.ring) (by simp [fieldP, checkP])
    rcases p with e | e | e | ⟨b, e⟩ <;> simp only [e] at r a ⊢
    · obtain ⟨g1, g2⟩ := go .k a (fun _ _ => rfl) fun _ _ _ _ _ _ _ _ => rfl
      exact ⟨by simp [Pair.Free], fun j hj => by obtain ⟨_, e⟩ := g1 j hj; rw [e]; exact ⟨rfl, rfl⟩, g2⟩
    · obtain ⟨g1, g2⟩ := go .f a (fun _ _ => rfl) fun _ _ _ _ _ _ _ _ => rfl
      exact ⟨by simp [Pair.Free], fun j hj => by obtain ⟨_, e⟩ := g1 j hj; rw [e]; exact ⟨rfl, rfl⟩, g2⟩
    · obtain ⟨g1, g2⟩ := go .p26 a (fun _ _ => rfl) fun _ _ _ _ _ _ _ _ => rfl
      exact ⟨by simp [Pair.Free, ShortRing], fun j hj => by obtain ⟨_, e⟩ := g1 j hj; rw [e]; exact ⟨rfl, rfl⟩, g2⟩
    · obtain ⟨g1, g2⟩ := go (.two b.val) a (fun _ _ => by simp [Vec.add]) fun _ _ _ _ _ _ _ e => by rw [e]; rfl
      have := hP.rings.1
      exact ⟨⟨.inr (.inr (.inr (.inr ⟨b, rfl, r.2.1, by omega⟩))), nofun, nofun⟩,
        fun j hj => by obtain ⟨_, e⟩ := g1 j hj; rw [e]; exact ⟨by simp [Vec.ls], by simp [Vec.ls]⟩, g2⟩
  refine ⟨fun j hj => ⟨_, rfl, Pair.entry_opens (List.forall₂_iff_get.2 ⟨?_, fun i a b => ?_⟩) (by simp [Member.secret, short])⟩, fun i hi => ?_⟩
  · rw [(sums_at (hx j hj).2.2).1, (hx j hj).1]
  · have := one i a
    have k := this.2.1 j hj
    rw [getElem!_pos _ i a] at this k
    rw [getElem!_pos _ i b] at k
    exact ⟨this.1, k⟩
  · rw [List.foldl_map]; exact (one i hi).2.2

end Refine.SeedEngineFirm.Honest.Track

import Refine.Serac.Proof.Party.Sub
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.party (Party Approval Running)
open serac.profile (Profile)
open Refine.NunatakCores (block deg keyBytes Ident Stand out dropList need)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
variable {φ : Type}
theorem bind_sub (m : Memory φ) (x key : Ident) (drops : Prop) : Sub m (m.bind x key drops).1 := by
  unfold Memory.bind
  cases m.find x with
  | none => exact .refl m
  | some i =>
    show Sub m (if drops then _ else _)
    split
    exacts [erase_sub m i, put_sub m i _]
/-- m with further attempts. -/
def more (m : Memory φ) (l : List (Opened φ)) : Memory φ := { m with attempts := m.attempts ++ l }
theorem Sub.more {m m' : Memory φ} (s : Sub m m') (l : List (Opened φ)) : Sub (more m l) (more m' l) :=
  ⟨s.items, s.kits, s.pools, fun _ e => (List.mem_append.1 e).elim (fun e => List.mem_append_left _ (s.attempts e)) (List.mem_append_right _), by
    have := s.count
    simp only [Memory.count, Proof.more, List.length_append] at *; omega⟩
def fresh (names : List (List (Option Ident))) (S : ℕ) (g : Bytes) (x : attempts.Attempt × ℕ) : Opened φ := ⟨(g, x.2), S, namesOf names g x.2, x.1, none⟩
theorem ready_sub (names S g) (m : Memory φ) (x) : Sub (more m [fresh names S g x]) (Memory.ready names S g m x) := by
  have s : ∀ (l : List (Ident × ℕ)) (r : Memory φ × Prop), Sub r.1 (l.foldl (fun r y =>
      let s := r.1.bind y.1 (g, x.2) (x.1.void ∧ 0 < y.2); (s.1, r.2 ∧ s.2)) r).1 := fun l => by
    induction l with
    | nil => exact fun r => .refl _
    | cons y l ih => exact fun r => (bind_sub r.1 y.1 (g, x.2) (x.1.void ∧ 0 < y.2)).trans (ih (_, r.2 ∧ (r.1.bind y.1 (g, x.2) (x.1.void ∧ 0 < y.2)).2))
  unfold Memory.ready
  dsimp only
  split
  · exact (s _ (m, _)).more _
  · exact ((s _ (m, _)).more _).trans (close_sub _ _)
theorem readies_sub (names S g) (l : List (attempts.Attempt × ℕ)) (m : Memory φ) :
    Sub (more m (l.map (fresh names S g))) (l.foldl (Memory.ready names S g) m) := by
  induction l generalizing m with
  | nil => simpa [more] using Sub.refl m
  | cons x l ih => simpa [more] using ((ready_sub names S g m x).more (l.map (fresh names S g))).trans (ih _)
theorem pass_sub (m : Memory φ) (names S) (made : attempts.Made) : let g := bytes made.digest.val
    Sub (more { m with items := m.items ++ made.blocks.val.reverse.map fun x => ⟨(g, x.1.val), .Block x.2, .locked⟩ }
      (made.attempts.val.zipIdx.reverse.map (fresh names S g))) (m.pass names S made) := by
  refine (readies_sub ..).trans ⟨fun h e => ?_, fun _ e => e, fun _ e => e, fun _ e => e, by simp [Memory.count, Memory.pass]⟩
  obtain ⟨k, c, rfl⟩ := List.mem_map.1 e
  exact ⟨k, c, freed_item ..⟩

theorem pass_fit {p j} {m : Memory pool.Flight} {o made τ all} (h : FitMemory p j m) (ho : Ordered p o) (hc : Chosen p o.signers.val)
    (e : o.task = .Attempts τ all) (hm : FitMade p j o made) :
    FitMemory p j (m.pass (named o) o.signers.val made) ∧ (m.pass (named o) o.signers.val made).count ≤ m.count + room p o := by
  have s := pass_sub m (named o) o.signers.val made
  dsimp only at s
  refine ⟨FitMemory.sub ?_ s, s.count.trans ?_⟩
  refine ⟨fun k hk => ?_, h.kits, h.pools, fun a ha => ?_⟩
  · rcases List.mem_append.1 hk with c | c
    · exact h.items k c
    · obtain ⟨x, d, rfl⟩ := List.mem_map.1 c
      exact hm.blocks.2 x (List.mem_reverse.1 d)
  · rcases List.mem_append.1 ha with c | c
    · exact h.attempts a c
    obtain ⟨x, d, rfl⟩ := List.mem_map.1 c
    have hx := List.mem_zipIdx_iff_getElem?.1 (List.mem_reverse.1 d)
    have lt : x.2 < (named o).length := (List.getElem?_eq_some_iff.1 hx).1.trans_le hm.attempts.1
    obtain ⟨f1, f2⟩ := hm.attempts.2 x.1 (List.mem_of_getElem? hx)
    have hp : (named o).getD x.2 [] ∈ named o := by rw [List.getD_eq_getElem _ _ lt]; exact List.getElem_mem lt
    exact ⟨⟨hc, f2⟩, f1, by simpa [fresh, namesOf] using (ho.parts _ hp).1, fun _ c => by cases c⟩
  · have a := hm.blocks.1
    have b := hm.attempts.1
    have n : (named o).length = all.val.length := by simp [named, e, partsOf]
    simp only [Memory.count, more, room, e, List.length_append, List.length_map, List.length_reverse, List.length_zipIdx, Nat.mul_add, n] at *
    omega

end Refine.Serac.Proof

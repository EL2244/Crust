import OutsideTables.Proof.Wire.Ties.Reads

/-! # Posts that send no message of a signer and no hand-off -/
noncomputable section
namespace OutsideTables.Wire.Ties
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Fp)
open Screens (Done Next)
variable {p : Profile} {R : Rings p} {C : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ} {B B' : Board R} {K : Coarse R} {S : Side R} {F : Cells R}

theorem first_quiet {x : Post R} (t : touched C Cs cap B x = []) (a : after C Cs cap B x = pure ()) :
    first C Cs cap x B = board C Cs cap (screenForm C Cs) x B := by
  simp only [first, t, a, pure_bind, bind_pure]; split_ifs <;> rfl
theorem second_quiet {x : Post R} (t : touched C Cs cap B' x = []) : second C Cs cap x (B', S) = rowed C Cs cap x (B', S) := by
  simp only [second, t]; split_ifs <;> rfl
/-- The end of a post that opens no key. -/
abbrev Ends (C : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (S : Side R) {α : Type} (r : α × Board R) (K : Coarse R) (r' : α × Board R)
    (F : Cells R) : Prop := r.1 = r'.1 ∧ Rel C Cs cap r.2 K r'.2 S F
/-- A post that opens no key, from a coupling of the two boards. -/
theorem agree_plain {x : Post R} (e : first C Cs cap x B = board C Cs cap (screenForm C Cs) x B) (e' : second C Cs cap x (B', S) = plain C Cs cap x (B', S))
    (h : Rel C Cs cap B K B' S F)
    (k : B.Allows C Cs cap x → Rel C Cs cap B K B' ((asked x).foldl Side.hear S) F → ¬ Bad ((asked x).foldl Side.hear S).log F →
      Until ((asked x).foldl Side.hear S).log (board C Cs cap (screenForm C Cs) x B) K (up (lock C Cs cap x B')) F (Ends C Cs cap ((asked x).foldl Side.hear S))) :
    Until ((asked x).foldl Side.hear S).log (first C Cs cap x B) K (second C Cs cap x (B', S)) F fun r K r' F =>
      r.1 = r'.1 ∧ r'.2.2.log = ((asked x).foldl Side.hear S).log ∧ Rel C Cs cap r.2 K r'.2.1 r'.2.2 F := by
  rw [e, e', plain, ← id_map (board C Cs cap (screenForm C Cs) x B)]
  refine Until.map (Until.mono (P := Ends C Cs cap ((asked x).foldl Side.hear S)) ?_ fun _ _ _ _ _ q => ⟨q.1, rfl, q.2⟩)
  by_cases b : Bad ((asked x).foldl Side.hear S).log F
  · exact .of_bad b
  by_cases a : B.Allows C Cs cap x
  · exact k a (h.hears _) b
  · have a' : ¬ B'.Allows C Cs cap x := fun c => a (h.board ▸ (allows_strip x).2 c)
    simp only [lock, board, if_neg a, if_neg a']
    exact .pure ⟨rfl, h.hears _⟩
theorem allowed (h : Rel C Cs cap B K B' S F) {x : Post R} (a : B.Allows C Cs cap x) : B'.Allows C Cs cap x := (allows_strip x).1 (h.board ▸ a)
/-- A change of the table of calls on commitments. -/
theorem Rel.relog (h : Rel C Cs cap B K B' S F) (L) : Rel C Cs cap { B with log := L } K { B' with log := L } S F :=
  have t := h.tidy.congr (B' := { B with log := L }) rfl rfl rfl rfl rfl subset_rfl
  h.frame t.2 t.1 (by rw [h.board]; rfl) rfl
theorem hear_eq (M : Notes R) (z : Oracle R) (v) : M.hear z v = { M with log := (M.hear z v).log } := by cases z <;> rfl
theorem fold_hear {ι : Type} (L : List ι) (z : ι → Oracle R) (v : (t : ι) → (z t).Val) (M M' : Notes R) (e : M.log = M'.log) :
    L.foldl (fun M t => M.hear (z t) (v t)) M = { M with log := (L.foldl (fun M t => M.hear (z t) (v t)) M').log } := by
  induction L generalizing M M' with
  | nil => rw [List.foldl_nil, List.foldl_nil, ← e]
  | cons t L ih =>
    rw [List.foldl_cons, List.foldl_cons, ih _ (M'.hear (z t) (v t)) (by generalize v t = w; generalize z t = y at w; cases y <;> simp [Notes.hear, e]),
      hear_eq M]
theorem told_each (h : Rel C Cs cap B K B' S F) (nb : ¬ Bad S.log F) {α : Type} {z : p.Place → Oracle R}
    (a : ∀ t, guess (z t) ∈ S.log ∨ (guess (z t)).1 ∈ S.opened) {f f' : p.Place → Work R α}
    (k : ∀ t K F, Rel C Cs cap B K B' S F → ¬ Bad S.log F → (guess (z t) ∈ S.log ∨ (guess (z t)).1 ∈ S.opened) →
      Until S.log (f t) K (up (f' t)) F fun a K₁ b F₁ => a = b ∧ Alike C Cs cap B B' S K F K₁ F₁) :
    Until S.log (each (p.h + 1) f) K (up (each (p.h + 1) f')) F fun a K₁ b F₁ => a = b ∧ Rel C Cs cap B K₁ B' S F₁ :=
  (read_each h nb fun t K F n r => k t K F r.1 n (a t)).mono fun _ _ _ _ _ e => ⟨e.1, e.2.1⟩

theorem swapCalls : SwapCalls := fun p R C Cs cap x _ hx B K B' S F h _ _ => by
  have e : first C Cs cap x B = board C Cs cap (screenForm C Cs) x B := by
    cases x <;> first | exact hx.elim | exact first_quiet rfl rfl
  have e' : second C Cs cap x (B', S) = plain C Cs cap x (B', S) := by
    cases x <;> first | exact hx.elim | exact second_quiet rfl
  refine agree_plain e e' h fun a r nb => ?_
  have a' := allowed h a
  have heard := fun z m => ((hears (S := S) (asked x)).2.2 z m).imp_right fun o => (hears (S := S) (asked x)).1.symm ▸ o
  generalize (asked x).foldl Side.hear S = S₁ at r nb heard ⊢
  have lg : B.log = B'.log := by rw [h.board]; rfl
  cases x with
  | hand | send => exact hx.elim
  | oracle z =>
    simp only [lock, board, if_pos a, if_pos a', up_map]
    refine Until.map ((read_told r nb (heard z (List.mem_singleton_self _))).mono ?_)
    rintro v K₁ _ F₁ - ⟨rfl, q⟩
    have := fold_hear [()] (fun _ => z) (fun _ => v) B.toNotes B'.toNotes lg
    refine ⟨rfl, ?_⟩
    rw [show B.hear z v = _ from this, hear_eq B'.toNotes]
    exact q.1.relog _
  | mac b a₀ j s =>
    simp only [lock, board, if_pos a, if_pos a', up_map]
    exact Until.map ((read_own r (z := .mac b a₀ j s) trivial).mono fun _ _ _ _ _ q => ⟨q.1, q.2.2.1⟩)
  | key k =>
    simp only [lock, board, if_pos a, if_pos a']
    have n : Next B { B with key := some k } := ⟨fun c => (c a).elim, fun _ _ => id, subset_rfl, fun _ => subset_rfl, fun _ _ _ => rfl⟩
    exact .pure ⟨rfl, r.frame n (r.tidy.same n rfl ⟨fun b J c => ⟨(r.tidy.inv.jobs.fine b J c).1, nofun⟩, r.tidy.inv.jobs.count⟩)
      (by rw [h.board]; rfl) rfl⟩
  | enrol a₀ U =>
    simp only [lock, board, if_pos a, if_pos a', up_map]
    exact Until.map ((read_rows r (.enrol U) a₀).mono fun _ _ _ _ _ q => ⟨q.1, q.2.1⟩)
  | seeds j l u =>
    simp only [lock, board, if_pos a, if_pos a', up_map, Notes.reads, Functor.map_map]
    refine Until.map ((told_each (α := Long) (z := fun t => .commit l.coin (p.keeper (.coin l.coin) t) (u t)) r nb
      (fun t => heard _ (List.mem_ofFn.2 ⟨t, rfl⟩)) fun t K F q n m => read_told q n m).mono ?_)
    rintro v K₁ _ F₁ - ⟨rfl, q⟩
    refine ⟨by simp [screenForm, lockForm], ?_⟩
    rw [fold_hear _ (fun t => .commit l.coin (p.keeper (.coin l.coin) t) (u t)) v B.toNotes B'.toNotes lg,
      fold_hear _ (fun t => .commit l.coin (p.keeper (.coin l.coin) t) (u t)) v B'.toNotes B'.toNotes rfl]
    exact q.relog _
  | «show» j l i b κ c =>
    simp only [lock, board, if_pos a, if_pos a', up_map]
    refine Until.map ((told_each (α := Word) (z := fun t => .show (l.at i).attempt (p.keeper (.attempt (l.at i).attempt) t) b (κ t)) r nb
      (fun t => heard _ (List.mem_ofFn.2 ⟨t, rfl⟩)) fun t K F q n m => read_told q n m).mono ?_)
    rintro v K₁ _ F₁ - ⟨rfl, q⟩
    exact ⟨by simp [screenForm, lockForm], q⟩

end OutsideTables.Wire.Ties

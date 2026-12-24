import LargeTables.Proof.Wire.ThinForms

/-! # What holds of record, memory and tables on the way from covers to traces -/
noncomputable section
namespace LargeTables.Wire.Thin
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name)
open MoulinCores (Chal)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party}

variable (C C') in
structure Inv (B : Rec R) (o : View p → Option (p.Party → Numbers R)) (T T' : Cells R) : Prop where
  off : ∀ c, DryCell c → T c = T' c
  used : ∀ κ, T (.cover κ) ≠ none → κ ∈ B.covers
  opened : ∀ v ∈ B.opened, ∃ y z, B.jobs (.number v) = some y ∧
    (∀ i : Fin 16, i.val < v.list.positions.length → T (.cover (position v i).kit) = some (z i)) ∧ o v = some (y.1.numbersOf C' y.2 v (y.1.masked y.2 z))
  shut : ∀ v ∉ B.opened, o v = none
  who : ∀ l j, j ∈ B.who l → j ∉ C
  bases : ∀ l J, B.bases l = some J → #l.signers = p.T ∧ l.positions.length ≤ 16 ∧ l.items.Nodup
  jobs : ∀ v y, B.jobs (.number v) = some y → #v.list.signers = p.T ∧ v.list.positions.length ≤ 16 ∧ y.2.length = v.list.positions.length
variable {B : Rec R} {o : View p → Option (p.Party → Numbers R)} {T T' U U' : Cells R}
theorem Inv.first : Inv C C' ({} : Rec R) (fun _ => none) (fun _ => none) (fun _ => none) :=
  ⟨fun _ _ => rfl, fun _ h => (h rfl).elim, nofun, fun _ _ => rfl, nofun, nofun, nofun⟩
theorem Inv.near (h : Inv C C' B o T T') : Near T T T' := ⟨h.off, fun _ => rfl⟩
theorem Inv.move (h : Inv C C' B o T T') (e : Near T U U') : Inv C C' B o U U' :=
  { h with off := e.1, used := fun κ k => h.used κ (e.2 κ ▸ k), opened := fun v hv => by simpa only [e.2] using h.opened v hv }
theorem most_le : p.most ≤ 16 := by unfold Profile.most; split <;> omega

variable {j : p.Party} {l : Label p} {J : Job R} {chals : List Chal}
theorem sent_who : (B.sent C j l J chals).who = update B.who l (insert j (B.who l)) := by cases l <;> rfl
theorem sent_jobs : (B.sent C j l J chals).jobs = update B.jobs l (some (J, chals)) := by cases l <;> rfl
theorem jobs_stay (a : B.Allows C (.send j l J chals)) {l' y} (e : B.jobs l' = some y) : (B.sent C j l J chals).jobs l' = some y := by
  rw [sent_jobs, update_apply]; split_ifs with c
  · subst c
    rcases a.2.2.1 with k | k
    · exact nomatch e.symm.trans k
    · exact k.symm.trans e
  · exact e
/-- The facts on the record alone. -/
theorem Inv.record (h : Inv C C' B o T T') (a : B.Allows C (.send j l J chals)) : let B' := B.sent C j l J chals
    (∀ l j, j ∈ B'.who l → j ∉ C) ∧ (∀ l J, B'.bases l = some J → #l.signers = p.T ∧ l.positions.length ≤ 16 ∧ l.items.Nodup) ∧
    ∀ v y, B'.jobs (.number v) = some y → #v.list.signers = p.T ∧ v.list.positions.length ≤ 16 ∧ y.2.length = v.list.positions.length := by
  refine ⟨fun l' i hi => ?_, fun l' J' e => ?_, fun v y e => ?_⟩
  · rw [sent_who, update_apply] at hi
    split_ifs at hi with c
    · exact (mem_insert.1 hi).elim (fun e => e ▸ a.1) (h.who _ _)
    · exact h.who _ _ hi
  · cases l with
    | list l =>
      replace e : update B.bases l (some J) l' = some J' := e
      rw [update_apply] at e
      split_ifs at e with c
      · subst c; exact ⟨a.2.2.2.2.1, a.2.2.2.2.2.2.1.trans most_le, a.2.2.2.2.2.2.2.1⟩
      · exact h.bases _ _ e
    | _ => exact h.bases _ _ e
  · rw [sent_jobs, update_apply] at e
    split_ifs at e with c
    · subst c; cases e
      have := h.bases _ _ a.2.2.2.2.2.2.1
      exact ⟨this.1, this.2.1, a.2.2.2.2.2.2.2⟩
    · exact h.jobs _ _ e
/-- The message completes step 2 on the true coin. -/
def Opens (C : Finset p.Party) (B : Rec R) (j : p.Party) (J : Job R) : Label p → Prop
  | .number v => B.Last C (.number v) v.list.signers j ∧ v.toss = some J.coin | _ => False
theorem Inv.quiet (h : Inv C C' B o T T') (a : B.Allows C (.send j l J chals)) (n : ¬ Opens C B j J l) : Inv C C' (B.sent C j l J chals) o T T' := by
  have e : (B.sent C j l J chals).opened = B.opened ∧ B.covers ⊆ (B.sent C j l J chals).covers := by
    cases l with
    | number v => exact ⟨Set.ext fun u => ⟨fun k => k.elim id fun k => (n k.2).elim, .inl⟩, fun _ => .inl⟩
    | _ => exact ⟨rfl, le_rfl⟩
  obtain ⟨r₁, r₂, r₃⟩ := h.record a
  refine ⟨h.off, fun κ k => e.2 (h.used κ k), fun v hv => ?_, fun v hv => h.shut v (e.1 ▸ hv), r₁, r₂, r₃⟩
  obtain ⟨y, z, k, k'⟩ := h.opened v (e.1 ▸ hv)
  exact ⟨y, z, jobs_stay a k, k'⟩
theorem position_mem (v : View p) {i : ℕ} (h : i < v.list.positions.length) : position v i ∈ v.list.positions := by
  rw [position, List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
theorem numbersOf_congr (v : View p) {y y' : Fin 16 → R.long.P} (e : ∀ i : Fin 16, i.val < v.list.positions.length → y i = y' i) :
    J.numbersOf C' chals v y = J.numbersOf C' chals v y' := by
  funext j i; unfold Job.numbersOf; split_ifs with c
  exacts [by rw [e i c], rfl]
theorem Inv.opens {v : View p} (h : Inv C C' B o T T') (a : B.Allows C (.send j (.number v) J chals)) (f : B.Fresh C (.send j (.number v) J chals))
    (n : Opens C B j J (.number v)) {z : Covers R} (e₁ : ∀ i : Fin 16, i.val < v.list.positions.length → U (.cover (position v i).kit) = some (z i))
    (e₂ : ∀ c, (∀ i : Fin 16, i.val < v.list.positions.length → c ≠ .cover (position v i).kit) → U c = T c) :
    Inv C C' (B.sent C j (.number v) J chals) (update o v (some (J.numbersOf C' chals v (J.masked chals z)))) U T' := by
  obtain ⟨r₁, r₂, r₃⟩ := h.record a
  have fresh := f n.1
  rw [if_pos n.2] at fresh
  refine ⟨fun c hc => (e₂ c fun _ _ => hc _).trans (h.off c hc), fun κ k => ?_, fun u hu => ?_, fun u hu => ?_, r₁, r₂, r₃⟩
  · by_cases c : ∃ i : Fin 16, i.val < v.list.positions.length ∧ κ = (position v i).kit
    · obtain ⟨i, hi, rfl⟩ := c
      exact .inr ⟨n.1, n.2, _, position_mem v hi, rfl⟩
    · exact .inl (h.used κ (e₂ _ (fun i hi x => c ⟨i, hi, Cell.cover.inj x⟩) ▸ k))
  · by_cases c : u = v
    · subst c; exact ⟨(J, chals), z, by rw [sent_jobs, update_self], e₁, update_self ..⟩
    · obtain ⟨y, w, k, k₁, k₂⟩ := h.opened u (hu.elim id fun x => (c x.1).elim)
      refine ⟨y, w, jobs_stay a k, fun i hi => (e₂ _ fun i' hi' x => fresh _ (position_mem v hi') ?_).trans (k₁ i hi), by rwa [update_of_ne c]⟩
      exact Cell.cover.inj x ▸ h.used _ (by rw [k₁ i hi]; nofun)
  · have c : u ≠ v := fun c => hu (.inr ⟨c, n⟩)
    rw [update_of_ne c]; exact h.shut u fun x => hu (.inl x)
/-- The kits of a list are distinct. -/
theorem kits_apart (v : View p) (h : v.list.items.Nodup) {i k : ℕ} (hi : i < v.list.positions.length) (hk : k < v.list.positions.length)
    (e : (position v i).kit = (position v k).kit) : i = k := by
  have w := List.pairwise_iff_getElem.1 (List.nodup_flatMap.1 h).2
  simp only [position, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hk] at e
  rcases lt_trichotomy i k with c | c | c
  · exact (w i k hi hk c (a := .kit v.list.positions[i].kit) (by simp) (by simp [e])).elim
  · exact c
  · exact (w k i hk hi c (a := .kit v.list.positions[i].kit) (by simp [e]) (by simp)).elim

end LargeTables.Wire.Thin

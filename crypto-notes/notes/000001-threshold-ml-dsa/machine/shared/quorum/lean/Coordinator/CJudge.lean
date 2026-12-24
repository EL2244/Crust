import Coordinator.CHold
/-! The reports of a dispute. -/
namespace Threshold.Moulin.Out.C
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical DisputeCoord
variable {o : Ops} {c : Case} {ans : Nat → Bytes → Bytes} {m : Com} {d w : Nat} {F : Nat → Option File} {hon : Nat → Prop} {t : Hall} {G : List Nat}

theorem nat_ne {b : Bool} : b.toNat ≠ 0 ↔ b = true := by cases b <;> decide
theorem skip_at {A : Bytes} {n : Nat} (h : A.length = n) (r : Bytes) (k : Nat) : (A ++ r).getD (n + k) 0 = r.getD k 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), h, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]
theorem tab_at {n k : Nat} (h : k < n) (g : Nat → Nat) (r : Bytes) : (tab n g ++ r).getD k 0 = g k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [JPf.length_tab]; exact h), ← List.getD_eq_getElem?_getD, getD_tab' _ _ h]
theorem disputeCoord_report (Z : DisputeCoord) {k : Nat} (h : k < 128) : Z.report.getD (4 + k) 0 = (Z.named k).toNat ∧ Z.report.getD (132 + k) 0 = (Z.late k).toNat := by
  rw [DisputeCoord.report, List.append_assoc, List.append_assoc, List.append_assoc, show 132 + k = 4 + (128 + k) by omega, skip_at (n := 4) rfl,
    skip_at (n := 4) rfl, skip_at (JPf.length_tab ..), tab_at h, tab_at h]
  exact ⟨rfl, rfl⟩
theorem Told.facts (h : Told o c G t) : (∀ k, k < 128 → (t.told.getD (4 + k) 0 ≠ 0 → t.D.named k = true) ∧ (t.told.getD (132 + k) 0 ≠ 0 → t.D.late k = true)) ∧
    ((if ¬ t.told.headD 0 ≠ 0 then 2 else if c.st = none then 3 else 4) ≤ t.lates → t.told.getD 2 0 ≠ 0) ∧
    (t.told.getD 2 0 ≠ 0 → t.D.step = 4 ∧ (t.told.headD 0 ≠ 0 ↔ t.D.notes ≠ none) ∧
      ∀ k, k < 128 → (t.D.named k = true → t.told.getD (4 + k) 0 ≠ 0) ∧ (t.D.late k = true → t.told.getD (132 + k) 0 ≠ 0)) := by
  rcases h.told with ⟨e, z⟩ | ⟨Z, e, a1, a2, a3, a4, a5⟩ <;> rw [e]
  · exact ⟨fun _ _ => ⟨(absurd rfl ·), (absurd rfl ·)⟩, by rw [if_pos (· rfl)]; omega, (absurd rfl ·)⟩
  have two : Z.report.getD 2 0 ≠ 0 ↔ Z.step = 4 := nat_ne.trans decide_eq_true_iff
  refine ⟨fun k hk => ?_, fun z => two.2 ?_, fun z => ⟨a1 ▸ two.1 z, ?_, fun k hk => ?_⟩⟩
  · rw [(disputeCoord_report Z hk).1, (disputeCoord_report Z hk).2, nat_ne, nat_ne]; exact ⟨a3 k, a2 ▸ id⟩
  · have := h.lates; have := h.form.early.2.2.2
    by_cases a : Z.report.headD 0 ≠ 0
    · rw [if_neg (· a)] at z
      by_cases b : c.st = none
      · have : t.D.step ≠ 3 := fun s => (h.form.few s).2 b
        rw [if_pos b] at z; omega
      · rw [if_neg b] at z; omega
    · have : ¬ (Z.step = 2 ∨ Z.step = 3) := fun s => a (nat_ne.2 (Option.isSome_iff_ne_none.2 (a5 s)))
      rw [if_pos a] at z; omega
  · rw [← (a4 (two.1 z)).2]; exact nat_ne.trans Option.isSome_iff_ne_none
  · rw [(disputeCoord_report Z hk).1, (disputeCoord_report Z hk).2, nat_ne, nat_ne, (a4 (two.1 z)).1, a2]; exact ⟨id, id⟩
theorem wave_eq (x : Octets) : ∃ g, (t.move o c ans w hon (.next x)).D = { t.D.next c (x.nat.headD 0 = 1) with out := g } := by
  simp only [Hall.move]
  obtain ⟨g, q, e, -⟩ := fold_dial (c := c) (List.range w) _ List.nodup_range
  exact ⟨g, congrArg Hall.D e⟩
theorem waves_eq (lt : c.i < c.N) : ∀ (n : Nat) {t : Hall}, (∃ g, t.D = { ask {} 1 (· = c.i) with out := g }) →
    ∃ g, ((List.replicate n (Move.next [])).foldl (Hall.move o c ans w hon) t).D = { ask {} 1 (· = c.i) with out := g }
  | 0, _, h => h
  | n + 1, t, ⟨g, e⟩ => waves_eq lt n ((wave_eq (t := t) []).imp fun _ k => by
    rw [k, e, DisputeCoord.next, if_neg nofun, if_pos (.inr ⟨nofun, c.i, lt, to_dec rfl⟩)])
/-- The first waves, and the claim or row of a corrupt i. -/
theorem lead_made (lt : c.i < c.N) {x a : Octets} {n b dg} (k : Made o c a.nat b dg) (ne : a.nat ≠ []) (hi : c.i < w ∧ ¬ hon c.i) :
    let u := (Move.next x :: .replicate n (.next []) ++ [Move.hand c.i a]).foldl (Hall.move o c ans w hon) { good := G }; u.D.notes = some b ∧ u.D.dg = dg := by
  intro u
  obtain ⟨g, e⟩ := waves_eq (o := o) (ans := ans) (w := w) (hon := hon) lt n (wave_eq (o := o) (ans := ans) (w := w) (hon := hon) (t := { good := G }) x)
  have s : u.D = _ := congrArg Hall.D (List.foldl_append.trans (if_pos hi))
  rw [s]
  dsimp only
  rw [List.foldl_cons, e]
  refine take_cases (P := fun Z => Z.notes = some b ∧ Z.dg = dg) (fun z => absurd (z.symm.trans (to_dec rfl)) nofun) fun _ _ _ =>
    ⟨fun z => z.elim (absurd · ne) (absurd rfl ·.1), fun _ z => absurd ?_ (Eq.mp (if_pos rfl) z), fun _ _ b' dg' k' => ?_, nofun, nofun, (absurd rfl ·)⟩
  · rcases k with ⟨st, e, n, -⟩ | ⟨e, n, -⟩
    · rw [if_neg (by rw [e]; nofun)]; exact n
    · rw [if_pos e]; exact n
  · rcases k with ⟨st, e, -, rfl, rfl⟩ | ⟨e, -, rfl, rfl⟩ <;> rcases k' with ⟨st', e', -, rfl, rfl⟩ | ⟨e', -, rfl, rfl⟩ <;> cases e.symm.trans e' <;>
      exact ⟨rfl, rfl⟩
variable (B : Bar o c ans m d F) (h : Told o c G t) (H : Held o c ans m d F t) (M : Many m F t.good) (s : t.D.step = 4) (n : t.D.notes ≠ none)
  (ni : ¬ t.D.named c.i = true)
include B h H M s n ni
/-- At most f good parties deny a row whose owner is not named. -/
theorem few_deny (e : c.st = none) (hi : c.i ∉ t.good) : (t.good.countP fun l =>
    ans l (bytesOf c.name ++ l :: 2 :: c.i :: l :: (bytesOf t.D.dg ++ note c t.D l)) = [0]) ≤ m.f := by
  rw [List.countP_eq_length_filter]
  refine Nat.le_trans (count_ge (v := 1) (M.1.sublist List.filter_sublist) fun l hl => ?_) (B.par.1 ▸ ((h.form.fin s n).resolve_left ni).1)
  obtain ⟨a, z⟩ := List.mem_filter.1 hl
  have li : l ≠ c.i := fun w => hi (w ▸ a)
  obtain ⟨-, -, u, v⟩ := M.hon B a
  obtain ⟨y, f, k⟩ := H.safe.said l u v (((H.fair _ M fun _ => id).said n (by omega) l a li).resolve_right (by omega))
  refine ⟨B.par.2 ▸ u, (k.resolve_right fun k => ?_).1⟩
  replace z := of_dec z
  rw [B.filed.ans, f, Option.elim, says_witness B.facts.1 B.facts.2.1 (B.filed.file _ _ f).2.2.1 u u li li _ (note_length B h.form n u li),
    if_pos k.2.1] at z
  cases z
theorem not_true (no : ¬ Slip o c F t.D) {st y} (e : c.st = some st) (hj : st.j.val ∈ t.good) (f : F st.j.val = some y) : ¬ Fits o (y.pk st.i) st := by
  have k := ((h.form.fin s n).resolve_left ni).2 (by rw [e]; nofun)
  rw [(B.facts.2.2.2 st e).1] at k
  obtain ⟨st', y', e', -, f', z⟩ := (H.fair _ M fun _ => id).late _ hj
    (k.resolve_left fun k => no (H.safe.named _ (B.filed.file _ _ f).1 (B.filed.file _ _ f).2.1 k))
  cases e.symm.trans e'; cases f.symm.trans f'
  exact z
end Threshold.Moulin.Out.C

import MoulinTables.Proof.Two.Late.Hosts

/-! # The late draws in two rounds -/
noncomputable section
namespace MoulinTables.Two
open Common Common.KeyOnly Function Classical MoulinTables.Late
namespace Late
variable {p : Profile} {N : Counts} (ball : Seed → Out) (key : Key) {s : Seen₂ p}

local instance (priority := high) slots : DecidableEq (Name ⊕ Name) := fun a b => propDecidable (a = b)
/-- An attempt is read until its Answer, and a coin until its list is complete. -/
def live (s : Seen₂ p) : Name ⊕ Name → Prop
  | .inl a => s.covers a ≠ none ∧ s.masks a = none
  | .inr n => n ∈ s.coins ∧ s.lists n = none
def post (s : Seen₂ p) : Name ⊕ Name → PMF (Cell p)
  | .inl a => (law key (s.cover a) (s.commits a)).map (·, 0)
  | .inr _ => (unif Toss).map (blank, ·)
/-- The record is sound, and a kit masks for the attempt of its name. -/
def Kept (s : Seen₂ p) : Prop := Sound s ∧ ∀ κ y, s.masks κ = some y → y.1 = κ

/-- The states that the late host reaches are records after the call. -/
theorem reached {x : Ask p} {r t} (hr : r ∈ (late₂ ball key x s).support) (ht : t ∈ r.2) : ∃ o, t = noteBoth s x r.1.1 o := by
  cases x with
  | key | coin => obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨[], (Option.some.inj ht).symm⟩
  | attempt | commit | plus => obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact ⟨[], (Option.some.inj ht).symm⟩
  | complete l =>
    obtain ⟨κ, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    unfold completed at hr
    split_ifs at hr
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; cases ht
    · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact ⟨w.2, (Option.some.inj ht).symm⟩
  | answer a c =>
    obtain ⟨v, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨z, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact ⟨[], (Option.some.inj ht).symm⟩
theorem Kept.note (h : Kept s) {Q} {x : Ask p} (al : Rules s Q x) (r o) : Kept (noteBoth s x r o) := by
  cases x with
  | key => exact ⟨h.1.note (Q := Q) (x := .key) trivial _ _, h.2⟩
  | plus κ l i => exact ⟨h.1.note (Q := Q) (x := .plus κ l i) trivial _ _, h.2⟩
  | coin n => exact ⟨h.1.note (Q := Q) (x := .coin n) al _ _, h.2⟩
  | commit a C v => exact ⟨h.1.note (Q := Q) (x := .commit a (v.moves C a)) al _ _, h.2⟩
  | complete l => exact ⟨h.1.note (Q := Q) (x := .complete l) al _ _, h.2⟩
  | attempt a v => exact ⟨(h.1.note al.1 _ _).note (Q := Q) (x := .kit a ()) al.2 _ _, h.2⟩
  | answer a c =>
    obtain ⟨fit, free, e, t, rest⟩ := al
    refine ⟨(h.1.note (Q := Q) (x := .mask a a c) ⟨fit, free, e, _, t⟩ _ _).note (Q := Q) (x := .verdict a a c r.1) ⟨update_self .., e, t, rest⟩ _ _,
      fun κ y m => ?_⟩
    by_cases k : κ = a
    · subst k
      simp only [noteBoth, Seen.note, Seen.after, update_self, Option.some.injEq] at m
      rw [← m]
    · exact h.2 κ y ((update_of_ne k ..).symm.trans m)

/-- A call leaves the other cells as they are. -/
theorem others {Q} {x : Ask p} (al : Rules s Q x) (a : Option (Name ⊕ Name)) (own : a = some (cellOf x) ∨ x = .key ∨ ∃ κ l i, x = .plus κ l i) :
    Others (late₂ ball key) live (post key) x s a := fun r hr t ht b hb hl => by
  obtain ⟨o, rfl⟩ := reached ball key hr ht
  rcases own with rfl | rfl | ⟨κ, l, i, rfl⟩
  rotate_left
  · cases b <;> exact ⟨hl, rfl⟩
  · cases b <;> exact ⟨hl, rfl⟩
  have ne : b ≠ cellOf x := fun e => hb (congrArg some e)
  cases x with
  | key | plus => cases b <;> exact ⟨hl, rfl⟩
  | attempt a v =>
    rcases b with b | b
    · have e : (noteBoth s (.attempt a v) r.1.1 o).covers b = s.covers b := update_of_ne (fun e => ne (congrArg _ e)) ..
      exact ⟨⟨e ▸ hl.1, hl.2⟩, by simp only [post, Seen.cover, e]; rfl⟩
    · exact ⟨hl, rfl⟩
  | coin n =>
    rcases b with b | b
    · exact ⟨hl, rfl⟩
    · exact ⟨⟨hl.1.resolve_left fun e => ne (congrArg _ e), hl.2⟩, rfl⟩
  | commit a C v =>
    rcases b with b | b
    · have e : (noteBoth s (.commit a C v) r.1.1 o).commits b = s.commits b := update_of_ne (fun e => ne (congrArg _ e)) ..
      exact ⟨hl, by simp only [post, e]; rfl⟩
    · exact ⟨hl, rfl⟩
  | complete l =>
    rcases b with b | b
    · exact ⟨hl, rfl⟩
    · exact ⟨⟨hl.1, (update_of_ne (fun e => ne (congrArg _ e)) ..).symm.trans hl.2⟩, rfl⟩
  | answer a c =>
    rcases b with b | b
    · exact ⟨⟨hl.1, (update_of_ne (fun e => ne (congrArg _ e)) ..).symm.trans hl.2⟩, rfl⟩
    · refine ⟨⟨hl.1, ?_⟩, rfl⟩
      by_cases e : (s.home a).map (·.1) = some b
      · exact Option.map_eq_none_iff.1 ((if_pos e).symm.trans hl.2)
      · exact (if_neg e).symm.trans hl.2

theorem step {Q} {x : Ask p} (h : Kept s) (al : Rules s Q x) : Step (late₂ ball key) (onCells ball key) live (post key) x s := by
  have idle (x : Ask p) (e : ∀ t, act ball key x s t = (fun r => (r.1, r.2.map (·, t))) <$> late₂ ball key x s) (m : Cells p) :
      onCells ball key x (s, m) = (late₂ ball key x s).map fun r => (r.1, r.2.map (·, m)) := ext_mean fun g => by
    simp only [onCells, e, mean_map, mean_map', Option.map_map, comp_def, update_eq_self]
  have o := others ball key al _ (.inl rfl)
  cases x with
  | key => exact .idle (idle _ fun _ => rfl) (others ball key al _ (.inr (.inl rfl)))
  | plus κ l i => exact .idle (idle _ fun _ => rfl) (others ball key al _ (.inr (.inr ⟨_, _, _, rfl⟩)))
  | attempt a v =>
    refine .cell (.inl a) (act ball key _ s) (fun _ t => post key t (.inl a)) (fun _ => rfl) (.inr fun c => ext_mean fun g => ?_) (fun _ _ _ _ _ => rfl) o
    have none : s.commits a = none := by_contra fun n => by
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 n; exact (h.1.covered a y hy).1 al.1
    have e (y) : post key (noteBoth s (.attempt a v) y []) (.inl a) = (law key ⟨v, y.1, y.2⟩ .none).map (·, 0) := by
      have c : (noteBoth s (.attempt a v) y []).cover a = ⟨v, y.1, y.2⟩ := by
        simp only [noteBoth, Seen.note, Seen.after, Seen.cover, update_self, Option.getD_some]
      rw [post, c, show (noteBoth s (.attempt a v) y []).commits a = .none from none]
    simp only [act, Vault.answer, thenCell, late₂, plain, mean_map', mean_bind', mean_pure', mean_bind, Option.elim_some, e, mean_map, update_self]
    exact born key v fun y t => g ((y, []), some (noteBoth s (.attempt a v) y [], t, 0))
  | coin n =>
    refine .cell (.inr n) (act ball key _ s) (fun _ t => post key t (.inr n)) (fun _ => rfl) (.inr fun c => ext_mean fun g => ?_) (fun _ _ _ _ _ => rfl) o
    simp only [act, thenCell, late₂, plain, post, mean_map', mean_pure', mean_bind, Option.elim_some, mean_map]
  | commit a C v =>
    have free : s.masks a = none := by_contra fun n => by
      obtain ⟨⟨b, c, D⟩, hy⟩ := Option.ne_none_iff_exists'.1 n
      obtain rfl : b = a := h.2 a _ hy
      exact h.1.masked _ _ _ _ hy al.2.1
    refine .cell (.inl a) (act ball key _ s) (fun _ t => post key t (.inl a)) (fun _ => rfl) (.inl ⟨⟨al.1, free⟩, ext_mean fun g => ?_⟩)
      (fun _ _ _ _ _ => rfl) o
    have e (y) : post key (noteBoth s (.commit a C v) y []) (.inl a) = (law key (s.cover a) (some (v.moves C a, y))).map (·, 0) := by
      rw [post, show (noteBoth s (.commit a C v) y []).commits a = some (v.moves C a, y) from update_self ..]; rfl
    simp only [act, thenCell, late₂, plain, mean_map', mean_bind', mean_pure', mean_bind, Option.elim_some, e, mean_map]
    simp only [cellOf, post, show s.commits a = none from al.2.1, mean_map]
    exact committed key _ _ fun y t => g ((y, []), some (noteBoth s (.commit a C v) y [], t, 0))
  | complete l =>
    refine .last (.inr l.coin) (act ball key _ s) (fun _ => rfl) ⟨al.1, al.2.1⟩ (ext_mean fun g => ?_) (fun r hr t ht hl => ?_) o
    · simp only [act, late₂, cellOf, post, mean_map', mean_bind', mean_bind, mean_map, Option.map_map, comp_def, Option.map_id']
    · obtain ⟨w, rfl⟩ := reached ball key hr ht
      cases (update_self ..).symm.trans hl.2
  | answer a c =>
    obtain ⟨fit, free, e, t, rest⟩ := al
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (h.1.at_commit t).1
    refine .last (.inl a) (act ball key _ s) (fun _ => rfl) ⟨(h.1.covered a y hy).1, free⟩ (ext_mean fun g => ?_) (fun r hr t ht hl => ?_) o
    · have c' : s.commit a = y := by rw [Seen.commit, hy]; rfl
      simp only [act, late₂, plain, cellOf, post, hy, c', mean_map', mean_bind', mean_pure', mean_bind, mean_map, Option.map_some]
      refine (answered key p.digit _ (h.1.covered a y hy).2 c fun r => g ((r, []), some (noteBoth s (.answer a c) r []))).trans
        (mean_congr _ fun v _ => mean_congr _ fun z _ => ?_)
      cases z <;> simp only [Seen.finish, c', Option.elim_none, Option.elim_some, mean_pure', mean_map']
      rfl
    · obtain ⟨w, rfl⟩ := reached ball key hr ht
      cases (update_self ..).symm.trans hl.2
end Late
open Late

theorem stepLate : StepLate := fun p N ball key good D => by
  rw [odds_kept, odds_kept, vaultWith, val_map (ok' := fun x t => Admits t.1 N x) (fun u => (u.1, cells u.2)) (fun _ _ => .rfl)
    (fun x t _ => vault_cells ball key good.2.2.2.2 x t),
    val_late_start (L := late₂ ball key) (live := live) (post := post key) (ok := fun x s => Admits s N x) Kept
      (fun x u hu n r hr t ht => by obtain ⟨o, rfl⟩ := reached ball key hr ht; exact hu.note n.1 _ _)
      (fun x u hu n => step ball key hu n.1) D _ _ ⟨sound_start, nofun⟩ fun | .inl _ => fun l => l.1 rfl | .inr _ => fun l => l.1]
  exact ENNReal.toReal_mono (val_ne_top _ _ _) (val_through N ball key D _)

end MoulinTables.Two

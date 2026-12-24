import LateApproval.Proof.Spare.Unfold

/-! # Only candidates of flagged attempts are written -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Function Classical MoulinTables
open scoped ENNReal
namespace Arm
variable {F : Form} {p : Profile} {flag : F.Cover → Bool} {N : Counts} {ball : Seed → Out} {k : Public}

/-- A walk keeps the covers, and writes only at the candidates of flagged attempts. -/
theorem walk_arms {A : Mat} {l : Listing p} {κ : Toss} : ∀ (rest : List Position) (i : ℕ) (live : Bool) (s : Blind F p),
    ∀ w ∈ (spareWalk flag ball A l κ rest i live s).support, w.2.2.covers = s.covers ∧ ∀ z ∈ w.2.1,
      ∃ y ∈ List.zipWith (fun (x : Position) (w : Bytes × Opened) => (x.attempt, w.1, w.2.map (·.1))) rest w.1,
        y.2.1 = z.1 ∧ z.2 ∈ y.2.2 ∧ flag (s.covers y.1) = true
  | [], _, _, s, w, hw => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hw
    exact ⟨rfl, nofun⟩
  | x :: rest, i, live, s, w, hw => by
    simp only [spareWalk_cons, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hw
    obtain ⟨y, -, o, -, D, -, b, -, w, hw, rfl⟩ := hw
    obtain ⟨c, h⟩ := walk_arms rest _ _ _ w hw
    refine ⟨c, fun z hz => ?_⟩
    rcases List.mem_append.1 hz with hz | hz
    · split_ifs at hz with a
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hz
        exact ⟨_, .head _, rfl, List.mem_map.2 ⟨_, List.mem_ofFn.2 ⟨j, rfl⟩, rfl⟩, (Bool.and_eq_true_iff.1 a).2⟩
      · cases hz
    · obtain ⟨v, hv, e⟩ := h z hz
      exact ⟨v, .tail _ hv, e⟩

/-- The log knows each flag, and each written point is a candidate of an attempt with a flag. -/
def Knows (flag : F.Cover → Bool) (L : Log) (s : Option (Spare F p)) : Prop := ∀ t ∈ s, (∀ a, flag (t.sim.covers a) = true → L.may a = true) ∧
  ∀ z ∈ t.armed, ∃ y ∈ L.points, y.2.1 = z.1 ∧ z.2 ∈ y.2.2 ∧ L.may y.1 = true

theorem knows_step (x : Use F p) (L : Log) (s : Option (Spare F p)) (h : Knows flag L s) :
    ∀ r ∈ (spare flag N ball k x s).support, Knows flag (Log.note flag x r.1 L) r.2 := by
  intro r hr
  have lost {y : x.Shown} (e : r ∈ (PMF.pure (y, none)).support) : Knows flag (Log.note flag x r.1 L) r.2 := by
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 e
    exact nofun
  cases s with
  | none => exact lost hr
  | some t =>
    obtain ⟨h1, h2⟩ := h t rfl
    simp only [spare, guarded] at hr
    split_ifs at hr
    swap
    · exact lost hr
    cases x with
    | nonce a v =>
      simp only [spareAnswer, blind, PMF.monad_map_eq_map, PMF.mem_support_map_iff] at hr
      obtain ⟨_, ⟨c, -, rfl⟩, rfl⟩ := hr
      rintro _ ⟨⟩
      have up (b) (e : L.may b = true) : update L.may a (L.may a || flag c) b = true := by
        by_cases z : b = a
        · subst z; simp [e]
        · rwa [update_of_ne z]
      refine ⟨fun b e => ?_, fun z hz => ?_⟩
      · by_cases z : b = a
        · subst z; simp only [update_self] at e; simp [Log.note, e]
        · exact up b (h1 b (by simpa only [update_of_ne z] using e))
      · obtain ⟨y, hy, e⟩ := h2 z hz
        exact ⟨y, hy, e.1, e.2.1, up _ e.2.2⟩
    | complete l =>
      simp only [spareAnswer, bind, PMF.mem_support_bind_iff] at hr
      obtain ⟨κ, -, hr⟩ := hr
      split_ifs at hr
      · exact lost hr
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      obtain ⟨c, h⟩ := walk_arms _ _ _ _ w hw
      rintro _ ⟨⟩
      refine ⟨fun b e => h1 b (c ▸ e), fun z hz => ?_⟩
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨y, hy, e⟩ := h2 z hz
        exact ⟨y, List.mem_append_left _ hy, e⟩
      · obtain ⟨y, hy, e⟩ := h z hz
        exact ⟨y, List.mem_append_right _ hy, e.1, e.2.1, h1 _ e.2.2⟩
    | commit a v =>
      simp only [spareAnswer, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
      obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := hr
      rintro _ ⟨⟩
      exact ⟨h1, h2⟩
    | verdict a κ c D =>
      simp only [spareAnswer, blind, pure, PMF.monad_map_eq_map, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hr
      obtain ⟨_, rfl, rfl⟩ := hr
      rintro _ ⟨⟩
      simp only [Log.note]
      split_ifs <;> exact ⟨h1, h2⟩
    | key | coin =>
      simp only [spareAnswer, blind, pure, PMF.monad_map_eq_map, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hr
      obtain ⟨_, rfl, rfl⟩ := hr
      rintro _ ⟨⟩
      exact ⟨h1, h2⟩
    | kit | plus | mask =>
      simp only [spareAnswer, blind, PMF.monad_map_eq_map, PMF.mem_support_map_iff] at hr
      obtain ⟨_, ⟨c, -, rfl⟩, rfl⟩ := hr
      rintro _ ⟨⟩
      exact ⟨h1, h2⟩

theorem arm_le (D : Namer F p) : ∀ (L : Log) (s : Option (Spare (flagged F) p)), Knows (F := flagged F) Prod.snd L s →
    mean (lawWith (spare (F := flagged F) Prod.snd N ball k) (logged (Log.note (F := flagged F) Prod.snd) (blinded D) L) s) (fun r =>
      ind ((r.1.1.1 ∧ ∀ y ∈ r.1.2.points, y.2.1 = r.1.1.2.1 → r.1.1.2.2 ∈ y.2.2 → r.1.2.may y.1 = false) ∧ r.2 ≠ none)) ≤
    mean (lawWith (veiled (spare (F := flagged F) Prod.snd N ball k)) D s) fun r => ind (Unwritten r) := by
  induction D with
  | ret a =>
    intro L s h
    refine (mean_pure _ _).le.trans ((ind_mono ?_).trans (Eq.ge (mean_pure _ _)))
    rintro ⟨⟨w, n⟩, e⟩
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 e
    refine ⟨w, t, ht, fun m => ?_⟩
    obtain ⟨y, hy, e⟩ := (h t ht).2 _ m
    exact absurd (n y hy e.1 e.2.1) (by simp [e.2.2])
  | draw d c ih =>
    intro L s h
    exact (mean_bind _ _ _).le.trans ((mean_mono _ fun b _ => ih b L s h).trans (mean_bind _ _ _).ge)
  | ask x c ih =>
    intro L s h
    refine (mean_bind _ _ _).le.trans (le_trans ?_ (mean_bind _ _ _).ge)
    rw [veiled, mean_map']
    exact mean_mono _ fun r hr => ih _ _ _ (knows_step _ L s h r hr)
end Arm

theorem stepArm : StepArm := by
  intro F p N ball k D
  have h := Arm.arm_le (N := N) (ball := ball) (k := k) D {} (some {}) (by rintro _ ⟨⟩; exact ⟨nofun, nofun⟩)
  refine ENNReal.toReal_mono ?_ ?_
  · rw [← mean_ind]; exact mean_ind_ne_top _ _
  · rw [← mean_ind, ← mean_ind, unflagged, mean_lawWith_map]; exact h

end LateApproval

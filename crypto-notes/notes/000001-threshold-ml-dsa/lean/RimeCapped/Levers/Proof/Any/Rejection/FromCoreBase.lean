import RimeCapped.Levers.Proof.Any.Rejection.Facts
import RimeCapped.Levers.Proof.Rejection.FromCore
/-! # Matching states of the core and of the signer's engine, for teams -/
noncomputable section
namespace RimeCapped.Levers.Any.Teams.OfCore
open Classical Finset Function Common Levers.Row
open Any.Core (Record Attempt Team Stage)
open scoped ENNReal
variable {G : Sharing} {κ : Choice} {A : Mat} {g : Seed → Out} {key : Key G} {Λ : Laws G.ρ}

/-- The record of the core: the public record with the nonce y and the refinement r. -/
def wear (y : Pair) (r : Vec 6 ℤ) (u : Try G) : Attempt G Pair := ⟨u.slot, u.team, u.stage, u.kept.map fun v => ⟨v.e, v.I, r⟩, y⟩
def dress (s : Record G (Seen G.ρ) Challenge) (ys : Name G → Pair) (rs : Name G → Vec 6 ℤ) : Record G Pair Challenge :=
  ⟨fun n => (s.attempts n).map (wear (ys n) (rs n)), s.teams, s.aimed, s.flagged⟩
section
variable (s : Record G (Seen G.ρ) Challenge) (ys : Name G → Pair) (rs : Name G → Vec 6 ℤ)
theorem dress_others (S num i) (P : Attempt G Pair → Prop) (P' : Try G → Prop) (h : ∀ y r u, P (wear y r u) ↔ P' u) :
    (dress s ys rs).Others S num i P ↔ s.Others S num i P' := by
  simp only [Record.Others, dress, Option.mem_def, Option.map_eq_some_iff]
  refine forall₂_congr fun l _ => ⟨?_, fun ⟨u, a, b⟩ => ⟨_, ⟨u, a, rfl⟩, (h ..).2 b⟩⟩
  rintro ⟨_, ⟨u, a, rfl⟩, b⟩; exact ⟨u, a, (h ..).1 b⟩
theorem dress_mayJoin (n x) : (dress s ys rs).MayJoin n x ↔ s.MayJoin n x :=
  and_congr_right fun _ => and_congr_right fun _ => dress_others s ys rs _ _ _ _ _ fun _ _ _ => .rfl
theorem dress_choose (y r u how) : (dress s ys rs).choose (wear y r u) how = s.choose u how := by cases how <;> rfl
theorem dress_aims (n y r u aim) : (dress s ys rs).aims n (wear y r u) aim = s.aims n u aim := by
  have o (z : Name G × Crew G × Core.Aim G.ρ × Fin G.ρ.J) (e : Option (Fin G.ρ.J)) (I : G.ρ.Places) :=
    dress_others s ys rs z.2.1.S z.2.1.num n.1 (fun v => v.stage = .shown ∧ ∃ k' ∈ v.kept, k'.e = e ∧ k'.I = I)
      (fun v => v.stage = .shown ∧ ∃ k' ∈ v.kept, k'.e = e ∧ k'.I = I) fun _ _ v => by simp [wear]
  refine Option.ext fun z => ?_
  rw [aims_eq, aims_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ⟨k, a, b, c⟩
    obtain ⟨v, a', rfl⟩ := Option.map_eq_some_iff.1 a
    exact ⟨v, a', b, (o ..).1 c⟩
  · rintro ⟨k, a, b, c⟩
    exact ⟨⟨k.e, k.I, r⟩, by simp [wear, a], b, (o ..).2 c⟩
theorem dress_member (n st) : (dress s ys rs).member n st =
    (s.member n st).map fun x => (wear (ys n) (rs n) x.1, x.2.1, x.2.2.1, ⟨x.2.2.2.e, x.2.2.2.I, rs n⟩) := by
  refine Option.ext fun z => ?_
  simp only [Option.map_eq_some_iff, member_eq]
  constructor
  · rintro ⟨a, b, c, d, e⟩
    obtain ⟨u, a', hu⟩ := Option.map_eq_some_iff.1 a
    obtain ⟨_, T, y, v⟩ := z
    obtain rfl := hu
    obtain ⟨v', e', rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨(u, T, y, v'), ⟨a', b, c, d, e'⟩, rfl⟩
  · rintro ⟨x, ⟨a, b, c, d, e⟩, rfl⟩
    exact ⟨by simp [dress, a], b, c, d, by simp [wear, e]⟩
theorem dress_put (n y r u) : (dress s ys rs).put n (wear y r u) = dress (s.put n u) (update ys n y) (update rs n r) := by
  simp only [dress, Record.put, Record.mk.injEq, and_true]
  funext m
  by_cases e : m = n
  · subst e; simp
  · simp [e]
theorem dress_put' (n u) : (dress s ys rs).put n (wear (ys n) (rs n) u) = dress (s.put n u) ys rs := by
  rw [dress_put, update_eq_self, update_eq_self]
theorem dress_drawn (n slot join l keys y v w) :
    (dress s ys rs).drawn n slot join l keys y w = dress (s.drawn n slot join l keys v w) (update ys n y) rs := by
  have a : ((dress s ys rs).drawn n slot join l keys y w).attempts = (dress (s.drawn n slot join l keys v w) (update ys n y) rs).attempts := by
    funext m
    simp only [dress, drawn_attempts]
    by_cases e : m = n
    · subst e; simp only [update_self, Option.map_some]; split_ifs <;> rfl
    · simp only [update_of_ne e, Option.map_map]
      exact congrArg (Option.map · _) (funext fun u => by simp only [comp_apply]; split_ifs <;> rfl)
  cases join <;> exact congrArg (Record.mk · _ _ _) a
end

/-- The hidden value h of the engine, beside the nonce y and the refinement r of the core. -/
def Fits (taken : Prop) (st : Stage) (h : Pair × Vec 6 ℤ) (y : Pair) (r : Vec 6 ℤ) : Prop :=
  (st ∈ [.drawn, .dropped, .kept] → h.1 = y) ∧ (st = .kept → h.2 = r) ∧ (st ∈ [.shown, .flagged, .answered] → ¬ taken → h.1 = (y.1, y.2 + r))
def Hid (t : Shared G) (a : Name G → Pair × Vec 6 ℤ) (ys : Name G → Pair) (rs : Name G → Vec 6 ℤ) : Prop :=
  ∀ n u, t.log.attempts n = some u → Fits (n ∈ t.taken) u.stage (a n) (ys n) (rs n)
variable {t t' : Shared G} {a : Name G → Pair × Vec 6 ℤ} {ys : Name G → Pair} {rs : Name G → Vec 6 ℤ}
theorem Hid.put (H : Hid t a ys rs) {n u h y r} (e : t'.log.attempts = update t.log.attempts n (some u)) (tk : t'.taken = t.taken)
    (f : Fits (n ∈ t.taken) u.stage h y r) : Hid t' (update a n h) (update ys n y) (update rs n r) := by
  intro m v hv
  rw [e] at hv
  rw [tk]
  by_cases c : m = n
  · subst c; simp only [update_self, Option.some.injEq] at hv ⊢; exact hv ▸ f
  · simp only [update_of_ne c] at hv ⊢; exact H m v hv
theorem Hid.put' (H : Hid t a ys rs) {n u h} (e : t'.log.attempts = update t.log.attempts n (some u)) (tk : t'.taken = t.taken)
    (f : Fits (n ∈ t.taken) u.stage h (ys n) (rs n)) : Hid t' (update a n h) ys rs := by
  simpa only [update_eq_self] using H.put e tk f
theorem Hid.drawn (H : Hid t a ys rs) (i slot join l keys y) :
    Hid (t.drawn κ i slot join l keys) (update a (t.next i) (y, 0)) (update ys (t.next i) y) rs := by
  intro m v hv
  simp only [Shared.drawn, drawn_attempts] at hv
  by_cases c : m = t.next i
  · subst c
    simp only [update_self, Option.map_some, Option.some.injEq] at hv ⊢
    have : v.stage = .drawn := by rw [← hv]; split_ifs <;> rfl
    simp [Fits, this]
  · simp only [update_of_ne c] at hv ⊢
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hv
    have := H m u hu
    split_ifs <;> exact this
/-- The signer's engine gives the sum of the nonces. -/
theorem takeAll_signer : ∀ (l : List (Name G)) (V : Name G → View G.ρ) (a : Name G → Pair × Vec 6 ℤ), l.Nodup →
    (∀ n ∈ l, ∃ I w c x, V n = .flagged I w c x) →
    (signer A Λ).takeAll l V a = .pure ((l.map fun n => (a n).1).sum, fun n => if n ∈ l then (0 : Pair × Vec 6 ℤ) else a n)
  | [], _, a, _, _ => congrArg (fun a => PMF.pure (0, a)) (funext fun n => (if_neg List.not_mem_nil).symm)
  | n :: l, V, a, d, h => by
    obtain ⟨hn, d⟩ := List.nodup_cons.1 d
    obtain ⟨I, w, c, x, e⟩ := h n List.mem_cons_self
    have ne {m} (hm : m ∈ l) : m ≠ n := fun e => hn (e ▸ hm)
    have ih := takeAll_signer l (update V n .gone) (update a n 0) d fun m hm => by rw [update_of_ne (ne hm)]; exact h m (List.mem_cons_of_mem _ hm)
    refine (congrArg₂ (fun v (p : PMF (Pair × (Name G → Pair × Vec 6 ℤ))) => ((signer A Λ).take v (a n)).bind fun y => p.map fun r => (y + r.1, r.2))
      e ih).trans ?_
    refine (PMF.pure_bind ..).trans ((PMF.pure_map ..).trans (congrArg PMF.pure (Prod.ext ?_ (funext fun m => ?_))))
    · exact congrArg ((a n).1 + List.sum ·) (List.map_congr_left fun m hm => by rw [update_of_ne (ne hm)])
    · show (if m ∈ l then (0 : Pair × Vec 6 ℤ) else update a n 0 m) = if m ∈ n :: l then 0 else a m
      by_cases c : m = n <;> simp [c]
/-- The state of the core with its table, and the state of the engine's host. -/
def Match (A : Mat) (g : Seed → Out) (key : Key G) (s : Core.State G × (Bytes → Option Out)) (t : Shared G × (Name G → Pair × Vec 6 ℤ)) : Prop :=
  ∃ ys rs, s = (⟨t.1.key, t.1.books, dress t.1.log ys rs⟩, t.1.table) ∧ Wf key t.1 ∧ RimeCapped.Reject.OfCore.Clean g t.1.table t.1.met ∧ Hid t.1 t.2 ys rs
end RimeCapped.Levers.Any.Teams.OfCore

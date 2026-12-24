import Pingo.Robust.Proof.Attempts.Steps
/-! # The rules for one unit, with potentials on views and audited nonces -/
noncomputable section
namespace Pingo.Robust.Proof
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical JointTest JointTest.Test JointTest.Proof Units
open Finset hiding image
open scoped ENNReal
open JointTest.Test.View
variable {T : Test} (a : Turn T) (κ : T.Known) (k : Key) (ball : Seed → Out)

variable (T) in
/-- A view of the base, and the audited nonces with their twists. -/
structure Sight where (v : T.View) (aud : T.Member → Option (T.Twist × Pair) := fun _ => none)
abbrev Sample : Act T → Type | .inl x => x.Sample | .inr _ => Pair
namespace Sight
variable (s : Sight T)
def out : Set T.Member := {i | s.aud i ≠ none}
def Al (x : Act T) : Prop := Allows a s.v.toSeen s.out x
def Legal : (x : Act T) → Sample x → Prop | .inl x, r => s.v.Legal x r | .inr _, _ => True
def reply : (x : Act T) → Sample x → Full x | .inl x, r => replyT a k s.v x r | .inr _, y => ((some y, []), 0, False)
def move : (x : Act T) → Sample x → Sight T
  | .inl x, r => ⟨moveT a k ball s.v x r, s.aud⟩
  | .inr x, y => ⟨s.v, update s.aud x.1 (some (x.2, y))⟩
def after (x : Act T) (F : Full x → Sight T → ℝ≥0∞) : ℝ≥0∞ := ∑' r : Sample x, if s.Legal x r then F (s.reply a k x r) (s.move a k ball x r) else 0
structure Ok : Prop where
  fine : Fine a k ball s.v
  aud : ∀ i, s.aud i ≠ none → i ∈ T.crew s.v.team ∧ s.v.images i = none
/-- The masses of the audited nonces in the game and in the middle host. -/
def paid : ℝ≥0∞ := ∏ i ∈ T.crew s.v.team, (s.aud i).elim 1 fun p => (T.draw κ k s.v.team i p.1).map (·.2) p.2
def free : ℝ≥0∞ := ∏ i ∈ T.crew s.v.team, (s.aud i).elim 1 fun p => audited T k.1.2 p.2
def real (g : T.Slot → ℝ≥0∞) : ℝ≥0∞ := s.paid κ k * s.v.real κ k g
def mid (g : T.Plan → ℝ≥0∞) : ℝ≥0∞ := s.free k * midT a κ k s.v g

variable {a κ k ball s}
theorem moveT_team (v : T.View) (x : T.Act) (r) : (moveT a k ball v x r).team = v.team := by cases x <;> rfl
theorem Ok.last_none (h : s.Ok a k ball) {x : Act T} (hx : s.Al a x) : s.v.last = none := by
  rcases x with x | ⟨i, tw⟩
  · exact h.fine.last_none (lets_of hx)
  · by_contra c
    obtain ⟨-, _, _, _, _, -, -, h3, -⟩ := h.fine.last c
    exact (h.fine.ok.score i _ (h3 i hx.1)).1 hx.2.1
theorem Ok.move (h : s.Ok a k ball) {x : Act T} (hx : s.Al a x) (r) (hr : s.Legal x r) : (s.move a k ball x r).Ok a k ball := by
  rcases x with x | ⟨i, tw⟩
  · refine ⟨h.fine.move (lets_of hx) r hr, fun j hj => ⟨(moveT_team ..).symm ▸ (h.aud j hj).1, ?_⟩⟩
    have := (h.aud j hj).2
    cases x with
    | draw i | last i => exact (update_of_ne (fun e : j = i => hx.2 (e ▸ hj)) ..).trans this
    | _ => exact this
  · refine ⟨h.fine, fun j hj => ?_⟩
    by_cases e : j = i
    · subst e; exact ⟨hx.1, hx.2.1⟩
    · exact h.aud j (by simpa [Sight.move, e] using hj)
theorem reply_injective (x : Act T) : Injective (s.reply a k x) := by
  rcases x with x | x
  · exact replyT_injective x
  · exact fun y y' e => Option.some.inj (congrArg (·.1.1) e)
theorem out_move (x : Act T) (r) : (s.move a k ball x r).out = mark s.out x := by
  rcases x with x | ⟨i, tw⟩
  · rfl
  · ext j
    by_cases e : j = i <;> simp [out, move, mark, e]
theorem after_mono {x : Act T} {F G : Full x → Sight T → ℝ≥0∞}
    (h : ∀ r, s.Legal x r → F (s.reply a k x r) (s.move a k ball x r) ≤ G (s.reply a k x r) (s.move a k ball x r)) :
    s.after a k ball x F ≤ s.after a k ball x G :=
  ENNReal.tsum_le_tsum fun r => by split_ifs with l; exacts [h r l, le_rfl]
theorem weighs_mul {σ : Type} {seen : σ → T.Seen} {z} {Λ : (σ → ℝ≥0∞) → ℝ≥0∞} (h : Weighs seen z Λ) (c : ℝ≥0∞) :
    Weighs seen z fun g => c * Λ g := by
  obtain ⟨H, w, f, e, h⟩ := h
  exact ⟨H, fun b => c * w b, f, e, fun g => by simp only [h, mul_assoc, ENNReal.tsum_mul_left]⟩
theorem real_weighs : Weighs (·.toSeen) s.v.toSeen (s.real κ k) := weighs_mul (s.v.real_weighs κ k) _
theorem mid_weighs : Weighs (·.toSeen) s.v.toSeen (s.mid a κ k) := weighs_mul midT_weighs _
theorem prod_audit {i tw} (hx : s.Al a (.inr (i, tw))) (y : Pair) (f : T.Member → T.Twist × Pair → ℝ≥0∞) :
    ∏ j ∈ T.crew s.v.team, (update s.aud i (some (tw, y)) j).elim 1 (f j) = f i (tw, y) * ∏ j ∈ T.crew s.v.team, (s.aud j).elim 1 (f j) := by
  have : s.aud i = none := by_contra hx.2.2
  rw [← mul_prod_erase _ _ hx.1, ← mul_prod_erase _ (fun j => (s.aud j).elim 1 (f j)) hx.1, update_self, this, Option.elim_none, one_mul]
  exact congrArg _ (prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)])
theorem real_step (h : s.Ok a k ball) {x : Act T} (hx : s.Al a x) (G : Full x × T.Slot → ℝ≥0∞) :
    s.real κ k (fun z => mean (realStep a κ k ball x z) G) = s.after a k ball x fun r w => w.real κ k fun t => G (r, t) := by
  rcases x with x | ⟨i, tw⟩
  · refine (congrArg _ (real_stepT h.fine (lets_of hx) G)).trans ((afterT_mul ..).symm.trans (tsum_congr fun r => ?_))
    simp only [real, paid, Sight.move, moveT_team]; rfl
  · rw [real_weighs.congr (g' := fun z => ∑' y, (T.draw κ k s.v.team i tw).map (·.2) y * G (((some y, []), 0, False), z)) fun z hz => by
      rw [realStep, mean_map, congrArg Seen.team hz]
      exact (mean_map _ (fun d : T.Latent × Pair => d.2) fun y => G (((some y, []), 0, False), z)).symm, real_weighs.tsum]
    refine tsum_congr fun y => (real_weighs.mul ..).trans (Eq.trans ?_ (if_pos trivial).symm)
    rw [real, ← mul_assoc, paid, ← prod_audit hx y fun j p => (T.draw κ k s.v.team j p.1).map (·.2) p.2]; rfl
theorem mid_step (h : s.Ok a k ball) {x : Act T} (hx : s.Al a x) (G : Full x × T.Plan → ℝ≥0∞) :
    (s.after a k ball x fun r w => w.mid a κ k fun t => G (r, t)) ≤ s.mid a κ k fun z => mean (midStep a κ k ball x z) G := by
  rcases x with x | ⟨i, tw⟩
  · refine le_trans (le_of_eq ((tsum_congr fun r => ?_).trans (afterT_mul ..))) (mul_le_mul_right (mid_stepT h.fine (lets_of hx) G) _)
    simp only [mid, free, Sight.move, moveT_team]; rfl
  · rw [mid_weighs.congr (g' := fun z => ∑' y, audited T k.1.2 y * G (((some y, []), 0, False), z)) fun z _ => by
      rw [midStep, mean_map]; rfl, mid_weighs.tsum]
    refine le_of_eq (tsum_congr fun y => ((mid_weighs.mul ..).trans (Eq.trans ?_ (if_pos trivial).symm)).symm)
    rw [mid, ← mul_assoc, free, ← prod_audit hx y fun _ p => audited T k.1.2 p.2]; rfl
theorem real_new (A : T.Team) (g) : real κ k ({ v := { team := A } } : Sight T) g = g { team := A } := by
  rw [real, View.real_new]; simp [paid]
theorem mid_new (A : T.Team) (g) : mid a κ k ({ v := { team := A } } : Sight T) g = g { team := A } := by
  rw [mid, mid_eq rfl, View.mid_new]; simp [free]
end Sight

variable (T) in
/-- A unit before its start, or with a view, or after a reply that it cannot give. -/
inductive Stage | bad | fresh | live (s : Sight T)
namespace Stage
open Sight
open JointTest.Test.Stage (pure_ind)
def first (x : Act T) : Stage T := (starts x).elim fresh fun A => live { v := { team := A } }
def next : Stage T → (x : Act T) → Full x → Stage T
  | bad, _, _ => bad
  | fresh, x, r => if r = noFull x then first x else bad
  | live s, x, r => if s.Al a x then if h : ∃ c, s.Legal x c ∧ s.reply a k x c = r then live (s.move a k ball x h.choose) else bad
      else if r = noFull x then live s else bad
def Ok : Stage T → Prop | bad => False | fresh => True | live s => s.Ok a k ball
def wts {σ : Type} (Λ : Sight T → (σ → ℝ≥0∞) → ℝ≥0∞) : Stage T → Option (σ × Set T.Member) → ℝ≥0∞
  | bad => 0
  | fresh => point none
  | live s => fun o => o.elim 0 fun t => Λ s fun z => ind ((z, s.out) = t)
def lift (Φ : Sight T → ℝ≥0∞) (b : ℝ≥0∞) : Stage T → ℝ≥0∞ | bad => 0 | fresh => b | live s => Φ s
variable {a κ k ball}
theorem next_move {s : Sight T} {x} (hx : s.Al a x) {c} (hc : s.Legal x c) :
    next a k ball (live s) x (s.reply a k x c) = live (s.move a k ball x c) := by
  have e : ∃ c', s.Legal x c' ∧ s.reply a k x c' = s.reply a k x c := ⟨c, hc, rfl⟩
  rw [next, if_pos hx, dif_pos e, Sight.reply_injective x e.choose_spec.2]
theorem next_bad {s : Sight T} {x} (hx : s.Al a x) {r} (h : ¬ ∃ c, s.Legal x c ∧ s.reply a k x c = r) :
    next a k ball (live s) x r = bad := by rw [next, if_pos hx, dif_neg h]
theorem ok_next {z : Stage T} (hz : z.Ok a k ball) (x r) : (next a k ball z x r).Ok a k ball ∨ next a k ball z x r = bad := by
  cases z with
  | bad => exact hz.elim
  | fresh =>
    rw [next]; split_ifs
    · rw [first]; cases starts x
      exacts [.inl trivial, .inl ⟨.of_ok (ok_new _) rfl, fun _ c => absurd rfl c⟩]
    · exact .inr rfl
  | live v =>
    rw [next]; split_ifs with a b
    exacts [.inl (Sight.Ok.move hz a _ b.choose_spec.1), .inr rfl, .inl hz, .inr rfl]
theorem sum_next {z : Stage T} (x) (F : Full x → Stage T → ℝ≥0∞) (hF : ∀ r, F r bad = 0) :
    ∑' r, F r (next a k ball z x r) = match z with
      | bad => 0
      | fresh => F (noFull x) (first x)
      | live s => if s.Al a x then s.after a k ball x fun r w => F r (live w) else F (noFull x) z := by
  cases z with
  | bad => simp only [next, hF, tsum_zero]
  | fresh => rw [tsum_eq_single (noFull x) fun r a => by rw [next, if_neg a, hF], next, if_pos rfl]
  | live v =>
    by_cases al : v.Al a x
    · simp only [if_pos al, Sight.after]
      have e (s) : (if v.Legal x s then F (v.reply a k x s) (live (v.move a k ball x s)) else 0) =
          (fun r => if ∃ s, v.Legal x s ∧ v.reply a k x s = r then F r (next a k ball (live v) x r) else 0) (v.reply a k x s) := by
        by_cases l : v.Legal x s
        · simp only [if_pos l]; rw [if_pos ⟨s, l, rfl⟩, next_move al l]
        · simp only [if_neg l]; rw [if_neg fun ⟨s', l', e⟩ => l (Sight.reply_injective x e ▸ l')]
      refine Eq.trans ?_ ((tsum_congr e).trans ((Sight.reply_injective x).tsum_eq (f := fun r =>
        if ∃ s, v.Legal x s ∧ v.reply a k x s = r then F r (next a k ball (live v) x r) else 0) ?_)).symm
      · refine tsum_congr fun r => ?_
        split_ifs with b
        · rfl
        · rw [next_bad al b, hF]
      · intro r b
        by_contra c
        exact b (if_neg fun ⟨s, _, e⟩ => c ⟨s, e⟩)
    · simp only [if_neg al]
      rw [tsum_eq_single (noFull x) fun r b => by rw [next, if_neg al, if_neg b, hF], next, if_neg al, if_pos rfl]

section Host
variable {σ : Type} {seen : σ → T.Seen} {new : T.Team → σ} {run : (x : Act T) → σ → PMF (Full x × σ)}
  {Λ : Sight T → (σ → ℝ≥0∞) → ℝ≥0∞} (W : ∀ s, Weighs seen s.v.toSeen (Λ s))
include W
theorem tsum_on (s) (g : Option (σ × Set T.Member) → ℝ≥0∞) : ∑' o, wts Λ (live s) o * g o = Λ s fun z => g (some (z, s.out)) := by
  have inj : Injective fun z : σ => some (z, s.out) := fun _ _ e => congrArg Prod.fst (Option.some.inj e)
  rw [← inj.tsum_eq]
  · simp only [wts, Option.elim, Prod.mk.injEq, and_true]; exact (W s).points _
  · rintro (_ | ⟨z, o⟩) c
    · exact absurd (zero_mul _) c
    · by_cases e : s.out = o
      · exact ⟨z, by rw [e]⟩
      · exact absurd (by simp [wts, e, ind, (W s).zero]) c
omit W in
theorem step_fresh (N : ∀ A g, Λ { v := { team := A } } g = g (new A)) (x r) :
    step (unit a seen new noFull run) (wts Λ fresh) x r = wts Λ (next a k ball fresh x r) := by
  funext o
  simp only [step, wts, tsum_point, unit, next, pure_ind, Prod.mk.injEq]
  by_cases c : r = noFull x
  · rw [first]; cases starts x <;> cases o <;> simp [c, point, N, ind, eq_comm, out]
  · simp [c, ind]
theorem step_refused {s : Sight T} {x} (hx : ¬ s.Al a x) (r) :
    step (unit a seen new noFull run) (wts Λ (live s)) x r = wts Λ (next a k ball (live s) x r) := by
  funext o
  rw [step, tsum_on W, (W s).congr (g' := fun z => ind (r = noFull x) * ind (o = some (z, s.out))) fun z hz => by
    rw [unit, hz, if_neg (by exact hx), ← ind_and, pure_ind, Prod.mk.injEq], (W s).mul, next, if_neg hx]
  split_ifs with c
  · rw [ind_pos c, one_mul]
    cases o with
    | none => simpa [ind, wts] using (W s).zero
    | some t => simp only [wts, Option.elim, Option.some.injEq, eq_comm]
  · rw [ind_neg c, zero_mul]; rfl
theorem step_allowed {s : Sight T} {x} (hx : s.Al a x) (r o) :
    step (unit a seen new noFull run) (wts Λ (live s)) x r o =
      Λ s fun z => mean (run x z) fun y => ind (y.1 = r ∧ some (y.2, mark s.out x) = o) := by
  rw [step, tsum_on W]
  refine (W s).congr fun z hz => ?_
  rw [unit, hz, if_pos (by exact hx), ← mean_ind_eq, KeyOnly.mean_map']
  simp only [Prod.mk.injEq]
theorem after_point {s : Sight T} {x} (hx : s.Al a x) (r o) :
    (s.after a k ball x fun r' w => Λ w fun t => ind (r' = r ∧ some (t, mark s.out x) = o)) = wts Λ (next a k ball (live s) x r) o := by
  have := sum_next (a := a) (k := k) (ball := ball) (z := live s) x (fun r' z => ind (r' = r) * wts Λ z o) fun _ => mul_zero _
  rw [tsum_eq_single r fun r' c => by rw [ind_neg c, zero_mul], ind_pos rfl, one_mul] at this
  simp only [this, if_pos hx]
  refine tsum_congr fun c => congrArg (ite _ · _) ?_
  simp only [ind_and, (W _).mul]
  cases o with
  | none => simp [ind, wts, (W _).zero]
  | some t => simp only [wts, Option.elim, Option.some.injEq, out_move]
end Host

theorem real_next {z : Stage T} (hz : z.Ok a k ball) (x r) :
    step (realUnit a κ k ball) (wts (Sight.real κ k) z) x r = wts (Sight.real κ k) (next a k ball z x r) := by
  cases z with
  | bad => exact hz.elim
  | fresh => exact step_fresh Sight.real_new x r
  | live v =>
    by_cases c : v.Al a x
    · funext o
      rw [realUnit, step_allowed (fun _ => Sight.real_weighs) c, Sight.real_step hz c, after_point (fun _ => Sight.real_weighs) c]
    · exact step_refused (fun _ => Sight.real_weighs) c r
theorem mid_next {z : Stage T} (hz : z.Ok a k ball) (x r) :
    wts (Sight.mid a κ k) (next a k ball z x r) ≤ step (midUnit a κ k ball) (wts (Sight.mid a κ k) z) x r := by
  cases z with
  | bad => exact hz.elim
  | fresh => exact (step_fresh Sight.mid_new x r).ge
  | live v =>
    by_cases c : v.Al a x
    · intro o
      rw [midUnit, step_allowed (fun _ => Sight.mid_weighs) c, ← after_point (fun _ => Sight.mid_weighs) c]
      exact Sight.mid_step hz c fun y => ind (y.1 = r ∧ some (y.2, mark v.out x) = o)
    · exact (step_refused (fun _ => Sight.mid_weighs) c r).ge
theorem keep {z : Stage T} (hz : z.Ok a k ball) (x r) :
    (next a k ball z x r).Ok a k ball ∨ step (realUnit a κ k ball) (wts (Sight.real κ k) z) x r = 0 :=
  (ok_next hz x r).imp_right fun e => by rw [real_next hz, e]; rfl
theorem lift_first {Φ : Sight T → ℝ≥0∞} {b : ℝ≥0∞} (start : ∀ A, Φ { v := { team := A } } ≤ b) (x : Act T) : lift Φ b (first x) ≤ b := by
  rw [first]; cases starts x; exacts [le_rfl, start _]
theorem tsum_one {σ : Type} {seen : σ → T.Seen} {Λ : Sight T → (σ → ℝ≥0∞) → ℝ≥0∞} (W : ∀ s, Weighs seen s.v.toSeen (Λ s)) (s) :
    ∑' o, wts Λ (live s) o = Λ s fun _ => 1 := by simpa using tsum_on W s fun _ => 1
end Stage

open Pingo.Robust.Proof.Stage
variable {a κ k ball} (Φ : Sight T → ℝ≥0∞) {b : ℝ≥0∞}
theorem not_released (x : Act T) : ¬ Released x (noShow x) := by
  rcases x with x | x
  · cases x <;> simp [Released, Act.Released, noShow, refuse, Act.refuse]
  · exact id
theorem faulty_view (start : ∀ A, Φ { v := { team := A } } ≤ b)
    (fall : ∀ s x, s.Ok a k ball → s.Al a x → s.after a k ball x (fun r w => if r.2.2 then w.real κ k fun _ => 1 else Φ w) ≤ Φ s)
    (u : Prog (Act T) Full Unit) : faulty (realUnit a κ k ball) (fun _ r => ¬ r.2.2) u none ≤ b := by
  refine faulty_le (Stage.Ok a k ball) (next a k ball) (wts (Sight.real κ k)) (lift Φ b)
    (fun z x r hz _ => keep hz x r) (fun z x r hz _ => (real_next hz x r).le) (fun z x hz => ?_) u (z := .fresh) trivial le_rfl
  let F : Full x → Stage T → ℝ≥0∞ := fun r z => if r.2.2 then ∑' o, wts (Sight.real κ k) z o else lift Φ b z
  refine (ENNReal.tsum_le_tsum fun r => (?_ : _ ≤ F r (next a k ball z x r))).trans ?_
  · simp only [F, real_next hz]; split_ifs <;> simp
  rw [sum_next x F fun _ => by simp [F, wts, lift]]
  cases z with
  | bad => exact hz.elim
  | fresh => exact (if_neg not_false).trans_le (lift_first start x)
  | live v =>
    dsimp only; split_ifs with c
    · simpa only [F, tsum_one fun _ => Sight.real_weighs, lift] using fall v x hz c
    · exact (if_neg not_false).le
theorem value_view {α : ℝ} {M : ℝ≥0∞} (ha : 1 < α) (one : 1 ≤ b) (start : ∀ A, Φ { v := { team := A } } ≤ b)
    (last : ∀ s, s.Ok a k ball → (s.real κ k fun _ => 1) ^ α / (s.mid a κ k fun _ => 1) ^ (α - 1) ≤ Φ s)
    (fall : ∀ s x, s.Ok a k ball → s.Al a x →
      s.after a k ball x (fun r w => if r.2.2 then 0 else (if Released x r.1 then M⁻¹ else 1) * Φ w) ≤ Φ s)
    (u : Prog (Act T) Full Unit) :
    value (realUnit a κ k ball) (midUnit a κ k ball) (fun _ r => ¬ r.2.2) (fun x r => Released x r.1) α M u (point none) (point none) ≤ b := by
  refine value_le (Stage.Ok a k ball) (next a k ball) (wts (Sight.real κ k)) (wts (Sight.mid a κ k)) (lift Φ b) ha
    (fun z x r hz _ => keep hz x r) (fun z x r hz _ => (real_next hz x r).le) (fun z x r hz _ => mid_next hz x r)
    (fun z hz => ?_) (fun z x hz => ?_) u (z := .fresh) trivial le_rfl le_rfl
  · cases z with
    | bad => exact hz.elim
    | fresh =>
      have e {σ : Type} : ∑' o : Option σ, point none o = 1 := by simpa using tsum_point (none : Option σ) fun _ => 1
      simpa [wts, e, lift] using one
    | live v => rw [tsum_one fun _ => Sight.real_weighs, tsum_one fun _ => Sight.mid_weighs]; exact last v hz
  let F : Full x → Stage T → ℝ≥0∞ := fun r z => if r.2.2 then 0 else (if Released x r.1 then M⁻¹ else 1) * lift Φ b z
  have no (z) : F (noFull x) z = lift Φ b z := (if_neg not_false).trans (by rw [if_neg (by exact not_released x), one_mul])
  refine (ENNReal.tsum_le_tsum fun r => (?_ : _ ≤ F r (next a k ball z x r))).trans ?_
  · simp only [F]; split_ifs <;> simp_all
  rw [sum_next x F fun _ => by simp [F, lift]]
  cases z with
  | bad => exact hz.elim
  | fresh => exact (no _).trans_le (lift_first start x)
  | live v => dsimp only; split_ifs with c; exacts [fall v x hz c, (no _).le]

end Pingo.Robust.Proof

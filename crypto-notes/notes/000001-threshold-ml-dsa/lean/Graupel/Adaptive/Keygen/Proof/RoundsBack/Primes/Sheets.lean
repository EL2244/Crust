import Graupel.Adaptive.Keygen.Proof.RoundsBack.Primes.Plan
import Graupel.Adaptive.Keygen.Proof.Wire.Masks.Moved
import Graupel.Keygen.Links.Proof.Tidy
/-! # Exact draws in the later rounds: cells of coins, and how the parties move -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Prime
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream honest)
open Graupel.Keygen.Links (Tools Hosting Seat Order Steps)
open Graupel.Keygen.Links.Trim (Near Calm leaves_seq leaves_all)
open Wire (Spare Stand Vault Notes Note Over note noting guarded)
open Wire.Hide (calm_map calm_ite calm_via leaves_map ordered_eq early_other simTail settle early fetch zeros)
open scoped ENNReal
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {α : Type}

/-! ## The tables -/
abbrev coin (d : Λ.Drawn Λ.Hist) : Wire.Spot ⊕ Wire.Secret Λ := .inr (.inr d)
section
variable (t : Notes Λ) (u : Lone T N F)
theorem both_left (x) : both T N h F c (.inl x) (t, u) = (single T N h F c x u).map fun r => (r.1, t, r.2) := by
  simp only [both, under, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem both_write (z y) : both T N h F c (.inr (.write z y)) (t, u) = .pure ((), update t z y, u) := by
  simp only [both, under, noting, lawWith_pure, PMF.pure_map]
theorem both_read (z) : both T N h F c (.inr (.read z)) (t, u) = (t z).elim ((Wire.Cell.law Λ (.inr z)).map
    fun y : Wire.Cell.Ans Λ (.inr z) => (y, update t z (some y), u)) fun y : Wire.Cell.Ans Λ (.inr z) => .pure (y, t, u) := by
  simp only [both, under, noting]
  cases t z
  · simp only [Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · simp only [Option.elim_some, lawWith_pure, PMF.pure_map]
theorem both_fill (z y) : both T N h F c (.inr (.fill z y)) (t, u) =
    .pure ((t (.inr (.inl z))).getD y, update t (.inr (.inl z)) ((t (.inr (.inl z))).getD y), u) := by
  simp only [both, under, noting, lawWith_pure, PMF.pure_map]
theorem both_search (x) : ∃ y, both T N h F c (.inr (.search x)) (t, u) = .pure (y, t, u) ∧
    ∀ d v, both T N h F c (.inr (.search x)) (update t (coin d) v, u) = .pure (y, update t (coin d) v, u) := by
  refine ⟨_, by simp only [both, under, noting, lawWith_pure, PMF.pure_map]; rfl, fun d v => ?_⟩
  have e (x) : update t (coin d) v (.inl x) = t (.inl x) := update_of_ne (show Sum.inl x ≠ coin d from nofun) ..
  simp only [both, under, noting, lawWith_pure, PMF.pure_map, e]
end
/-- A cell of coins may be drawn early. -/
theorem touch (d : Λ.Drawn Λ.Hist) (p : Wire.Under T N F Λ α) (φ : α → Lone T N F → ℝ≥0∞) (t : Notes Λ) (u) (e : t (coin d) = none) :
    (mean (lawWith (both T N h F c) p (t, u)) fun r => φ r.1 r.2.2) = mean (unif Keygen.Links.Coins) fun y =>
      mean (lawWith (both T N h F c) p (update t (coin d) (some y), u)) fun r => φ r.1 r.2.2 := by
  induction p generalizing t u with
  | ret a => simp only [lawWith, mean_pure, mean_const]
  | draw l k ih => simp only [lawWith, mean_bind]; rw [mean_comm]; exact mean_congr _ fun b _ => ih b t u e
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    have other {z} (ne : z ≠ coin d) (v y) : update (update t (coin d) (some y)) z v = update (update t z v) (coin d) (some y) :=
      update_comm ne.symm ..
    rcases x with x | z | ⟨z, v⟩ | ⟨z, v⟩ | x
    · simp only [both_left, mean_map]; rw [mean_comm]; exact mean_congr _ fun r _ => ih _ t _ e
    · by_cases q : z = coin d
      · subst q
        simp only [both_read, e, update_self, Option.elim_none, Option.elim_some, mean_map, mean_pure]; rfl
      · simp only [both_read, update_of_ne q, other q]
        cases t z
        · simp only [Option.elim_none, mean_map]; rw [mean_comm]
          exact mean_congr _ fun r _ => ih _ _ _ ((update_of_ne (Ne.symm q) ..).trans e)
        · simp only [Option.elim_some, mean_pure]; exact ih _ t _ e
    · simp only [both_write, mean_pure]
      by_cases q : z = coin d
      · subst q; simp only [update_idem, mean_const]
      · simp only [other q]; exact ih _ _ _ ((update_of_ne (Ne.symm q) ..).trans e)
    · have q : Sum.inr (Sum.inl z) ≠ coin d := nofun
      simp only [both_fill, mean_pure, update_of_ne q, other q]
      exact ih _ _ _ ((update_of_ne (Ne.symm q) ..).trans e)
    · obtain ⟨y, a, b⟩ := both_search (h := h) (c := c) t u x
      simp only [a, b, mean_pure]; exact ih _ t _ e
/-- The call reads and writes no cell of Z. -/
def Avoids {Q : Type} (Z : Λ.Drawn Λ.Hist → Prop) : Q ⊕ Note Λ → Prop
  | .inr (.read (.inr (.inr d))) | .inr (.write (.inr (.inr d)) _) => ¬ Z d
  | _ => True
theorem avoids_law {Z} {p : Wire.Under T N F Λ α} (hp : Calm (Avoids Z) p) (s) :
    ∀ r ∈ (lawWith (both T N h F c) p s).support, ∀ d, Z d → r.2.1 (coin d) = s.1 (coin d) := by
  induction p generalizing s with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact fun _ _ => rfl
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hp b) s r hb
  | ask x k ih =>
    intro r hr d m
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    refine (ih y.1 (hp.2 _) y.2 r hb d m).trans ?_
    obtain ⟨t, u⟩ := s
    have put {z} (v) (a : z = coin d → False) : update t z v (coin d) = t (coin d) := update_of_ne (fun q => a q.symm) ..
    rcases x with x | z | ⟨z, v⟩ | ⟨z, v⟩ | x
    · rw [both_left] at hy; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; rfl
    · rw [both_read] at hy
      cases q : t z <;> rw [q] at hy
      · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
        exact put _ fun a => by subst a; exact hp.1 m
      · rw [(PMF.mem_support_pure_iff ..).1 hy]
    · rw [both_write] at hy; rw [(PMF.mem_support_pure_iff ..).1 hy]; exact put _ fun a => by subst a; exact hp.1 m
    · rw [both_fill] at hy; rw [(PMF.mem_support_pure_iff ..).1 hy]; exact put _ nofun
    · obtain ⟨_, a, -⟩ := both_search (h := h) (c := c) t u x
      rw [a] at hy; rw [(PMF.mem_support_pure_iff ..).1 hy]

/-! ## The cells that a step reads -/
abbrev Called (Λ : Tools) := (Oracle ⊕ Stream) ⊕ Keygen.Links.Prim Λ
/-- The set Z holds cells of masks and errors alone. -/
def Taped (Z : Λ.Drawn Λ.Hist → Prop) : Prop := (∀ s i d x, ¬ Z (.opening s i d x)) ∧ ∀ i d x, ¬ Z (.coinKey i d x)
def Skips (Z : Λ.Drawn Λ.Hist → Prop) : Called Λ → Prop
  | .inr (.masks i s) => ¬ Z (.masks s i) | .inr (.errors i d) => ¬ Z (.errors d.1 i d) | _ => True
section
variable {Z : Λ.Drawn Λ.Hist → Prop} (z : Taped Z) {C : Finset Party} {e : Spare} {P : Stand}
theorem calm_along {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {G : Q → Prop} {G' : Q' → Prop}
    {k : (x : Q) → σ → Prog Q' R' (R x × σ)} (hk : ∀ x, G x → ∀ s, Calm G' (k x s)) {p : Prog Q R α} (hp : Calm G p) (s) :
    Calm G' (p.serve k s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b (hp b) s
  | ask x f ih => exact Near.seq (hk x hp.1 s) fun r => ih r.1 (hp.2 _) r.2
theorem calm_through {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {G : Q → Prop} {G' : Q' → Prop}
    {k : (x : Q) → Prog Q' R' (R x)} (hk : ∀ x, G x → Calm G' (k x)) {p : Prog Q R α} (hp : Calm G p) : Calm G' (p.via k) := by
  induction p with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b (hp b)
  | ask x f ih => exact Near.seq (hk x hp.1) fun r => ih r (hp.2 _)
include z
theorem avoids_real (w : Vault Λ) {x} (s : Skips Z x) : Calm (Avoids Z) (w.real N (toSolo T N F) C x : Wire.Under T N F Λ _) := by
  have ask (y) : Calm (Avoids Z) (Wire.reading (toSolo T N F) (.inl y) : Wire.Under T N F Λ _) := calm_via (fun _ => Near.call trivial) _
  let G : Keygen.Links.Public ⊕ Wire.Secret Λ → Prop := fun | .inr (.inr d) => ¬ Z d | _ => True
  refine calm_map _ (calm_along (G := Skips Z) (fun y m v => ?_) (Near.call s) _)
  rcases y with (y | y) | y
  · exact calm_map _ (ask _)
  · exact calm_map _ (ask _)
  refine calm_map _ (calm_through (G := G) (fun a m => ?_) ?_)
  · rcases a with ((a | a) | a) | a | a
    exacts [ask _, ask _, Near.call trivial, Near.call trivial, Near.call m]
  have stream (i j a) : Calm G (v.1.stream ∅ i j a) := calm_ite trivial (Near.call trivial)
  have zero (i ι a) : Calm G (v.1.zeroShare N ∅ i ι a) := calm_map _ (Near.each fun _ => calm_ite (calm_map _ (stream ..)) trivial)
  cases y with
  | link | reveal => trivial
  | pad => exact calm_map _ (zero ..)
  | masks | errors => exact calm_map _ (Near.call m)
  | coinKey => exact calm_map _ (Near.call (z.2 _ _ _))
  | G => exact calm_map _ (Near.call trivial)
  | vow =>
    simp only [Keygen.Links.Ring.answer]; split
    · trivial
    · exact Near.seq (zero ..) fun _ => Near.seq (Near.call (z.1 _ _ _ _)) fun _ => Near.seq (Near.call trivial) fun _ => trivial
  | _ => exact calm_map _ (stream ..)
theorem avoids_guarded (x) (s : Skips Z x) (w : Vault Λ) : Calm (Avoids Z) (guarded N h (toSolo T N F) C e P x w : Wire.Under T N F Λ _) := by
  have real (x : Keygen.Links.Prim Λ) (v : Vault Λ) (s : Skips Z (.inr x)) := avoids_real (T := T) (N := N) (F := F) (C := C) z v s
  rcases x with x | x
  · exact avoids_real z _ s
  cases x with
  | point => exact calm_ite trivial (calm_map _ (calm_ite trivial (real _ _ trivial)))
  | encrypt => exact calm_ite (real _ _ trivial) (calm_map _ (calm_ite (real _ _ trivial) trivial))
  | decrypt => exact calm_ite trivial (real _ _ trivial)
  | masks | errors => exact calm_ite trivial (real _ _ s)
  | vow => exact calm_ite (real _ _ trivial) (Near.seq (real _ _ trivial) fun _ _ => trivial)
  | reveal => exact calm_ite (calm_map _ (Near.sample _)) (real _ _ trivial)
  | stored => exact calm_ite (calm_map _ (Near.call trivial)) trivial
  | coinKey => trivial
  | G => exact calm_map _ (real _ _ trivial)
  | _ => exact real _ _ trivial
theorem avoids_ordered (k : Wire.Desk Λ) (i o) (s : ∀ y, Calm (Skips Z) (Seat.step T N loads
    (if i = h ∧ (k.seats i).round = 28 then { k.seats i with points := y } else k.seats i) o)) :
    Calm (Avoids Z) (Wire.ordered T N h loads F k e i o) := by
  have keys : Calm (Avoids Z) (k.keys N h e (toSolo T N F) : Wire.Under T N F Λ _) :=
    calm_map _ (Near.each fun _ => Near.each fun _ => calm_ite (calm_map _ (avoids_guarded z (.inr (.stored ..)) trivial _)) trivial)
  rw [ordered_eq]
  refine Near.seq ?_ fun u => calm_ite trivial (Near.seq (calm_ite (calm_map _ (Near.call trivial)) trivial) fun y =>
    Near.seq (calm_map _ (calm_along (avoids_guarded z) (s y) _)) fun r => ?_)
  · unfold early; split
    exacts [calm_ite (calm_map _ (Near.call trivial)) trivial, trivial]
  unfold simTail
  dsimp only
  split
  · exact calm_ite trivial (Near.seq keys fun _ => Near.seq (Near.call trivial) fun _ => trivial)
  · refine calm_ite trivial ?_
    have rest (y) : Calm (Avoids Z) ((u.elim (Wire.solo' (Λ := Λ) T N F (.reply y)) pure)) := by
      cases u; exacts [Near.call trivial, trivial]
    unfold Wire.own
    extract_lets jp
    have jp' (x) : Calm (Avoids Z) (jp x) := Near.seq (rest _) fun m => by
      cases m; exacts [trivial, calm_ite (Near.seq (Near.call trivial) fun _ => trivial) trivial]
    exact calm_ite (Near.seq (Near.each fun _ => calm_ite (calm_map _ (Near.call trivial)) trivial) jp') (jp' _)
  · trivial
theorem avoids_shows (k : Wire.Desk Λ) (j x y K) : Calm (Avoids Z) (k.shows T N h e j x y K : Wire.Under T N F Λ _) := by
  unfold Wire.Desk.shows
  extract_lets d n u last middle
  have last' (x) : Calm (Avoids Z) (last x) := calm_ite (Near.call (z.2 _ _ _)) trivial
  have middle' (x) : Calm (Avoids Z) (middle x) :=
    calm_ite (Near.seq (Near.each fun _ => calm_ite (Near.call trivial) trivial) fun _ => last' ()) (last' ())
  exact calm_ite (Near.seq (calm_ite (Near.call trivial) (Near.call trivial)) middle') (middle' ())
end
/-- A party reads its masks in the step from round 22, and its errors in the step from round 23. -/
def Due (a : Seat Λ) : Called Λ → Prop
  | .inr (.masks i _) => i = a.me ∧ a.round = 22 | .inr (.errors i _) => i = a.me ∧ a.round = 23 | _ => True
theorem due_step (a : Seat Λ) (o : Order Λ) : Calm (Due a) (a.step T N loads o) := by
  have tags (b : Seat Λ) (x) : Calm (Due a) (b.tagsTo N x) := Wire.Hide.calm_tags b (fun _ _ _ _ => trivial) _
  have speak (b : Seat Λ) (ι) (m : b.me = a.me) (r : ι = a.round + 1) : Calm (Due a) (b.speak T N ι) := by
    unfold Seat.speak; dsimp only; split
    · exact calm_ite (Near.seq (Near.call ⟨m, by omega⟩) fun _ => Near.seq (Near.each fun _ => calm_ite (Near.call trivial) trivial) fun _ =>
        Near.seq (Near.each fun _ => calm_ite (Near.call trivial) trivial) fun _ => trivial) trivial
    all_goals repeat first | trivial | exact tags .. | exact calm_map _ (Near.call trivial) | exact Near.call trivial | refine Near.seq ?_ fun _ => ?_
  cases o with
  | begin name past names keys =>
    unfold Seat.step; dsimp only
    refine Near.ite (fun _ => trivial) fun r => Near.seq (Near.call trivial) fun _ => ?_
    have r := not_not.1 r
    exact calm_ite (Near.seq (calm_map _ (Near.call ⟨rfl, r⟩)) fun _ => calm_map _ (speak _ _ rfl (by omega)))
      (calm_map _ (speak _ _ rfl (by omega)))
  | reply p sealed tags' =>
    rcases e : a.view.take a.round ((p.cut N).reply 0 0 0 0 0) with _ | next
    · rw [Keygen.Links.Counts.step_none _ _ e]; trivial
    rw [Keygen.Links.Counts.step_some _ _ e]
    refine Near.seq (Wire.Hide.calm_hear a (fun _ _ _ _ _ => trivial) (fun _ => trivial) ..) fun _ => calm_ite trivial (Near.seq (calm_ite
      (calm_map _ (Near.each fun _ => calm_ite (calm_ite (Near.call trivial) (Near.call trivial)) trivial)) trivial) fun _ =>
      Near.seq (calm_via (fun _ => Near.call trivial) _) fun _ => calm_ite trivial (calm_ite (calm_map _ ?_) (calm_map _ (speak _ _ rfl rfl))))
    exact Near.seq (Near.each fun _ => calm_ite (Near.call trivial) trivial) fun _ => Near.seq (Near.call trivial) fun _ =>
      Near.seq (tags ..) fun _ => trivial
end Graupel.Adaptive.Keygen.RoundsBack.Prime

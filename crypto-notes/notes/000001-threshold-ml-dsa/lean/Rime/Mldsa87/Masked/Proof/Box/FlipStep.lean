import Common.Hops.Proof.LawVal
import Common.Tools.Mean
import Common.Tools.Prog
import Rime.Mldsa87.Masked.Proof.Box.IdealSpec
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core.Flip
open Classical Function Shared.Games Common
open Rime.Mldsa87.Constants (onCoset)
open Rime.Constants (coin)
open scoped ENNReal
variable (F : Frame) (G : Bytes → Out)
theorem fixed_sample {β : Type} (p : PMF β) : fixed (V := fun _ : Bytes => Out) G (sample p) = p := PMF.bind_pure p
def law (x : Call F.t) (s : State) : PMF (x.Reply × State) := fixed G (answer F .plain x s)
def Ready (a : Try F.t) (s : State) : Prop := ¬ s.lost ∧ s.atts.length < F.na ∧ a.V ∈ F.widths ∧ 1 ≤ a.h ∧ F.least ≤ a.M
def zLaw (A : Mat) (star : Vec 8 Fq) (a : Try F.t) (w : Vec 8 Fq) : Option Pick → Bool → PMF (Option Pair)
  | some p, true => (onCoset A (a.law F p.c) (w + a.target F star p.c)).map some
  | _, _ => PMF.pure none
def picked (A : Mat) (key : Vec 8 Fq) (a : Try F.t) (w : Vec 8 Fq) (o : Fin 8 → Out) (c : Fin 8 → Challenge) : Option Pick :=
  (choose F.hidden key (a.cells F A w) c).map (pickAt a.mu (a.cells F A w) o c)
def grown (s : State) (a : Try F.t) (w : Vec 8 Fq) (o : Fin 8 → Out) (p : Option Pick) (l : List Bool) (Z : Option Pair) : State :=
  { s with
    atts := s.atts ++ [⟨a.mu, p, l, Z, ∅⟩]
    set := s.set.put (points a.mu (a.cells F s.A w)) (some <| o ·) fun _ => Write.kept = Write.kept }
def rest (s : State) (d : Vec 8 Fq × Vec 8 Fq) (a : Try F.t) (l : List Bool) (Φ : (Call.draw a).Reply × State → ℝ≥0∞) : ℝ≥0∞ :=
  mean (unif (Vec 8 Fq)) fun w => mean (unif (Fin 8 → Out)) fun o => mean (fixed G (chals s.g o)) fun c =>
    mean (zLaw F s.A d.1 a w (picked F s.A d.2 a w o c) (l.all id)) fun Z =>
      Φ (some (cellOf w, picked F s.A d.2 a w o c), grown F s a w o (picked F s.A d.2 a w o c) l Z)
variable {F G}
theorem law_draw {a : Try F.t} {s : State} {d} (hd : s.dealt = some d) (h : Ready F a s) (Φ) :
    mean (law F G (.draw a) s) Φ = mean (each a.h fun _ => coin (1 / a.M)) fun cs => rest F G s d a (List.ofFn cs) Φ := by
  unfold Ready at h
  simp only [law, answer, hd, if_pos h]
  rw [fixed_bind, fixed_sample, mean_bind]
  refine congrArg _ (funext fun cs => ?_)
  rw [fixed_map, mean_map]
  unfold attempt rest
  rw [fixed_bind, fixed_sample, mean_bind]
  refine mean_congr _ fun w _ => ?_
  simp only [values]
  rw [fixed_bind, fixed_map, fixed_sample, mean_bind, mean_map]
  refine mean_congr _ fun o _ => ?_
  rw [fixed_bind, mean_bind]
  refine mean_congr _ fun c _ => ?_
  unfold picked grown
  simp only [Option.elim]
  rcases hp : (choose F.hidden d.2 (a.cells F s.A w) c).map (pickAt a.mu (a.cells F s.A w) o c) with _ | p <;>
    rcases (List.ofFn cs).all id with _ | _ <;>
    simp only [zLaw, fixed_pure, mean_pure, fixed_map, fixed_sample, mean_map, hd]
theorem law_idle {a : Try F.t} {s : State} (h : s.dealt = none ∨ ¬ Ready F a s) : law F G (.draw a) s = PMF.pure (none, s) := by
  rcases hd : s.dealt with _ | d
  · simp only [law, answer, hd]; rfl
  · have : ¬ Ready F a s := h.resolve_left (by simp [hd])
    unfold Ready at this
    simp only [law, answer, hd, if_neg this]; rfl
theorem law_f (y : Bytes) (s : State) : law F G (.f y) s = (fixed G (read s.g s.set y)).map (·, s) := fixed_map ..
theorem law_deal (r : Vec 8 Fq) (s : State) : law F G (.deal r) s = PMF.pure (if s.dealt = none then
    (some (s.star r), { s with dealt := some (s.star r, s.star r + r) }) else (none, s)) := rfl
def peeked (n i : ℕ) (s : State) : Option (Bool × Option Pair) × State := match s.atts[n]? with
  | some b => if b.pick.isSome ∧ i < b.coins.length then
      let b := { b with seen := insert i b.seen }
      (some (b.coins.getD i false, if b.shown then b.Z else none), { s with atts := s.atts.set n b })
    else (none, s)
  | none => (none, s)
theorem law_peek (n i : ℕ) (s : State) : law F G (.peek n i) s = PMF.pure (peeked n i s) := rfl
theorem law_keeps (I : List Att → Prop) (app : ∀ l b, I l → I (l ++ [b]))
    (seen : ∀ l n b i, l[n]? = some b → I l → I (l.set n { b with seen := insert i b.seen })) (x : Call F.t) (s : State)
    (h : I s.atts) (Φ : x.Reply × State → ℝ≥0∞) (c : ℝ≥0∞) (le : ∀ r, I r.2.atts → Φ r ≤ c) : mean (law F G x s) Φ ≤ c := by
  rcases x with y | r | a | ⟨n, i⟩
  · rw [law_f, mean_map]; exact mean_le _ fun _ _ => le _ h
  · rw [law_deal, mean_pure]; split_ifs <;> exact le _ h
  · by_cases k : s.dealt = none ∨ ¬ Ready F a s
    · rw [law_idle k, mean_pure]; exact le _ h
    · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (not_or.1 k).1
      rw [law_draw hd (not_not.1 (not_or.1 k).2)]
      exact mean_le _ fun _ _ => mean_le _ fun _ _ => mean_le _ fun _ _ => mean_le _ fun _ _ => mean_le _ fun _ _ =>
        le _ (app _ _ h)
  · rw [law_peek, mean_pure]; refine le _ ?_
    unfold peeked; split
    · split_ifs
      · exact seen _ _ _ _ ‹_› h
      · exact h
    · exact h
def got (G : Bytes → Out) (o : Bytes × Bytes) (s : State) : PMF (Option Bytes) := s.dealt.elim (PMF.pure none) fun d =>
  fixed G (pointOf (read s.g s.set) ⟨s.rho, s.A, high d.2⟩ o.1 o.2)
def ends (G : Bytes → Out) (E : State → Bytes → Prop) (o : Bytes × Bytes) (s : State) : ℝ≥0∞ :=
  mean (got G o s) fun r => ind (¬ s.lost ∧ ∃ x ∈ r, E s x)
theorem fixed_ending (w : Win) (o : Bytes × Bytes) (s : State) : fixed G (ending w o s) true = ends G (Wins w) o s := by
  unfold ending ends got
  rcases s.dealt with _ | d
  · simp [fixed_pure]
  · simp only [Option.elim, fixed_map, map_true]
    exact congrArg _ (funext fun r => by simp [indB, ind])
end Rime.Mldsa87.MaskedForm.Core.Flip

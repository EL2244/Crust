import Ogive.Proof.Three.NamesRelease
import Ogive.Proof.Three.SettleTop
/-! # Lemma 3 (b): closings and releases follow from the requests -/
noncomputable section
namespace Ogive.Three.Proof
open Classical Finset Function Common Common.Hop Three.Front
namespace Naming
variable {Γ : Setting} {a : Rho × Mat} {g : Table Γ} {w : Written Γ} {x₀ : Option Pair} {β : Books Γ} {e : Extra Γ}
  {st : Γ.Party × Hash → List (Scored Γ)} {cl : Hash → List (Closed Γ)}
variable (T : Tidy tabled β e) (V : Valued (seen .late a.2 g w) a.2 x₀ β e st) (W : Shut (seen .late a.2 g w) a.2 x₀ β e cl fun _ _ => False)

include T in
theorem keyed_of_listed {i d l} (h : β.lists (i, d) = some l) : ∃ k P, β.key = some k ∧ β.at i d = some (l, P) := by
  obtain ⟨P, hP, -⟩ := T.lists.lists i d l h
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (T.blocks.pools _ _ hP).2.1
  obtain ⟨P, h'⟩ := at_of_listed T h
  exact ⟨k, P, hk, h'⟩
include T V in
theorem pre_lift {x : Op Γ} (pre : Pre β e x) : Pre (lift st cl β) (strip e) x := by
  cases x with
  | score i d rq =>
    obtain ⟨l, hl, no, n₁, n₂, n₃, n₄⟩ := pre
    obtain ⟨k, P, hk, -⟩ := keyed_of_listed T hl
    obtain ⟨f, hf⟩ := last_lift T V hk (i, d)
    refine ⟨l, hl, no, n₁, ?_, n₃, ?_⟩
    · refine le_of_eq_of_le (congrArg (· + _) ?_) n₂
      show (st (i, d)).getLast?.elim 0 (·.done) = (β.stages (i, d)).getLast?.elim 0 (·.done)
      rw [hf]; cases (β.stages (i, d)).getLast? <;> rfl
    · cases rq with
      | first => exact ⟨List.eq_nil_of_length_eq_zero ((st_length T V hk _).trans (congrArg _ n₄.1)), n₄.2⟩
      | later => obtain ⟨y, hy, b⟩ := n₄; exact ⟨{ y with st := { y.st with o := f y } }, show (st (i, d)).getLast? = _ by rw [hf, Option.mem_def.1 hy]; rfl, b⟩
      | release => exact n₄
  | release i d n told =>
    obtain ⟨hl, no, y, hy, b⟩ := pre
    obtain ⟨l, hl'⟩ := Option.isSome_iff_exists.1 hl
    obtain ⟨k, P, hk, -⟩ := keyed_of_listed T hl'
    obtain ⟨f, hf⟩ := last_lift T V hk (i, d)
    exact ⟨hl, no, { y with st := { y.st with o := f y } }, show (st (i, d)).getLast? = _ by rw [hf, Option.mem_def.1 hy]; rfl, b⟩
  | _ => exact pre
include T V in
theorem shows_lift {i d value} : onG .late a.2 g w (step named a x₀ (.shows i d value) (lift st cl β) (strip e)) =
    (onG .late a.2 g w (step tabled a x₀ (.shows i d value) β e)).map fun y => (both st cl y.1, y.2) := by
  simp only [step, show (lift st cl β).at i d = β.at i d from rfl]
  rcases h : β.at i d with _ | ⟨l, P⟩
  · simp only [Option.elim_none, onG_pure, PMF.pure_map]; rfl
  obtain ⟨k, -, hk, -⟩ := keyed_of_listed T (at_some h).1
  obtain ⟨f, hf⟩ := last_lift T V hk (i, d)
  have : called (lift st cl β) i d = called β i d := by
    simp only [called, show (lift st cl β).stages = st from rfl, show (lift st cl β).gave = β.gave from rfl, hf]; cases (β.stages (i, d)).getLast? <;> rfl
  have guess (lb) : onG .late a.2 g w (sec (.guess P.S P.p lb value)) = .pure (false, w) := onG_sec ..
  simp only [Option.elim_some, shows, this, show (lift st cl β).sealed = β.sealed from rfl, onG_ite, onG_bind, guess, PMF.pure_bind, onG_pure, Bool.false_eq_true, if_false]
  split_ifs <;> (rw [PMF.pure_map]; rfl)
include T V W in
theorem sim_step {x : Op Γ} (pre : Pre β e x) (fine : e.Fine) : Sim a.2 g w x₀ β (step tabled a x₀ x β e) (step named a x₀ x (lift st cl β) (strip e)) := by
  by_cases o : Other x
  · refine sim_map (st := st) (cl := cl) ?_ fun y hy f t same => ?_
    · by_cases s : ∃ i d v, x = .shows i d v
      · obtain ⟨i, d, v, rfl⟩ := s; exact shows_lift T V
      · rw [quiet_step st cl a x₀ o fun i d v c => s ⟨i, d, v, c⟩, onG_map]
    · have Q := quiet_of_next o pre (leaves_onG _ _ _ _ (lv_step tabled a x₀ x β e) y hy) f
      have D := T.digests (by decide)
      exact ⟨(V.table T D same).quiet Q T, (W.table T D same).quiet Q T t⟩
  cases x with
  | score i d rq =>
    obtain ⟨l, hl, -⟩ := id pre
    obtain ⟨k, P, hk, h⟩ := keyed_of_listed T hl
    simp only [step, show (lift st cl β).at i d = β.at i d from rfl, show (lift st cl β).key = β.key from rfl, hk, h]
    exact sim_score T V W hk h pre
  | release i d n told =>
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 pre.1
    obtain ⟨k, P, hk, h⟩ := keyed_of_listed T hl
    simp only [step, show (lift st cl β).at i d = β.at i d from rfl, show (lift st cl β).key = β.key from rfl, hk, h]
    exact sim_release T V W hk h pre fine
  | _ => exact (o trivial).elim
/-- The states of both games on the table g. -/
def Rel (g : Table Γ) (s t : All Γ) : Prop := ∃ st cl, t = (s.1, s.2.1, lift st cl s.2.2.1, strip s.2.2.2.1, s.2.2.2.2) ∧ Tidy tabled s.2.2.1 s.2.2.2.1 ∧
  Valued (seen .late s.1.2 g s.2.2.2.2) s.1.2 s.2.1 s.2.2.1 s.2.2.2.1 st ∧ Shut (seen .late s.1.2 g s.2.2.2.2) s.1.2 s.2.1 s.2.2.1 s.2.2.2.1 cl fun _ _ => False
end Naming
open Naming
theorem names : Names := by
  intro Γ B
  refine hop_fixed (v := tabled) (v' := named) rfl B Rel (fun g a x => ⟨fun _ => [], fun _ => [], ?_, tidy_start _, ?_, ?_⟩) ?_ ?_
  · simp only [first, lift, strip, Books.start, Extra.start]
  · constructor <;> simp [first, Books.start, Extra.start]
  · constructor <;> simp [first, Books.start, Extra.start, Books.at]
  · rintro g o ⟨a, x₀, β, e, w⟩ _ ⟨st, cl, rfl, -⟩ - -
    exact le_of_eq rfl
  · rintro g x ⟨a, x₀, β, e, w⟩ _ F F' ⟨st, cl, rfl, T, V, W⟩ lost - worth
    have fine : e.Fine := not_not.1 (mt (lost_iff (v := tabled) (by decide) (a, x₀, β, e, w)).2 lost)
    have dead (r) (s : All Γ) (d : ¬ s.2.2.2.1.Fine) : F (r, s) = 0 := worth.lost r s ((lost_iff (v := tabled) (by decide) s).2 d)
    rw [fixed_host, fixed_host, answer_fine _ _ _ _ _ fine, answer_fine _ _ _ _ _ (e := strip e) fine]
    by_cases al : Allowed β e tabled.level x
    swap
    · rw [if_neg al, onG_pure, avg_pure, dead _ _ fun c => c.2 trivial]; exact zero_le
    have pre := al.1 (by decide)
    rw [if_pos al, if_pos (show Allowed (lift st cl β) (strip e) named.level x from
      ⟨fun _ => pre_lift T V pre, fun _ => by have := al.2.1 (by decide); cases x <;> exact this, fun c => absurd c (by decide)⟩)]
    refine sim_step T V W pre fine _ (fun y => F' (y.1.1, a, x₀, y.1.2.1, y.1.2.2, y.2)) (fun y d => dead _ _ d)
      (fun y st' cl' _ t good => worth.rel _ _ _ ⟨st', cl', rfl, t, good⟩) fun y hy f => ⟨T.next pre (leaves_onG _ _ _ _ (lv_step tabled a x₀ x β e) y hy) f, fun z hz => ?_⟩
    have : (y.1.1, a, x₀, y.1.2.1, y.1.2.2, y.2) ∈ (fixed g (host tabled x (a, x₀, β, e, w))).support := by
      rw [host_eq, fixed_map, answer_fine _ _ _ _ _ fine, if_pos al, PMF.mem_support_map_iff]; exact ⟨y, hy, rfl⟩
    have k := leaves_fixed g (keeps_host settles (v := tabled) (by decide) x (s := (a, x₀, β, e, w)) T) _ this
    exact (seen_congr _ _ _ fun x' ex => (k.2.2 x' (ex ▸ hz)).1).1
end Ogive.Three.Proof

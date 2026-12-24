import Ml87.Glaze.Joined.Proof.Relation.Complete
import Ml87.Glaze.Joined.Proof.Runs.Rig
import Ml87.Glaze.Joined.Proof.Runs.Work
-- A copy of `Glaze.Joined.Proof.Runs.Able` at the constants of ML-DSA-87.
/-! # The honest prover over the argument: when it gives a proof -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest Glaze.Game.Run Matrix
open Finset hiding image pi
open Glaze.Game.Argument (anyOf_spec anyOf_some anyOf_none)
open Glaze.Game.Argument.Honest (mem_bind mem_pure)
variable {Γ : Setting} {α β γ σ : Type} {h : (z : Ora₃ Γ) → σ → PMF (z.Ans × σ)}

theorem cpl_within {Rel : α → β → Prop} {P : α → Prop} {p q} (c : Cpl Rel p q) (h : ∀ a ∈ p.support, P a) : Cpl (fun a b => Rel a b ∧ P a) p q :=
  ((Cpl.self p).trans c).imp fun a _ ⟨_, e, r⟩ => ⟨e.1 ▸ r, h a (e.1 ▸ e.2)⟩
/-- One trial, where the matrix has the law `μ`. -/
def trialBy (μ : PMF Wide) (a : Fin 257 → ℤ) : PMF (Option (Wide × (Fin 70 → ℤ))) :=
  testMask.bind fun y => μ.bind fun G => (keeps y (y + G *ᵥ a)).map fun c => if c then some (G, y + G *ᵥ a) else none
theorem bind_isSome (p : PMF α) (f : α → Option β) (L : PMF Bool) {k : α → PMF Bool} (e : ∀ a, k a = (f a).elim L fun _ => .pure true) :
    p.bind k = (p.map fun a => (f a).isSome).bind fun c => if c then .pure true else L := by
  rw [PMF.bind_map]
  refine congrArg _ (funext fun a => ?_)
  rw [e, Function.comp]
  cases f a <;> rfl
theorem law_trials {one : Code₃ Γ (Option β)} {q : PMF (Option γ)} (e : ∀ s, (lawWith h one s).map (·.1.isSome) = q.map (·.isSome)) :
    ∀ left count s, (lawWith h (trials one left count) s).map (·.1.isSome) = (trials q left count).map (·.isSome)
  | 0, _, _ => (PMF.pure_map ..).trans (PMF.pure_map (·.isSome) (none : Option (ℕ × γ))).symm
  | left + 1, count, s => by
    rw [trials, trials, lawWith_seq, PMF.map_bind, bind_isSome _ (·.1) ((trials q left (count + 1)).map (·.isSome)), e]
    · refine ((PMF.map_bind ..).trans (bind_isSome _ id _ ?_)).symm
      rintro (_ | _)
      exacts [rfl, PMF.pure_map ..]
    rintro ⟨_ | _, s⟩
    exacts [law_trials e left _ s, PMF.pure_map ..]
variable {μ : PMF Wide} (hμ : ∀ t s, (h (.matrix t) s).map (·.1) = μ)
include hμ
theorem law_trial (p : Page) (b s o a x) : (lawWith h (p.trial b s o a) x).map (·.1.isSome) = (trialBy μ a).map (·.isSome) := by
  rw [Page.trial, lawWith_sample_seq, trialBy, PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun y => ?_)
  rw [lawWith_seq, ora₃, lawWith_call, ← hμ _ x, PMF.bind_map, PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun r => ?_)
  rw [lawWith_sample_seq, PMF.map_bind, Function.comp, PMF.map_comp]
  refine congrArg _ (funext fun c => ?_)
  cases c <;> exact PMF.pure_map ..
/-- A proof comes if the relation holds and a trial is kept. -/
theorem cpl_prove {g i K B k e} {id : Sid} {m : Made} (hm : m.On g id i K B k e) {c : FullClaim Γ} {radius l} {ok : Prop} (line : Γ.line c.row ∈ lines) (tame : Tame c.w.1.rounded)
    (hter : ∀ t, |c.pick.2 t| ≤ 1) (lt : c.n < B * K) (short : Short k.1) (one : ∀ y, (sheetOf k e).Proves y c radius ↔ y = l ∧ ok) (s) :
    Cpl (fun a t => a.1.isSome ↔ ok ∧ t = true) (lawWith h (m.prove id i c radius) s) ((trials (trialBy μ l.entry.a) 4096 1).map (·.isSome)) := by
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (hm.full (c.n / K) (Nat.div_lt_of_lt_mul (mul_comm B K ▸ lt)))
  rw [Made.prove, hm.size, hm.sheet]
  dsimp only
  rw [hp, Option.elim_some]
  by_cases o : ok
  · have proves := (one l).2 ⟨rfl, o⟩
    obtain ⟨_, -, whole⟩ := Option.map_eq_some_iff.1 proves.1
    obtain ⟨w, wit⟩ := (Relation.lifts Γ c _ line tame hter).2 l radius k.1 proves (by rw [← whole]) short rfl
    obtain ⟨⟨x, w⟩, hx⟩ := anyOf_some (P := Able Γ (sheetOf k e) c radius) (a := (l, w)) ⟨proves, wit⟩
    obtain rfl : x = l := ((one x).1 (anyOf_spec hx).1).1
    rw [hx, Option.elim_some, lawWith_seq, ← law_trials (law_trial hμ p _ _ _ _) 4096 1 s]
    refine Cpl.map_right ((Cpl.self _).bind_left ?_)
    rintro ⟨_ | _, s⟩ _ ⟨rfl, -⟩
    · exact Coupled.pure (by simp)
    · rw [Option.elim_some, lawWith_seq]
      exact Cpl.draw_left _ fun _ _ => Coupled.pure (by simp [o])
  · rw [anyOf_none.2 fun x (a : Able Γ _ c radius x) => o ((one _).1 a.1).2]
    exact Cpl.of_left fun a ha _ => by rw [mem_lawWith_pure.1 ha]; simp [o]
omit hμ
theorem listed_length {g : (z : Ora₃ Γ) → z.Ans} {id i K B k e m} (hm : m ∈ (fixed g (commitPool id i K B k e)).support) : m.listed.1.length = B := by
  unfold commitPool at hm
  obtain ⟨_, -, hm⟩ := mem_bind hm
  obtain ⟨_, -, hm⟩ := mem_bind hm
  obtain ⟨_, -, hm⟩ := mem_bind hm
  obtain ⟨_, -, hm⟩ := mem_bind hm
  rw [mem_pure hm]
  exact List.length_ofFn

end Glaze.Game.Joined.Run

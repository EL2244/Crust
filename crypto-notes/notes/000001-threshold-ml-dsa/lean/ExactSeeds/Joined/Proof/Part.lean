import ExactSeeds.Joined.Proof.SignsRate
import ExactSeeds.Joined.Proof.Beside
import ExactSeeds.Proof.GatedTurns
/-! # What follows from the outcome of a run on a part of its batch, and the cap on runs -/
noncomputable section
namespace ExactSeeds.Joined.Proof
open Classical Finset Function Common Setup
open ExactSeeds.Proof (muOf digest_fixedHash)
open ExactSeeds.Proof.Loop (expected_eq)
open ExactSeeds.Proof.Gated (gated_pass gatedRate firstSome_one mem_firstSome)
open Completes (onePass fails)
open LowerBounds.Exact (law fixedHash)
open scoped ENNReal

variable {Γ : Profile} {G : Shares.Engine Γ} {J : Setup Γ G} {x : J.Session} {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {m g : ℕ}
/-- Each signature of the loop is delivered. -/
theorem looped_delivers (h2 : size s.2 ≤ 4) {o} (ho : o ∈ (Completes.expected H a s x.msg fun mu =>
    Completes.gated (fixedHash H) Γ.σ a.2 s mu m g).support) (some' : o.1 ≠ none) : Delivered H a s x.msg o := by
  rw [expected_eq] at ho
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  obtain ⟨z, rfl⟩ := Option.ne_none_iff_exists'.1 some'
  obtain ⟨y, e⟩ := gated_pass m g hz
  exact delivered_of h2 e
/-- An outcome near that of the loop delivers at the rate of the loop, less the terms. -/
theorem rate_part {o : PMF Completes.Outcome} {ε p b : ℝ} (B : ℕ) (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (p0 : 0 ≤ p)
    (hp : p ≤ onePass H Γ.σ B a.2 s (muOf H (.of a (image a.2 s)) x.msg)) (hb : 0.195356 + wide B a.2 ≤ b) (b1 : b ≤ 1)
    (near : statDist o (x.looped H m g a s) ≤ ε) :
    1 - fails p b m g - short x.y m - ε ≤ (o.toOuterMeasure {o | Delivered H a s x.msg o}).toReal := by
  rw [statDist_comm] at near
  have gap := (event_le_add_statDist _ _ {o | Delivered H a s x.msg o}).trans (add_le_add le_rfl near)
  have one := gatedRate H Γ.σ B a.2 s _ m g 1 p b h1 h2 p0 hp hb b1
  rw [pow_one, firstSome_one] at one
  refine sub_le_iff_le_add.2 (le_trans (sub_le_iff_le_add.2 (one.trans ?_)) gap)
  rw [short, ← ENNReal.toReal_add (event_ne_top _ _) (event_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨event_ne_top _ _, event_ne_top _ _⟩) ?_
  rw [← mean_ind, ← mean_ind, ← mean_ind, Session.looped, show ∀ (p : PMF Batch.Opened) (f : Batch.Opened → PMF Completes.Outcome),
    p >>= f = p.bind f from fun _ _ => rfl, mean_bind, ← mean_add, ← mean_const (Batch.openings J.D.batch x.y.r) (mean (law _) _)]
  refine mean_mono _ fun o _ => ?_
  by_cases all : ∀ i < m, o.Gives J.D.batch 0 x.y.r .low i
  · refine le_trans ?_ le_self_add
    rw [if_pos all]
    refine le_trans (le_of_eq ?_) (mean_ind_mono (E := fun o => o.1 ≠ none) _ fun o ho => looped_delivers h2 ho)
    rw [expected_eq, mean_map]
  · exact (mean_ind_le_one _ _).trans (le_add_left (ind_pos all).ge)
/-- An outcome near that of loops in turn delivers at their rate, and signs the message, less the distance. -/
theorem rate_turns {σ : Slots} {msg : Bytes} {t : ℕ} {o : PMF Completes.Outcome} {ε p b : ℝ} (B : ℕ) (h1 : size s.1 ≤ 4)
    (h2 : size s.2 ≤ 4) (near : statDist o (Completes.expected H a s msg fun mu =>
      firstSome (Completes.gated (fixedHash H) σ a.2 s mu m g) t) ≤ ε) :
    (0 ≤ p → p ≤ onePass H σ B a.2 s (muOf H (.of a (image a.2 s)) msg) → 0.195356 + wide B a.2 ≤ b → b ≤ 1 →
      1 - fails p b m g ^ t - ε ≤ (o.toOuterMeasure {o | Delivered H a s msg o}).toReal) ∧
    1 - ε ≤ (o.toOuterMeasure {o | msg ∈ o.2.2}).toReal := by
  rw [statDist_comm] at near
  refine ⟨fun p0 hp hb b1 => sub_le_iff_le_add.2 (le_trans ((gatedRate H σ B a.2 s _ m g t p b h1 h2 p0 hp hb b1).trans ?_)
    ((event_le_add_statDist _ _ _).trans (add_le_add le_rfl near))),
    sub_le_iff_le_add.2 (le_trans (le_of_eq ?_) ((event_le_add_statDist _ _ _).trans (add_le_add le_rfl near)))⟩
  · refine ENNReal.toReal_mono (event_ne_top _ _) ?_
    rw [← mean_ind, ← mean_ind, expected_eq, mean_map]
    refine mean_ind_mono _ fun z hz some' => ?_
    obtain ⟨z, rfl⟩ := Option.ne_none_iff_exists'.1 some'
    obtain ⟨y, e⟩ := gated_pass m g (mem_firstSome t hz)
    exact delivered_of h2 e
  · rw [← mean_ind, expected_eq, mean_map]
    simp [ind, mean_const]

theorem acceptedPart : AcceptedPart := fun H Γ G J C a s x k m g k' n f e X h1 h2 keeps => by
  refine (event_le_add_statDist _ _ _).trans (add_le_of_nonpos_of_le (le_of_eq ?_)
    (signsPart H Γ G J C a s x k m g k' n f e X h1 h2 keeps))
  rw [ENNReal.toReal_eq_zero_iff, ← mean_ind]
  refine .inl ((mean_ind_eq_zero _ _).2 fun o ho ⟨some', no⟩ => no ?_)
  obtain ⟨w, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
  split_ifs at ho
  · exact looped_delivers h2 ho some'
  · cases (PMF.mem_support_pure_iff _ _).1 ho
    exact absurd rfl some'
theorem releasesPart : ReleasesPart := fun H Γ G J C a s x k m g k' n mu p b f e X h1 h2 keeps hmu p0 hp hb b1 => by
  obtain rfl : muOf H (.of a (image a.2 s)) x.msg = mu := Prog.ret.inj ((digest_fixedHash ..).symm.trans hmu)
  exact rate_part _ h1 h2 p0 hp hb b1 (signsPart H Γ G J C a s x k m g k' n f e X h1 h2 keeps)

theorem overCap : OverCap := fun H Γ G J C st i r more => by
  have same : st.put i { st.party i with mind := (st.party i).mind, sights := (st.party i).mem.runs i } = st := by
    simp [State.put, Party.mem]
  have big q (e : own (st.party i).books r = some q) :
      ¬ (q.attempts.length ≤ G.most ∧ q.gates.length ≤ G.most ∧ ∀ y ∈ q.attempts ++ q.gates, y.2 < 2 ^ 16) := by
    simp only [own, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨l, hl, l', hl', rfl⟩ := e
    rw [length_mapM _ _ _ hl, length_mapM _ _ _ hl']
    omega
  refine ⟨fun a s streams => ?_, fun Q R lift pk key read => ?_⟩ <;> simp only [host, hostOn] <;>
    rcases e : own (st.party i).books r with _ | q
  any_goals rfl
  all_goals
    simp only [Option.elim_some, acts, Shares.Engine.front]
    rw [if_neg (big q e), map_pure, same]
    rfl
end ExactSeeds.Joined.Proof

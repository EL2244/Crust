import MoulinHelped.Adaptive.Proof.MoreSide
import MoulinHelped.Adaptive.Proof.MoreOut
/-! # The outputs of an entry on both sides -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {Sx : ℕ → ℕ → Prop} {ω ω' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
variable {dep mac : Party G → Vals}
variable {b : PrepRun G} {κ : PrepResult G} {k no : ℕ} {I : SessionId G} {y yf : Moved G} {i h : Party G} {d : Transcript G} {t : Task G}
  {X : Scene G} {c c' : Coins G} {L R : Party G → PartyState G}

theorem leader_iff : @Task.IsLeader (Bad.of D) G t i ↔ (t.holders \ D).min = i := by unfold Task.IsLeader; rw [corrupt_of]; rfl
theorem added_eq (ok : t.Ok) (old : t.receivers = ∅) : @Moved.added G (Bad.of D) y c t.afterCommit i =
    zeroOn D t.committee i • y.total + Pi.single .pad (padOver i (y.crew \ D) (fun k => (c.π i k, c.π k i)) .online) +
      Pi.single .wideMask (if t.attempts ≠ 0 then 0 else if (t.holders \ D).min = i then y.own else wideOf (c.wide i)) := by
  letI := Bad.of D
  rw [Moved.added, if_neg (by simpa using old), Task.after_home, Task.after_tries, corrupt_of]
  by_cases e : t.attempts = 0
  · rw [Task.after_plain (Task.plain_of_tries ok e)]; simp only [leader_iff]; rfl
  · rw [if_pos e, if_pos e]; rfl
theorem added_hand (new : t.receivers ≠ ∅) : @Moved.added G (Bad.of D) y c t.afterCommit i = 0 := by
  letI := Bad.of D
  rw [Moved.added, if_pos (by simpa using new)]
theorem min_stays {s : Finset (Party G)} (hh : (s \ insert j P).min = h) (hj : (s \ P).min ≠ j) : (s \ P).min = h := by
  have m := mem_sdiff.1 (mem_of_min hh)
  have hP : h ∈ s \ P := mem_sdiff.2 ⟨m.1, fun x => m.2 (mem_insert_of_mem x)⟩
  obtain ⟨a, ha⟩ := min_of_mem hP
  have m' := mem_sdiff.1 (mem_of_min ha)
  have ne : a ≠ j := fun e => hj (e ▸ ha)
  rw [ha, le_antisymm (min_le_of_eq hP ha) (min_le_of_eq (mem_sdiff.2 ⟨m'.1, by simp [ne, m'.2]⟩) hh)]
theorem cut_nil (n : ℕ × ℕ) : cut n 0 = 0 := (cutL n).map_zero
theorem masked_nil : masked 0 = 0 := by simp [masked, cut_nil]
theorem zeroOn_mem (ok : @Setup.Ok (Bad.of D) G) {ρ : ℕ} (hm : i ∈ G.members ρ) (hi : i ∈ D) : zeroOn D ρ i = 0 :=
  @Z_corrupt (Bad.of D) G ok _ _ (by rw [corrupt_of]; exact mem_inter.2 ⟨hm, hi⟩)
theorem zeroOn_other {ρ : ℕ} (hj : G.committee j ≠ ρ) : zeroOn (insert j P) ρ i = zeroOn P ρ i := by
  simp only [zeroOn, vanishing, corrupt_of]
  rw [inter_insert_of_notMem (by simpa [Setup.members] using hj)]

theorem Side.entry (S : Side P j X yf dep mac c c' d κ L R) (crew : y.crew = d.task.holders) (own : yf.own = y.own) (hi : i ∈ d.task.holders) :
    κ.out i (L i) + Pi.single .pad (padOver i d.task.holders (L i).streams .online) + @Moved.added G (Bad.of (insert j P)) y c d.task.afterCommit i =
    κ.out i (R i) + Pi.single .pad (padOver i d.task.holders (R i).streams .online) + @Moved.added G (Bad.of P) y c' d.task.afterCommit i +
      ((zeroOn P d.task.committee i - zeroOn (insert j P) d.task.committee i) • (yf.total - y.total) + role P j d.task y.own c' i + Pi.single .pad (dep i)) := by
  obtain ⟨task, -, rfl, due, kept, -, left, right, fixed, -⟩ := S
  obtain ⟨h, hh⟩ := due.lead
  have ok := due.ok; have old := due.plan.2; have hm := due.lead_mem hh
  have out := kept.out; have pad := kept.pad h hh; have wide := kept.wide h hh
  simp only [task, leader_iff] at ok old hh hm out pad wide
  have hi' := @Task.holders_subset (Bad.of P) G _ _ hi
  have away := kept.away
  have hP : h ∉ P := (mem_sdiff.1 hm.1).2
  let u : Vals := if d.task.attempts = 0 ∧ (d.task.holders \ P).min = j then
    (if i = j then wideOf (c'.wide h) - y.own else if i = h then y.own - wideOf (c'.wide h) else 0) else 0
  have eu : role P j d.task y.own c' i = masked u := by
    simp only [role, old, true_and, leader_iff, hh, u]
    split_ifs <;> first | rfl | exact masked_nil.symm | skip
    all_goals simp only [show ((h : WithTop (Party G)) : Option (Party G)) = some h from rfl, Option.elim_some, *, if_true, if_false, masked_nil]
  have ew : (if d.task.attempts ≠ 0 then 0 else if (d.task.holders \ insert j P).min = i then y.own else wideOf (c.wide i)) =
      (if d.task.attempts ≠ 0 then 0 else if (d.task.holders \ P).min = i then y.own else wideOf (c'.wide i)) + u := by
    by_cases e : d.task.attempts = 0
    swap
    · simp [u, e]
    by_cases e' : (d.task.holders \ P).min = j
    · simp only [u, wide, e, e', hh, ne_eq, not_true, if_false, and_self, if_true, WithTop.coe_inj, comp_apply]
      by_cases a1 : i = j
      · subst a1; simp [hm.2.2.1]
      by_cases a2 : i = h
      · subst a2; simp [a1, Ne.symm a1]
      · simp [a1, a2, Ne.symm a1, Ne.symm a2, Equiv.swap_apply_of_ne_of_ne]
    · simp only [u, wide, e', and_false, if_false, add_zero]
      rw [min_stays hh e', hh]
  rw [added_eq ok old, added_eq ok old, eu, ew, crew, masked, kept.same.1]
  by_cases hp : i ∈ P
  · have z₁ := zeroOn_mem due.okD (ok.1 hi') hp
    have z₂ := zeroOn_mem due.okE (ok.1 hi') (mem_insert_of_mem hp)
    have u0 : u = 0 := by
      have a1 : i ≠ j := fun e => due.fit.2.1 (e ▸ hp)
      have a2 : i ≠ h := fun e => hP (e ▸ hp)
      simp [u, a1, a2]
    simp [fixed i hp, z₁, z₂, u0, cut_nil, padOver, hp, away i hp]
  · have m := mem_sdiff.2 ⟨hi', hp⟩
    have ev : cut (2 ^ 21, 2 ^ 21) (((1, -1) : Twin) • u) = if d.task.attempts = 0 ∧ (d.task.holders \ P).min = j then
        (if i = j then cut (2 ^ 21, 2 ^ 21) (((1, -1) : Twin) • (wideOf (c'.wide h) - yf.own)) else
          if i = h then -cut (2 ^ 21, 2 ^ 21) (((1, -1) : Twin) • (wideOf (c'.wide h) - yf.own)) else 0) else 0 := by
      simp only [u, own, ← cutL_apply]
      split_ifs
      · rfl
      · rw [← map_neg, ← smul_neg, neg_sub]
      all_goals rw [smul_zero, map_zero]
    have pad := pad i (mem_sdiff.2 ⟨hi, hp⟩)
    rw [← ev, ← left i m, ← right i m] at pad
    have out := out i (mem_sdiff.2 ⟨hi, hp⟩)
    rw [← left i m, ← right i m] at out
    have pad' := congrArg (fun v : Vals => (Pi.single Output.pad v : OutputShares)) pad
    simp only [Pi.single_add] at pad' ⊢
    rw [out]
    linear_combination (norm := module) pad'
end MoulinHelped.Adaptive.More

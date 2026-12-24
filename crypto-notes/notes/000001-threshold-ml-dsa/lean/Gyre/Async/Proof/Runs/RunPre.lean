import Gyre.Async.Proof.Model.OutputOpen
import Gyre.Async.Proof.Runs.RunKing

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun
open Gyre.Async.Opening

section Generic

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ} {σ : State ℕ A} {s : Sid ℕ A} {D : Stmts ℕ A} {p : ℕ → ℕ} {x : ℕ → Proc ℕ A}

def KeysAt (s : Sid ℕ A) (D : Stmts ℕ A) (x : ℕ → Proc ℕ A) (ks : ℕ → List (List A)) : Prop :=
  ∀ i ∈ positions4, ∃ H, (Ctx.counted Faults.none s 1 D).lookup i = some H ∧ (x i).dealtAt s 1 = some (ks i, H) ∧
    ∀ l ∈ positions4, l ≠ i → ∃ key item, (x l).goodOn s i H = some (key, item) ∧
      (Ctx.keyOf (ks i) l).headD 0 = key.headD 0

def Keyed (s : Sid ℕ A) (D : Stmts ℕ A) (ks : ℕ → List (List A)) (j : ℕ) (y : Proc ℕ A) : Prop :=
  ∀ l ∈ positions4, l ≠ j → ∀ vals, Ctx.keyHere Faults.none y s ⟨[D], [], none, vals⟩ j (min j l, max j l) =
    some ((Ctx.keyOf (ks (min j l)) (max j l)).headD 0)

theorem KeysAt.keyed {ks : ℕ → List (List A)} (h : KeysAt s D x ks) {j : ℕ} (hj : j ∈ positions4) : Keyed s D ks j (x j) := by
  intro l hl hlj vals
  rcases Nat.lt_or_gt_of_ne hlj with hlt | hlt
  · obtain ⟨H, h1, -, h3⟩ := h l hl
    obtain ⟨key, item, h4, h5⟩ := h3 j hj (Ne.symm hlj)
    rw [min_eq_right hlt.le, max_eq_left hlt.le]
    rw [h5]
    simp [Ctx.keyHere, Pub.deal, h1, hlj, h4]
  · obtain ⟨H, h1, h2, -⟩ := h j hj
    rw [min_eq_left hlt.le, max_eq_right hlt.le]
    simp [Ctx.keyHere, Pub.deal, h1, h2, Option.filter]

theorem mulTrue_nil {k : ℕ} {vals : List (Step × List A)}
    (hr : c.circ.reads s (c.shape Faults.none s 1 D) (.pre k) = []) (h : c.MulTrue s D (.pre k) vals) : vals = [] := by
  have := (Output.needsOn_spec (by simp [Step.needs]) h.1).2
  rw [hr] at this
  exact List.map_eq_nil_iff.1 this

theorem trueOpen_nil {k : ℕ} {xs : List A} (hr : c.circ.reads s (c.shape Faults.none s 1 D) (.pre k) = [])
    (h : c.TrueOpen Faults.none s D [] none (.pre k) xs) :
    xs = padded s.f (trueVals c s ⟨[D], [], none, []⟩ (.pre k) 0) := by
  cases h with
  | @mk _ vals j _ h1 _ _ h4 =>
    obtain ⟨rfl, e⟩ := Output.needsOn_spec (by simp [Step.needs]) h1
    rw [hr] at e
    obtain rfl := List.map_eq_nil_iff.1 e
    rw [h4]
    simp [Ctx.pubAt, trueVals]

theorem mulTrue_one {k u : ℕ} {vals : List (Step × List A)}
    (hr : c.circ.reads s (c.shape Faults.none s 1 D) (.pre k) = [.pre u])
    (hu : c.circ.reads s (c.shape Faults.none s 1 D) (.pre u) = []) (h : c.MulTrue s D (.pre k) vals) :
    vals = [(.pre u, padded s.f (trueVals c s ⟨[D], [], none, []⟩ (.pre u) 0))] := by
  have e := (Output.needsOn_spec (by simp [Step.needs]) h.1).2
  rw [hr] at e
  obtain ⟨⟨st, z⟩, rfl, e1⟩ := List.map_eq_singleton_iff.1 e
  simp only at e1
  subst e1
  have hz : z = _ := trueOpen_nil hu (h.2.1 (.pre u, z) List.mem_cons_self)
  rw [hz]

theorem not_luckySums {st : Step} {vals : List (Step × List A)} (h : ∀ vals', c.MulTrue s D st vals' → vals' = vals) :
    ¬ c.LuckySums (trueDigest c s D ⟨[D], [], none, vals⟩ st) := by
  rintro ⟨vals', hm, -, -, hne⟩
  obtain rfl := h vals' hm
  exact hne rfl

structure Between (c : Ctx K A ℕ) (σ : State ℕ A) (s : Sid ℕ A) (D : Stmts ℕ A) (p : ℕ → ℕ) (x : ℕ → Proc ℕ A)
    (ks : ℕ → List (List A)) : Prop where
  four : Four4 c σ s D p x
  fell : ∀ j ∈ positions4, (x j).has (.fellBack s) = false
  keyed : ∀ j ∈ positions4, Keyed s D ks j (x j)

theorem between_of_dealt {ks : ℕ → List (List A)} (h : Four4 c σ s D p x) (hd : ∀ j ∈ positions4, DealtAt c s D j (x j))
    (hk : KeysAt s D x ks) : Between c σ s D p x ks :=
  ⟨h, fun j hj => by
    simp only [Proc.has, decide_eq_false_iff_not]
    exact fun hm => (hd j hj).facts _ hm, fun j hj => hk.keyed hj⟩

def pidAt (pids : List ℕ) (j : ℕ) : ℕ := pids.getD (j - 1) 0

theorem between_of_Dealt {pids : List ℕ} (h4 : Four s) (h : Dealt c σ s D pids) :
    ∃ x ks, Between c σ s D (pidAt pids) x ks ∧ ∀ j ∈ positions4, DealtAt c s D j (x j) := by
  have hmem : s.members = positions4 := h4.2.2
  have hx : ∀ j, ∃ y : Proc ℕ A, j ∈ positions4 →
      pids[j - 1]? = some (pidAt pids j) ∧ σ.running (pidAt pids j) = some y ∧ DealtAt c s D j y := by
    intro j
    by_cases hj : j ∈ positions4
    · obtain ⟨pid, y, h1, h2, h3⟩ := h.procs j (hmem ▸ hj)
      have e : pidAt pids j = pid := by simp [pidAt, List.getD_eq_getElem?_getD, h1]
      exact ⟨y, fun _ => ⟨e ▸ h1, e ▸ h2, h3⟩⟩
    · exact ⟨⟨0, 0, false, fun _ => [], []⟩, fun e => absurd e hj⟩
  choose x hx using hx
  have hlook : ∀ i ∈ positions4, ∃ H, (Ctx.counted Faults.none s 1 D).lookup i = some H ∧
      (i, H) ∈ Ctx.counted Faults.none s 1 D := by
    have hc := h.counted
    rw [hmem] at hc
    obtain ⟨⟨i1, H1⟩, r1, e1, rfl, hc1⟩ := List.map_eq_cons_iff.1 hc
    obtain ⟨⟨i2, H2⟩, r2, rfl, rfl, hc2⟩ := List.map_eq_cons_iff.1 hc1
    obtain ⟨⟨i3, H3⟩, r3, rfl, rfl, hc3⟩ := List.map_eq_cons_iff.1 hc2
    obtain ⟨⟨i4, H4⟩, r4, rfl, rfl, -⟩ := List.map_eq_cons_iff.1 hc3
    intro i hi
    rw [e1]
    simp only [positions4, List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact ⟨H1, by simp [List.lookup], by simp⟩
    · exact ⟨H2, by simp [List.lookup], by simp⟩
    · exact ⟨H3, by simp [List.lookup], by simp⟩
    · exact ⟨H4, by simp [List.lookup], by simp⟩
  have hks : ∀ i, ∃ k : List (List A), i ∈ positions4 → ∃ H, (Ctx.counted Faults.none s 1 D).lookup i = some H ∧
      (x i).dealtAt s 1 = some (k, H) ∧ ∀ l ∈ positions4, l ≠ i → ∃ key item, (x l).goodOn s i H = some (key, item) ∧
        (Ctx.keyOf k l).headD 0 = key.headD 0 := by
    intro i
    by_cases hi : i ∈ positions4
    · obtain ⟨H, h1, h2⟩ := hlook i hi
      obtain ⟨k, h3, h5⟩ := h.keys _ h2
      exact ⟨k, fun _ => ⟨H, h1, h3 _ _ (hx i hi).1 (hx i hi).2.1,
        fun l hl hli => h5 l (hmem ▸ hl) hli _ _ (hx l hl).1 (hx l hl).2.1⟩⟩
    · exact ⟨[], fun e => absurd e hi⟩
  choose ks hks using hks
  refine ⟨x, ks, between_of_dealt ⟨h4, fun j hj k hk e => ?_, fun j hj => (hx j hj).2.1,
    fun j hj => (hx j hj).2.2.calm⟩ (fun j hj => (hx j hj).2.2) hks, fun j hj => (hx j hj).2.2⟩
  have e1 : x j = x k := Option.some.inj ((hx j hj).2.1.symm.trans (e ▸ (hx k hk).2.1))
  obtain ⟨sh, h1⟩ := (hx j hj).2.2.live
  obtain ⟨sh', h2⟩ := (hx k hk).2.2.live
  rw [e1, h2] at h1
  exact (Prod.mk.inj (Option.some.inj h1)).1.symm

end Generic

end JoinRun
end Gyre.Async

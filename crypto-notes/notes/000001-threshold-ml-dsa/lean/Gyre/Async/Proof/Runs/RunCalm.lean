import Gyre.Async.Proof.Model.OpeningVals
import Gyre.Async.Proof.Runs.RunAlg
import Gyre.Async.Proof.Runs.RunNet
import Gyre.Async.Proof.Runs.RunTrue

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun
open Gyre.Async.Opening

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]

structure CalmAt (c : Ctx K A ℕ) (s : Sid ℕ A) (D : Stmts ℕ A) (j : ℕ) (x : Proc ℕ A) : Prop where
  up : x.up = true
  party : s.party j = some x.party
  life : s.life j = some x.life
  live : ∃ sh, c.live x s = some (j, sh)
  held : x.heldDec s (.deal 1) = some (.deal s 1 D)
  greeted : ∀ l ∈ s.members, l ≠ j → x.frames s l ≠ []
  pts : ∀ d ∈ Ctx.counted Faults.none s 1 D,
    x.ptsOn s d.1 d.2 = some ((c.layout s d.2.prev).map (c.truePt s j d.1 d.2))

theorem DealtAt.calm {c : Ctx K A ℕ} {s : Sid ℕ A} {D : Stmts ℕ A} {j : ℕ} {x : Proc ℕ A} (h : DealtAt c s D j x) :
    CalmAt c s D j x :=
  ⟨h.up, h.party, h.life, h.live, h.held, h.greeted, h.pts⟩

theorem name_none_of_deal {pay : Pay ℕ A} (h : PayOfDeal pay) : pay.name.2.1 = none := by
  cases pay <;> simp_all [PayOfDeal, Pay.name]
  rename_i e
  cases e <;> rfl

theorem DealtAt.fresh {c : Ctx K A ℕ} {s : Sid ℕ A} {D : Stmts ℕ A} {j : ℕ} {x : Proc ℕ A} (h : DealtAt c s D j x)
    (s' : Sid ℕ A) (st : Step) : Fresh x s' st := by
  intro y hy
  have := h.facts y hy
  cases y <;> simp_all [stepOfFact, DealFact]
  all_goals simp [name_none_of_deal this]

theorem CalmAt.addMem {c : Ctx K A ℕ} {s : Sid ℕ A} {D : Stmts ℕ A} {j : ℕ} {x : Proc ℕ A} (h : CalmAt c s D j x)
    {ys : List (Fact ℕ A)} (hy : ∀ y ∈ ys, (∀ s j sh, y ≠ .joined s j sh) ∧ (∀ e, y ≠ .held e) ∧ ∀ s i H xs, y ≠ .pts s i H xs) :
    CalmAt c s D j (JoinRun.addMem ys x) := by
  refine ⟨h.up, h.party, h.life, ?_, ?_, ?_, ?_⟩
  · rw [live_addMem (fun y hm => (hy y hm).1)]; exact h.live
  · simp only [JoinRun.addMem, Proc.heldDec, List.findSome?_append]
    rw [List.findSome?_eq_none_iff.2 (fun y hm => ?_), Option.none_or]
    · exact h.held
    · cases y <;> first | rfl | exact absurd rfl ((hy _ hm).2.1 _)
  · intro l hl hlj
    rw [frames_addMem]
    intro e
    exact h.greeted l hl hlj (List.append_eq_nil_iff.1 e).2
  · intro d hd
    simp only [JoinRun.addMem, Proc.ptsOn, List.findSome?_append]
    rw [List.findSome?_eq_none_iff.2 (fun y hm => ?_), Option.none_or]
    · exact h.pts d hd
    · cases y <;> first | rfl | exact absurd rfl ((hy _ hm).2.2 _ _ _ _)

theorem Fresh.addMem {x : Proc ℕ A} {s : Sid ℕ A} {st : Step} (h : Fresh x s st) {ys : List (Fact ℕ A)}
    (hy : ∀ y ∈ ys, stepOfFact y ≠ some (s, st)) : Fresh (JoinRun.addMem ys x) s st := by
  intro y hm
  rcases List.mem_append.1 hm with hm | hm
  · exact hy y hm
  · exact h y hm

theorem counted_prev1 {s : Sid ℕ A} {D : Stmts ℕ A} {d : ℕ × Header ℕ A} (h : d ∈ Ctx.counted Faults.none s 1 D) :
    d.2.prev = [] := by
  obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 h
  obtain ⟨Hd, h1, rfl⟩ := Option.map_eq_some_iff.1 hi
  have h2 := List.find?_some h1
  simp only [Bool.and_eq_true, Header.b] at h2
  exact List.length_eq_zero_iff.1 (by have := h2.1; simpa [Faults.none] using this)

theorem CalmAt.agree {c : Ctx K A ℕ} {s : Sid ℕ A} {D : Stmts ℕ A} {j : ℕ} {x : Proc ℕ A} (h : CalmAt c s D j x)
    {pub : Pub ℕ A} (hp : pub.deals = [D]) : Opening.Agree c Faults.none s pub (c.myPt x s) (c.truePt s j) := by
  intro b d hd v hv
  rw [hp] at hd
  cases b with
  | zero =>
    simp only [Ctx.countedAll, List.zipIdx_singleton, List.getD_cons_zero] at hd
    have hpr := counted_prev1 hd
    simp only [Ctx.myPt, h.pts d hd, Option.getD_some, hpr]
    simp only [hp, List.take_zero, List.take_nil] at hv
    rw [hpr] at *
    exact getD_map_idxOf hv _
  | succ b => simp [Ctx.countedAll] at hd

theorem decode_polyList (c : Ctx K A ℕ) {f : ℕ} {L : ℕ → List A} (hL : PolyList K f L) {js : List ℕ} (hn : js.Nodup)
    (hN : ∀ l ∈ js, l ≤ c.I.N) (hl : f + 1 ≤ js.length) {vec : ℕ → List A} (hv : ∀ h ∈ js, vec h = L h) :
    c.onDeg f (L 0).length js vec = true ∧ c.atZero f (L 0).length js vec = L 0 := by
  have hlen := polyList_length hL
  have hG : ∀ k < (L 0).length, IsPoly K f (fun h => (L h).getD k 0) := fun k _ => polyList_getD hL k
  refine ⟨onDeg_of_isPoly c hn hN hl hG fun h hh => ⟨by rw [hv h hh, hlen h 0], fun k _ => by rw [hv h hh]⟩, ?_⟩
  rw [atZero_of_isPoly c hn hN hl hG fun h hh k _ => by rw [hv h hh]]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

end JoinRun
end Gyre.Async

import Gyre.Party.Many.Proof.DeliverRunD
import Gyre.Party.Many.Proof.DeliverRunE
/-! # A new request for parts, and objections that reach a member -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest)
open Gyre.Keyed.Typed (opens)
open Gyre.Records (Book)
open Gyre.Records.Typed (In Held Sent drive tagsOn valid numbers everyone)
open Gyre.Party.Bridge (Seed32 bitsOf bytesOf keyOf digestOf digestBytes kept Sizes events length_digestBytes kept_at Unvoted run_four)
open Gyre.Party.Drawn (Wallet)
set_option linter.unusedSectionVars false
variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} {α β : Type} {gt : (x : In p (primitives p κ K)) → x.Out} {gp : Table} {z : Ring p (primitives p κ K)}
  {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {sign : Seed → Seed32} {w : World p κ K} {n : ℕ} {t : TProc p κ K} {B : TBatch p κ K}
  {v : Locks p K} {c : Committee} {sl : ℕ} {x : Member} {wl : Wallet p}
  {D : Finset (Party p)} {r : Run} {y : Shade p} {u : Pub p} {l₀ : List (Party p × Bytes)} {id : Identity}
/-- Answers to objections, in each phase after the deal. -/
theorem Follows.answer (F : Facts) (hs : Sizes κ) (A : Here gt gp z H E sign v c sl l₀ n x wl w y t) (h : Dealt gt x wl t B)
    (hb : y.batch = x.batch) (b : Bytes) :
    Follows gt gp z H E Ends sign v c sl l₀ n x wl w t (x.answer (ora κ gt gp v c sl wl sign) b) (answerT κ K wd y b) := by
  obtain ⟨g, k⟩ := F.answer p κ K gt gp z H E sign w t B v c sl x wl y b hs A.ground.root A.base h
    (A.shaded.who.1 ▸ A.proc) hb A.shaded.who.2.1 A.shaded.who.2.2.2.1 A.shaded.who.2.2.2.2.2.2.1
  rcases e : x.answer (ora κ gt gp v c sl wl sign) b with a | ⟨out, x'⟩ <;> rw [e] at g k
  · exact .refuse A g (.inl rfl)
  · obtain ⟨rfl, head⟩ := k _ rfl
    exact .reply A g (by rw [head]; decide)
/-- The parts that a request asks for at a sum. -/
theorem Runner.parts (A : Runner gt gp z H E sign w n t B v c sl x wl D r y u l₀) (F : Facts) (hc : Coded wd p) (hs : Sizes κ)
    (sum : r.plan.front.1 = 0) {b i req} (asked : request b i r.members x.batch.f = some req) :
    Follows gt gp z H E Ends sign v c sl l₀ n x wl w t (.ok (x.answerParts (ora κ gt gp v c sl wl sign) r r.plan.front.2.1 req, x))
      (if ¬ x.last then pure (pure [2]) else do
        let o ← moveT κ K (.parts y.n (groupsOf y req))
        pure (pure (2 :: pack (req.blocks.flatMap fun k => if y.me ∈ req.group y.batch.f k then
          (o.values.take (k * (skeleton H E y u).1.front.2.1.length / u.D.length)).drop
            ((k - 1) * (skeleton H E y u).1.front.2.1.length / u.D.length) else [])))) := by
  rw [Member.answerParts]
  cases x.last
  · exact .reply A.toHere (.pure _) (by simp)
  obtain ⟨s, -⟩ | ⟨rest, V, at', keys, -, pl, plan, -, -, -, f₂, -⟩ := A.node
  · rw [s] at sum; cases sum
  have short := (neat_at (H := H) (E := E) (B := B) A.base ⟨D, rest, V⟩ rest).1
  rw [kept, if_neg (by have := (kept_at (by decide) (by decide)).1 (plan ▸ sum); omega)] at plan
  obtain ⟨a, k, e⟩ : ∃ a k, r.plan = .sum a k := by revert sum; cases r.plan <;> simp [Plan.front]
  rw [← plan, e] at pl short f₂
  obtain ⟨k₁, pl⟩ := pl.sum
  obtain ⟨o, g, same⟩ := F.parts p κ K gt gp z H E sign w n t B v c sl x wl r D rest V a k₁ _ req b i y (A.setting hc hs) (A.going at')
    at'.view A.pub.2.1 A.shaded.who.2.2.2.2.2.2.1 pl (short nofun) (.inr (A.dealt.size.1 ▸ asked))
  rw [f₂ nofun, e, A.shaded.who.1, A.shaded.who.2.1, A.pub.2.2.2.1, A.pub.2.1, A.dealt.size.1]
  exact .reply A.toHere (g.bind ((congrArg Except.ok same) ▸ .pure _)) (by simp [Member.parts])

theorem runT_four {b last} : runT κ K wd H E Ends y last u 4 b = if u.locked = false ∧ (skeleton H E y u).1.front.1 = 0 then
    (request b 0 u.D y.batch.f).elim (pure (.error .malformed)) fun req => if ¬ last then pure (pure [2]) else do
      let o ← moveT κ K (.parts y.n (groupsOf y req))
      pure (pure (2 :: pack (req.blocks.flatMap fun k => if y.me ∈ req.group y.batch.f k then
        (o.values.take (k * (skeleton H E y u).1.front.2.1.length / u.D.length)).drop
          ((k - 1) * (skeleton H E y u).1.front.2.1.length / u.D.length) else [])))
    else pure (.error .outOfTurn) := by
  unfold runT
  generalize skeleton H E y u = c; generalize u.locked = l
  obtain ⟨c, _⟩ := c
  cases l <;> cases c <;> try rfl
  dsimp only
  cases request b 0 u.D y.batch.f <;> rfl
/-- A new request for parts. -/
theorem runs_four (F : Facts) : Handles 4 Unvoted := by
  intro p κ K gt gp z H E Ends sign v c sl l₀ n x wl w y t id b hc hs A _ ⟨r, hr, hv⟩ _
  obtain ⟨B, D, u, A⟩ := A.runner hr hv
  refine A.handle ?_
  have form : (skeleton H E y u).1.front.1 = 0 ↔ r.plan.front.1 = 0 := by
    obtain ⟨s, sk⟩ | ⟨_, _, -, -, -, -, plan, -, -, f₁, -⟩ := A.node
    · rw [s, sk]
    · rw [f₁, plan, kept_at (by decide) (by decide)]
  rw [run_four, runT_four, A.pub.2.2.2.2.1, A.pub.2.1]
  simp only [form]
  by_cases q : r.locked = false ∧ r.plan.front.1 = 0
  swap; · rw [if_neg q, if_neg q]; exact .refuse A.toHere (.pure _) (.inl rfl)
  rw [if_pos q, if_pos q, show request b 0 u.D = request b 0 r.members from A.pub.2.2.2.1 ▸ rfl]
  rcases e : request b 0 r.members x.batch.f with _ | req
  · exact .refuse A.toHere (.pure _) (.inl rfl)
  · simpa only [A.pub.2.1, Option.elim_some] using A.parts F hc hs q.2 e
/-- Objections that reach a member that runs. -/
theorem runs_eleven (F : Facts) : Handles 11 Unvoted := by
  intro p κ K gt gp z H E Ends sign v c sl l₀ n x wl w y t id b hc hs A _ ⟨r, hr, hv⟩ len
  obtain ⟨B, D, u, A⟩ := A.runner hr hv
  refine A.handle ?_
  have left : x.run (ora κ gt gp v c sl wl sign) E Ends (some id) r 11 b =
      if r.locked then .error .outOfTurn else x.answer (ora κ gt gp v c sl wl sign) b := by
    unfold Member.run; rw [if_neg (by simp)]
    generalize r.plan = k; generalize r.locked = l
    cases l <;> cases k <;> rfl
  have right : runT κ K wd H E Ends y x.last u 11 b = if u.locked then pure (.error .outOfTurn) else answerT κ K wd y b := by
    unfold runT
    generalize skeleton H E y u = k; generalize u.locked = l
    obtain ⟨k, _⟩ := k
    cases l <;> cases k <;> rfl
  rw [left, right, A.pub.2.2.2.2.1]
  split_ifs
  · exact .refuse A.toHere (.pure _) (.inl rfl)
  · exact .answer F hs A.toHere A.dealt A.pub.2.1 b
/-- Objections that reach a member that waits for its own answers. -/
theorem answers (F : Facts) : Answers := by
  intro p κ K gt gp z H E Ends sign v c sl l₀ n x wl w y t id b hc hs A _ phase len
  have a := A.phased; have s := A.shaded.phase
  rcases e : x.phase with _ | _ | _ | _ <;> simp only [e, Bool.false_eq_true] at phase
  simp only [Phased, e] at a s
  obtain ⟨B, _, dealt, -⟩ := a
  rw [show x.handle _ H E Ends (some id) 11 b = x.answer (ora κ gt gp v c sl wl sign) b by simp only [Member.handle, e]]
  refine (Follows.answer F hs A dealt s.2.1 b).of fun a w' g => ?_
  unfold handleT
  rw [s.1]
  exact g
theorem runs (F : Facts) (hE : Enters) : Runs := runs_of hE fun k hk => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  exacts [runs_four F, runs_eight F, runs_eleven F, runs_twelve F]
end Gyre.Party.Many

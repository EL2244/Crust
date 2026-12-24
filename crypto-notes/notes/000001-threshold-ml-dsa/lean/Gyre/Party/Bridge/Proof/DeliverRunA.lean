import Gyre.Party.Bridge.Proof.DeliverRunD
import Gyre.Party.Bridge.Proof.DeliverRunE
/-! # A new request for parts, and objections that reach a member -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Seeds)
open Gyre.Keyed.Typed (In Record place)
variable {p : Setup} {κ : Fixed} {gt : (x : In p (prims κ)) → x.Out} {gp : Table} {z : Seeds p.N (prims κ)}
  {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {sign : Seed → Seed32} {w : World p κ} {n : ℕ} {t : TProc p κ} {B : TBatch p κ}
  {v : Drawn.Vault p} {c : Committee} {c₀ : Record p (prims κ)} {x : Member} {wl : Drawn.Wallet p}
  {D : Finset (Party p)} {r : Run} {y : Shade p} {u : Pub p} {l₀ : List (Party p × Bytes)} {id : Identity}

/-- Equal replies that change nothing. -/
theorem Follows.still (A : Here gt gp z H E sign v c c₀ l₀ n x wl w y t) {m : Tr p κ (Except Abort Bytes)} {out}
    (g : Gives gt gp z H E sign m w (.ok out) w) (ho : out.head? ≠ some 6) :
    Follows gt gp z H E Ends sign v c c₀ l₀ n x wl w t (.ok (out, x)) m := by
  refine ⟨_, w, g, fun _ => (if_neg fun h => ho (congrArg List.head? h)).symm, rfl, ⟨⟨rfl, rfl, rfl, rfl, fun h => h, y, ?_⟩,
    ⟨rfl, rfl, rfl, rfl, t, ?_⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩, .inl rfl, .inl ⟨rfl, rfl, rfl⟩,
    .inl ⟨rfl, fun _ _ _ => rfl⟩⟩, y, t, A⟩
  exacts [(Keyed.Typed.set_same A.shade).symm, (Keyed.Typed.set_same A.proc).symm]
/-- Answers to objections, in each phase after the deal. -/
theorem Follows.answer (F : Facts) (hp : p.Ok) (hs : Sizes κ) (A : Here gt gp z H E sign v c c₀ l₀ n x wl w y t) (h : Dealt gt x wl t B)
    (hb : y.batch = x.batch) {b : Bytes} (len : b.length < 2 ^ 62) :
    Follows gt gp z H E Ends sign v c c₀ l₀ n x wl w t (x.answer (ora κ gt gp c v x wl sign) b) (answerT κ wd y b) := by
  obtain ⟨g, k⟩ := F.answer p κ gt gp z H E sign w t B v c c₀ x wl y b hp hs A.ground A.record.1 A.record.2 A.base h
    (A.shaded.who.1 ▸ A.proc) hb A.shaded.who.2.1 len
  rcases e : x.answer (ora κ gt gp c v x wl sign) b with a | ⟨out, x'⟩ <;> rw [e] at g k
  · exact .refuse A g (.inl rfl)
  · obtain ⟨rfl, head⟩ := k _ rfl
    exact .still A g (by rw [head]; decide)
/-- The parts that a request asks for at a sum. -/
theorem Runner.parts (A : Runner gt gp z H E sign w n t B v c c₀ x wl D r y u l₀) (F : Facts) (hp : p.Ok) (hs : Sizes κ)
    (sum : r.plan.front.1 = 0) {b i req} (asked : request b i r.members x.batch.f = some req) :
    Follows gt gp z H E Ends sign v c c₀ l₀ n x wl w t (.ok (x.answerParts (ora κ gt gp c v x wl sign) r r.plan.front.2.1 req, x))
      (if ¬ x.last then pure (pure [2]) else do
        let o ← moveT κ (.parts y.n (groupsOf req))
        pure (pure (2 :: pack (req.blocks.flatMap fun k => if y.me ∈ req.group p.f k then
          (o.values.take (k * (skeleton H E y u).1.front.2.1.length / u.D.length)).drop
            ((k - 1) * (skeleton H E y u).1.front.2.1.length / u.D.length) else [])))) := by
  rw [Member.answerParts]
  cases x.last
  · exact .still A.toHere (.pure _) (by simp)
  obtain ⟨s, -, -⟩ | ⟨rest, V, at', keys, -, pl, plan, -, -, -, f₂, -⟩ := A.node
  · rw [s] at sum; cases sum
  have short := (neat_at (H := H) (E := E) (B := B) (F.neat p) A.base ⟨D, rest, V⟩ rest).1
  rw [kept, if_neg (by have := (kept_at (by decide) (by decide)).1 (plan ▸ sum); omega)] at plan
  obtain ⟨a, k, e⟩ : ∃ a k, r.plan = .sum a k := by revert sum; cases r.plan <;> simp [Plan.front]
  rw [← plan, e] at pl short f₂
  obtain ⟨o, g, same⟩ := F.parts p κ gt gp z H E sign w n t B v c c₀ x wl r D rest V a k _ req b i (A.setting hp hs) (A.going at')
    at'.view keys pl short (.inr (A.dealt.size.1 ▸ asked))
  rw [f₂, e, A.shaded.who.1, A.shaded.who.2.1, A.pub.2.2.2.1]
  exact .still A.toHere (g.bind ((congrArg Except.ok same) ▸ .pure _)) (by simp [Member.parts])

theorem run_four {O : Oracles} {b} : x.run O E Ends (some id) r 4 b = if r.locked = false ∧ r.plan.front.1 = 0 then
    (request b 0 r.members x.batch.f).elim (.error .malformed) fun req => .ok (x.answerParts O r r.plan.front.2.1 req, x)
    else .error .outOfTurn := by
  unfold Member.run; rw [if_neg (by simp)]
  obtain ⟨D, _, _, c, l, _, _⟩ := r
  cases l <;> cases c <;> try rfl
  dsimp only
  cases request b 0 D x.batch.f <;> rfl
theorem runT_four {b last} : runT κ wd H E Ends y last u 4 b = if u.locked = false ∧ (skeleton H E y u).1.front.1 = 0 then
    (request b 0 u.D y.batch.f).elim (pure (.error .malformed)) fun req => if ¬ last then pure (pure [2]) else do
      let o ← moveT κ (.parts y.n (groupsOf req))
      pure (pure (2 :: pack (req.blocks.flatMap fun k => if y.me ∈ req.group p.f k then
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
  intro p κ gt gp z H E Ends sign v c c₀ l₀ n x wl w y t id b hp _ hs A _ ⟨r, hr, hv⟩ _
  obtain ⟨B, D, u, A⟩ := A.runner hr hv
  refine A.handle ?_
  have form : (skeleton H E y u).1.front.1 = 0 ↔ r.plan.front.1 = 0 := by
    obtain ⟨s, -, sk⟩ | ⟨_, _, -, -, -, -, plan, -, -, f₁, -⟩ := A.node
    · rw [s, sk]
    · rw [f₁, plan, kept_at (by decide) (by decide)]
  rw [run_four, runT_four, A.pub.2.2.2.2.1, A.pub.2.1]
  simp only [form]
  by_cases q : r.locked = false ∧ r.plan.front.1 = 0
  swap; · rw [if_neg q, if_neg q]; exact .refuse A.toHere (.pure _) (.inl rfl)
  rw [if_pos q, if_pos q, show request b 0 u.D = request b 0 r.members from A.pub.2.2.2.1 ▸ rfl]
  rcases e : request b 0 r.members x.batch.f with _ | req
  · exact .refuse A.toHere (.pure _) (.inl rfl)
  · exact A.parts F hp hs q.2 e
/-- Objections that reach a member that runs. -/
theorem runs_eleven (F : Facts) : Handles 11 Unvoted := by
  intro p κ gt gp z H E Ends sign v c c₀ l₀ n x wl w y t id b hp _ hs A _ ⟨r, hr, hv⟩ len
  obtain ⟨B, D, u, A⟩ := A.runner hr hv
  refine A.handle ?_
  have left : x.run (ora κ gt gp c v x wl sign) E Ends (some id) r 11 b =
      if r.locked then .error .outOfTurn else x.answer (ora κ gt gp c v x wl sign) b := by
    unfold Member.run; rw [if_neg (by simp)]
    generalize r.plan = k; generalize r.locked = l
    cases l <;> cases k <;> rfl
  have right : runT κ wd H E Ends y x.last u 11 b = if u.locked then pure (.error .outOfTurn) else answerT κ wd y b := by
    unfold runT
    generalize skeleton H E y u = k; generalize u.locked = l
    obtain ⟨k, _⟩ := k
    cases l <;> cases k <;> rfl
  rw [left, right, A.pub.2.2.2.2.1]
  split_ifs
  · exact .refuse A.toHere (.pure _) (.inl rfl)
  · exact .answer F hp hs A.toHere A.dealt A.pub.2.1 len
/-- Objections that reach a member that waits for its own answers. -/
theorem answers (F : Facts) : Answers := by
  intro p κ gt gp z H E Ends sign v c c₀ l₀ n x wl w y t id b hp _ hs A _ phase len
  have a := A.phased; have s := A.shaded.phase
  rcases e : x.phase with _ | _ | _ | _ <;> simp only [e, Bool.false_eq_true] at phase
  simp only [Phased, e] at a s
  obtain ⟨B, _, dealt, -⟩ := a
  rw [show x.handle _ H E Ends (some id) 11 b = x.answer (ora κ gt gp c v x wl sign) b by simp only [Member.handle, e]]
  refine (Follows.answer F hp hs A dealt s.2.1 len).of fun a w' g => Gives.get.bind ?_
  rw [A.record.1, s.1]
  exact g
theorem runs (F : Facts) (hE : Enters) : Runs := runs_of F hE fun k hk => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  exacts [runs_four F, runs_eight F, runs_eleven F, runs_twelve F]
end Gyre.Party.Bridge

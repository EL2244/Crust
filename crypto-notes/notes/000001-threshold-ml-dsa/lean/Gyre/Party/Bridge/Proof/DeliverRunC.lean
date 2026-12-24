import Gyre.Party.Bridge.Proof.DeliverRunB
import Gyre.Party.Bridge.Proof.DeliverClaimsMoves
import Gyre.Party.Bridge.Proof.DeliverClaimsNeat
/-! # A robust opening, and a message with signed approvals -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest Primitives Seeds Service Book Proofs)
open Gyre.Keyed.Typed (In Node Code Record Sent drive Calm place opens tagsOn valid)
set_option linter.unusedSectionVars false
variable {p : Setup} {κ : Fixed} {α β : Type} {gt : (x : In p (prims κ)) → x.Out} {gp : Table} {z : Seeds p.N (prims κ)}
  {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {sign : Seed → Seed32} {w : World p κ} {n : ℕ} {t : TProc p κ} {B : TBatch p κ}
variable {v : Drawn.Vault p} {c : Committee} {c₀ : Record p (prims κ)} {x : Member} {wl : Drawn.Wallet p}
  {D : Finset (Party p)} {r : Run} {y : Shade p} {u : Pub p} {l₀ : List (Party p × Bytes)} {id : Identity}
/-- The phase of a member that runs and has not voted. -/
def Unvoted (ph : Phase) : Prop := ∃ r, ph = .running r ∧ r.vote = .none
theorem run_six_other {O : Oracles} {b} (h : r.plan.front.1 ≠ 3) : x.run O E Ends (some id) r 6 b = .error .outOfTurn := by
  unfold Member.run; rw [if_neg (by simp)]
  generalize r.plan = c at h ⊢; generalize r.locked = l
  cases c <;> cases l <;> first | rfl | exact absurd rfl h
theorem runT_six_other {b last} (h : (skeleton H E y u).1.front.1 ≠ 3) : runT κ wd H E Ends y last u 6 b = pure (.error .outOfTurn) := by
  unfold runT
  generalize skeleton H E y u = c at h ⊢; generalize u.locked = l
  obtain ⟨c, _⟩ := c
  cases c <;> cases l <;> first | rfl | exact absurd rfl h
theorem run_six {O : Oracles} {b a note k} (h : r.plan = .show a note k) : x.run O E Ends (some id) r 6 b =
    (x.opened O r (Member.showKind r) a b).elim (.error .tooFew) fun o =>
      pure (x.enter O E Ends (some id) ⟨[], []⟩ { r with view := O.view r.view 6 (pack o) } (k o)) := by
  unfold Member.run; rw [if_neg (by simp)]
  obtain ⟨_, _, _, _, l, _, _⟩ := r
  cases h; cases l <;> rfl
theorem runT_six {b last} (h : (skeleton H E y u).1.front.1 = 3) : runT κ wd H E Ends y last u 6 b = (do
    let f := y.batch.f; let n := (skeleton H E y u).1.front.2.1.length
    let some base := parties b 0 u.D | pure soft
    if base.length ≠ f ∨ y.me ∈ base then return soft
    let some l := proofsOf u.D b (1 + f + f * packedLen n) | pure soft
    let some a := (List.range f).mapM fun k => unpack b (1 + f + k * packedLen n) n | pure soft
    let _ ← moveT κ (.take y.n ((List.range n).map fun c => interp (p := p) (base ++ [y.me]) (a ++ [u.own]) c) (proofsIn κ l))
    if ← (do let (r', _) ← refresh κ y u; pure (decide (u.events.length < r'.events.length)))
      then pure <$> enterT κ wd H E Ends y last ⟨[], []⟩ 64 u else pure soft) := by
  unfold runT
  generalize skeleton H E y u = c at h ⊢; generalize u.locked = l
  obtain ⟨c, _⟩ := c
  cases c <;> cases l <;> first | rfl | cases h
/-- A robust opening. -/
theorem runs_six (hE : Enters) : Handles 6 Unvoted := by
  intro p κ gt gp z H E Ends sign v c c₀ l₀ n x wl w y t id b hp hc hs A own ⟨r, hr, hv⟩ len
  obtain ⟨B, D, u, A⟩ := A.runner hr hv
  have hN : p.N < 256 := by have := hp.1; omega
  refine A.handle ?_
  rcases A.node with ⟨s, -, sk⟩ | ⟨rest, V, at', keys, ev, pl, plan, lk, sh, f₁, f₂, -, said⟩
  · rw [run_six_other (by rw [s]; decide), runT_six_other (by rw [sk]; decide)]
    exact .refuse A.toHere (.pure _) (.inl rfl)
  by_cases q : r.plan.front.1 = 3; swap
  · rw [run_six_other q, runT_six_other fun h => q (plan ▸ (kept_at (by decide) (by decide)).2 (f₁ ▸ h))]
    exact .refuse A.toHere (.pure _) (.inl rfl)
  obtain ⟨short, few, -⟩ := neat_at (H := H) (E := E) (B := B) neat A.base ⟨D, rest, V⟩ rest
  have q' := (kept_at (by decide) (by decide)).1 (plan ▸ q)
  rw [kept, if_neg (by omega)] at plan
  obtain ⟨a, note, k, e⟩ : ∃ a note k, r.plan = .show a note k := by
    revert q; cases r.plan <;> simp [Plan.front]
  obtain ⟨mine, said⟩ := said a note k e
  rw [← plan, e] at pl short f₂
  have key := opened_iff (sign := sign) hN A.ground A.base A.dealt A.live.members.1 A.live.members.2.1 at'.view (sh ▸ few) short b
  rw [run_six e, runT_six (f₁.trans q'), f₂, A.pub.2.1, A.dealt.size.1, A.pub.2.2.2.1, A.shaded.who.2.1, A.shaded.who.1, mine]
  have no {m} (h : ∀ o, x.opened (ora κ gt gp c v x wl sign) r (Member.showKind r) a b ≠ some o)
      (g : Gives gt gp z H E sign m w soft w) : Follows gt gp z H E Ends sign v c c₀ l₀ n x wl w t
      ((x.opened (ora κ gt gp c v x wl sign) r (Member.showKind r) a b).elim (.error .tooFew) fun o => pure (x.enter (ora κ gt gp c v x wl sign) E Ends
        (some id) ⟨[], []⟩ { r with view := (ora κ gt gp c v x wl sign).view r.view 6 (pack o) } (k o))) m := by
    rw [Option.eq_none_iff_forall_ne_some.2 h]; exact .refuse A.toHere g (.inl rfl)
  dsimp only [Plan.front] at key short ⊢
  rcases hb : parties b 0 r.members with _ | base
  · exact no (fun o h => by simpa [hb] using (key o).1 h) (.pure _)
  dsimp only
  split_ifs with bad
  · exact no (fun o h => by obtain ⟨_, e, h₁, h₂, -⟩ := (key o).1 h; cases hb.symm.trans e; tauto) (.pure _)
  push Not at bad
  rcases hl : proofsOf r.members b (1 + p.f + p.f * packedLen a.length) with _ | l
  · exact no (fun o h => by simpa [hl] using (key o).1 h) (.pure _)
  rcases hu : (List.range p.f).mapM fun k => unpack b (1 + p.f + k * packedLen a.length) a.length with _ | vs
  · exact no (fun o h => by simpa [hu] using (key o).1 h) (.pure _)
  dsimp only
  have g := gives_take (gt := gt) (gp := gp) (z := z) (sign := sign) (A.going at') (P := polys p base x.me vs a) (τ := proofsIn κ l)
    (y := fun i => evC gt z w.b (Gyre.Keyed.Typed.sharing r.locked r.shown B.sid V ((polys p base x.me vs a).map (·.at i)))) pl
    (by rw [sh, ← opens_marks]; rfl)
  have self := (polys_spec hN (A.live.members.1 ▸ hb) bad.1 (A.base.me.1 ▸ bad.2) (by simpa using mapM_length hu) a).2.2
  rw [← A.base.me.1] at self
  by_cases many : 2 * p.f + 1 ≤ #(insert t.party (evC gt z w.b (valid enc t B
    (fun i => evC gt z w.b (Gyre.Keyed.Typed.sharing r.locked r.shown B.sid V ((polys p base x.me vs a).map (·.at i)))) (proofsIn κ l))))
  · rw [if_pos ⟨by simp [polys], by beta_reduce; rw [self]; exact said, many⟩] at g
    rw [(key _).2 ⟨base, hb, bad.1, bad.2, l, hl, vs, hu, many, rfl⟩]
    exact A.took neat hE hp hc hs own at' keys ⟨plan, lk, sh⟩ (by rw [e]; nofun) (e := .shown _) rfl
      (by rw [pack_length, packedLen]; simp [polys]; omega) (by rw [e]; rfl) A.base.approved (y₁ := y) (by rw [← A.shaded.same.2.1])
      (b := []) (i := 0) (.inl rfl) fun o w' h => g.bind ((A.moved ev).bind (h.map _))
  · rw [if_neg fun h => many h.2.2] at g
    refine no (fun o h => ?_) (g.bind ((A.still at' ev).bind (.pure _)))
    obtain ⟨_, e₁, -, -, _, e₂, _, e₃, h, -⟩ := (key o).1 h
    cases hb.symm.trans e₁; cases hl.symm.trans e₂; cases hu.symm.trans e₃
    exact many h
theorem run_ten_other {O : Oracles} {b} (h : ¬ (r.locked = true ∧ r.plan.front.1 = 6)) : x.run O E Ends (some id) r 10 b = .error .outOfTurn := by
  unfold Member.run; rw [if_neg (by simp)]
  generalize r.plan = c at h ⊢; generalize r.locked = l at h ⊢
  cases c <;> cases l <;> first | rfl | exact absurd ⟨rfl, rfl⟩ h
theorem runT_ten_other {b last} (h : ¬ (u.locked = true ∧ (skeleton H E y u).1.front.1 = 6)) :
    runT κ wd H E Ends y last u 10 b = pure (.error .outOfTurn) := by
  unfold runT
  generalize skeleton H E y u = c at h ⊢; generalize u.locked = l at h ⊢
  obtain ⟨c, _⟩ := c
  cases c <;> cases l <;> first | rfl | exact absurd ⟨rfl, rfl⟩ h
theorem run_ten {O : Oracles} {b k} (l : r.locked = true) (h : r.plan = .ask k) : x.run O E Ends (some id) r 10 b =
    (x.approvals O b).elim (.error .notApproved) fun i =>
      pure (x.enter O E Ends (some id) ⟨[], []⟩ { r with view := O.view r.view 7 (b.drop i) } (k (b.drop i))) := by
  unfold Member.run; rw [if_neg (by simp)]
  obtain ⟨_, _, _, _, _, _, _⟩ := r
  cases h; cases l; rfl
theorem runT_ten {b last} (l : u.locked = true) (h : (skeleton H E y u).1.front.1 = 6) : runT κ wd H E Ends y last u 10 b = (do
    let some _ := y.task.sharing | pure soft
    let some l := parties b 0 y.task.who.all | pure soft
    let stop := 1 + l.length * (1 + sigBytes)
    if ¬ (l.length = y.task.who.T ∧ stop < b.length ∧ Member.IsRequest (b.drop stop)) then return soft
    let _ ← moveT κ (.message y.n (b.drop stop) (some (sigsIn κ l b)))
    if ← (do let (r', _) ← refresh κ y u; pure (decide (u.events.length < r'.events.length)))
      then pure <$> enterT κ wd H E Ends y last ⟨[], []⟩ 64 u else pure soft) := by
  unfold runT
  generalize skeleton H E y u = c at h ⊢; generalize u.locked = l' at l ⊢
  obtain ⟨c, _⟩ := c
  cases l; cases c <;> first | rfl | cases h
/-- A message with signed approvals. -/
theorem runs_ten (hE : Enters) : Handles 10 Unvoted := by
  intro p κ gt gp z H E Ends sign v c c₀ l₀ n x wl w y t id b hp hc hs A own ⟨r, hr, hv⟩ len
  obtain ⟨B, D, u, A⟩ := A.runner hr hv
  have hN : p.N < 256 := by have := hp.1; omega
  have lock := A.pub.2.2.2.2.1
  refine A.handle ?_
  rcases A.node with ⟨-, l, -⟩ | ⟨rest, V, at', keys, ev, pl, plan, lk, sh, f₁, -, -, -⟩
  · rw [run_ten_other (by simp [l]), runT_ten_other (by simp [lock, l])]
    exact .refuse A.toHere (.pure _) (.inl rfl)
  by_cases q : r.locked = true ∧ r.plan.front.1 = 6; swap
  · rw [run_ten_other q, runT_ten_other fun h => q ⟨lock ▸ h.1, plan ▸ (kept_at (by decide) (by decide)).2 (f₁ ▸ h.2)⟩]
    exact .refuse A.toHere (.pure _) (.inl rfl)
  have q' := (kept_at (by decide) (by decide)).1 (plan ▸ q.2)
  rw [kept, if_neg (by omega)] at plan
  obtain ⟨k, e⟩ : ∃ k, r.plan = .ask k := by
    have := q.2; revert this; cases r.plan <;> simp [Plan.front]
  have store := (neat_at (H := H) (E := E) (B := B) neat A.base ⟨D, rest, V⟩ rest).2.2.1
  rw [← plan, e] at pl
  have key := approvals_iff (w := wl) (sign := sign) hN A.ground A.base (m := b) (by omega)
  rw [run_ten q.1 e, runT_ten (lock.trans q.1) (f₁.trans q'), A.shaded.who.2.2.2.1, A.base.task.1, A.shaded.who.1]
  have no {m} (h : ∀ i, x.approvals (ora κ gt gp c v x wl sign) b ≠ some i)
      (g : Gives gt gp z H E sign m w soft w) : Follows gt gp z H E Ends sign v c c₀ l₀ n x wl w t
      ((x.approvals (ora κ gt gp c v x wl sign) b).elim (.error .notApproved) fun i => pure (x.enter (ora κ gt gp c v x wl sign) E Ends
        (some id) ⟨[], []⟩ { r with view := (ora κ gt gp c v x wl sign).view r.view 7 (b.drop i) } (k (b.drop i)))) m := by
    rw [Option.eq_none_iff_forall_ne_some.2 h]; exact .refuse A.toHere g (.inr ⟨rfl, rfl⟩)
  rcases hs' : x.task.sharing with _ | s
  · exact no (fun i h => by simpa [hs'] using ((key i).1 h).1) (.pure _)
  rcases hl : parties b 0 c.all with _ | l
  · exact no (fun i h => by simpa [hl] using ((key i).1 h).2) (.pure _)
  dsimp only
  split_ifs with good; swap
  · refine no (fun i h => ?_) (.pure _)
    obtain ⟨-, _, e, rfl, h₁, h₂, h₃, -⟩ := (key i).1 h
    cases hl.symm.trans e; exact good ⟨h₁, h₂, h₃⟩
  have g := gives_message (gt := gt) (gp := gp) (z := z) (sign := sign) (A.going at') (m := b.drop (1 + l.length * (1 + sigBytes)))
    (σ := some (sigsIn κ l b)) A.record.2 pl
  split_ifs at g with ok
  · rw [(key _).2 ⟨by rw [hs']; rfl, l, hl, rfl, good.1, good.2.1, good.2.2, ok⟩]
    have none : ∀ V', storing gt t.party B.sid V' (k (b.drop (1 + l.length * (1 + sigBytes)))) = [] := fun V' => by
      have := store (.message (b.drop (1 + l.length * (1 + sigBytes))))
      rw [advance, ← plan, e] at this
      change (k _).settle.1.front.1 = 7 → _ at this
      revert this; cases k (b.drop (1 + l.length * (1 + sigBytes))) <;> simp [storing, Plan.settle, Plan.front]
    refine A.took neat hE hp hc hs own at' keys ⟨plan, lk, sh⟩ (by rw [e]; nofun) (e := .message _) rfl
      (by rw [List.length_drop]; omega) (by rw [e]; rfl) A.base.approved (y₁ := y) (by rw [← A.shaded.same.2.1])
      (b := []) (i := 0) (.inl rfl) fun o w' h => Gives.bind (a := {}) ?_ ((A.moved ev).bind (h.map _))
    unfold Runner.taking
    rw [none, List.append_nil]
    exact g
  · refine no (fun i h => ?_) (g.bind ((A.still at' ev).bind (.pure _)))
    obtain ⟨-, _, e, rfl, -, -, -, h⟩ := (key i).1 h
    cases hl.symm.trans e; exact ok h
end Gyre.Party.Bridge

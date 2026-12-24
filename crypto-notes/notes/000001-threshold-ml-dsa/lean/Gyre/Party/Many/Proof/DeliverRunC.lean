import Gyre.Party.Many.Proof.DeliverRunB
/-! # A robust opening, and a message with signed approvals -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest)
open Gyre.Keyed.Typed (opens)
open Gyre.Records (Book)
open Gyre.Records.Typed (In Held Sent drive tagsOn valid numbers everyone)
open Gyre.Party.Bridge (Seed32 bitsOf bytesOf keyOf digestOf digestBytes kept Sizes events length_digestBytes kept_at Unvoted run_six run_six_other run_ten run_ten_other)
open Gyre.Party.Drawn (Wallet)
set_option linter.unusedSectionVars false
variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} {α β : Type} {gt : (x : In p (primitives p κ K)) → x.Out} {gp : Table} {z : Ring p (primitives p κ K)}
  {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {sign : Seed → Seed32} {w : World p κ K} {n : ℕ} {t : TProc p κ K} {B : TBatch p κ K}
  {v : Locks p K} {c : Committee} {sl : ℕ} {x : Member} {wl : Wallet p}
  {D : Finset (Party p)} {r : Run} {y : Shade p} {u : Pub p} {l₀ : List (Party p × Bytes)} {id : Identity}
theorem runT_six_other {b last} (h : (skeleton H E y u).1.front.1 ≠ 3) : runT κ K wd H E Ends y last u 6 b = pure (.error .outOfTurn) := by
  unfold runT
  generalize skeleton H E y u = c at h ⊢; generalize u.locked = l
  obtain ⟨c, _⟩ := c
  cases c <;> cases l <;> first | rfl | exact absurd rfl h
theorem runT_six {b last} (h : (skeleton H E y u).1.front.1 = 3) : runT κ K wd H E Ends y last u 6 b = (do
    let f := y.batch.f; let n := (skeleton H E y u).1.front.2.1.length
    let some base := parties b 0 u.D | pure soft
    if base.length ≠ f ∨ y.me ∈ base then return soft
    let some l := proofsOf u.D b (1 + f + f * packedLen n) | pure soft
    let some a := (List.range f).mapM fun k => unpack b (1 + f + k * packedLen n) n | pure soft
    let _ ← moveT κ K (.take y.n ((List.range n).map fun c => y.com.cut (within (p := p) f (base ++ [y.me]) (a ++ [u.own]) c)) (proofsIn κ K y.com l))
    if ← (do let (r', _) ← refresh κ K y u; pure (decide (u.events.length < r'.events.length)))
      then pure <$> enterT κ K wd H E Ends y last ⟨[], []⟩ 64 u else pure soft) := by
  unfold runT
  generalize skeleton H E y u = c at h ⊢; generalize u.locked = l
  obtain ⟨c, _⟩ := c
  cases c <;> cases l <;> first | rfl | cases h
/-- A robust opening. -/
theorem runs_six (hE : Enters) : Handles 6 Unvoted := by
  intro p κ K gt gp z H E Ends sign v c sl l₀ n x wl w y t id b hc hs A own ⟨r, hr, hv⟩ len
  obtain ⟨B, D, u, A⟩ := A.runner hr hv
  refine A.handle ?_
  rcases A.node with ⟨s, sk⟩ | ⟨rest, V, at', keys, ev, pl, plan, lk, sh, f₁, f₂, -, said⟩
  · rw [run_six_other (by rw [s]; decide), runT_six_other (by rw [sk]; decide)]
    exact .refuse A.toHere (.pure _) (.inl rfl)
  by_cases q : r.plan.front.1 = 3; swap
  · rw [run_six_other q, runT_six_other fun h => q (plan ▸ (kept_at (by decide) (by decide)).2 (f₁ ▸ h))]
    exact .refuse A.toHere (.pure _) (.inl rfl)
  obtain ⟨short, few, -⟩ := neat_at (H := H) (E := E) (B := B) A.base ⟨D, rest, V⟩ rest
  have q' := (kept_at (by decide) (by decide)).1 (plan ▸ q)
  rw [kept, if_neg (by omega)] at plan
  obtain ⟨a, note, k, e⟩ : ∃ a note k, r.plan = .show a note k := by
    revert q; cases r.plan <;> simp [Plan.front]
  obtain ⟨mine, said⟩ := said a note k e
  rw [← plan, e] at pl short f₂
  replace short := short nofun; replace f₂ := f₂ nofun
  obtain ⟨k₁, pl, st⟩ := pl.show
  have key := opened_iff (sign := sign) (bk := w.b) A.ground.root A.base A.dealt A.live.toHolds at'.view (sh ▸ few) short b
  rw [run_six e, runT_six (f₁.trans q'), f₂, A.pub.2.1, A.dealt.size.1, A.pub.2.2.2.1, A.shaded.who.2.1, A.shaded.who.1, mine,
    A.shaded.who.2.2.2.2.2.2.1]
  have no {m} (h : ∀ o, x.opened (ora κ gt gp v c sl wl sign) r (Member.showKind r) a b ≠ some o)
      (g : Gives gt gp z H E sign m w soft w) : Follows gt gp z H E Ends sign v c sl l₀ n x wl w t
      ((x.opened (ora κ gt gp v c sl wl sign) r (Member.showKind r) a b).elim (.error .tooFew) fun o => pure (x.enter (ora κ gt gp v c sl wl sign) E Ends
        (some id) ⟨[], []⟩ { r with view := (ora κ gt gp v c sl wl sign).view r.view 6 (pack o) } (k o))) m := by
    rw [Option.eq_none_iff_forall_ne_some.2 h]; exact .refuse A.toHere g (.inl rfl)
  dsimp only [Plan.front] at key short ⊢
  rcases hb : parties b 0 r.members with _ | base
  · exact no (fun o h => by simpa [hb] using (key o).1 h) (.pure _)
  dsimp only
  split_ifs with bad
  · exact no (fun o h => by obtain ⟨_, e, h₁, h₂, -⟩ := (key o).1 h; cases hb.symm.trans e; tauto) (.pure _)
  push Not at bad
  rcases hl : proofsOf r.members b (1 + t.com.f + t.com.f * packedLen a.length) with _ | l
  · exact no (fun o h => by simpa [hl] using (key o).1 h) (.pure _)
  rcases hu : (List.range t.com.f).mapM fun k => unpack b (1 + t.com.f + k * packedLen a.length) a.length with _ | vs
  · exact no (fun o h => by simpa [hu] using (key o).1 h) (.pure _)
  dsimp only
  have g := gives_take (gt := gt) (gp := gp) (z := z) (sign := sign) (A.going at') (P := polys t.com t.com.f base x.me vs a) (τ := proofsIn κ K t.com l)
    (y := fun i => evC gt z w.b (Records.Typed.sharing r.locked r.shown B.sid V ((polys t.com t.com.f base x.me vs a).map (t.com.at · i)))) pl
    (by rw [sh, ← opens_marks]; rfl)
  rw [st] at g
  obtain ⟨-, -, self, low⟩ := polys_spec A.base.ok hb bad.1 (A.base.me.1 ▸ bad.2) (by simpa using Bridge.mapM_length hu) a
  rw [← A.base.me.1] at self low
  by_cases many : 2 * t.com.f + 1 ≤ #(insert t.party (evC gt z w.b (valid enc t B
    (fun i => evC gt z w.b (Records.Typed.sharing r.locked r.shown B.sid V ((polys t.com t.com.f base x.me vs a).map (t.com.at · i)))) (proofsIn κ K t.com l))))
  · rw [if_pos ⟨by simp [polys], low, by beta_reduce; rw [self]; exact said, many⟩] at g
    rw [(key _).2 ⟨base, hb, bad.1, bad.2, l, hl, vs, hu, many, rfl⟩]
    exact A.took hE hc hs own at' keys ⟨plan, lk, sh⟩ (by rw [e]; nofun) (e := .shown _) rfl
      (by rw [pack_length, packedLen]; simp [polys]; omega) (by rw [e]; rfl) A.base.approved (y₁ := y) (by rw [← A.shaded.same.2.1])
      (b := []) (i := 0) (.inl rfl) fun o w' h => g.bind ((A.moved ev).bind (h.map _))
  · rw [if_neg fun h => many h.2.2.2] at g
    refine no (fun o h => ?_) (g.bind ((A.still at' ev).bind (.pure _)))
    obtain ⟨_, e₁, -, -, _, e₂, _, e₃, h, -⟩ := (key o).1 h
    cases hb.symm.trans e₁; cases hl.symm.trans e₂; cases hu.symm.trans e₃
    exact many h
theorem runT_ten_other {b last} (h : ¬ (u.locked = true ∧ (skeleton H E y u).1.front.1 = 6)) :
    runT κ K wd H E Ends y last u 10 b = pure (.error .outOfTurn) := by
  unfold runT
  generalize skeleton H E y u = c at h ⊢; generalize u.locked = l at h ⊢
  obtain ⟨c, _⟩ := c
  cases c <;> cases l <;> first | rfl | exact absurd ⟨rfl, rfl⟩ h
theorem runT_ten {b last} (l : u.locked = true) (h : (skeleton H E y u).1.front.1 = 6) : runT κ K wd H E Ends y last u 10 b = (do
    let some _ := y.task.sharing | pure soft
    let some l := parties b 0 y.task.who.all | pure soft
    let stop := 1 + l.length * (1 + sigBytes)
    if ¬ (l.length = y.task.who.T ∧ stop < b.length ∧ Member.IsRequest (b.drop stop)) then return soft
    let _ ← moveT κ K (.message y.n (b.drop stop) (some (sigsIn κ K y.com l b)))
    if ← (do let (r', _) ← refresh κ K y u; pure (decide (u.events.length < r'.events.length)))
      then pure <$> enterT κ K wd H E Ends y last ⟨[], []⟩ 64 u else pure soft) := by
  unfold runT
  generalize skeleton H E y u = c at h ⊢; generalize u.locked = l' at l ⊢
  obtain ⟨c, _⟩ := c
  cases l; cases c <;> first | rfl | cases h
/-- A message with signed approvals. -/
theorem runs_ten (hE : Enters) : Handles 10 Unvoted := by
  intro p κ K gt gp z H E Ends sign v c sl l₀ n x wl w y t id b hc hs A own ⟨r, hr, hv⟩ len
  obtain ⟨B, D, u, A⟩ := A.runner hr hv
  have lock := A.pub.2.2.2.2.1
  refine A.handle ?_
  rcases A.node with ⟨s, sk⟩ | ⟨rest, V, at', keys, ev, pl, plan, lk, sh, f₁, -, -, -⟩
  · rw [run_ten_other (by simp [s, Plan.front]), runT_ten_other (by simp [sk, Plan.front])]
    exact .refuse A.toHere (.pure _) (.inl rfl)
  by_cases q : r.locked = true ∧ r.plan.front.1 = 6; swap
  · rw [run_ten_other q, runT_ten_other fun h => q ⟨lock ▸ h.1, plan ▸ (kept_at (by decide) (by decide)).2 (f₁ ▸ h.2)⟩]
    exact .refuse A.toHere (.pure _) (.inl rfl)
  have q' := (kept_at (by decide) (by decide)).1 (plan ▸ q.2)
  rw [kept, if_neg (by omega)] at plan
  obtain ⟨k, e⟩ : ∃ k, r.plan = .ask k := by
    have := q.2; revert this; cases r.plan <;> simp [Plan.front]
  have store := (neat_at (H := H) (E := E) (B := B) A.base ⟨D, rest, V⟩ rest).2.2.1
  rw [← plan, e] at pl
  obtain ⟨_, pl⟩ := pl.ask
  have key := approvals_iff (w := wl) (sign := sign) (bk := w.b) (v := v) A.base (m := b) (by omega)
  rw [run_ten q.1 e, runT_ten (lock.trans q.1) (f₁.trans q'), A.shaded.who.2.2.2.1, A.base.task.1, A.shaded.who.1,
    A.shaded.who.2.2.2.2.2.2.1]
  have no {m} (h : ∀ i, x.approvals (ora κ gt gp v c sl wl sign) b ≠ some i)
      (g : Gives gt gp z H E sign m w soft w) : Follows gt gp z H E Ends sign v c sl l₀ n x wl w t
      ((x.approvals (ora κ gt gp v c sl wl sign) b).elim (.error .notApproved) fun i => pure (x.enter (ora κ gt gp v c sl wl sign) E Ends
        (some id) ⟨[], []⟩ { r with view := (ora κ gt gp v c sl wl sign).view r.view 7 (b.drop i) } (k (b.drop i)))) m := by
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
    (σ := some (sigsIn κ K t.com l b)) pl
  split_ifs at g with ok
  · rw [(key _).2 ⟨by rw [hs']; rfl, l, hl, rfl, good.1, good.2.1, good.2.2, ok⟩]
    have none : ∀ V', storing gt t B.sid V' (k (b.drop (1 + l.length * (1 + sigBytes)))) = [] := fun V' => by
      have := store (.message (b.drop (1 + l.length * (1 + sigBytes))))
      rw [advance, ← plan, e] at this
      change (k _).settle.1.front.1 = 7 → _ at this
      revert this; cases k (b.drop (1 + l.length * (1 + sigBytes))) <;> simp [storing, Plan.settle, Plan.front]
    refine A.took hE hc hs own at' keys ⟨plan, lk, sh⟩ (by rw [e]; nofun) (e := .message _) rfl
      (by rw [List.length_drop]; omega) (by rw [e]; rfl) A.base.approved (y₁ := y) (by rw [← A.shaded.same.2.1])
      (b := []) (i := 0) (.inl rfl) fun o w' h => Gives.bind (a := {}) ?_ ((A.moved ev).bind (h.map _))
    unfold Runner.taking
    rw [none, List.append_nil]
    exact g
  · refine no (fun i h => ?_) (g.bind ((A.still at' ev).bind (.pure _)))
    obtain ⟨-, _, e, rfl, -, -, -, h⟩ := (key i).1 h
    cases hl.symm.trans e; exact ok h
end Gyre.Party.Many

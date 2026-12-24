import RobustTables.Proof.Run.GoodKeep
import RobustTools.Proof.TalliesUse

/-! # The run for `u`: a message and an entry keep the invariant, and break no promise of the tools -/
noncomputable section
namespace RobustTables.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
variable {U : Sets p.Party p.f} {val : Under → Under} {P P' : Pub Y C} {S : Priv Y C} {b : Name} {j : p.Party} {u : Y.Sight} {G : Y.Ground}

theorem Fit.crew (fit : Fit Y C U) (b : Name) : 2 * p.f + 1 ≤ #(X.crew b) := by
  obtain ⟨ε, h⟩ := fit.fine
  exact h.ok.holders.2.1 ▸ h.ok.crews b
theorem Fit.few (fit : Fit Y C U) : #C ≤ p.f := by
  obtain ⟨ε, h⟩ := fit.fine
  exact h.card ▸ card_le_card h.sub
theorem Fit.honest (fit : Fit Y C U) (b : Name) : (X.crew b \ C).Nonempty := by
  have := fit.crew b; have := fit.few; have := le_card_sdiff C (X.crew b)
  exact card_pos.1 (by omega)
theorem Fit.frame (fit : Fit Y C U) (x : Y.Pos) (h : j ∈ (u.frame b x).P) : 2 * p.f + #(u.frame b x).σ ≤ #(u.frame b x).P := by
  have := fit.crew b; have := (fit.ok.layout b).1
  rcases x with x | x | x <;> simp only [Sight.frame, RobustTools.Shape.σ, Sum.elim_inl, Sum.elim_inr, id, card_singleton] at h ⊢ <;>
    split_ifs at h ⊢ <;> first | omega | simp at h

/-- A message under the label of a view was sent on this view. -/
theorem Good.sent_on (g : Good U val P S) (hc : P.Clean) (hG : P.ground b = some G) (r : Reach P b u) {l y} (h : S.wl.sent u.label l = some y) :
    y.1 = u.frame b ∧ y.2.1 = (u.sending C U.1 (S.fill val b G) b l).t ∧ ∃ u' ph, P.runs l b = some (u', ph) ∧ Before u u' := by
  obtain ⟨b', u', G', h₁, h₂, h₃, -, -, h₆⟩ := g.sent _ l y h
  obtain ⟨rfl, rfl⟩ := h₂.unique hc r (congrArg Prod.snd h₃)
  rw [hG] at h₁; cases h₁
  exact h₆
/-- A party has not sent on the view that it takes now. -/
theorem Good.unsent (g : Good U val P S) (hc : P.Clean) (hG : P.ground b = some G) (r : Reach P b u) (t : Turns P j b u) : S.wl.sent u.label j = none := by
  by_contra n
  obtain ⟨y, h⟩ := Option.ne_none_iff_exists'.1 n
  obtain ⟨-, -, u', ph, h₁, h₂⟩ := g.sent_on hc hG r h
  have := (t.talking h₁).2.2; have := h₂.le
  omega
/-- It has made no entry on it. -/
theorem Good.unmade (g : Good U val P S) (hc : P.Clean) (hG : P.ground b = some G) (r : Reach P b u) (t : Turns P j b u) : S.tl.made u.last j = none := by
  by_contra n
  obtain ⟨y, h⟩ := Option.ne_none_iff_exists'.1 n
  obtain ⟨ph, n, k⟩ := (g.made_on hc hG r h).1
  exact n (t.talking k).1

theorem Good.say (g : Good U val P S) (fit : Fit Y C U) (hc : P.Clean) (hG : P.ground b = some G) (hj : j ∈ X.crew b \ C) (r : Reach P b u)
    (t : Turns P j b u) (len : u.said.length < Sight.rounds Y b) (fair : Fair u b) {q} (h : q ∈ (valued U val (.say G b j u) S).support)
    (hk : P'.known = P.known) (ho : P'.offers = P.offers) (hr : P'.runs = (P.put j b u .talking).runs) (hh : P'.ch = P.ch) (hp : P'.passes = P.passes)
    (hs : P'.cs = P.cs) : Good U val P' q.2 := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  have new := g.unsent hc hG r t
  refine g.turn hG hj r t len.le hk ho hr hh hp rfl (fun _ => ⟨len, fair, by simp [Sight.sending]⟩) (fun e => nomatch e) (fun _ _ => hs ▸ id)
    (fun k l n => ?_) (fun k l y e => ?_) (fun _ _ _ e => .inl e) (hs ▸ g.seats) (hs ▸ g.shut) (fun _ => hs ▸ .inl) ?_
  · by_cases e : k = u.label
    · subst e
      by_cases e' : l = j
      · subst e'; simp [Sight.sending]
      · simpa [Sight.sending, e'] using n
    · simpa [Sight.sending, e] using n
  · by_cases e₁ : k = u.label
    · subst e₁
      by_cases e' : l = j
      · subst e'
        simp only [Sight.sending, update_self] at e
        cases e
        exact .inr ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact .inl (by simpa [Sight.sending, e'] using e)
    · exact .inl (by simpa [Sight.sending, e₁] using e)
  · rintro ((f | f | f | ⟨l, y, e, f⟩ | ⟨x, e, f⟩) | f)
    · exact g.fair (.inl f)
    · exact (mem_sdiff.1 hj).2 f
    · exact f new
    · exact f (g.sent_on hc hG r e).1
    · exact (fit.frame x e).not_gt f
    · exact g.fair (.inr f)

/-- If all other honest preparers have an entry, a sum over the entries is a sum over them. -/
theorem Good.total (g : Good U val P S) (hc : P.Clean) (hG : P.ground b = some G) (r : Reach P b u) (new : S.tl.made u.last j = none)
    (all : S.tl.Others u.last (X.crew b) j) {A : Type} [AddCommMonoid A] (φ : (Y.tallying C).Own → A) :
    S.tl.total u.last (fun y => φ y.1) = ∑ l ∈ (X.crew b \ C).erase j, φ (u.entering C (S.fill val b G) b l U) := by
  unfold Tallying.Log.total
  rw [← sum_subset (subset_univ ((X.crew b \ C).erase j)) fun l _ n => ?_]
  · refine sum_congr rfl fun l hl => ?_
    obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 (all l (by simpa only [mem_erase, mem_sdiff] using hl))
    rw [e, Option.map_some, Option.getD_some, ← (g.made_on hc hG r e).2.2.2]
  · cases e : S.tl.made u.last l with
    | none => rfl
    | some y => exact absurd (mem_erase.2 ⟨fun k => by simp [k, new] at e, (g.made_on hc hG r e).2.1⟩) n

theorem Good.enter (g : Good U val P S) (fit : Fit Y C U) (tal : Tallied Y C U) (hc : P.Clean) (hG : P.ground b = some G) (hj : j ∈ X.crew b \ C)
    (r : Reach P b u) (t : Turns P j b u) (len : u.said.length = Sight.rounds Y b) (fair : Fair u b) {cs q}
    (h : q ∈ (valued U val (.enter G b j u cs) S).support) (salt : Salt)
    (hk : P'.known = P.known) (ho : P'.offers = P.offers) (hr : P'.runs = (P.put j b u .committed).runs) (hh : P'.ch = P.ch) (hp : P'.passes = P.passes)
    (hs : P'.cs = Committing.State.put { P.cs with tight := update P.cs.tight u.last q.1.2 } u.last j
      ⟨tallyFrame C b u, q.1.1, salt, none, False, False, False⟩) : Good U val P' q.2 := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  have new := g.unmade hc hG r t
  refine g.turn hG hj r t len.le hk ho hr hh hp rfl (fun e => nomatch e) (fun _ => ⟨len, fair, by simp [hs, Committing.State.put]⟩) (fun κ l n => ?_)
    (fun _ _ => id) (fun _ _ _ e => .inl e) (fun κ l y e => ?_) (fun κ l => ?_) (hs ▸ g.shut) (fun κ e => ?_) ?_
  · rw [hs]
    by_cases e : κ = u.last
    · subst e
      by_cases e' : l = j
      · subst e'; simp [Committing.State.put]
      · simpa [Committing.State.put, e'] using n
    · simpa [Committing.State.put, e] using n
  · exact ((RobustTools.Proof.Entries.note_made new _).1 e).imp_right fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, rfl, by rw [h₃], by rw [h₃]⟩
  · rw [hs]
    by_cases e : κ = u.last
    · subst e
      by_cases e' : l = j
      · subst e'; simp [Committing.State.put]
      · simpa [Committing.State.put, e'] using g.seats _ l
    · simpa [Committing.State.put, e] using g.seats κ l
  · rw [hs] at e
    by_cases k : κ = u.last
    · subst k
      simp only [Committing.State.put, update_self] at e
      refine .inr ⟨rfl, funext fun i => ?_⟩
      have z := congrFun ((RobustTools.Proof.Tallies.tight_iff (g.shut.1 _)).1 e.2 () (mem_univ _)) i
      rw [RobustTools.Proof.Entries.tested, Pi.add_apply, RobustTools.Proof.Entries.total_apply, g.total hc hG r new e.1 fun d => d.e () i] at z
      exact ((tal fit (S.fill val b G) b u).1 i).symm.trans ((add_sum_erase _ _ hj).symm.trans z)
    · exact .inl (by simpa [Committing.State.put, k] using e)
  · rintro (f | f | f | f | f | ⟨l, y, e, f⟩ | ⟨-, -, κ, c, l, y, e, f, -, all⟩)
    · exact g.fair (.inl f)
    · exact g.fair (.inr f)
    · exact f (by simpa only [mem_sdiff, tallyFrame] using hj)
    · exact (fit.crew b).not_gt f
    · exact f new
    · exact f (g.made_on hc hG r e).2.2.1
    · obtain ⟨b', u', G', ph, h₁, h₂, h₃, rfl, -, -, h₇, -⟩ := g.made κ l y e
      have r' := (g.runs _ _ _ _ h₂).2.2.1
      rw [h₇] at f all
      obtain rfl := r'.batch hc r f
      have : S.tl.made u'.last j ≠ none := by
        by_cases k : j = l
        · simp [k, e]
        · exact all j (by simpa only [mem_erase, mem_sdiff, tallyFrame] using And.intro k hj)
      obtain ⟨y', e'⟩ := Option.ne_none_iff_exists'.1 this
      obtain ⟨ph', n, k⟩ := (g.made_on hc h₁ r' e').1
      exact n (t.talking k).1

end RobustTables.Run

import SeedEngine.Proof.Game.MidPlain
/-! What holds when a live run tests Verdict on a complete view. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

/-- A live run on a complete view, with its record and track. -/
structure Ripe (X : G.Profile) (M : G.Program → G.Matching) (m : Mid G) (Γ : Ghost G) (i : G.H) (n : ℕ) (h : Past G)
    (B : G.Record) (T : G.Track) : Prop where
  inv : Inv X M m Γ none
  hist : Γ.hist i n = some h
  live : m.1.runs i n = .live (copy h.L)
  full : Complete m i h
  record : m.2.1.F.records h.rid = some B
  track : m.1.tracks h.rid = some T

theorem Inv.runOk (hs : Inv X M m Γ pend) (hh : Γ.hist i n = some h) (hB : m.2.1.F.records h.rid = some B)
    (hT : m.1.tracks h.rid = some T) : RunOk X m pend i n h B T := by
  obtain ⟨B', T', hB', hT', k⟩ := hs.run i n h hh
  rw [hB, Option.some.injEq] at hB'; rw [hT, Option.some.injEq] at hT'
  subst hB' hT'; exact k

theorem Inv.nameOk (hs : Inv X M m Γ pend) {rid : G.Dg} (hB : m.2.1.F.records rid = some B) (hT : m.1.tracks rid = some T) :
    NameOk X M m Γ rid B T := by
  obtain ⟨T', hT', k⟩ := hs.name rid B hB
  rw [hT, Option.some.injEq] at hT'; subst hT'; exact k

theorem upto_own_len (v : G.View) : v.upto v.len = v := by simp [View.upto, View.len]

theorem upto_of_le {v : G.View} {r : ℕ} (hr : v.len ≤ r) : v.upto r = v := by
  simp only [View.upto, View.len] at *; rw [List.take_of_length_le hr]

theorem step_upto_gt (v : G.View) {r k : ℕ} (hk : r < k) : (v.upto r).seen.step k = ⟨0, 0, 0, 0⟩ := by
  unfold Seen.step
  rw [if_neg (by omega), List.getElem?_eq_none (by simp [View.seen, View.upto]; omega)]
  rfl

/-- The replies of a first part of a view. -/
theorem pub_upto {P : G.Program} (v : G.View) (r : ℕ) :
    P.pub (P.replies (v.upto r).seen) = P.pub (P.before (r + 1) (P.replies v.seen)) := by
  funext p
  have key : P.when (.prog p) = P.round p → P.replies (v.upto r).seen p = P.before (r + 1) (P.replies v.seen) p := fun e => by
    unfold Program.before
    split_ifs with hp
    · exact (Agree.upto v r).replies_at (by omega)
    · unfold Program.replies Program.reply
      rw [e, step_upto_gt v (by omega)]; rfl
  unfold Program.pub
  split <;> first | rfl | exact key (by simp only [Program.when, *])

theorem reply_idle {P : G.Program} (v : G.Seen) {y : G.Spot} (hy : P.when y = 0) : P.reply v y = 0 := by
  unfold Program.reply Seen.step; rw [hy, if_pos rfl]; rfl

/-- A run on values that names the replies `e` and finds them true is `e`. -/
theorem run_true {P : G.Program} {W : G.Hand} {x : G.H → G.Priv} {named e : G.Replies} {d : ℕ}
    (h0 : ∀ p, P.round p = 0 → e p = 0) (hf : ∀ p, P.Formed p → e p = P.truth W x e p)
    (hn : ∀ p, P.round p ≤ d → named p = e p) : ∀ r ≤ d, P.run W x named r = P.before (r + 1) e := by
  intro r hr
  induction r with
  | zero =>
    funext p; unfold Program.before Program.run
    split_ifs with hp
    · exact (h0 p (by omega)).symm
    · rfl
  | succ r ih =>
    funext p
    have ih := ih (by omega)
    unfold Program.run
    rw [ih]
    by_cases hp : P.round p = r + 1
    · rw [if_pos hp]
      have : P.before (r + 1 + 1) e p = e p := if_pos (by omega)
      rw [this]
      split_ifs with hF
      · rw [hf p hF]
        exact truth_before (by rw [hp, before_before le_rfl]) W x
      · exact hn p (by omega)
    · rw [if_neg hp]
      unfold Program.before
      by_cases h1 : P.round p < r + 1
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]

namespace Ripe
variable (k : Ripe X M m Γ i n h B T)
include k

theorem run : RunOk X m none i n h B T := k.inv.runOk k.hist k.record k.track
theorem name : NameOk X M m Γ h.rid B T := k.inv.nameOk k.record k.track
theorem req : B.req = h.L.req := k.run.record.2.1
theorem tidy : Tidy X m.2.2.tab := k.inv.base.fit.tidy k.inv.base.good

theorem good (hX : X.Ok M) : h.P.Good (M h.P) X := by
  have := k.inv.good hX k.record
  rwa [k.req] at this

theorem sent : h.sent = h.P.last + 1 := by
  have a := k.run.count
  have b := k.run.state
  rw [k.live] at b
  simp only [reduceCtorEq, if_false, or_false] at a b
  have := k.full.1
  omega

/-- Each honest preparer holds the view and has sent Verdict. -/
theorem holds (hX : X.Ok M) (hj : j ∈ h.P.preparers) (hj' : j ∉ G.corrupt) :
    ∃ n' h', Γ.hist j n' = some h' ∧ h'.v = h.v ∧ h'.L.req = h.L.req ∧ h'.sent = h.P.last + 1 := by
  by_cases e : j = i
  · subst e; exact ⟨n, h, k.hist, rfl, rfl, k.sent⟩
  · obtain ⟨n', h', a, -, b, c⟩ := (k.inv.told h.v.now j).1 (k.full.2 j (by simp [e, hj, hj']))
    obtain ⟨-, d, r, u⟩ := k.inv.same_label hX a k.hist le_rfl le_rfl (by rw [upto_own_len, upto_own_len, c])
    rw [upto_own_len, upto_own_len] at u
    refine ⟨n', h', a, u, d, ?_⟩
    rw [b]; exact congrArg (·.prog.last + 1) d

/-- Any run of an honest preparer on this name is such a run. -/
theorem holds' (hX : X.Ok M) (hh : Γ.hist j n' = some h') (e : h'.rid = h.rid) (hj : j ∈ h.P.preparers) :
    h'.v = h.v ∧ h'.L.req = h.L.req ∧ h'.sent = h.P.last + 1 := by
  obtain ⟨B', T', -, -, r⟩ := k.inv.run j n' h' hh
  obtain ⟨n'', h'', a, b, c, d⟩ := k.holds hX hj r.honest.1
  obtain ⟨-, rfl⟩ := k.inv.same_run hX hh a (e.trans (congrArg View.rid b).symm)
  exact ⟨b, c, d⟩

omit k in
theorem some_honest (ok : G.Ok) {S : Finset G.H} (hS : G.f + 1 ≤ #S) : ∃ l ∈ S, l ∉ G.corrupt := by
  by_contra hn
  push Not at hn
  have := card_le_card (fun l hl => ok.within (hn l hl) : S ⊆ G.plus.1)
  rw [G.plus.2] at this; omega

theorem main (ok : G.Ok) (hX : X.Ok M) (hd : ¬ T.doomed) : T.main = h.v := by
  have sh := (k.good hX).shape
  obtain ⟨l, hl, hl'⟩ := some_honest ok (S := h.P.preparers) (by have := sh.preparers.2; omega)
  obtain ⟨n', h', a, b, c, -⟩ := k.holds hX hl hl'
  have e : h'.rid = h.rid := congrArg View.rid b
  have r := k.inv.runOk a (e ▸ k.record) (e ▸ k.track)
  obtain ⟨u, w⟩ := (r.main (by show l ∈ h'.L.req.prog.preparers; rw [c]; exact hl)).2 hd
  rw [b] at u w
  have le : T.main.len ≤ h.v.len := by
    rcases k.name.main with z | ⟨j, n'', h'', a', e', p, -, q⟩
    · rw [z]; exact Nat.zero_le _
    · have r' := k.inv.runOk a' (e' ▸ k.record) (e' ▸ k.track)
      have q' : h''.L.req = h.L.req := r'.record.2.1.symm.trans k.req
      have := r'.leads.len_le
      rw [k.full.1]
      exact q.trans (this.trans (le_of_eq (congrArg (·.prog.last) q')))
  rw [u, upto_of_le le]

/-- The digest of the view belongs to this name only. -/
theorem own_digest {rid : G.Dg} {B' : G.Record} {ys} (hB : m.2.1.F.records rid = some B') (hf : B'.first = some (h.v.now, ys)) :
    rid = h.rid := by
  obtain ⟨T', hT, r⟩ := k.inv.name rid B' hB
  obtain ⟨v, -, a, -, b, -⟩ := r.first _ _ hf
  exact (Leads.unique k.tidy r.carries.parse k.run.name.1 r.carries.name k.run.name.2.1 a k.run.leads b).2.2.1

/-- An earlier pass on this name had this view. -/
theorem same_view {v : G.View} (a : Leads X m.2.2.tab B.req.prog h.rid v) (b : v.now = h.v.now) : v = h.v :=
  (Leads.unique k.tidy k.name.carries.parse k.run.name.1 k.name.carries.name k.run.name.2.1 a k.run.leads b).2.2.2

end Ripe

end SeedEngine.Proof.Game

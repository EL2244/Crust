import Gyre.Party.Bridge.Proof.DeliverRunTools
import Gyre.Party.Bridge.Proof.DeliverClaimsMoves
/-! # The echo of a view and the approved message, to a member that runs its program -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest Primitives Seeds Service Book Proofs)
open Gyre.Keyed.Typed (In Node Code Record Sent drive Calm place opens tagsOn valid)
variable {p : Setup} {κ : Fixed} {gt : (x : In p (prims κ)) → x.Out} {gp : Table} {z : Seeds p.N (prims κ)}
  {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {sign : Seed → Seed32} {w : World p κ} {n : ℕ} {t : TProc p κ} {B : TBatch p κ}
variable {v : Drawn.Vault p} {c : Committee} {c₀ : Record p (prims κ)} {x : Member} {wl : Drawn.Wallet p}
  {D : Finset (Party p)} {r : Run} {y : Shade p} {u : Pub p} {l₀ : List (Party p × Bytes)} {id : Identity}
theorem front_echo {c : Plan Fq} : c.front.1 = 2 ↔ ∃ k, c = .echo k := by cases c <;> simp [Plan.front]
theorem front_ask {c : Plan Fq} : c.front.1 = 6 ↔ ∃ k, c = .ask k := by cases c <;> simp [Plan.front]
theorem kept_at {c : Plan Fq} {k : ℕ} (h7 : k ≠ 7) (h8 : k ≠ 8) : (kept c).front.1 = k ↔ c.front.1 = k := by
  unfold kept; split
  · next e => rw [e]; exact ⟨fun h => (h8 h.symm).elim, fun h => (h7 h.symm).elim⟩
  · rfl
namespace Runner
variable (A : Runner gt gp z H E sign w n t B v c c₀ x wl D r y u l₀)
include A
theorem echoed (N : Neat p) (hE : Enters) (hp : p.Ok) (hc : CodedFor wd p) (hs : Sizes κ) (own : Owns z id t) (b : Bytes) :
    Follows gt gp z H E Ends sign v c c₀ l₀ n x wl w t (x.run (ora κ gt gp c v x wl sign) E Ends (some id) r 5 b)
      (runT κ wd H E Ends y x.last u 5 b) := by
  have hN : p.N < 256 := by have := hp.1; omega
  have off (h1 : r.plan.front.1 ≠ 2) (h2 : (skeleton H E y u).1.front.1 ≠ 2) : Follows gt gp z H E Ends sign v c c₀ l₀ n x wl w t
      (x.run (ora κ gt gp c v x wl sign) E Ends (some id) r 5 b) (runT κ wd H E Ends y x.last u 5 b) := by
    have e1 : x.run (ora κ gt gp c v x wl sign) E Ends (some id) r 5 b = .error .outOfTurn := by
      unfold Member.run; revert h1; cases r.plan <;> simp [Plan.front] <;> rfl
    have e2 : runT κ wd H E Ends y x.last u 5 b = pure (.error .outOfTurn) := by
      unfold runT; revert h2; rcases skeleton H E y u with ⟨S, _⟩; cases S <;> simp [Plan.front] <;> rfl
    rw [e1, e2]; exact .refuse A.toHere (.pure _) (.inl rfl)
  rcases A.node with ⟨h1, -, h2⟩ | ⟨rest, V, at', keys, ev, pl, plan, lock, shown, fr, -, said, -⟩
  · exact off (by rw [h1]; decide) (by rw [h2]; decide)
  by_cases e : r.plan.front.1 = 2
  swap; · exact off e fun k => e (plan ▸ (kept_at (by decide) (by decide)).2 (fr ▸ k))
  have e' := (kept_at (by decide) (by decide)).1 (plan ▸ e)
  obtain ⟨k, hk⟩ := front_echo.1 e'
  obtain ⟨k', hk'⟩ := front_echo.1 (fr.trans e')
  have pk : r.plan = .echo k := by rw [plan, hk]; rfl
  have st := A.dealt.statement (gp := gp) (c := c) (v := v) (sign := sign) (r := r) hN (kind := Member.echoKind r)
    (by unfold Member.echoKind; split <;> decide) (V := V) (fun _ => at'.view) 0
  rw [digestBytes_zero, if_neg (by unfold Member.echoKind; split <;> decide)] at st
  have q := quorum_iff (bk := w.b) hN A.ground A.base A.dealt A.live.members.1 A.live.members.2.1 st b
  have e1 : x.run (ora κ gt gp c v x wl sign) E Ends (some id) r 5 b = if x.Quorum (ora κ gt gp c v x wl sign) r (Member.echoKind r) b then
      pure (x.enter (ora κ gt gp c v x wl sign) E Ends (some id) ⟨[], []⟩ { r with view := (ora κ gt gp c v x wl sign).view r.view 5 [] } k)
      else .error .tooFew := by unfold Member.run; simp only [pk, reduceCtorEq, and_false, if_false]; rfl
  have e2 : runT κ wd H E Ends y x.last u 5 b = match proofsOf r.members b 0 with
      | some l => moveT κ (.pass n (proofsIn κ l)) >>= fun _ => (do let (r', _) ← refresh κ y u; pure (decide (u.events.length < r'.events.length))) >>=
          fun m => if m then pure <$> enterT κ wd H E Ends y x.last ⟨[], []⟩ 64 u else pure soft
      | none => pure soft := by
    unfold runT; revert hk'; rcases skeleton H E y u with ⟨S, _⟩; rintro rfl; rw [← A.pub.2.2.2.1, ← A.shaded.who.1]; rfl
  rw [e1, e2, q]
  cases hl : proofsOf r.members b 0 with
  | none => rw [if_neg (by simp)]; exact .refuse A.toHere (.pure _) (.inl rfl)
  | some l =>
    have g := gives_pass (gt := gt) (gp := gp) (z := z) (sign := sign) (A.going at') (τ := proofsIn κ l) (hk ▸ pl) rfl
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
    split
    · next enough =>
      rw [if_pos ⟨said e, enough⟩] at g
      refine A.took N hE hp hc hs own at' keys ⟨pk.trans hk.symm, lock, shown⟩ (by rw [pk]; simp) (e := .echoed) rfl (by simp) (by rw [pk]; rfl)
        (a := x.approved) A.base.approved (y₁ := y) (by rw [← A.shaded.same.2.1]) (b := []) (i := 0) (.inl rfl) fun o w' h => ?_
      have tk : taking (gt := gt) w n { t with approved := t.approved } B ⟨D, rest, V⟩ .echoed k = w.put n (after gt t ⟨D, rest, V⟩ .echoed) := by
        have : storing gt t.party B.sid (gt (.hash (.next V .echoed))) k = [] := by
          unfold storing; split
          · have := (neat_at (H := H) (E := E) (B := B) N A.base ⟨D, rest, V⟩ rest).2.2.1 .echoed (by simp only [advance, hk]; rfl)
            obtain ⟨_, e⟩ := this.1; cases e
          · rfl
        simp only [taking, this, List.append_nil]; rfl
      rw [← tk] at g
      exact g.bind ((A.moved ev).bind (by rw [if_pos rfl]; exact h.map _))
    · next few =>
      rw [if_neg fun a => few a.2] at g
      exact .refuse A.toHere (g.bind ((A.still at' ev).bind (.pure _))) (.inl rfl)
theorem asked (N : Neat p) (hE : Enters) (hp : p.Ok) (hc : CodedFor wd p) (hs : Sizes κ) (own : Owns z id t) {b : Bytes} (hb : b.length < 2 ^ 62) :
    Follows gt gp z H E Ends sign v c c₀ l₀ n x wl w t (x.run (ora κ gt gp c v x wl sign) E Ends (some id) r 7 b)
      (runT κ wd H E Ends y x.last u 7 b) := by
  have hN : p.N < 256 := by have := hp.1; omega
  have lk := A.pub.2.2.2.2.1
  have off (h : r.locked = false ∨ r.plan.front.1 ≠ 6 ∧ (skeleton H E y u).1.front.1 ≠ 6) : Follows gt gp z H E Ends sign v c c₀ l₀ n x wl w t
      (x.run (ora κ gt gp c v x wl sign) E Ends (some id) r 7 b) (runT κ wd H E Ends y x.last u 7 b) := by
    have e1 : x.run (ora κ gt gp c v x wl sign) E Ends (some id) r 7 b = .error .outOfTurn := by
      unfold Member.run; revert h; cases r.locked <;> cases r.plan <;> simp [Plan.front] <;> intros <;> rfl
    have e2 : runT κ wd H E Ends y x.last u 7 b = pure (.error .outOfTurn) := by
      unfold runT; rw [lk]; revert h; rcases skeleton H E y u with ⟨S, _⟩; cases r.locked <;> cases S <;> simp [Plan.front] <;> intros <;> rfl
    rw [e1, e2]; exact .refuse A.toHere (.pure _) (.inl rfl)
  rcases A.node with ⟨-, h1, -⟩ | ⟨rest, V, at', keys, ev, pl, plan, lock, shown, fr, -, -, -⟩
  · exact off (.inl h1)
  cases hl : r.locked with
  | false => exact off (.inl hl)
  | true =>
  by_cases e : r.plan.front.1 = 6
  swap; · exact off (.inr ⟨e, fun k => e (plan ▸ (kept_at (by decide) (by decide)).2 (fr ▸ k))⟩)
  have e' := (kept_at (by decide) (by decide)).1 (plan ▸ e)
  obtain ⟨k, hk⟩ := front_ask.1 e'
  obtain ⟨k', hk'⟩ := front_ask.1 (fr.trans e')
  have pk : r.plan = .ask k := by rw [plan, hk]; rfl
  have e1 : x.run (ora κ gt gp c v x wl sign) E Ends (some id) r 7 b = if x.approved = some ((seen κ gt gp).digest 20 b) then
      pure (({ x with approved := none } : Member).enter (ora κ gt gp c v x wl sign) E Ends (some id) ⟨[], []⟩
        { r with view := (ora κ gt gp c v x wl sign).view r.view 7 b } (k b)) else .error .notApproved := by
    unfold Member.run; simp only [pk, hl, reduceCtorEq, and_false, if_false]; rw [← hl, ← pk]; rfl
  have e2 : runT κ wd H E Ends y x.last u 7 b = dig κ wd 20 b >>= fun d => if x.approved ≠ some d then pure soft else
      moveT κ (.message n b none) >>= fun _ => pure <$> enterT κ wd H E Ends { y with approved := none } x.last ⟨[], []⟩ 64 u := by
    unfold runT; revert hk'; rcases skeleton H E y u with ⟨S, _⟩; rintro rfl; rw [lk, hl, ← A.shaded.same.2.1, ← A.shaded.who.1]; rfl
  rw [e1, e2]
  split
  · next ok =>
    have g := gives_message (gt := gt) (gp := gp) (z := z) (sign := sign) (A.going at') (m := b) (σ := none) A.record.2 (hk ▸ pl)
    rw [if_pos (allowed_caller hN A.base (by omega) ok)] at g
    refine A.took N hE hp hc hs own at' keys ⟨pk.trans hk.symm, lock, shown⟩ (by rw [pk]; simp) (e := .message b) rfl (by omega) (by rw [pk]; rfl)
      (a := none) (a' := none) (fun _ h => by cases h) rfl (b := []) (i := 0) (.inl rfl) fun o w' h => ?_
    have tk : taking (gt := gt) w n { t with approved := none } B ⟨D, rest, V⟩ (.message b) (k b) =
        w.put n (after gt { t with approved := none } ⟨D, rest, V⟩ (.message b)) := by
      have : storing gt t.party B.sid (gt (.hash (.next V (.message b)))) (k b) = [] := by
        unfold storing; split
        · next e =>
          have := (neat_at (H := H) (E := E) (B := B) N A.base ⟨D, rest, V⟩ rest).2.2.1 (.message b) (by simp only [advance, hk, Plan.pre, e]; rfl)
          obtain ⟨_, e⟩ := this.1; cases e
        · rfl
      simp only [taking, this, List.append_nil]; rfl
    refine (Gives.dig 20 b).bind ?_
    rw [if_neg (not_not.2 ok)]
    exact (tk ▸ g).bind (h.map _)
  · next no => exact .refuse A.toHere ((Gives.dig 20 b).bind (by rw [if_pos no]; exact .pure _)) (.inr ⟨rfl, rfl⟩)
end Runner
theorem runs_five (F : Facts) (hE : Enters) : Handles 5 fun φ => ∃ r, φ = .running r ∧ r.vote = .none :=
  fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b hp hc hs A own ⟨_, e, hv⟩ _ =>
    let ⟨_, _, _, R⟩ := A.runner e hv; R.handle (R.echoed (F.neat p) hE hp hc hs own b)
theorem runs_seven (F : Facts) (hE : Enters) : Handles 7 fun φ => ∃ r, φ = .running r ∧ r.vote = .none :=
  fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hc hs A own ⟨_, e, hv⟩ hb =>
    let ⟨_, _, _, R⟩ := A.runner e hv; R.handle (R.asked (F.neat p) hE hp hc hs own hb)
end Gyre.Party.Bridge

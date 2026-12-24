import Gyre.Party.Many.Proof.DeliverRunTools
import Gyre.Party.Many.Proof.DeliverClaimsMoves
/-! # The echo of a view and the approved message, to a member that runs its program -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest)
open Gyre.Keyed.Typed (opens)
open Gyre.Records (Book)
open Gyre.Records.Typed (In Held Sent drive tagsOn valid numbers everyone)
open Gyre.Party.Bridge (Seed32 bitsOf bytesOf keyOf digestOf digestBytes kept Sizes events length_digestBytes front_echo front_ask kept_at Unvoted)
open Gyre.Party.Drawn (Wallet)
set_option linter.unusedSectionVars false
variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} {α β : Type} {gt : (x : In p (primitives p κ K)) → x.Out} {gp : Table} {z : Ring p (primitives p κ K)}
  {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {sign : Seed → Seed32} {w : World p κ K} {n : ℕ} {t : TProc p κ K} {B : TBatch p κ K}
  {v : Locks p K} {c : Committee} {sl : ℕ} {x : Member} {wl : Wallet p}
  {D : Finset (Party p)} {r : Run} {y : Shade p} {u : Pub p} {l₀ : List (Party p × Bytes)} {id : Identity}
namespace Runner
variable (A : Runner gt gp z H E sign w n t B v c sl x wl D r y u l₀)
include A
theorem echoed (hE : Enters) (hc : Coded wd p) (hs : Sizes κ) (own : Owns z id t) (b : Bytes) :
    Follows gt gp z H E Ends sign v c sl l₀ n x wl w t (x.run (ora κ gt gp v c sl wl sign) E Ends (some id) r 5 b)
      (runT κ K wd H E Ends y x.last u 5 b) := by
  have off (h1 : r.plan.front.1 ≠ 2) (h2 : (skeleton H E y u).1.front.1 ≠ 2) : Follows gt gp z H E Ends sign v c sl l₀ n x wl w t
      (x.run (ora κ gt gp v c sl wl sign) E Ends (some id) r 5 b) (runT κ K wd H E Ends y x.last u 5 b) := by
    have e1 : x.run (ora κ gt gp v c sl wl sign) E Ends (some id) r 5 b = .error .outOfTurn := by
      unfold Member.run; revert h1; cases r.plan <;> simp [Plan.front] <;> rfl
    have e2 : runT κ K wd H E Ends y x.last u 5 b = pure (.error .outOfTurn) := by
      unfold runT; revert h2; rcases skeleton H E y u with ⟨S, _⟩; cases S <;> simp [Plan.front] <;> rfl
    rw [e1, e2]; exact .refuse A.toHere (.pure _) (.inl rfl)
  rcases A.node with ⟨h1, h2⟩ | ⟨rest, V, at', keys, ev, pl, plan, lock, shown, fr, -, said, -⟩
  · exact off (by rw [h1]; decide) (by rw [h2]; decide)
  by_cases e : r.plan.front.1 = 2
  swap; · exact off e fun k => e (plan ▸ (kept_at (by decide) (by decide)).2 (fr ▸ k))
  have e' := (kept_at (by decide) (by decide)).1 (plan ▸ e)
  obtain ⟨k, hk⟩ := front_echo.1 e'
  obtain ⟨k', hk'⟩ := front_echo.1 (fr.trans e')
  have pk : r.plan = .echo k := by rw [plan, hk]; rfl
  have st := A.dealt.statement (gp := gp) (c := c) (v := v) (a := sl) (sign := sign) (r := r) (kind := Member.echoKind r)
    (by unfold Member.echoKind; split <;> decide) (V := V) (fun _ => at'.view) 0
  rw [digestBytes_zero, if_neg (by unfold Member.echoKind; split <;> decide)] at st
  have q := quorum_iff (bk := w.b) A.ground.root A.base A.dealt A.live.toHolds st b
  have e1 : x.run (ora κ gt gp v c sl wl sign) E Ends (some id) r 5 b = if x.Quorum (ora κ gt gp v c sl wl sign) r (Member.echoKind r) b then
      pure (x.enter (ora κ gt gp v c sl wl sign) E Ends (some id) ⟨[], []⟩ { r with view := (ora κ gt gp v c sl wl sign).view r.view 5 [] } k)
      else .error .tooFew := by unfold Member.run; simp only [pk, reduceCtorEq, and_false, if_false]; rfl
  have e2 : runT κ K wd H E Ends y x.last u 5 b = match proofsOf r.members b 0 with
      | some l => moveT κ K (.pass n (proofsIn κ K t.com l)) >>= fun _ => (do let (r', _) ← refresh κ K y u; pure (decide (u.events.length < r'.events.length))) >>=
          fun m => if m then pure <$> enterT κ K wd H E Ends y x.last ⟨[], []⟩ 64 u else pure soft
      | none => pure soft := by
    unfold runT; revert hk'; rcases skeleton H E y u with ⟨S, _⟩; rintro rfl; rw [← A.pub.2.2.2.1, ← A.shaded.who.1, ← A.shaded.who.2.2.2.2.2.2.1]; rfl
  rw [e1, e2, q]
  cases hl : proofsOf r.members b 0 with
  | none => rw [if_neg (by simp)]; exact .refuse A.toHere (.pure _) (.inl rfl)
  | some l =>
    obtain ⟨_, pl⟩ := (hk ▸ pl : Placed H E t (.echo k) r.locked).echo
    have g := gives_pass (gt := gt) (gp := gp) (z := z) (sign := sign) (A.going at') (τ := proofsIn κ K t.com l) pl rfl
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
    split
    · next enough =>
      rw [if_pos ⟨said e, enough⟩] at g
      refine A.took hE hc hs own at' keys ⟨pk.trans hk.symm, lock, shown⟩ (by rw [pk]; simp) (e := .echoed) rfl (by simp) (by rw [pk]; rfl)
        (a := x.approved) A.base.approved (y₁ := y) (by rw [← A.shaded.same.2.1]) (b := []) (i := 0) (.inl rfl) fun o w' h => ?_
      have tk : taking (gt := gt) w n { t with approved := t.approved } B ⟨D, rest, V⟩ .echoed k = w.put n (after gt t ⟨D, rest, V⟩ .echoed) := by
        have : storing gt t B.sid (gt (.hash (.next V .echoed))) k = [] := by
          unfold storing; split
          · have := (neat_at (H := H) (E := E) (B := B) A.base ⟨D, rest, V⟩ rest).2.2.1 .echoed (by simp only [advance, hk]; rfl)
            obtain ⟨_, e⟩ := this.1; cases e
          · rfl
        simp only [taking, this, List.append_nil]; rfl
      rw [← tk] at g
      exact g.bind ((A.moved ev).bind (by rw [if_pos rfl]; exact h.map _))
    · next few =>
      rw [if_neg fun a => few a.2] at g
      exact .refuse A.toHere (g.bind ((A.still at' ev).bind (.pure _))) (.inl rfl)
theorem asked (hE : Enters) (hc : Coded wd p) (hs : Sizes κ) (own : Owns z id t) {b : Bytes} (hb : b.length < 2 ^ 62) :
    Follows gt gp z H E Ends sign v c sl l₀ n x wl w t (x.run (ora κ gt gp v c sl wl sign) E Ends (some id) r 7 b)
      (runT κ K wd H E Ends y x.last u 7 b) := by
  have lk := A.pub.2.2.2.2.1
  have off (h : r.locked = false ∨ r.plan.front.1 ≠ 6 ∧ (skeleton H E y u).1.front.1 ≠ 6) : Follows gt gp z H E Ends sign v c sl l₀ n x wl w t
      (x.run (ora κ gt gp v c sl wl sign) E Ends (some id) r 7 b) (runT κ K wd H E Ends y x.last u 7 b) := by
    have e1 : x.run (ora κ gt gp v c sl wl sign) E Ends (some id) r 7 b = .error .outOfTurn := by
      unfold Member.run; revert h; cases r.locked <;> cases r.plan <;> simp [Plan.front] <;> intros <;> rfl
    have e2 : runT κ K wd H E Ends y x.last u 7 b = pure (.error .outOfTurn) := by
      unfold runT; rw [lk]; revert h; rcases skeleton H E y u with ⟨S, _⟩; cases r.locked <;> cases S <;> simp [Plan.front] <;> intros <;> rfl
    rw [e1, e2]; exact .refuse A.toHere (.pure _) (.inl rfl)
  rcases A.node with ⟨h1, h2⟩ | ⟨rest, V, at', keys, ev, pl, plan, lock, shown, fr, -, -, -⟩
  · exact off (.inr ⟨by rw [h1]; decide, by rw [h2]; decide⟩)
  cases hl : r.locked with
  | false => exact off (.inl hl)
  | true =>
  by_cases e : r.plan.front.1 = 6
  swap; · exact off (.inr ⟨e, fun k => e (plan ▸ (kept_at (by decide) (by decide)).2 (fr ▸ k))⟩)
  have e' := (kept_at (by decide) (by decide)).1 (plan ▸ e)
  obtain ⟨k, hk⟩ := front_ask.1 e'
  obtain ⟨k', hk'⟩ := front_ask.1 (fr.trans e')
  have pk : r.plan = .ask k := by rw [plan, hk]; rfl
  have e1 : x.run (ora κ gt gp v c sl wl sign) E Ends (some id) r 7 b = if x.approved = some ((seen κ gt gp).digest 20 b) then
      pure (({ x with approved := none } : Member).enter (ora κ gt gp v c sl wl sign) E Ends (some id) ⟨[], []⟩
        { r with view := (ora κ gt gp v c sl wl sign).view r.view 7 b } (k b)) else .error .notApproved := by
    unfold Member.run; simp only [pk, hl, reduceCtorEq, and_false, if_false]; rw [← hl, ← pk]; rfl
  have e2 : runT κ K wd H E Ends y x.last u 7 b = dig κ K wd 20 b >>= fun d => if x.approved ≠ some d then pure soft else
      moveT κ K (.message n b none) >>= fun _ => pure <$> enterT κ K wd H E Ends { y with approved := none } x.last ⟨[], []⟩ 64 u := by
    unfold runT; revert hk'; rcases skeleton H E y u with ⟨S, _⟩; rintro rfl; rw [lk, hl, ← A.shaded.same.2.1, ← A.shaded.who.1]; rfl
  rw [e1, e2]
  split
  · next ok =>
    obtain ⟨_, pl⟩ := (hk ▸ pl : Placed H E t (.ask k) r.locked).ask
    have g := gives_message (gt := gt) (gp := gp) (z := z) (sign := sign) (A.going at') (m := b) (σ := none) pl
    rw [if_pos (allowed_caller A.base (by omega) ok)] at g
    refine A.took hE hc hs own at' keys ⟨pk.trans hk.symm, lock, shown⟩ (by rw [pk]; simp) (e := .message b) rfl (by omega) (by rw [pk]; rfl)
      (a := none) (a' := none) (fun _ h => by cases h) rfl (b := []) (i := 0) (.inl rfl) fun o w' h => ?_
    have tk : taking (gt := gt) w n { t with approved := none } B ⟨D, rest, V⟩ (.message b) (k b) =
        w.put n (after gt { t with approved := none } ⟨D, rest, V⟩ (.message b)) := by
      have : storing gt { t with approved := none } B.sid (gt (.hash (.next V (.message b)))) (k b) = [] := by
        unfold storing; split
        · next e =>
          have := (neat_at (H := H) (E := E) (B := B) A.base ⟨D, rest, V⟩ rest).2.2.1 (.message b) (by simp only [advance, hk, Plan.pre, e]; rfl)
          obtain ⟨_, e⟩ := this.1; cases e
        · rfl
      simp only [taking, this, List.append_nil]; rfl
    refine (Gives.dig 20 b).bind ?_
    rw [if_neg (not_not.2 ok)]
    exact (tk ▸ g).bind (h.map _)
  · next no => exact .refuse A.toHere ((Gives.dig 20 b).bind (by rw [if_pos no]; exact .pure _)) (.inr ⟨rfl, rfl⟩)
end Runner
theorem runs_five (hE : Enters) : Handles 5 Unvoted :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b hc hs A own ⟨_, e, hv⟩ _ =>
    let ⟨_, _, _, R⟩ := A.runner e hv; R.handle (R.echoed hE hc hs own b)
theorem runs_seven (hE : Enters) : Handles 7 Unvoted :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc hs A own ⟨_, e, hv⟩ hb =>
    let ⟨_, _, _, R⟩ := A.runner e hv; R.handle (R.asked hE hc hs own hb)
end Gyre.Party.Many

import Refine.Freshet.Statement.Prepare.Public
import Refine.Freshet.Proof.Stored
import Refine.Freshet.Proof.Carry.Run
import Refine.Freshet.Proof.Carry.Signer
import Refine.Freshet.Proof.Bridge.Prepared
/-! # The game from Hello on is the same on the public calls -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Prepare Classical Function
open Refine.RangeKeys (Wide A32 A64 Gives)
open Refine.RangeKeys.Spec (Vals cut zeros points)
open freshet.prepare
open Refine.Freshet.Prepare.Laying (vouch_ok table_read keys_length)

variable [Lock]
/-- What a vouch leaves always loads, and names the party of the session. -/
theorem vouch_loads {O : Oracles} {g : Group} {x : Prepare.Opened} {req seed lasting : Bytes} {columns : List Bytes} {z : Prepare.Finished}
    (hs : g.s.Ok) (hx : x.Ok g) (hd : x.digest.length = 64) (e : x.vouch O g req columns seed lasting = .ok z) :
    ∃ h, load z.table z.holding = .ok h ∧ h.me = x.session.me := by
  obtain ⟨keys, rows, own, k, t, few, lo, r, eh⟩ := vouch_ok e
  obtain ⟨ses, -, plan, -, -, -, ris, bl, kl, nl, -, -, sized⟩ := hx
  have small : ∀ b ∈ x.base, b < 256 := fun b hb => by
    have := ris
    unfold Spec.Setting.Rising Refine.Nilas.Rising at this
    have h2 := hs.2
    have := this.2 b hb
    omega
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := table_read hs ses.2 hd (plan.2.2.2.2.2 ▸ keys_length k) bl small t
  have eo : cut z.holding 65 32 = own := by
    rw [eh, holdingHead, List.append_assoc, List.append_assoc]; exact cut_at _ _ _ (by simp [t4]) lo
  have len : rows.length = g.s.f + 1 := by
    split_ifs at r with c
    · unfold Opened.decodeRows at r
      simp only at r
      split_ifs at r with d
      all_goals first | cases r | skip
      all_goals (simp only [coefficients, toCoefficients, points, List.length_map, List.length_range, List.length_take]; omega)
    · cases r; rw [if_neg c] at sized; exact sized.1
  obtain ⟨-, -, h, ld, -⟩ := Prepare.records O g x req columns seed lasting z rows hs ses.1 ses.2 e (by rw [eo]; exact r) len hd
    plan.2.2.2.2.2 bl small kl nl
  refine ⟨h, ld, ?_⟩
  have few : x.session.me < 256 := by
    have := ses.1
    have h2 := hs.2
    simp only [Spec.Setting.parties, List.mem_range'_1] at this
    omega
  unfold load at ld
  split_ifs at ld
  cases ld
  rw [eh, holdingHead]
  simp [le, Nat.mod_eq_of_lt few]

/-- A process of the preparation bears the number i. -/
def Local.Bears (i : ℕ) : Local → Prop
  | .greeted x => x.me = i
  | .joined x => x.session.me = i
  | .dealt x => x.session.me = i
  | .checked x => x.session.me = i
  | .echoed x => x.session.me = i
  | .spared x => x.earlier.session.me = i
  | .planned x => x.earlier.earlier.session.me = i
  | .opened x => x.session.me = i
  | _ => True
omit [Lock] in
theorem next_bears {α : Type} {i : ℕ} {p : Local} {r : Except Spec.Abort α} {f} (hp : p.Bears i) (h : ∀ y, r = .ok y → (f y).1.Bears i) :
    (next p r f).1.Bears i := by
  cases r
  exacts [hp, h _ rfl]
theorem step_bears {O g sh me seed lasting} {x : Local} (h : x.Bears me) (c) : (step O g sh me seed lasting x c).1.Bears me := by
  unfold step
  split
  · refine next_bears trivial fun y e => ?_
    unfold hello at e
    split_ifs at e
    obtain ⟨_, -, e⟩ := Run.ok_of_bind e
    cases e; rfl
  · refine next_bears trivial fun y e => ?_
    unfold Greeted.join at e
    split_ifs at e
    cases e; exact h
  · exact next_bears trivial fun y e => (congrArg Session.me (Run.deal_session e)).trans h
  · exact next_bears h fun y e => (congrArg Session.me (Run.take_session e)).trans h
  · exact h
  · exact next_bears trivial fun y e => (congrArg Session.me (Run.echo_session e)).trans h
  · exact next_bears trivial fun y e => (congrArg (fun z : DealEchoed => z.session.me) (Run.spares_earlier e)).trans h
  · exact next_bears h fun y e => h
  · exact next_bears trivial fun y e => (congrArg (fun z : Spared => z.earlier.session.me) (Run.plan_earlier e)).trans h
  · exact next_bears trivial fun y e => (congrArg Session.me (Run.open_session e)).trans h
  · exact next_bears trivial fun y e => trivial
  · exact next_bears trivial fun y e => trivial
  · exact next_bears trivial fun y e => trivial
  · exact next_bears trivial fun y e => trivial
  · exact h

/-- On the states and requests of the game, the public calls give the same step. -/
theorem runPub_eq [X : Ext] {O : Oracles} {grp : shape.Group} {g : Group} (hon : On X O grp g) (sh : shape.Shape) (me : Usize)
    (seed : A64) (lasting : A32) {p : Proc} (hp : p.Good g) (hm : p.read.Bears me.val) {c : Ask} (hc : c.Fits) :
    runPub grp sh me seed lasting p c = run grp sh me seed lasting p c := by
  unfold runPub
  split
  · next x req columns =>
    obtain ⟨r, er, h⟩ := spec_imp_exists ((Prepare.vouches O g grp hon req).1 x columns seed lasting (fun _ => hp.2) hc)
    unfold run
    simp only [onward, er, bind_tc_ok]
    cases r with
    | Err e => rfl
    | Ok y =>
      obtain ⟨s, ld, named⟩ := vouch_loads hon.group.setting.ok hp.2.1 (by simp [Prepare.openedOf]) h.1
      obtain ⟨a | _, ea, g⟩ := spec_imp_exists (load_spec h.2 y.holding)
      swap
      · cases ld.symm.trans g
      have own : a.me = me := UScalar.eq_of_val_eq ((congrArg Holding.me (Except.ok.inj (g.1.symm.trans ld))).trans (named.trans hm))
      simp only [reloads.2.2 y.table me y hon.wide (reloads.1 X O hon.runs) (.inr ⟨h.2, a, ea⟩), ea, bind_tc_ok, forParty, if_pos own]
  · rfl

/-! The whole second game on the public calls. -/
section Lift
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
omit [Lock] in
theorem bind_congr' {P : α → Prop} (p : Prog Q R α) {f f' : α → Prog Q R β} (hp : Leaves P p) (h : ∀ a, P a → f a = f' a) : p.bind f = p.bind f' := by
  induction p with
  | ret a => exact h a hp
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (hp b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (hp b))
omit [Lock] in
theorem leaves_and {P P' : α → Prop} (p : Prog Q R α) (h : Leaves P p) (h' : Leaves P' p) : Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun b => ih b (h b) (h' b)
omit [Lock] in
theorem serve_congr {I : σ → Prop} {h h' : (x : Q) → σ → Prog Q' R' (R x × σ)} (e : ∀ x s, I s → h' x s = h x s)
    (hh : ∀ x s, I s → Leaves (fun r => I r.2) (h x s)) (p : Prog Q R α) (s : σ) (hs : I s) : p.serve h' s = p.serve h s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s hs)
  | ask x k ih =>
    show (h' x s).bind _ = (h x s).bind _
    rw [e x s hs]
    exact bind_congr' _ (hh x s hs) fun r hr => ih r.1 r.2 hr
end Lift
open Refine.Nilas.Code (value)
variable {Y : Setting} (T : Y.Table) (a : Rho × Mat) (k : Pairs Y)
/-- Each process bears the number of its party. -/
def Placed {Y : Setting} (H : Hall Y Proc) : Prop := (∀ κ l, (H.proc κ l).read.Bears (l.val + 1)) ∧ ∀ e ∈ H.pool, e.2.read.Bears (e.1.val + 1)
theorem enter_placed {H : Hall Y Proc} (h : Placed H) (κ l c) : (H.enter Proc.read .idle .gone κ l c).read.Bears (l.val + 1) := by
  cases c
  case hello => trivial
  case join n lives =>
    simp only [Hall.enter]
    split
    · cases e : H.pool[n]? with
      | none => trivial
      | some y =>
        simp only [Option.filter]
        split
        · next c => exact (of_decide_eq_true c : y.1 = l) ▸ h.2 y (List.mem_of_getElem? e)
        · trivial
    · trivial
  all_goals exact h.1 κ l
theorem leave_placed {H : Hall Y Proc} (h : Placed H) (κ l c) {p : Proc} (hp : p.read.Bears (l.val + 1)) :
    Placed (H.leave Proc.read .gone κ l p c) := by
  have put (κ' j) : (update H.proc κ (update (H.proc κ) l p) κ' j).read.Bears (j.val + 1) := by
    by_cases e : κ' = κ
    · subst e
      rw [update_self]
      by_cases e : j = l
      · rwa [e, update_self]
      · rw [update_of_ne e]; exact h.1 _ _
    · rw [update_of_ne e]; exact h.1 _ _
  cases c
  case hello => exact ⟨h.1, fun e he => (List.mem_append.1 he).elim (h.2 e) fun c => by rwa [List.mem_singleton.1 c]⟩
  case join n lives =>
    have pool : ∀ e ∈ H.pool.set n (l, .gone), e.2.read.Bears (e.1.val + 1) := fun e he =>
      (List.mem_or_eq_of_mem_set he).elim (h.2 e) fun c => by rw [c]; trivial
    simp only [Hall.leave]
    split
    · split
      exacts [⟨put, pool⟩, ⟨h.1, pool⟩]
    · exact h
  all_goals exact ⟨put, h.2⟩
open _root_.RangeKeys (leaves_any leaves_map) in
theorem host_placed (ok : Y.Ok) (x : Move Y) {s : State Y} (e : Safety.Enrolled a k s) (g : Safety.Sane a s) (h : Placed s.hall) :
    Leaves (fun u => Placed u.2.hall) (host T a k x s) := by
  cases x with
  | enrol keys =>
    show Placed _
    split
    · split <;> exact h
    · exact h
  | sign i m => rw [host]; split; exacts [leaves_map _ fun _ => h, h]
  | ask κ l c =>
    rw [host]; split
    · next grp hg =>
      split
      · exact h
      · next hc =>
        refine leaves_any _ fun R => ?_
        obtain ⟨p', r, e1, -, sh, seed, lasting, e3⟩ := Safety.called (T := T) ok e g hg κ l (not_not.1 (not_or.1 hc).2) R
        have hp : p'.read.Bears (l.val + 1) := by
          have := step_bears (O := oraclesFor (groupOf Y a grp) T a s κ l R (s.hall.enter Proc.read .idle .gone κ l c).read c)
            (g := groupOf Y a grp) (sh := sh) (seed := seed) (lasting := lasting) (enter_placed h κ l c) c
          rwa [e3] at this
        have z : (Frame.closed (groupOf Y a grp) T a s κ l c R (s.hall.enter Proc.read .idle .gone κ l c) p' r).2.hall =
            s.hall.leave Proc.read .gone κ l p' c := by
          unfold Frame.closed
          dsimp only
          split <;> rfl
        dsimp only
        rw [e1, Option.elim_some, Frame.closes_eq]; split
        exacts [h, leaves_map _ fun _ => z ▸ leave_placed h κ l c hp]
    · exact h
  | _ => exact h
theorem hostPub_eq (ok : Y.Ok) (x : Move Y) (s : State Y) (h : (Safety.Enrolled a k s ∧ Safety.Sane a s) ∧ Placed s.hall) :
    hostPub T a k x s = host T a k x s := by
  obtain ⟨h, placed⟩ := h
  cases x with
  | ask κ l c =>
    cases hg : s.group with
    | none => simp only [hostPub, host, hg]
    | some grp =>
      simp only [hostPub, host, hg]
      by_cases hc : l ∈ Y.C ∨ ¬ c.Fits
      · rw [if_pos hc, if_pos hc]
      · rw [if_neg hc, if_neg hc]
        congr 1
        funext R
        rw [@runPub_eq _ (Y.X _) _ grp _ ⟨ok.wide, runs_for ok _ T a s κ l R _ c, (h.1 grp hg).1, (h.1 grp hg).2.2.1⟩ _ _ _ _ _
          (Safety.enter_good (h.2.2 grp hg) κ l c) ((Frame.me_val ok l).symm ▸ enter_placed placed κ l c) c (not_not.1 (not_or.1 hc).2)]
  | _ => rfl
theorem onPublic : OnPublic := fun _ T a k _ _ ok =>
  serve_congr (I := fun s => (Safety.Enrolled a k s ∧ Safety.Sane a s) ∧ Placed s.hall) (hostPub_eq T a k ok)
    (fun x _ h => leaves_and _ (leaves_and _ (Safety.host_enrolled ok x h.1.1) (Safety.host_sane ok x h.1.1 h.1.2))
      (host_placed T a k ok x h.1.1 h.1.2 h.2)) _ _
    ⟨⟨fun _ hg => (by cases hg), fun _ => ⟨fun _ _ => rfl, rfl⟩, fun _ hg => (by cases hg)⟩, fun _ _ => trivial, nofun⟩
end Refine.Freshet.Whole

import MoulinMajority.Sealed.OnBytes.Chosen.Proof.CoreSane
import MoulinMajority.Sealed.OnBytes.Chosen.Proof.CoreRelog
import MoulinMajority.Sealed.OnBytes.Chosen.Proof.CoreReplyA
import MoulinMajority.Sealed.OnBytes.Chosen.Proof.CoreJoinStart
import MoulinMajority.Sealed.OnBytes.Proof.CoreFed
/-! # A step on bytes is the step on the input that both sides read -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
  Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Sealed.OnBytes.Core (lockAt answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinMajority.Sealed.OnBytes.Core (readAt auditOn replyOf markOf listOf innerOf)
open MoulinMajority.Sealed.OnBytes.Core.Both (entry_of)
variable {w : Both W} {m : ℕ} {i : Party G} {run p : ℕ} {a a' : Seat G}

/-- A reply is read from the public state and the last own entry. Where that entry counts, the reply is dropped or carries the sum that the bytes show. -/
theorem read_reply (g : Fix G) (y : Bytes) (a : Seat G) : ∃ (F : Vals → Given G) (mk : Option Mark),
    (∀ c : Seat G, c.proc.t = a.proc.t → c.proc.depth = a.proc.depth → c.proc.rid = a.proc.rid → ready c.proc.memory = ready a.proc.memory →
      seatRead W g i c (.reply y) = F (lastEntry i c.proc.memory)) ∧
    ((∀ e e', F e = F e') ∨ a.proc.depth ≠ 0 ∧ ∀ e, F e = .layer .drop ∨ ∃ r hd tags list own, F e = .layer (.reply r hd tags mk list own)) := by
  let t := a.proc.t; let d := a.proc.depth
  by_cases bt : isBatch t
  · refine ⟨fun e => .layer (if ready a.proc.memory then .pass else if OnBytes.Core.Short t d y then .drop else if d = 0 then OnBytes.Core.firstOf (formOf W) t d y else
      replyOf (formOf W) t d y a.proc.rid i e (auditOn (formOf W) (narrow g) t d a.proc.rid (innerOf t d y).1)), markOf t d y, fun c e₁ e₂ e₃ e₄ => ?_, ?_⟩
    · rw [seatRead, if_pos (e₁ ▸ bt), readAt, e₁, e₂, e₃, e₄]
    split_ifs with c₁ c₂ c₃
    · exact .inl fun _ _ => rfl
    · exact .inl fun _ _ => rfl
    · exact .inl fun _ _ => rfl
    refine .inr ⟨c₃, fun e => ?_⟩
    beta_reduce; unfold replyOf; split
    exacts [.inr ⟨_, _, _, _, _, rfl⟩, .inl rfl]
  let s := (tagging t d).sort (· ≤ ·); let n := if d ≤ 1 then 0 else 48
  refine ⟨fun e => keyForm W i t d a.proc.rid e y, if n = 0 then none else some (block 48 ((y.drop (y.length - 64 * s.length - n)).take n) 0), fun b e₁ e₂ e₃ _ => ?_, ?_⟩
  · rw [seatRead, if_neg (e₁ ▸ bt), keyRead, e₁, e₂, e₃]
  by_cases c₁ : y.length < 64 * s.length + n
  · exact .inl fun _ _ => (if_pos c₁).trans (if_pos c₁).symm
  by_cases c₂ : d = 0
  · exact .inl fun _ _ => ((if_neg c₁).trans (if_pos c₂)).trans ((if_neg c₁).trans (if_pos c₂)).symm
  refine .inr ⟨c₂, fun e => ?_⟩
  beta_reduce
  rw [show keyForm W i t d a.proc.rid e y = _ from (if_neg c₁).trans (if_neg c₂)]; split
  exacts [.inr ⟨_, _, _, _, _, rfl⟩, .inl rfl]
namespace Both
theorem truly_nothing (c c' : Seat G) (k) (x : Given G) : (truly i c c' k x .nothing : Act W _) = pure .nothing := by
  rcases x with x | _
  · cases x <;> rfl
  · rfl
/-- Two inputs on which the shadow says nothing and ends alike. -/
theorem giving_same {x x'} {o : Option (Seat G)} (hr : (w.B.desk i).procs p = some a')
    (r : rights w.g (((w.B.mended i a').take i W (w.B.desk i).armed x).via (mockFor w.B i (w.B.mended i a') x)) w.σ = .pure (o.map (.nothing, ·, none), w.σ))
    (r' : rights w.g (((w.B.mended i a').take i W (w.B.desk i).armed x').via (mockFor w.B i (w.B.mended i a') x')) w.σ = .pure (o.map (.nothing, ·, none), w.σ)) :
    acts w.g (giving i (.inr (.give p x'))) w.B w.σ = acts w.g (giving i (.inr (.give p x))) w.B w.σ := by
  let y : Said G × Desk G := o.elim ({}, w.mendedDesk i) fun b =>
    (spoke' .nothing (w.B.mended i a') b none, placed (w.mendedDesk i) p (some (aged (w.B.mended i a') b)))
  have one {x} (r : rights w.g (((w.B.mended i a').take i W (w.B.desk i).armed x).via (mockFor w.B i (w.B.mended i a') x)) w.σ = .pure (o.map (.nothing, ·, none), w.σ)) :
      acts w.g (giving i (.inr (.give p x))) w.B w.σ = .pure ((y.1, { w.B with desk := update w.B.desk i y.2 }), w.σ) := by
    have r' : rights w.g (((w.mendedDesk i).step i W (.inr (.give p x))).via (mockFor w.B i (w.B.mended i a') x)) w.σ = .pure ((y.1, y.2), w.σ) := by
      simp only [Desk.step, Desk.give, hr, Option.map_some, Common.via_bind]
      rw [rights_then _ r]; cases o <;> exact rights_pure ..
    rw [acts_give hr r']
    cases o <;> simp only [y, Option.elim, hr, Option.map_some, update_self, truly_nothing] <;> exact (acts_then _ (acts_pure ..)).trans (acts_pure ..)
  rw [one r, one r']
theorem reads_same (h : w.Inv m) (A : w.s.Good) (hr : (w.B.desk i).procs p = some a') (ok : w.ProcOk i a a') (y : Feed) :
    acts w.g (giving i (.inr (.give p (seatRead W w.g i (w.B.mended i a') y)))) w.B w.σ =
      acts w.g (giving i (.inr (.give p (seatRead W w.g i a y)))) w.B w.σ := by
  have sh := ok.1.mended (i := i) w.B
  obtain ⟨dp, wt, rd, cm, -, p0⟩ := sh.public
  generalize e : w.B.mended i a' = c at sh dp wt rd cm p0
  have et : c.proc.t = a.proc.t := by rw [sh.2.2.1]
  have er : c.proc.rid = a.proc.rid := by rw [sh.2.2.1]
  have el : c.proc.live = a.proc.live := by rw [sh.2.2.1]
  have eh : c.proc.th = a.proc.th := by rw [sh.2.2.1]
  by_cases lv : a.proc.live
  swap
  · have no (x) : c.take i W (w.B.desk i).armed x = pure none := by
      have dead : ¬ c.proc.live := el ▸ lv
      rcases x with x | _
      swap; · exact if_neg fun u => dead u.1
      by_cases bt : isBatch c.proc.t
      · rw [take_batch bt]; unfold Proc.take; rw [if_pos dead]; rfl
      · refine (if_neg fun u => bt (isBatch_iff.trans u)).trans ?_
        split
        exacts [if_neg fun u => dead u.1, if_neg fun u => dead u.1, rfl]
    refine giving_same (o := none) hr ?_ ?_ <;> rw [e, no] <;> exact rights_pure ..
  by_cases rp : ∃ z, y = .reply z
  swap
  · refine congrArg (fun x => acts w.g (giving i (.inr (.give p x))) w.B w.σ) ?_
    unfold seatRead
    rw [et]
    split_ifs with bt
    swap; · cases y <;> first | rfl | exact (rp ⟨_, rfl⟩).elim
    refine congrArg Given.layer ?_
    cases y with
    | reply z => exact (rp ⟨_, rfl⟩).elim
    | handed y => simp only [readAt, Proc.reads, et, dp, rd]
    | stop => simp only [readAt, Proc.reads, dp, rd, cm, p0]
    | sign k y => simp only [readAt, Proc.reads, recsOf, et, er, List.map_map, comp_def]
    | online k y =>
      simp only [readAt, Proc.reads, et]
      obtain ⟨u, u'⟩ | ⟨b, b', u, u', lk⟩ := sh.2.2.2.2 (k + 1)
      · simp only [u, u']
      simp only [u, u', lk.wait, lk.face]
      rcases wb : b.wait with _ | κ
      · rfl
      obtain ⟨v, v'⟩ | ⟨s, z, z', v, v'⟩ := lk.heads
      · simp only [v, v']
      obtain ⟨o, H, b₀, spent, ts, msg, X, y₀, fo, -, bg, -, -, -, -, -, -, ph, sent, -, sp, -⟩ := ok.awaits ⟨lv, b, κ, _, u, wb, v⟩
      obtain ⟨-, -, -, -, s₀, hd, sn, -⟩ := OnBytes.Core.phase_stage (fo.1 ▸ bg.form.1) ⟨y₀, sent⟩
      cases u.symm.trans ph
      cases v.symm.trans hd
      obtain rfl : y₀ = z := by have := sent.symm.trans sn; cases this; rfl
      have : z' = y₀ := by
        subst e
        have ph' : a'.proc.phase = a.proc.phase := by rw [ok.1.2.2.1]
        simp only [Books.mended, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, ph', show w.B.said.lookup ((a.proc.phase k).2, i) = some y₀ from sp] at u'
        obtain ⟨b₁, -, rfl⟩ := Option.map_eq_some_iff.1 u'
        unfold told at v'
        rcases lg : b₁.log with _ | ⟨⟨s₁, d₁⟩, tl⟩ <;> simp only [lg] at v' <;> cases v'
        rfl
      simp only [v, v', this]
  obtain ⟨y, rfl⟩ := rp
  obtain ⟨F, mk, rd', same | ⟨c₃, form⟩⟩ := read_reply (W := W) (i := i) w.g y a
  · rw [rd' c et dp er rd, rd' a rfl rfl rfl rfl, same]
  rw [rd' c et dp er rd, rd' a rfl rfl rfl rfl]
  have drop (u : c.proc.depth = 0 ∨ c.proc.waits) : c.take i W (w.B.desk i).armed (.layer .drop) = pure (some (.nothing, dropOf c, none)) := by
    by_cases bt : isBatch c.proc.t
    · rw [take_batch bt, Proc.take, if_neg (by rw [el]; exact not_not.2 lv), if_pos u]; rfl
    · exact (if_neg fun u => bt (isBatch_iff.trans u)).trans (if_pos ⟨el ▸ lv, u⟩)
  by_cases wa : a.proc.waits
  swap
  · have no (en) : c.take i W (w.B.desk i).armed (F en) = pure none := by
      by_cases bt : isBatch c.proc.t
      · obtain v | ⟨_, _, _, _, _, v⟩ := form en <;> rw [v, take_batch bt] <;> simp [Proc.take, wt, wa, dp, c₃]
      · obtain v | ⟨_, _, _, _, _, v⟩ := form en <;> rw [v] <;> refine (if_neg fun u => bt (isBatch_iff.trans u)).trans (if_neg fun u => ?_)
        exacts [u.2.elim (fun q => c₃ (dp ▸ q)) fun q => wa (wt ▸ q), wa (wt ▸ u.2)]
    refine giving_same (o := none) hr ?_ ?_ <;> rw [e, no] <;> exact rights_pure ..
  by_cases du : dueIn w.g w.K w.B i c mk
  swap
  · have no (en) : rights w.g ((c.take i W (w.B.desk i).armed (F en)).via (mockFor w.B i c (F en))) w.σ = .pure (some (.nothing, dropOf c, none), w.σ) := by
      obtain v | ⟨_, _, _, _, _, v⟩ := form en <;> rw [v]
      · rw [drop (.inr (wt ▸ wa))]; exact rights_pure ..
      · exact right_bad (el ▸ lv) (wt ▸ wa) h.static.shown (.inr (.inl du))
    refine giving_same (o := some (dropOf c)) hr ?_ ?_ <;> rw [e] <;> exact no _
  obtain ⟨o, H, fo, -, -, at', -, -, -, -, em, sn, -, dH, nil, gave, -⟩ := ok.waiting lv wa
  obtain ⟨z, lz, ez⟩ := (sn.stage at'.2.2.1 at'.mem).2.2.2.2.2.2.2.2.2.1
  rw [← em] at lz
  have sp : w.Spoke a.proc.th i (w.msg o H) := by
    by_cases n : H = []
    · exact nil n
    rw [dueIn, if_neg (by rw [dp, dH]; simpa using n), eh, et, dp, dH, sh.1, fo.1, fo.2.2] at du
    exact (h.spoken A at' n (.inr ⟨gave n, du.1⟩)).1
  have := lastOf_mended (i := i) ok.1 (b := w.B) lz (by rw [ez]; exact sp)
  rw [e, show lastOf a.proc.memory 0 = some z from lz] at this
  rw [entry_of this, entry_of lz]

/-! ## One step -/
theorem steps_fed (all : ∀ x, (∀ p y, x ≠ .inr (.feed p y)) → w.Steps i run x m) (h : w.Inv (m + 1)) (f : w.Fine) (hi : i ∉ G.corrupt) (x) :
    w.StepsFed i run x m := fun R bu cp => by
  have S₀ : w.Sane w.s.seen := ⟨fun _ => id, fun _ => ⟨f.1.1, f.2⟩⟩
  have fine {x} {B : Books W} {d z u us fx op} {L : Log (layered W)} (S : w.Sane (w.left i x).2.seen) (R : (w.left i x).2.Apart) :
      Fine ⟨w.g, ⟨L, update w.S.desk i (w.left i x).1.2⟩, (w.left i x).2, B, d, z, u, us, fx, op⟩ := by
    have gr := grown_runs (g := w.g) (i := i) ((w.S.desk i).step i W x) w.s
    refine ⟨⟨(S.2 R.1).1, R.2⟩, fun y my => ((S.2 R.1).2 y my).mono (fun _ => id) ⟨rfl, gr.keys, fun j o v H b => ?_⟩⟩
    obtain ⟨b₁, b₂, b₃, b₄, ⟨κ, b₅, b₆⟩, b₇⟩ := b
    refine ⟨b₁, b₂, b₃, b₄, ⟨κ, ?_, b₆.mono gr.seen gr.sends⟩, fun k => ?_⟩
    · by_cases c : j = i
      · subst c
        obtain ⟨r, e⟩ := leaves_runs (g := w.g) (i := j) (named_step (W := W) (i := j) (w.S.desk j) x) w.s
        show heldIn W (update w.S.desk j (w.left j x).1.2 j).named _ _ = _
        rw [update_self, show (w.left j x).1.2.named = _ from e.symm]; exact heldIn_append b₅ r
      · show heldIn W (update w.S.desk i (w.left i x).1.2 j).named _ _ = _
        rw [update_of_ne c]; exact b₅
    · have := b₇ k
      split_ifs at this ⊢
      exacts [this, gr.truth _ _ this, ⟨gr.offs this.1, gr.off _ _ this.1 this.2⟩]
  by_cases nf : ∀ p y, x ≠ .inr (.feed p y)
  · have S := sane_left h S₀ hi nf fun p z a e _ => (cp.2 i run p z (w.left i x).1.1 [] (by subst e; exact .head _)).elim
    obtain ⟨B, d, z, u, us, fx, op, e, J⟩ := all x nf ⟨(S.2 R.1).1, R.2⟩ bu cp.1
    refine ⟨B, d, z, u, us, fx, op, Eq.trans ?_ e, J, fine S R⟩
    rcases x with _ | _ | _ | _ | _
    exacts [rfl, rfl, rfl, rfl, (nf _ _ rfl).elim]
  simp only [not_forall, not_not] at nf
  obtain ⟨p, y, rfl⟩ := nf
  let x : Given G := ((w.S.desk i).procs p).elim (.layer .pass) fun a => seatRead W w.g i a y
  let z := w.left i (.inr (.give p x))
  have L : w.left i (.inr (.feed p y)) = (({ z.1.1 with word := printed i (formOf W) (z.1.2.face p y) z.1.1.word }, z.1.2), z.2) := by
    have : lefts w.g i (((w.S.desk i).procs p).elim (pure (.layer .pass)) fun a => a.reads i W y) w.s = (x, w.s) := by
      simp only [x]; cases (w.S.desk i).procs p
      exacts [rfl, left_reads y]
    rw [left, Desk.step, left_then _ this, lefts, runs_bind]; rfl
  have S := sane_left (x := .inr (.give p x)) h S₀ hi nofun fun q x' a e hl => by
    cases e; simp only [x, hl]; exact legible_read y
  simp only [seats, L] at R bu cp ⊢
  obtain ⟨B, d, z', u, us, fx, op, e, J⟩ := all (.inr (.give p x)) nofun ⟨(S.2 R.1).1, R.2⟩ (budget_relog bu) (caps_relog cp.1)
  refine ⟨B, d, z', u, us, fx, op, ?_, Inv.relog J, fine S R⟩
  have fc : (B.desk i).face p y = z.1.2.face p y := by
    have := J.procs i hi p
    simp only [seats, update_self] at this
    obtain ⟨u, u'⟩ | ⟨c, c', u, u', ok⟩ := this
    · simp only [Desk.face, u', show z.1.2.procs p = none from u]
    · simp only [Desk.face, u', show z.1.2.procs p = some c from u, Option.elim, ok.1.2.2.2.face]
  unfold stepping
  rcases h.procs i hi p with ⟨hl, hr⟩ | ⟨a, a', hl, hr, ok⟩
  · refine (acts_then _ (acts_get ..)).trans ((acts_then (a := x) _ (acts_lift _ (by simp only [x, hl, hr]; exact rights_pure ..))).trans ?_)
    exact (acts_then _ e).trans ((acts_then _ (acts_get ..)).trans (by rw [fc]; exact acts_pure ..))
  · refine (acts_then _ (acts_get ..)).trans ((acts_then (a := seatRead W w.g i (w.B.mended i a') y) _ (acts_lift _ (by
      simp only [hr]; exact right_reads _ _ y))).trans ?_)
    have e' := (reads_same h f.1 hr ok y).trans (by simpa only [x, hl, Option.elim] using e)
    exact (acts_then _ e').trans ((acts_then _ (acts_get ..)).trans (by rw [fc]; simp only [z, x, hl]; exact acts_pure ..))
end Both
end MoulinMajority.Sealed.OnBytes.Chosen.Core

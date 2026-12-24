import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreSane
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreRelog
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreReplyA
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreErase
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreSumming
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreJoinStart
import MoulinHelped.Sealed.OnBytes.Proof.CoreFed
/-! # A step on bytes is the step on the input that both sides read -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (lockAt answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinHelped.Sealed.OnBytes.Core (readAt auditOn replyOf markOf listOf innerOf)
open MoulinHelped.Sealed.OnBytes.Core.Both (entry_of)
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
    · rw [seatRead, if_pos (e₁ ▸ bt), show ∀ x, filed W c.proc (.reply y) x = x from fun _ => rfl, readAt, e₁, e₂, e₃, e₄]
    split_ifs with c₁ c₂ c₃
    · exact .inl fun _ _ => rfl
    · exact .inl fun _ _ => rfl
    · exact .inl fun _ _ => rfl
    refine .inr ⟨c₃, fun e => ?_⟩
    beta_reduce; unfold replyOf; split
    exacts [.inr ⟨_, _, _, _, _, rfl⟩, .inl rfl]
  let s := placed t (everyone t); let n := if d ≤ 1 then 0 else 48
  refine ⟨fun e => keyForm W i t d a.proc.rid e y, if n = 0 then none else some (block 48 ((y.drop (y.length - 64 * s.length - n)).take n) 0), fun b e₁ e₂ e₃ _ => ?_, ?_⟩
  · rw [seatRead, if_neg (e₁ ▸ bt), keyRead, e₁, e₂, e₃]
  by_cases c₁ : y.length < 64 * s.length + n
  · exact .inl fun _ _ => (if_pos c₁).trans (if_pos c₁).symm
  by_cases c₂ : d = 0
  · exact .inl fun _ _ => ((if_neg c₁).trans (if_pos c₂)).trans ((if_neg c₁).trans (if_pos c₂)).symm
  by_cases c₃ : Departs i t ∧ 3 ≤ d
  · exact .inl fun _ _ => ((if_neg c₁).trans ((if_neg c₂).trans (if_pos c₃))).trans ((if_neg c₁).trans ((if_neg c₂).trans (if_pos c₃))).symm
  refine .inr ⟨c₂, fun e => ?_⟩
  beta_reduce
  rw [show keyForm W i t d a.proc.rid e y = _ from (if_neg c₁).trans ((if_neg c₂).trans (if_neg c₃))]; split
  exacts [.inr ⟨_, _, _, _, _, rfl⟩, .inl rfl]
theorem take_dead {c : Seat G} (dead : ¬ c.proc.live) (armed x) : c.take i W armed x = pure none := by
  rcases x with x | _
  swap; · exact if_neg fun u => dead u.1
  by_cases bt : isBatch c.proc.t
  · rw [take_batch bt]; unfold Proc.take; rw [if_pos dead]; rfl
  · refine (if_neg fun u => bt (isBatch_iff.trans u)).trans ?_
    split
    exacts [if_neg fun u => dead u.1, if_neg fun u => dead u.1, rfl]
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
    (spoke' i .nothing (w.B.mended i a') b none, placed (w.mendedDesk i) p (some (aged (w.B.mended i a') b)))
  have one {x} (r : rights w.g (((w.B.mended i a').take i W (w.B.desk i).armed x).via (mockFor w.B i (w.B.mended i a') x)) w.σ = .pure (o.map (.nothing, ·, none), w.σ)) :
      acts w.g (giving i (.inr (.give p x))) w.B w.σ = .pure ((y.1, { w.B with desk := update w.B.desk i y.2 }), w.σ) := by
    have r' : rights w.g (((w.mendedDesk i).step i W (.inr (.give p x))).via (mockFor w.B i (w.B.mended i a') x)) w.σ = .pure ((y.1, y.2), w.σ) := by
      simp only [Desk.step, Desk.give, hr, Option.map_some, Common.via_bind]
      rw [rights_then _ r]; cases o <;> exact rights_pure ..
    rw [acts_give hr r']
    cases o <;> simp only [y, Option.elim, hr, Option.map_some, update_self, truly_nothing] <;> exact (acts_then _ (acts_pure ..)).trans (acts_pure ..)
  rw [one r, one r']
/-- A shadow holds the last message of a six-round phase that waits. -/
theorem head_same {k b b'} (ok : w.ProcOk i a a') (aw : OnBytes.Core.Awaits a.proc k) (u : a.proc.memory.phases (k + 1) = some b)
    (u' : (w.B.mended i a').proc.memory.phases (k + 1) = some b') (lk : Like b b') : b'.log.head? = b.log.head? := by
  obtain ⟨o, H, b₀, spent, ts, msg, X, y₀, fo, -, bg, -, -, -, -, -, -, ph, sent, -, sp, -⟩ := ok.awaits aw
  obtain ⟨-, -, -, -, s₀, hd, sn, -⟩ := OnBytes.Core.phase_stage (fo.1 ▸ bg.form.1) ⟨y₀, sent⟩
  cases u.symm.trans ph
  obtain ⟨v, -⟩ | ⟨s, z, z', v, v'⟩ := lk.heads
  · cases v.symm.trans hd
  cases v.symm.trans hd
  obtain rfl : y₀ = z := by have := sent.symm.trans sn; cases this; rfl
  have ph' : a'.proc.phase = a.proc.phase := by rw [ok.1.2.2.1]
  simp only [Books.mended, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, ph', show w.B.said.lookup ((a.proc.phase k).2, i) = some y₀ from sp] at u'
  obtain ⟨b₁, -, rfl⟩ := Option.map_eq_some_iff.1 u'
  rw [v', v]
  unfold OnBytes.told at v'
  rcases lg : b₁.log with _ | ⟨⟨s₁, d₁⟩, tl⟩ <;> simp only [lg] at v' <;> cases v'
  rfl
/-- A reply in a phase is read alike, and fails alike. -/
theorem online_same (ok : w.ProcOk i a a') (lv : a.proc.live) (k y) : let x := seatRead W w.g i a (.online k y)
    seatRead W w.g i (w.B.mended i a') (.online k y) = x ∧ ∀ wd, (w.B.mended i a').falls i W x wd = a.falls i W x wd := by
  have sh := ok.1.mended (i := i) w.B
  have et : (w.B.mended i a').proc.t = a.proc.t := by rw [sh.2.2.1]
  unfold seatRead
  rw [et]
  split_ifs with bt
  swap; · exact ⟨rfl, fun _ => rfl⟩
  refine ⟨congrArg Given.layer ?_, fun wd => ?_⟩
  · simp only [filed, readAt, Proc.reads, et, sh.2.2.2.2 k]
    obtain ⟨u, u'⟩ | ⟨b, b', u, u', lk⟩ := sh.2.2.2.1.2 (k + 1)
    · simp only [u, u']
    simp only [u, u', lk.wait, lk.face]
    rcases wb : b.wait with _ | κ
    · rfl
    obtain ⟨v, v'⟩ | ⟨s, z, z', v, v'⟩ := lk.heads
    · simp only [v, v']
    by_cases q : (a.proc.quick k).isSome
    · simp only [v, v', q, if_true]
    simp only [head_same ok ⟨⟨lv, by simpa using q⟩, b, κ, _, u, wb, v⟩ u u' lk]
  · have lg := OnBytes.Core.legible_read (D := formOf W) (g := narrow w.g) (i := i) (l := recsOf i a) (a := a.proc) (.online k y)
    generalize readAt (formOf W) (narrow w.g) i (recsOf i a) a.proc (.online k y) = x at lg
    cases x with
    | online k e tags =>
      obtain ⟨⟨q, c, κ, s, u₀, wb, v⟩, -⟩ := lg
      obtain ⟨u, -⟩ | ⟨b, b', u, u', lk⟩ := sh.2.2.2.1.2 (k + 1)
      · cases u.symm.trans u₀
      simp only [filed, Seat.falls, Proc.falls, u, u', et, Option.any_some, lk.face, head_same ok ⟨⟨lv, q⟩, c, κ, s, u₀, wb, v⟩ u u' lk]
    | _ => rfl
theorem falls_other {y} (n : ∀ k b, y ≠ .online k b) (c : Seat G) (wd) : c.falls i W (seatRead W w.g i a y) wd = false := by
  unfold seatRead
  split_ifs with bt
  · have e := OnBytes.Core.falls_other (D := formOf W) (g := narrow w.g) (i := i) (l := recsOf i a) (a := a.proc) n c.proc wd
    unfold filed; split
    · split
      · split_ifs; exacts [rfl, e]
      · exact e
    · exact e
  · cases y with
    | reply y =>
      rw [keyRead, keyForm]; dsimp only
      split_ifs <;> (try split) <;> rfl
    | _ => rfl
theorem reads_same (h : w.Inv m) (A : w.s.Good) (hr : (w.B.desk i).procs p = some a') (ok : w.ProcOk i a a') (y : Feed) :
    acts w.g (giving i (.inr (.give p (seatRead W w.g i (w.B.mended i a') y)))) w.B w.σ =
      acts w.g (giving i (.inr (.give p (seatRead W w.g i a y)))) w.B w.σ := by
  have sh := ok.1.mended (i := i) w.B
  obtain ⟨dp, wt, rd, cm, -, p0⟩ := sh.public
  generalize e : w.B.mended i a' = c at sh dp wt rd cm p0
  have et : c.proc.t = a.proc.t := by rw [sh.2.2.1]
  have er : c.proc.rid = a.proc.rid := by rw [sh.2.2.1]
  have el : c.proc.live = a.proc.live := by rw [sh.2.2.1]
  have ep : c.proc.parts = a.proc.parts := by rw [sh.2.2.1]
  have eh : c.proc.th = a.proc.th := by rw [sh.2.2.1]
  by_cases lv : a.proc.live
  swap
  · have no (x) : c.take i W (w.B.desk i).armed x = pure none := take_dead (el ▸ lv) ..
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
    | handed y => simp only [filed, readAt, Proc.reads, et, dp, rd]
    | stop => simp only [filed, readAt, Proc.reads, dp, rd, cm, p0]
    | sign k y => simp only [filed, readAt, Proc.reads, recsOf, et, er, ep, List.map_map, comp_def]
    | online k y =>
      have := (online_same ok lv k y).1
      rw [e, seatRead, seatRead, et, if_pos bt, if_pos bt] at this
      exact Given.layer.inj this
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
    exact (at'.word sn).1 ▸ (h.voiced A at' n (.inr ⟨gave n, du.1⟩)).1
  have := lastOf_mended (i := i) ok.1 (b := w.B) lz (by rw [ez]; exact sp)
  rw [e, show lastOf a.proc.memory 0 = some z from lz] at this
  rw [entry_of this, entry_of lz]

/-! ## One step -/
/-- A step keeps the tasks of the processes but at a start that passes its tests, and keeps each share that it stores under its name. -/
theorem desk_step (w : Both W) (i x) : let y := (w.left i x).1
    (∀ q c, y.2.procs q = some c → (∃ q' c', (w.S.desk i).procs q' = some c' ∧ c.proc.t = c'.proc.t ∧ c.proc.parts = c'.proc.parts) ∨
      (∃ ab, Admitted w.g c.proc.t ab c.proc.parts ∧ cohorts w.g c.proc.t ab ⊆ (w.left i x).2.seen) ∧ (∃ z, heldIn W (w.S.desk i).named i c.proc.t c.proc.parts = some z) ∧
      y.1.trusts = if i ∈ c.proc.t.parties then none else (W.shape c.proc.parts c.proc.t.committee (target c.proc.t)).bind fun x => (keyIn c.proc.t).map (x.2, ·)) ∧
    ∀ key ∈ y.1.stored, ∃ z, (y.1.name, key, z) ∈ y.2.named := by
  let d := w.S.desk i
  let P (y : Said G × Desk G) : Prop := (∀ q c, y.2.procs q = some c → ∃ q' c', d.procs q' = some c' ∧ c.proc.t = c'.proc.t ∧ c.proc.parts = c'.proc.parts) ∧
    ∀ key ∈ y.1.stored, ∃ z, (y.1.name, key, z) ∈ y.2.named
  have same : P ({}, d) := ⟨fun q c u => ⟨q, c, u, rfl, rfl⟩, nofun⟩
  have fin {x} (h : P (w.left i x).1) := And.intro (fun q c u => Or.inl (b := (∃ ab, Admitted w.g c.proc.t ab c.proc.parts ∧ cohorts w.g c.proc.t ab ⊆ (w.left i x).2.seen) ∧
    (∃ z, heldIn W (w.S.desk i).named i c.proc.t c.proc.parts = some z) ∧ (w.left i x).1.1.trusts = if i ∈ c.proc.t.parties then none else
      (W.shape c.proc.parts c.proc.t.committee (target c.proc.t)).bind fun x => (keyIn c.proc.t).map (x.2, ·)) (h.1 q c u)) h.2
  have give (p x) : Leaves P (d.give i W p x) := by
    unfold Desk.give; split
    swap; · exact same
    rename_i a ea
    refine Rule.leaves_bind (take_keeps ..) fun y u => ?_
    split
    swap; · exact same
    rename_i wd b y
    refine ⟨fun q c e => ?_, fun key e => ?_⟩
    · by_cases k : q = p
      · subst k; dsimp only at e; rw [update_self] at e; cases e; exact ⟨q, a, ea, u _ rfl⟩
      · dsimp only at e; rw [update_of_ne k] at e; exact ⟨q, c, e, rfl, rfl⟩
    · obtain ⟨z, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
      exact ⟨z.2, List.mem_append_right _ (.head _)⟩
  rcases x with c | ⟨q, t, s, pt, ab⟩ | ⟨q, q'⟩ | ⟨q, z⟩ | ⟨q, y⟩
  · cases c <;> exact fin same
  · rcases e : d.holds i W t pt with _ | y
    · exact fin (by rw [left, Desk.step, e]; exact same)
    by_cases c : d.procs q = none ∧ t.Ok ∧ i ∈ everyone t
    swap; · exact fin (by rw [left, Desk.step, e]; dsimp only; rw [if_neg c]; exact same)
    by_cases ad : Admitted w.g t ab pt
    swap; · exact fin (by rw [left, Desk.step, e]; dsimp only; rw [if_pos c, left_then _ (left_admits ..), if_pos (by simpa using ad)]; exact same)
    intro y'
    let tu : Option (Bytes × KeyInfo) := if i ∈ t.parties then none else (W.shape pt t.committee (target t)).bind fun x => (keyIn t).map (x.2, ·)
    let a (u : Dig) (cs : List Ct) : Seat G := ⟨{ t := t, source := s, nonce := u, parts := pt }, y.2, y.1, fun j => (((ChosenMoves.placed t (mates i t)).zip cs).lookup j).getD 0, ab⟩
    have L : ∃ u cs cs', ∃ s' : Mid G, cohorts w.g t ab ⊆ s'.seen ∧ w.left i (.inr (.start q t s pt ab)) =
        ((({ word := .nonce u, cts := cs', trusts := tu } : Said G), { d with procs := update d.procs q (some (a u cs)) }), s') := by
      rw [left, Desk.step, e]; dsimp only
      rw [if_pos c, left_then _ (left_admits ..), if_neg (by simpa using ad), left_then _ ((runs_wish ..).trans (does_nonce ..)), lefts, runs_bind]
      exact ⟨_, _, _, _, fun _ m => (grown_runs _ _).seen (.tail _ (List.mem_append_left _ m)), rfl⟩
    obtain ⟨u, cs, cs', s', sub, L⟩ := L
    simp only [y', L]
    refine ⟨fun p c v => ?_, nofun⟩
    by_cases k : p = q
    · subst k; rw [update_self] at v; cases v; exact .inr ⟨⟨ab, ad, sub⟩, ⟨y, e⟩, rfl⟩
    · rw [update_of_ne k] at v; exact .inl ⟨p, c, v, rfl, rfl⟩
  · refine fin ⟨fun p c v => ?_, nofun⟩
    replace v : (if d.procs q' = none then { d with procs := update d.procs q' (d.procs q) } else d).procs p = some c := v
    split_ifs at v
    · by_cases k : p = q'
      · subst k; dsimp only at v; rw [update_self] at v; exact ⟨q, c, v, rfl, rfl⟩
      · dsimp only at v; rw [update_of_ne k] at v; exact ⟨p, c, v, rfl, rfl⟩
    · exact ⟨p, c, v, rfl, rfl⟩
  · exact fin (leaves_runs (give q z) _)
  · refine fin (leaves_runs (P := P) (p := d.step i W (.inr (.feed q y))) ?_ _)
    rw [Desk.step]
    refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (give ..) fun z u => ?_
    show P (_, _)
    split_ifs
    swap; · exact u
    refine ⟨fun p c v => ?_, u.2⟩
    by_cases k : p = q
    · subst k
      replace v : update z.2.procs p ((z.2.procs p).map ({ · with proc.live := false })) p = some c := v
      rw [update_self] at v
      obtain ⟨c', e, rfl⟩ := Option.map_eq_some_iff.1 v
      exact u.1 p c' e
    · exact u.1 p c ((update_of_ne k ..).symm.trans v)
theorem onto_step (w : Both W) (i x) {B : Books W} {d z u us fx op fy tl} {L : Log (layered W)} :
    Onto w ⟨w.g, ⟨L, update w.S.desk i (w.left i x).1.2⟩, (w.left i x).2, B, d, z, u, us, fx, op, fy, tl⟩ := by
  have gr := grown_runs (g := w.g) (i := i) ((w.S.desk i).step i W x) w.s
  refine ⟨rfl, gr.keys, fun j o v H b => ?_⟩
  obtain ⟨b₁, b₂, b₃, b₄, ⟨κ, b₅, b₆⟩, b₇⟩ := b
  refine ⟨b₁, b₂, b₃, b₄, ⟨κ, ?_, b₆.mono gr.seen gr.sends⟩, fun k => ?_⟩
  · by_cases c : j = i
    · subst c
      obtain ⟨r, e⟩ := leaves_runs (g := w.g) (i := j) (named_step (W := W) (i := j) (w.S.desk j) x) w.s
      show heldIn W (update w.S.desk j (w.left j x).1.2 j).named _ _ _ = _
      rw [update_self, show (w.left j x).1.2.named = _ from e.symm]; exact heldIn_append b₅ r
    · show heldIn W (update w.S.desk i (w.left i x).1.2 j).named _ _ _ = _
      rw [update_of_ne c]; exact b₅
  · have := b₇ k
    split_ifs at this ⊢
    exacts [this, gr.truth _ _ this, ⟨gr.offs this.1, gr.off _ _ this.1 this.2⟩]
theorem kept_step (h : w.Inv m) (k : w.Shelved) (hi : i ∉ G.corrupt) (x) (tr : Trusted (w.seats i run x).log) {B : Books W} {d z u us fx op fy tl} :
    Shelved ⟨w.g, w.seats i run x, (w.left i x).2, B, d, z, u, us, fx, op, fy, tl⟩ := by
  have gr := grown_runs (g := w.g) (i := i) ((w.S.desk i).step i W x) w.s
  have V := onto_step w i x (B := B) (d := d) (z := z) (u := u) (us := us) (fx := fx) (op := op) (fy := fy) (tl := tl) (L := (w.seats i run x).log)
  obtain ⟨s₁, s₂⟩ := desk_step w i x
  have pre : (w.S.desk i).named <+: (w.left i x).1.2.named := leaves_runs (g := w.g) (i := i) (named_step (W := W) (i := i) (w.S.desk i) x) w.s
  refine ⟨fun j hj p a e => ?_, fun j r x' y n e => ?_⟩
  · by_cases c : j = i
    swap; · exact (k.1 j hj p a (by simpa only [seats, update_of_ne c] using e)).mono gr.seen V
    subst c
    obtain ⟨q, a', e', e₁, e₂⟩ | ⟨ad, ⟨y, hd⟩, tu⟩ := s₁ p a (by simpa only [seats, update_self] using e)
    · rw [e₁, e₂]; exact (k.1 j hj q a' e').mono gr.seen V
    obtain ⟨name, sh, cs⟩ := heldIn_iff.1 hd
    refine Titled.mono (w := w) ⟨ad, name, sh, fun key ek => ?_⟩ (fun _ => id) V
    by_cases mp : j ∈ a.proc.t.parties
    · obtain ⟨c | c, -⟩ | ⟨key', z', c, -, lk, -⟩ := cs
      · cases c.symm.trans ek
      · exact (c mp).elim
      cases c.symm.trans ek
      exact h.record hj (OnBytes.Core.lookup_mem lk)
    · rw [if_neg mp, sh, show keyIn a.proc.t = some key from ek] at tu
      obtain ⟨j', r', x', y', n', m', st, nm⟩ := tr [] j run x _ [] w.S.log.events rfl (name, key) tu
      obtain ⟨hj', rc⟩ := k.2 j' r' x' y' n' m'
      obtain ⟨z', mz⟩ := rc key st
      exact h.record hj' ((show y'.name = name from nm) ▸ mz)
  · rcases List.mem_cons.1 e with e | e
    · obtain ⟨rfl, -, -, rfl, -⟩ := Event.step.inj e
      refine ⟨hi, fun key ek => ?_⟩
      show ∃ z, _ ∈ (update w.S.desk j (w.left j x).1.2 j).named
      rw [update_self]; exact s₂ key ek
    obtain ⟨hj, rc⟩ := k.2 j r x' y n e
    refine ⟨hj, fun key ek => ?_⟩
    obtain ⟨z', mz⟩ := rc key ek
    refine ⟨z', ?_⟩
    show _ ∈ (update w.S.desk i (w.left i x).1.2 j).named
    by_cases c : j = i
    · subst c; rw [update_self]; exact pre.subset mz
    · rw [update_of_ne c]; exact mz
theorem steps_fed (all : ∀ x, (∀ p y, x ≠ .inr (.feed p y)) → w.Steps' i run x m) (h : w.Inv (m + 1)) (f : w.Fine) (hi : i ∉ G.corrupt) (x) :
    w.StepsFed i run x m := fun R bu cp => by
  have S₀ : w.Sane w.s.seen := ⟨fun _ => id, fun _ => ⟨f.1.1, f.2.1⟩⟩
  have fine {B : Books W} {d z u us fx op fy tl} (S : w.Sane (w.left i x).2.seen) : Fine ⟨w.g, w.seats i run x, (w.left i x).2, B, d, z, u, us, fx, op, fy, tl⟩ :=
    ⟨⟨(S.2 R.1).1, R.2⟩, fun y my => ((S.2 R.1).2 y my).mono (fun _ => id) (onto_step w i x), kept_step h f.2.2 hi x cp.2.2⟩
  by_cases nf : ∀ p y, x ≠ .inr (.feed p y)
  · have S := sane_left h S₀ f.2.2 hi nf fun p z a e _ => (cp.2.1 i run p z (w.left i x).1.1 [] (by subst e; exact .head _)).elim
    intro r mr
    have : (stepping i x : Act W _) = giving i x := by
      rcases x with _ | _ | _ | _ | _
      exacts [rfl, rfl, rfl, rfl, (nf _ _ rfl).elim]
    obtain ⟨e, fx, op, fy, tl, J⟩ := all x nf ⟨(S.2 R.1).1, R.2⟩ bu cp.1 r (this ▸ mr)
    exact ⟨e, fx, op, fy, tl, J, fine S⟩
  simp only [not_forall, not_not] at nf
  obtain ⟨p, y, rfl⟩ := nf
  let x : Given G := ((w.S.desk i).procs p).elim (.layer .pass) fun a => seatRead W w.g i a y
  let z := w.left i (.inr (.give p x))
  let gone := ((w.S.desk i).procs p).any (·.falls i W x z.1.1.word)
  have L : w.left i (.inr (.feed p y)) = (({ z.1.1 with word := printed i (formOf W) (z.1.2.face p y) (z.1.2.byPlace i p z.1.1.word) }, if gone then z.1.2.erase p else z.1.2), z.2) := by
    have : lefts w.g i (((w.S.desk i).procs p).elim (pure (.layer .pass)) fun a => a.reads i W y) w.s = (x, w.s) := by
      simp only [x]; cases (w.S.desk i).procs p
      exacts [rfl, left_reads y]
    rw [left, Desk.step, left_then _ this, lefts, runs_bind]; rfl
  have S := sane_left (x := .inr (.give p x)) h S₀ f.2.2 hi nofun fun q x' a e hl => by
    cases e; simp only [x, hl]; exact legible_read y
  replace fine := fun {B d z u us fx op fy tl} => @fine B d z u us fx op fy tl (by rw [L]; exact S)
  simp only [seats, L] at R bu cp fine ⊢
  let x' : Given G := ((w.B.desk i).procs p).elim (.layer .pass) fun a => seatRead W w.g i (w.B.mended i a) y
  have E : acts w.g (stepping i (.inr (.feed p y))) w.B w.σ = (acts w.g (giving i (.inr (.give p x))) w.B w.σ).map fun r =>
      (({ r.1.1 with word := printed i (formOf W) ((r.1.2.desk i).face p y) ((r.1.2.desk i).byPlace i p r.1.1.word) }, if ((w.B.desk i).procs p).any fun a => (w.B.mended i a).falls i W x' r.1.1.word then
        { r.1.2 with desk := update r.1.2.desk i ((r.1.2.desk i).erase p) } else r.1.2), r.2) := by
    have e' : acts w.g (giving i (.inr (.give p x'))) w.B w.σ = acts w.g (giving i (.inr (.give p x))) w.B w.σ := by
      rcases h.procs i hi p with ⟨hl, hr⟩ | ⟨a, a', hl, hr, ok⟩
      · simp only [x, x', hl, hr, Option.elim]
      · simpa only [x, x', hl, hr, Option.elim] using reads_same h f.1 hr ok y
    unfold stepping
    refine (acts_then _ (acts_get ..)).trans ((acts_then (a := x') (σ' := w.σ) _ (acts_lift _ ?_)).trans ?_)
    · simp only [x']; cases (w.B.desk i).procs p
      exacts [rights_pure .., right_reads _ _ y]
    rw [acts_seq, e']
    refine congrArg _ (funext fun r => (acts_then _ (acts_get ..)).trans ((acts_then _ (acts_get ..)).trans ?_))
    dsimp only [comp]
    split_ifs
    exacts [(acts_then _ (acts_modify ..)).trans (acts_pure ..), acts_pure ..]
  rw [E]
  intro r₀ mr₀
  obtain ⟨r, mr, rfl⟩ := (PMF.mem_support_map_iff ..).1 mr₀
  clear mr₀
  obtain ⟨e, fx, op, fy, tl, J⟩ := all (.inr (.give p x)) nofun ⟨(S.2 R.1).1, R.2⟩ (budget_relog bu) (caps_relog cp.1) r mr
  have pr := J.procs i hi p
  simp only [seats, update_self] at pr
  have fp (wd) : (r.1.2.desk i).byPlace i p wd = z.1.2.byPlace i p wd := by
    obtain ⟨u, u'⟩ | ⟨c, c', u, u', ok⟩ := pr
    · cases wd <;> simp only [Desk.byPlace, u', show z.1.2.procs p = none from u]
    · have et : c'.proc.t = c.proc.t := by rw [ok.1.2.2.1]
      cases wd <;> simp only [Desk.byPlace, u', show z.1.2.procs p = some c from u, Option.elim, et, ok.1.public.1]
  have fc : (r.1.2.desk i).face p y = z.1.2.face p y := by
    obtain ⟨u, u'⟩ | ⟨c, c', u, u', ok⟩ := pr
    · simp only [Desk.face, u', show z.1.2.procs p = none from u]
    · simp only [Desk.face, u', show z.1.2.procs p = some c from u, Option.elim, ok.1.2.2.2.1.face]
  have e : r.1.1 = z.1.1 := e
  refine ⟨by rw [fc, fp, e], fx, op, fy, tl, ?_, by rw [e]; exact fine⟩
  have kept := Inv.relog (x' := .feed p y) (u := printed i (formOf W) (z.1.2.face p y) (z.1.2.byPlace i p z.1.1.word)) J
  rw [e]
  rcases h.procs i hi p with ⟨hl, hr⟩ | ⟨a, a', hl, hr, ok⟩
  · simp only [gone, hl, hr, Option.any_none, Bool.false_eq_true, if_false]; exact kept
  by_cases lv : a.proc.live
  · have same : (w.B.mended i a').falls i W x' z.1.1.word = a.falls i W x z.1.1.word := by
      simp only [x, x', hl, hr, Option.elim]
      by_cases c : ∃ k b, y = .online k b
      · obtain ⟨k, b, rfl⟩ := c
        rw [(online_same ok lv k b).1]; exact (online_same ok lv k b).2 _
      · rw [falls_other fun k b u => c ⟨k, b, u⟩, falls_other fun k b u => c ⟨k, b, u⟩]
    simp only [gone, hl, hr, Option.any_some, same]
    split_ifs
    swap; · exact kept
    have := kept.erase (p := p) (S.2 R.1).1 hi
    simp only [update_self, update_idem] at this
    exact this
  · have l : z = (({}, w.S.desk i), w.s) := left_none hl (by rw [take_dead lv]; rfl)
    have d₁ : z.1.2.erase p = z.1.2 := erase_dead fun c u => by rw [l] at u; cases hl.symm.trans u; simpa using lv
    have d₂ : (r.1.2.desk i).erase p = r.1.2.desk i := erase_dead fun c u => by
      obtain ⟨-, u'⟩ | ⟨c₁, c', u₁, u', ok'⟩ := pr
      · cases u'.symm.trans u
      cases u'.symm.trans u
      have u₁ : z.1.2.procs p = some c₁ := u₁
      rw [l] at u₁; cases hl.symm.trans u₁
      rw [ok'.1.2.2.1]; simpa using lv
    simp only [d₁, d₂, update_eq_self, ite_self]; exact kept
end Both
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core

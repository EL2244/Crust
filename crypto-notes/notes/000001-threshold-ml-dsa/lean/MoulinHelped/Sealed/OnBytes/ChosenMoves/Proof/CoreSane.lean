import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreRead
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreReplyTake
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CorePlain
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreOnlineProc
import MoulinHelped.Sealed.OnBytes.Proof.CoreSane
import MoulinHelped.Sealed.OnBytes.Proof.CoreSum
/-! # A step on an input that was read keeps the log of hashes sane -/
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
open MoulinHelped.Sealed.OnBytes.Core (spreadOn auditOn Mum mum_inner mum_coins mum_handed mum_stop only_only partOf Awaits online_none online_some shape
  afterInner mum_asked mum_padded Hears deaf sum_eq afterSum quick_brief quickAt bodyAt)
variable {w : Both W} {m : ℕ} {i : Party G} {a a' : Seat G} {armed : List (Request (types G Unit))}

theorem take_batch (bt : isBatch a.proc.t) (x) : a.take i W armed (.layer x) =
    Option.map (fun y => (y.1, { a with proc := y.2 }, none)) <$> old a.ring (a.proc.take i (formOf W) (recsOf i a) armed x) := if_pos (isBatch_iff.symm.trans bt)
theorem take_key (kb : ¬ isBatch a.proc.t) {x} (n : ∀ r h t s l o, x ≠ .reply r h t s l o) : Hush (a.take i W armed (.layer x)) := by
  rw [show a.take i W armed (.layer x) = _ from if_neg fun u => kb (isBatch_iff.trans u)]
  split
  · exact (n _ _ _ _ _ _ rfl).elim
  · split <;> exact .ret _
  · exact .ret _
theorem seen_map {g : Fix G} (f : α → β) (p : Acts G α) (s) : (lefts g i (f <$> p) s).2 = (lefts g i p s).2 := by rw [lefts, runs_map]
theorem left_asked {g : Fix G} {κ} {q : X α} (h : Still q) (s : Mid G) : lefts g i (old κ (q.via (want <| .ora ·))) s = (Hop.eval (ora g) q, s) := by
  induction q with
  | ret a => rfl
  | draw q k ih => exact h.1.elim
  | ask x k ih => exact (runs_bind g true true true true i s (wish (.old κ (.ora x))) _).trans (ih _ ⟨h.1 _⟩)
namespace Both
theorem sane_after (T : True' w.g w.s.seen w.s.sends) {s : Mid G} {κ} {p : Proc G} {y} (S : w.Sane s.seen) :
    w.Sane (lefts w.g i (old κ (afterInner (formOf W) i p y)) s).2.seen := by
  unfold afterInner; split
  · rw [Hush.seen]; exacts [S, .old _ ((Mum.want rfl).bind fun _ => (Mum.want rfl).bind fun _ => .ret _)]
  · exact S
  unfold Proc.deposit; split
  swap; · exact S
  rw [old_bind, old_want, left_then _ (left_hash ..), Hush.seen]
  exacts [S.cons T trivial, .old _ ((Mum.want rfl).bind fun _ => (Mum.want rfl).bind fun _ => .ret _)]
variable (h : w.Inv m) (S : w.Sane w.s.seen)
include h S
theorem sane_first {nonces list} (bt : isBatch a.proc.t) (nm : w.Titled w.s.seen a.proc.t a.proc.parts) (mi : i ∈ everyone a.proc.t) (lg : Legible W w.g i a (.layer (.first nonces list))) :
    w.Sane (lefts w.g i (old a.ring (a.proc.begin i (formOf W) (recsOf i a) nonces list)) w.s).2.seen := by
  have T := h.static.seen
  have S₁ {v} := S.cons T (x := .inl (.part 0 0 ⟨none, none, i, []⟩)) (v := v) (.inl ⟨rfl, rfl, rfl⟩)
  unfold Proc.begin
  rw [old_bind, old_want, left_then _ (left_hash ..)]
  split_ifs
  · exact S₁
  rw [old_bind, old_want, left_then _ (left_hash ..), old_bind, old_want, left_then _ (left_hash ..), Hush.seen]
  · refine Sane.cons T (Sane.cons T S₁ ?_) ?_
    · refine ⟨nm.mono (List.subset_cons_self ..) .refl, ?_, ?_, ⟨i, mi⟩⟩ <;> rw [everyone_batch bt]
      · exact (only_only ..).symm
      · rw [placed_batch (by generalize a.proc.t = t at bt; cases t <;> first | rfl | cases bt)]
        exact List.map_congr_left fun j m => (if_pos ((mem_sort _).1 m)).symm
    · exact .inl ⟨a.proc.t, rfl, by rw [everyone_batch bt, spreadBy_batch bt]; exact lg, _, .head _⟩
  · exact .old _ ((mum_inner ..).bind fun _ => (Mum.want rfl).bind fun _ => Mum.bind (.mapM (fun _ => by exact .want (x := .pub _) rfl) _) fun _ =>
      Mum.bind (.mapM (fun _ => (Mum.want (x := .runKey ..) rfl).bind fun _ => by exact .want (x := .pub _) rfl) _) fun _ => .ret _)
theorem sane_greet {nonces cts list own} (nm : w.Titled w.s.seen a.proc.t a.proc.parts) (mi : i ∈ everyone a.proc.t) (rd : W.cts (bare a.proc.t) i own = some cts) (lg : Legible W w.g i a (.greet nonces cts list own)) :
    w.Sane (lefts w.g i (a.greet i W nonces cts list own) w.s).2.seen := by
  have T := h.static.seen
  have S₁ {v} := S.cons T (x := .inr (.inr (.inl ⟨only (mates i a.proc.t) cts, i, a.proc.t, own⟩))) (v := v) ⟨cts, rd, rfl⟩
  unfold Seat.greet
  rw [left_then _ ((runs_wish ..).trans (does_cts ..))]
  split_ifs
  · exact S₁
  rw [old_want, left_then _ (left_hash ..), old_want, left_then _ (left_hash ..), Hush.seen]
  · exact Sane.cons T (Sane.cons T S₁ (by exact ⟨nm.mono (List.subset_cons_self ..) .refl, (only_only ..).symm,
      List.map_congr_left fun j m => (if_pos (mem_placed.1 m)).symm, ⟨i, mi⟩⟩))
      (.inl ⟨a.proc.t, rfl, lg, _, .head _⟩)
  · exact (hush_context ..).bind fun _ => (Hush.via (hush_needs _) _).bind fun _ => .ret _
theorem sane_reply {r hd tags sm list own} (ok : w.ProcOk i a a') (lv : a.proc.live) (wt : a.proc.waits) (lg : Legible W w.g i a (.layer (.reply r hd tags sm list own))) :
    w.Sane (lefts w.g i (a.take i W armed (.layer (.reply r hd tags sm list own))) w.s).2.seen := by
  have T := h.static.seen
  obtain ⟨o, H, fo, -, -, at', -, -, -, -, em, -, -, dp, -⟩ := ok.waiting lv wt
  have er : a.proc.rid = o.x.rid := by rw [← fo.2.1]; rfl
  obtain ⟨l₁, l₂, p, l₃, l₄⟩ := lg
  have S₁ {v} := S.cons T (x := .inl (partOf a.proc i hd tags sm own)) (v := v) (.inr ⟨a.proc.th, o, H, p, rfl, at',
    by rw [← em, ← dp, ← fo.1]; exact l₃, l₄.imp (fun u => ⟨List.eq_nil_of_length_eq_zero (by omega), u.2⟩) fun u => ⟨by rintro rfl; exact u.1 dp.le, u.2⟩⟩)
  rw [take_eq lv wt, left_then _ (left_hash ..)]
  split_ifs
  · exact S₁
  rw [left_then _ left_due]
  split_ifs
  · exact S₁
  rw [left_then _ (left_hash ..), lefts, runs_bind]
  have hm {th} : Hush (middle W i a r hd tags th) := by
    unfold middle; split
    · exact (Hush.old _ (mum_coins _)).bind fun _ => (Hush.old _ (mum_inner ..)).bind fun _ => .ret _
    refine Hush.bind (by split_ifs; exacts [.wish (x := .wide ..) rfl, .ret _]) fun _ => (Hush.via (hush_needs _) _).bind fun y => ?_
    split
    exacts [(hush_tags ..).bind fun _ => .ret _, .ret _]
  have cl {s : Mid G} {p y} (S : w.Sane s.seen) : w.Sane (lefts w.g i (closing W i a p y) s).2.seen := by
    unfold closing; split
    · rw [Hush.seen]
      exacts [S, Hush.bind (by split; exacts [.wish rfl, .ret _]) fun _ => (Hush.wish (x := .old _ (.close ..)) rfl).bind fun _ => .ret _]
    · split
      exacts [by rw [seen_map]; exact sane_after T S, S]
  refine cl ?_
  rw [show (runs w.g true true true true i _ _).2.seen = _ from hm.seen _]
  exact S₁.cons T (.inr ⟨i, o, H, at', by rw [← dp, ← fo.1]; exact l₁, by rw [← dp, ← fo.1, ← er]; exact l₂⟩)
theorem sane_online {k e tags} (ok : w.ProcOk i a a') (lg : Legible W w.g i a (.layer (.online k e tags))) :
    w.Sane (lefts w.g i (old a.ring (a.proc.take i (formOf W) (recsOf i a) armed (.online k e tags))) w.s).2.seen := by
  by_cases aw : Awaits a.proc k
  swap; · rw [online_none aw]; exact S
  obtain ⟨o, H, b, spent, ts, msg, X, y, fo, -, bg, -, -, -, -, -, sd, ph, sent, ld, -⟩ := ok.awaits aw
  have ld₀ := bg.form.1
  rw [← fo.1] at ld₀
  obtain ⟨wt, -, -, tr, s, hd, -, ec, sp, ls, -⟩ := OnBytes.Core.phase_stage ld₀ ⟨y, sent⟩
  obtain ⟨κ, wt⟩ := Option.isSome_iff_exists.1 wt
  obtain ⟨ne, rb⟩ := lg.2 _ ph
  rw [online_some aw.1 ph wt hd, old_bind, old_want, left_then _ (left_hash ..), Hush.seen]
  swap; · exact .old _ ((mum_inner ..).bind fun _ => .ret _)
  refine S.cons h.static.seen ⟨i, o, a.proc.th, H, ts, msg, _, _, bg.1, bg.seen, ld, ?_⟩
  rw [OnBytes.Core.commons_length, ← fo.1]
  have fc : faceAt (w.P a.proc.t b ts msg X).2 = ⟨a.proc.t.afterCommit, w.C a.proc.t b ts msg X ++ { request := (ts, msg) } :: b.transcript.past, s.1.step, s.1.echo, s.1.lists, s.1.spread⟩ := by
    have hd' : (w.P a.proc.t b ts msg X).2.log.head? = some s := hd
    simp only [faceAt, hd', tr, ld₀.2.1]
  by_cases c : X.length < 2
  · refine .inl ⟨c, ?_⟩
    unfold shape
    split_ifs with u v
    · rfl
    · obtain rfl : X = [] := List.eq_nil_of_length_eq_zero (by have := mt sp.2 u; omega)
      obtain ⟨-, s', hd', -, nl, -⟩ := OnBytes.Core.phase_nil (D := formOf W) (o := ora w.g) (ts := ts) (msg := msg) ld₀
      cases hd.symm.trans hd'; rw [nl] at v; cases v
    · rfl
  · have u : ¬ s.1.spread := fun u => by have := sp.1 u; omega
    rw [fc] at ne rb
    have v : s.1.lists := ls (by rintro rfl; simp at c) (ec.resolve_right ne)
    refine .inr ⟨by omega, W.listed (faceAt (w.P a.proc.t b ts msg X).2) (only a.proc.t.holders e), ?_⟩
    have := rb v u
    rw [Face.depth, OnBytes.Core.depth_at (h.phases.opened _ _ _ _ _ _ _ _ _ bg sd).2.1] at this
    dsimp only at this
    rw [shape, if_neg u, if_pos v, fc]
    erw [this]; rfl
theorem sane_sum {k y} (ok : w.ProcOk i a a') :
    w.Sane (lefts w.g i (old a.ring (a.proc.take i (formOf W) (recsOf i a) armed (.sum k y))) w.s).2.seen := by
  by_cases go : Hears a.proc k
  swap; · rw [deaf go]; exact S
  obtain ⟨lv, qk, pl₀, q₀, e, wt, -⟩ := go
  obtain ⟨fresh, -⟩ | ⟨o, H, fo, -, -, at', ps, kn, -, -, ⟨-, -, -, -, -, -, -, -, nq⟩ | ⟨bt, sg, rd, gv, -, b, spent, e₀, held, phs⟩⟩ := ok.2.2.2.2.2 lv
  · rw [fresh] at qk; cases qk
  · rw [nq k] at qk; cases qk
  obtain ⟨u, -⟩ | ⟨q₁, g, ts, msg, r₁, op, r₃, r₄, r₅, -, -, r₈⟩ := phs k
  · cases (Option.mem_def.1 e).symm.trans u
  cases (Option.mem_def.1 e).symm.trans r₁
  obtain rfl : g = true := r₄.symm.trans qk
  obtain ⟨u, -⟩ | ⟨-, Y, qu, qm, sm, -⟩ | ⟨u, -⟩ := r₈
  · rw [u] at wt; cases wt
  swap; · exact (u rfl).elim
  have ld := (loaded_of at' ps (fo.1 ▸ bt) (fo.1 ▸ sg) e₀ rd).1
  obtain ⟨pl, res⟩ := ld.2.2.2.2.2
  have pc : pool a.proc.memory = some (spend spent b, { pl with image := fun n => if spent n then none else pl.image n }) := by simp [pool, held, spend, res]
  obtain ⟨f₀, k₀, B₀⟩ := quick_brief qu
  have bg : w.Began i true (a.proc.phase k).1 o a.proc.th H b ts msg := ⟨at', ps, fo.1 ▸ bt, fo.1 ▸ sg, kn, e₀, rd, gv, fun u => fo.1 ▸ r₅ u, op⟩
  have ne := (h.phases.opened _ _ _ _ _ _ _ _ _ bg r₃).2.1
  have st : OnBytes.Core.stepOf q₀ = f₀.step := by simp only [OnBytes.Core.stepOf, B₀.head, Option.elim_some]
  have cc (n : ℕ × ℕ) (y : Vals) : cut n (cut n y) = cut n y := by funext c; simp only [cut]; split_ifs <;> rfl
  have cy := cc (sizeOf a.proc.t ts (OnBytes.Core.stepOf q₀)) y
  generalize ey : cut (sizeOf a.proc.t ts (OnBytes.Core.stepOf q₀)) y = y' at cy
  rw [show a.proc.take i (formOf W) (recsOf i a) armed (.sum k y) = a.proc.sum i (formOf W) k y by unfold Proc.take; rw [if_neg (not_not.2 lv)],
    sum_eq r₁ qm pc B₀.wait B₀.head, B₀.attempts ne, ← st, ey, old_bind, left_then _ (left_asked (Sessions.still_asked _) _)]
  have nx : quickAt (ora w.g) b ts msg (y' :: Y) = match Hop.eval (ora w.g) (Sessions.asked (k₀ { sum := y' } 0)) with
      | .send f k' => some { q₀ with transcript := ⟨q₀.transcript.task, { sum := y' } :: q₀.transcript.past⟩, wait := some k', log := (f, {}) :: q₀.log }
      | _ => none := by
    have qu' : quickAt (ora w.g) b ts msg Y = some q₀ := qu
    simp only [quickAt, qu', Option.bind_some, B₀.wait]; rfl
  generalize Hop.eval (ora w.g) (Sessions.asked (k₀ { sum := y' } 0)) = c at nx
  rcases c with _ | _ | ⟨f, next⟩ | _
  any_goals exact S
  have mt : Hush (old a.ring (OnBytes.Core.tested f (a.proc.phase k).2 a.proc.t.signers (sizeOf a.proc.t ts (OnBytes.Core.stepOf q₀)) (bodyAt q₀) y')) := .old _ (by
    unfold OnBytes.Core.tested; split
    exacts [.want rfl, .ret _])
  have S₁ := (mt.seen (g := w.g) (i := i) w.s).symm ▸ S
  rw [afterSum, old_bind, lefts, runs_bind]
  split
  · exact S₁
  show w.Sane (lefts w.g i (old a.ring (want (.hash _) >>= _)) _).2.seen
  rw [old_bind, old_want, left_then _ (left_hash ..), (Hush.old _ (mum_padded ..)).seen]
  refine S₁.cons h.static.seen ?_
  rw [mt.seen]
  exact ⟨i, o, a.proc.th, H, ts, msg, _, Y, b, q₀, _, at', fo.1 ▸ bt, op, sm, e₀, ld.2.1, qu, nx, rfl, by simp only [maskedOf, OnBytes.Core.maskedOf, res]; rfl,
    fo.1 ▸ cy, by rw [← fo.1]; rfl⟩
theorem sane_take {x} (nm : w.Titled w.s.seen a.proc.t a.proc.parts) (ok : w.ProcOk i a a') (lg : Legible W w.g i a x) : w.Sane (lefts w.g i (a.take i W armed x) w.s).2.seen := by
  rcases x with x | ⟨nonces, cts, list, own⟩
  swap
  · unfold Seat.take; dsimp only; split_ifs with c
    exacts [sane_greet h S nm ok.2.2.1 c.2.2.2.1 lg, S]
  by_cases r : ∃ r hd t s l o, x = .reply r hd t s l o
  · obtain ⟨r, hd, t, s, l, o, rfl⟩ := r
    by_cases c : a.proc.live ∧ a.proc.waits
    · exact sane_reply h S ok c.1 c.2 lg
    by_cases bt : isBatch a.proc.t
    · rw [take_batch bt, seen_map]; unfold Proc.take; split
      · exact S
      · dsimp only; rw [if_neg fun u => c ⟨not_not.1 ‹_›, u⟩]; exact S
    · rw [show a.take i W armed (.layer (.reply r hd t s l o)) = pure none from (if_neg fun u => bt (isBatch_iff.trans u)).trans (if_neg c)]; exact S
  by_cases bt : isBatch a.proc.t
  swap; · rw [(take_key bt fun _ _ _ _ _ _ e => r ⟨_, _, _, _, _, _, e⟩).seen]; exact S
  rw [take_batch bt, seen_map]
  by_cases o : ∃ k e tags, x = .online k e tags
  · obtain ⟨k, e, tags, rfl⟩ := o; exact sane_online h S ok lg
  by_cases o' : ∃ k y, x = .sum k y
  · obtain ⟨k, y, rfl⟩ := o'; exact sane_sum h S ok
  unfold Proc.take
  split
  · exact S
  rename_i lv
  cases x with
  | first nonces list => dsimp only; split; exacts [sane_first h S bt nm ok.2.2.1 lg, S]
  | reply => exact (r ⟨_, _, _, _, _, _, rfl⟩).elim
  | handed marks => dsimp only; split; exacts [by rw [(Hush.old _ (mum_handed _)).seen]; exact S, S]
  | stop => dsimp only; split; exacts [by rw [(Hush.old _ mum_stop).seen]; exact S, S]
  | sign k r =>
    dsimp only; split
    swap; · exact S
    unfold Proc.sign; split
    swap; · exact S
    rw [old_bind, old_want, left_then _ (left_hash ..), Hush.seen]
    exacts [S.cons h.static.seen trivial, .old _ ((mum_inner ..).bind fun _ => .ret _)]
  | online k e tags => exact (o ⟨_, _, _, rfl⟩).elim
  | sum k y => exact (o' ⟨_, _, rfl⟩).elim
  | fast k r =>
    dsimp only; split
    swap; · exact S
    unfold Proc.fast; split
    swap; · exact S
    split
    · exact S
    rw [old_bind, old_want, left_then _ (left_hash ..), Hush.seen]
    · exact S.cons h.static.seen trivial
    refine .old _ (mum_asked.bind fun _ => ?_)
    split
    exacts [mum_padded .., .ret _]
  | drop => dsimp only; split <;> exact S
  | spoil k => exact S
  | pass => exact S
/-- Each step but a feed, where an input that is given was read. -/
theorem sane_left {x} (kp : w.Shelved) (hi : i ∉ G.corrupt) (nf : ∀ p y, x ≠ .inr (.feed p y))
    (lg : ∀ p z a, x = .inr (.give p z) → (w.S.desk i).procs p = some a → Legible W w.g i a z) : w.Sane (w.left i x).2.seen := by
  rcases x with c | ⟨q, t, s, pt, ab⟩ | ⟨q, q'⟩ | ⟨q, z⟩ | ⟨q, y⟩
  · cases c <;> exact S
  · unfold left
    unfold Desk.step; dsimp only
    split
    swap; · exact S
    by_cases c : (w.S.desk i).procs q = none ∧ t.Ok ∧ i ∈ everyone t
    swap; · rw [if_neg c]; exact S
    have S₁ : w.Sane (cohorts w.g t ab ++ w.s.seen) := Sane.cons h.static.seen (x := .inr (.inr (.inr (ab.2, target t))))
      (S.cons h.static.seen (x := .inr (.inr (.inr (ab.1, t.committee)))) trivial) trivial
    rw [if_pos c, left_then _ (left_admits ..)]
    by_cases ad : Admitted w.g t ab pt
    swap; · rw [if_pos (by simpa using ad)]; exact S₁
    rw [if_neg (by simpa using ad), left_then _ ((runs_wish ..).trans (does_nonce ..)), Hush.seen]
    exacts [S₁.cons h.static.seen trivial, Hush.bind (.mapM (fun _ => by exact .wish (x := .send ..) rfl) _) fun _ => .ret _]
  · exact S
  · rcases h.procs i hi q with ⟨hl, -⟩ | ⟨a, a', hl, -, ok⟩
    · have l : w.left i (.inr (.give q z)) = (({}, w.S.desk i), w.s) := by simp only [left, Desk.step, Desk.give, hl]; rfl
      rw [l]; exact S
    have s₁ := sane_take (armed := (w.S.desk i).armed) h S (kp.1 i hi q a hl) ok (lg q z a rfl hl)
    rcases L : lefts w.g i (a.take i W (w.S.desk i).armed z) w.s with ⟨_ | ⟨wd, b, y⟩, s'⟩ <;> rw [L] at s₁
    · rw [left_none hl L]; exact s₁
    · rw [left_some hl L]; exact s₁
  · exact (nf _ _ rfl).elim
end Both
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core

import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreRead
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreReplyTake
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CorePlain
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreOnlineProc
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreSane
/-! # A step on an input that was read keeps the log of hashes sane -/
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (spreadOn auditOn Mum mum_inner mum_coins mum_handed mum_stop only_only partOf Awaits online_none online_some shape)
variable {w : Both W} {m : ℕ} {i : Party G} {a a' : Seat G} {armed : List (Request (types G Unit))}

theorem take_batch (bt : isBatch a.proc.t) (x) : a.take W i armed (.layer x) =
    Option.map (fun y => (y.1, { a with proc := y.2 }, none)) <$> old a.ring (a.proc.take i (formOf W) (recsOf i a) armed x) := if_pos (isBatch_iff.symm.trans bt)
theorem take_key (kb : ¬ isBatch a.proc.t) {x} (n : ∀ r h t s l o, x ≠ .reply r h t s l o) : Hush (a.take W i armed (.layer x)) := by
  rw [show a.take W i armed (.layer x) = _ from if_neg fun u => kb (isBatch_iff.trans u)]
  split
  · exact (n _ _ _ _ _ _ rfl).elim
  · split <;> exact .ret _
  · exact .ret _
theorem seen_map {g : Fix G} (f : α → β) (p : Acts G α) (s) : (lefts W g i (f <$> p) s).2 = (lefts W g i p s).2 := by rw [lefts, runs_map]
namespace Both
variable (h : w.Inv m) (S : w.Sane w.s.seen)
include h S
theorem sane_first {nonces list} (bt : isBatch a.proc.t) (nm : w.Titled w.s.seen a.proc.t a.proc.parts) (mi : i ∈ everyone a.proc.t) (lg : Legible W w.g i a (.layer (.first nonces list))) :
    w.Sane (lefts W w.g i (old a.ring (a.proc.begin i (formOf W) (recsOf i a) nonces list)) w.s).2.seen := by
  have T := h.static.seen
  have S₁ {v} := S.cons T (x := .inl (.part 0 0 ⟨none, none, i, []⟩)) (v := v) (.inl ⟨rfl, rfl, rfl⟩)
  unfold Proc.begin
  rw [old_bind, old_want, left_then _ (left_hash ..)]
  split_ifs
  · exact S₁
  rw [old_bind, old_want, left_then _ (left_hash ..), old_bind, old_want, left_then _ (left_hash ..), Hush.seen]
  · refine Sane.cons T (Sane.cons T S₁ ?_) ?_
    · refine .inr ⟨nm.mono (List.subset_cons_self ..) .refl, ?_, ?_, ⟨i, mi⟩⟩ <;> rw [everyone_batch bt]
      · exact (only_only ..).symm
      · rw [placed_batch (by generalize a.proc.t = t at bt; cases t <;> first | rfl | cases bt)]
        exact List.map_congr_left fun j m => (if_pos ((mem_sort _).1 m)).symm
    · exact .inl ⟨a.proc.t, rfl, by rw [everyone_batch bt, spreadBy_batch bt]; exact lg, _, .head _⟩
  · exact .old _ ((mum_inner ..).bind fun _ => (Mum.want rfl).bind fun _ => Mum.bind (.mapM (fun _ => by exact .want (x := .pub _) rfl) _) fun _ =>
      Mum.bind (.mapM (fun _ => (Mum.want (x := .runKey ..) rfl).bind fun _ => by exact .want (x := .pub _) rfl) _) fun _ => .ret _)
theorem sane_greet {nonces cts list own} (nm : w.Titled w.s.seen a.proc.t a.proc.parts) (mi : i ∈ everyone a.proc.t) (rd : W.cts (bare a.proc.t) i own = some cts) (lg : Legible W w.g i a (.greet nonces cts list own)) :
    w.Sane (lefts W w.g i (a.greet W i nonces cts list own) w.s).2.seen := by
  have T := h.static.seen
  have S₁ {v} := S.cons T (x := .inr (.inr ⟨only (mates i a.proc.t) cts, i, a.proc.t, own⟩)) (v := v) ⟨cts, rd, rfl⟩
  unfold Seat.greet
  rw [left_then _ ((runs_wish ..).trans (does_cts ..))]
  split_ifs
  · exact S₁
  rw [old_want, left_then _ (left_hash ..), old_want, left_then _ (left_hash ..), Hush.seen]
  · exact Sane.cons T (Sane.cons T S₁ (.inr ⟨nm.mono (List.subset_cons_self ..) .refl, (only_only ..).symm,
      List.map_congr_left fun j m => (if_pos (mem_placed.1 m)).symm, ⟨i, mi⟩⟩))
      (.inl ⟨a.proc.t, rfl, lg, _, .head _⟩)
  · exact (hush_context ..).bind fun _ => (Hush.via (hush_needs _) _).bind fun _ => .ret _
theorem sane_reply {r hd tags sm list own} (ok : w.ProcOk i a a') (lv : a.proc.live) (wt : a.proc.waits) (lg : Legible W w.g i a (.layer (.reply r hd tags sm list own))) :
    w.Sane (lefts W w.g i (a.take W i armed (.layer (.reply r hd tags sm list own))) w.s).2.seen := by
  have T := h.static.seen
  obtain ⟨o, H, fo, -, -, at', -, -, -, -, em, -, -, dp, -⟩ := ok.waiting lv wt
  have er : a.proc.rid = o.x.rid := by rw [← fo.2.1]; rfl
  obtain ⟨l₁, l₂, p, l₃, l₄⟩ := lg
  have S₁ {v} := S.cons T (x := .inl (partOf a.proc i hd tags sm own)) (v := v) (.inr ⟨a.proc.th, o, H, p, rfl, at'.stood,
    by rw [← em, ← dp, ← fo.1]; exact l₃, l₄.imp (fun u => ⟨List.eq_nil_of_length_eq_zero (by omega), u.2⟩) fun u => ⟨by rintro rfl; exact u.1 dp.le, u.2⟩⟩)
  rw [take_eq lv wt, left_then _ (left_hash ..)]
  split_ifs
  · exact S₁
  rw [left_then _ (left_due (h.static.fits.seesAt (fo.2.2 ▸ at'.uses)))]
  split_ifs
  · exact S₁
  rw [left_then _ (left_hash ..), Hush.seen]
  · exact S₁.cons T (.inr ⟨i, o, H, at'.stood, by rw [← dp, ← fo.1]; exact l₁, by rw [← dp, ← fo.1, ← er]; exact l₂⟩)
  refine Hush.bind ?_ fun y => ?_
  · unfold middle; split
    · exact (Hush.old _ (mum_coins _)).bind fun _ => (Hush.old _ (mum_inner ..)).bind fun _ => .ret _
    refine Hush.bind (by split_ifs; exacts [.wish (x := .wide ..) rfl, .ret _]) fun _ => (Hush.via (hush_needs _) _).bind fun y => ?_
    split
    exacts [(hush_tags ..).bind fun _ => .ret _, .ret _]
  · unfold ending'; split
    exacts [Hush.bind (by split; exacts [.wish rfl, .ret _]) fun _ => (Hush.wish (x := .old _ (.close ..)) rfl).bind fun _ => .ret _, .ret _]
theorem sane_online {k e tags} (ok : w.ProcOk i a a') (lg : Legible W w.g i a (.layer (.online k e tags))) :
    w.Sane (lefts W w.g i (old a.ring (a.proc.take i (formOf W) (recsOf i a) armed (.online k e tags))) w.s).2.seen := by
  by_cases aw : Awaits a.proc k
  swap; · rw [online_none aw]; exact S
  obtain ⟨o, H, b, spent, ts, msg, X, y, fo, -, bg, -, -, -, -, -, sd, ph, sent, ld, -⟩ := ok.awaits aw
  have ld₀ := bg.form.1
  rw [← fo.1] at ld₀
  obtain ⟨wt, -, -, tr, s, hd, -, ec, sp, ls, -⟩ := OnBytes.Core.phase_stage ld₀ ⟨y, sent⟩
  obtain ⟨κ, wt⟩ := Option.isSome_iff_exists.1 wt
  obtain ⟨ne, rb⟩ := lg _ ph
  rw [online_some aw.1 ph wt hd, old_bind, old_want, left_then _ (left_hash ..), Hush.seen]
  swap; · exact .old _ ((mum_inner ..).bind fun _ => .ret _)
  refine S.cons h.static.seen ⟨i, o, a.proc.th, H, ts, msg, _, _, bg.1.stood, bg.2.2.2.2.2.2.2, ld, ?_⟩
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
    refine .inr ⟨by omega, W.listed (faceAt (w.P a.proc.t b ts msg X).2) (only a.proc.t.signers e), ?_⟩
    have := rb v u
    rw [Face.depth, OnBytes.Core.depth_at (h.phases.opened _ _ _ _ _ _ _ _ bg sd).2.1] at this
    dsimp only at this
    rw [shape, if_neg u, if_pos v, fc]
    erw [this]; rfl
theorem sane_take {x} (nm : w.Titled w.s.seen a.proc.t a.proc.parts) (ok : w.ProcOk i a a') (lg : Legible W w.g i a x) : w.Sane (lefts W w.g i (a.take W i armed x) w.s).2.seen := by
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
    · rw [show a.take W i armed (.layer (.reply r hd t s l o)) = pure none from (if_neg fun u => bt (isBatch_iff.trans u)).trans (if_neg c)]; exact S
  by_cases bt : isBatch a.proc.t
  swap; · rw [(take_key bt fun _ _ _ _ _ _ e => r ⟨_, _, _, _, _, _, e⟩).seen]; exact S
  rw [take_batch bt, seen_map]
  by_cases o : ∃ k e tags, x = .online k e tags
  · obtain ⟨k, e, tags, rfl⟩ := o; exact sane_online h S ok lg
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
  | drop => dsimp only; split <;> exact S
  | spoil k => exact S
  | pass => exact S
/-- Each step but a feed, where an input that is given was read. -/
theorem sane_left {x} (kp : w.Kept) (hi : i ∉ G.corrupt) (nf : ∀ p y, x ≠ .inr (.feed p y))
    (lg : ∀ p z a, x = .inr (.give p z) → (w.S.desk i).procs p = some a → Legible W w.g i a z) : w.Sane (w.left i x).2.seen := by
  rcases x with c | ⟨q, t, s, pt⟩ | ⟨q, q'⟩ | ⟨q, z⟩ | ⟨q, y⟩
  · cases c <;> exact S
  · unfold left
    rw [Desk.step]
    split
    swap; · exact S
    by_cases c : (w.S.desk i).procs q = none ∧ t.Ok ∧ i ∈ everyone t
    swap; · rw [if_neg c]; exact S
    have S₁ : w.Sane (cohorts w.g t ++ w.s.seen) := Sane.cons h.static.seen (x := .inl (cohort (target t)))
      (S.cons h.static.seen (x := .inl (cohort t.committee)) (Or.inl ⟨_, rfl⟩)) (Or.inl ⟨_, rfl⟩)
    rw [if_pos c, left_then _ (left_admits ..)]
    by_cases ad : Admitted w.g t pt
    swap; · rw [if_pos (by simpa using ad)]; exact S₁
    rw [if_neg (by simpa using ad), left_then _ ((runs_wish ..).trans (does_nonce ..)), Hush.seen]
    exacts [S₁.cons h.static.seen trivial, Hush.bind (.mapM (fun _ => by exact .wish (x := .send ..) rfl) _) fun _ => .ret _]
  · exact S
  · rcases h.procs i hi q with ⟨hl, -⟩ | ⟨a, a', hl, -, ok⟩
    · have l : w.left i (.inr (.give q z)) = (({}, w.S.desk i), w.s) := by simp only [left, Desk.step, Desk.give, hl]; rfl
      rw [l]; exact S
    have s₁ := sane_take (armed := (w.S.desk i).armed) h S (kp.1 i q a hl) ok (lg q z a rfl hl)
    rcases L : lefts W w.g i (a.take W i (w.S.desk i).armed z) w.s with ⟨_ | ⟨wd, b, y⟩, s'⟩ <;> rw [L] at s₁
    · rw [left_none hl L]; exact s₁
    · rw [left_some hl L]; exact s₁
  · exact (nf _ _ rfl).elim
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core

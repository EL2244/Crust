import Graupel.Proof.LastMessage.MirTop
import Graupel.Proof.Strong.MirLog
import Graupel.Proof.Strong.MirRight
import Graupel.Proof.Strong.Plan
open Common.Hop Graupel.LastMessage Graupel.Proof Graupel.Proof.Up Graupel.Reductions
/-! # Graupel: the simulation for the test on marks -/
noncomputable section
namespace Graupel.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Pads seals handle position hashOf val_yields val_call beside avg_under first_under first_on fix_comp)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.LastMessage (Stays Does Watched Tracks sideOk sideNote onLeft watch waveOf)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party}
open Graupel.OneMore (Picked marking)
open Graupel.Proof.Two.Up (start)
namespace Ground
variable {G : Ground F T N C} {c : Config (scheme F T N)} {l : Seen E} {H : Holding F T N} {s : Watched} {p : Picked} {w : Under E T N C}

/-- The hash d.2 is the pick that the log gives for the last message d.1. -/
def Marks (G : Ground F T N C) (c : Config (scheme F T N)) (d : (Party × Last) × Seed) : Prop := ∃ b k,
  bodiesOf F T N c.log d.1.1 d.1.2.1.rid = some b ∧
  pickVal G.ora G.table.A d.1.2.1.mu d.1.2.1.task.set d.1.2.1.rid b d.1.2.2.1 d.1.2.2.2.2 = some (some k) ∧ k.1 = d.2
structure Noted (G : Ground F T N C) (c : Config (scheme F T N)) (l : Seen E) (H : Holding F T N) (s : Watched) (p : Picked)
    (w : Under E T N C) : Prop where
  (late : G.Late c l H s w) (kept : G.Kept c l) (notes : Notes s p w.mem) (marks : ∀ d ∈ p.sent, G.Marks c d)
theorem Noted.sent (h : G.Noted c l H s p w) (apart : Apart F l) {d} (a : Sent H (s, p) d) : G.Marks c d := by
  obtain ⟨i, run, v', t, rid, v, live, a, e, hon, told, alive, lv, wv, pk, eq⟩ := a
  obtain ⟨d, z⟩ := d
  obtain rfl : d = _ := eq
  rw [h.late.rel.log] at hon
  obtain ⟨bare, m⟩ := h.late.rel.members i fun m => hon ((h.late.rel.corrupt i).2 m)
  rw [bare] at told alive
  replace told : (State.run (c.state i) run).bare = .told t rid v live := told
  obtain ⟨live₀, was, rfl⟩ : ∃ y, State.run (c.state i) run = .told t rid v y ∧
      live = fun a => (y a).map fun v => (v.1.shown, v.2) := by
    cases q : State.run (c.state i) run <;> rw [q] at told <;> cases told
    exact ⟨_, rfl, rfl⟩
  rcases m with m | m
  swap; · cases (m.2.2.2.1 run).symm.trans was
  have tie := m.runs run
  rw [was] at tie
  obtain q | ⟨-, W, o, waved, view, listed, tries⟩ := tie
  · obtain ⟨_, _, _, _, u⟩ := alive
    cases (congrArg (Option.map Batch.bare) q).symm.trans u
  obtain ⟨y, hy⟩ : ∃ y, live₀ a = some y := by cases q : live₀ a; exacts [by simp [q] at lv, ⟨_, rfl⟩]
  have try' := (tries a y hy).1
  cases wv.symm.trans (h.late.tracks.wave _ _ _ W (by rw [try']; rfl)).1
  have seeds : s.seeds ((H.numbers i).batch rid) a = o := h.late.tracks.seeds _ _ o (by rw [try']; rfl)
  have picked := pk.symm.trans (h.notes.1 _ _ y.2 (by rw [try']; rfl))
  obtain ⟨v₀, I, μ, b, o', body, seen, hv, seen', pick⟩ := h.kept.told _ _ _ _ _ _ was
  rw [m.secrets] at pick
  obtain ⟨e₁, rfl⟩ := HashInput.openers.inj (apart _ seen' _ listed (hv.symm.trans view))
  obtain ⟨-, -, rfl⟩ := HashInput.request.inj (apart _ seen _ waved.2.2.2.2 e₁)
  have task : W.task.set = t.signers := congrArg Wide.Task.set waved.2.1.task
  refine ⟨b, y.2, ?_, ?_, (Option.some.inj picked).symm⟩
  · show bodiesOf F T N c.log i (W.rid (links F T N C)) = _
    rw [← waved.2.1.2.1]; exact body
  · show pickVal G.ora G.table.A W.mu W.task.set (W.rid (links F T N C)) b (s.seeds _ a) a = _
    rw [task, ← waved.2.1.2.1, seeds]; exact pick a y hy
theorem mark_move (d : G.Sound) (h : G.Noted c l H s p w) (x : Move (scheme F T N))
    (Φ : x.Reply × Config (scheme F T N) × Seen E → ℝ≥0∞) (Φ')
    (dead : ∀ r c' l', ¬ Apart F l' → Φ (r, c', l') = 0)
    (next : ∀ r c' l' H' s' p' w', G.Noted c' l' H' s' p' w' → Φ (r, c', l') ≤ Φ' (r, H', ((G.pk, s'), p'), G.low.up w')) :
    avg (G.leftGame.host x (c, l)) Φ ≤ avg (G.rightMark.host x (H, ((G.pk, s), p), G.low.up w)) Φ' := by
  by_cases apart : Apart F l
  swap; · exact (move_dead apart x Φ dead).trans_le zero_le
  refine le_trans (b := avg (G.leftGame.host x (c, l)) fun r =>
      if G.Began r.2.1 r.2.2 ∧ G.Kept r.2.1 r.2.2 ∧ Stable c r.2.1 then Φ r else 0)
    (avg_le_avg fun r m => (if_pos ⟨h.late.began.move x r m, h.kept.move x r m⟩).ge) ((move_le d h.late.rel x _
      (fun r => ⨅ s' : Watched × Picked, ⨅ _ : ((H.log.events ⊆ r.2.1.log.events ∧ ∀ d ∈ s'.1.closed, d ∈ s.closed ∨ Added H r.2.1 s d) ∧
        ∀ d ∈ s'.2.sent, d ∈ p.sent ∨ Sent H (s, p) d) ∧ G.Holds s' r.2.2, Φ' (r.1, r.2.1, ((G.pk, s'.1), s'.2), r.2.2))
      (fun r c' l' u => (congrArg (ite _ · 0) (dead r c' l' u)).trans (ite_self 0)) fun r c' l' H' w' h' => ?_).trans ?_)
  · split_ifs with b
    swap; · exact zero_le
    refine le_iInf₂ fun s' ⟨⟨⟨sub, new⟩, more⟩, f⟩ => next _ _ _ _ _ _ _ ⟨⟨h', b.1, f.1.1, fun e m => h'.log ▸ ?_⟩, b.2.1, f.2, fun e m => ?_⟩
    · exact (new e m).elim (fun m => (h.late.shown e m).mono (h.late.rel.log ▸ sub)) (h.late.added apart sub)
    · obtain ⟨x, k, u, v⟩ := (more e m).elim (h.marks e) (h.sent apart)
      exact ⟨x, k, b.2.2 _ _ _ u, v⟩
  · refine le_of_le_of_eq ?_ (avg_under G.low.marked (toWide F T N C) G.side x H _ Φ').symm
    refine (avg_under G.low.beneath (toWide F T N C) G.side x H _ _).trans_le ?_
    have f : G.Holds (s, p) (G.low.up w) := ⟨⟨h.late.tracks, pk_encode⟩, h.notes⟩
    exact marked_ge (fun (r : x.Reply × Holding F T N) t => Φ' (r.1, r.2, t)) (s, p) _ (stays_both (n₁ := sideNote G.noting)
      (by rintro (_ | _) _ _ <;> rfl) (s, p) (thinning_adds x H s) (thinning_sends x H (s, p))) f

/-! ## The last step -/
/-- An excused hash is among the marks. -/
theorem Noted.excused (h : G.Noted c l H s p w) {f : Forgery types} (origin : f.origin = ⟨G.table.pk, committee T N⟩)
    (strict : G.mu f.msg ∉ (others c f.msg).map G.mu) (ex : p.Excuses G.low.R s (G.mu f.msg) f.sig.ct) :
    f.sig.ct ∈ marksVal F T N G.ora c.log f.origin f.msg := by
  obtain ⟨⟨d, z⟩, m, own, ct, all⟩ := ex
  dsimp only at own ct all
  have md := h.notes.2 _ m
  obtain ⟨b, k, body, pick, rfl⟩ := h.marks _ m
  have named {j run hd S msg a v k k' n} (ev : Event.step (S := scheme F T N) j run (.inl (.sign ⟨hd, S, msg, a⟩))
      (Output.openers v k k') n ∈ c.log.events) (u : G.mu msg = G.mu f.msg) : msg = f.msg := by_contra fun ne =>
    strict (List.mem_map.2 ⟨msg, List.mem_filterMap.2 ⟨_, ev, if_neg ne⟩, u⟩)
  obtain ⟨value, W', m', wave, -⟩ := h.late.tracks.closed d md
  obtain ⟨t', -, -, -, -, -, -, b', takes⟩ := h.late.rel.logged _ m'
  have set : d.2.1.task.set = t'.signers := by rw [wave]; exact congrArg Wide.Task.set b'.task
  let r : Request types := ⟨⟨G.table.pk, committee T N⟩, d.2.1.task.set, f.msg, .inr (d.2.1.rid, d.2.1.tries)⟩
  have did (j : Party) (mem : j ∈ d.2.1.task.set) (hon : j ∉ C) :
      Finished F T N c.log (viewOf F d.2.1, d.2.2.1, d.2.2.2.1) j r := by
    obtain ⟨run, msg, k, k', z, z', u, v, x, y⟩ := h.late.shown _ (all j (mem_sdiff.2 ⟨mem, hon⟩))
    obtain rfl := named u (v.trans own)
    exact ⟨⟨_, value⟩, run, z, z', ⟨_, _, u⟩, ⟨_, _, _, u, List.mem_singleton_self _⟩, x, y⟩
  have bad (j : Party) (mem : j ∈ C) : ¬ (model F T N).Honest c.log r.share j :=
    fun z => z.2 ⟨j, rfl, (h.late.rel.corrupt j).2 mem, fun y => y.1⟩
  have answered : AnsweredOn F T N c.log r d.2.2.1 d.2.2.2.2 := by
    refine ⟨viewOf F d.2.1, d.2.2.2.1, value, ?_, fun j mem hon => did j mem fun z => bad j z hon⟩
    unfold Model.Enough
    refine le_trans (b := #t'.signers) takes.1 (card_le_card fun j mem => mem_filter.2 ⟨?_, ?_⟩)
    · exact mem_filter.2 ⟨mem_univ _, takes.2 j mem⟩
    · by_cases z : j ∈ C
      exacts [.inr (bad j z), .inl (did j (set ▸ mem) z)]
  obtain ⟨run, msg, k₁, k₂, z, z', u, v, x, -⟩ := h.late.shown _ md
  obtain rfl := named u (v.trans own)
  have req : requestOf F T N c.log d.1 run = some (r, d.2.1.rid) := requestOf_eq h.late.rel.once u rfl
  refine List.mem_flatten.2 ⟨_, List.mem_map_of_mem x, ?_⟩
  simp only [eventVal, req, Option.elim, show bodiesOf F T N c.log d.1 d.2.1.rid = some b from body]
  refine List.mem_filterMap.2 ⟨d.2.2.2.2, List.mem_finRange _, ?_⟩
  rw [if_pos ⟨origin.symm, rfl, answered⟩, h.late.rel.pub]
  have mu : muOf (fun y => G.ora (.H y)) G.table.pk f.msg = d.2.1.mu := own.symm
  rw [mu, show pickVal G.ora G.table.A d.2.1.mu r.signers d.2.1.rid b d.2.2.1 d.2.2.2.2 = _ from pick]
  exact congrArg some ct
variable (G) in
def finMark (f : Forgery types) (s : Config (scheme F T N) × Seen E) : ℝ≥0∞ := ((Marked.ideal F T N C true).fix G.cells).fin f s
def WinsMark (G : Ground F T N C) (c : Config (scheme F T N)) (l : Seen E) (f : Forgery types) : Prop :=
  let μ := Hops.Core.muOf (hashOf G.low.top) c.log.pub.pk
  (((Sign.Valid (hashOf G.low.top) f.origin.key (f.msg, f.sig) ∧ weight f.sig.h ≤ 55) ∧
    (model F T N).Protects c.log (strictAt 4) f.origin) ∧ f.sig.ct ∉ marksVal F T N G.ora c.log f.origin f.msg) ∧
  Apart F l ∧ μ f.msg ∉ (others c f.msg).map μ
theorem mark_fin (f : Forgery types) : G.finMark f (c, l) = PMF.pure (decide (G.WinsMark c l f)) true := by
  have ora {δ : Type} (y) : Yields (fixed G.ora : Prog _ _ δ → _) (call (Oracle.H y)) (hashOf G.low.top y) := fun _ => rfl
  have cell (y) : Yields (fixed G.cells : Prog _ _ Bool → _) (call (Sum.inl (Oracle.H y))) (hashOf G.low.top y) := fun _ => rfl
  have listed : fixed G.ora ((marks F T N c.log f.origin f.msg).via (primitives F fun _ => 0)) =
      .pure (marksVal F T N G.ora c.log f.origin f.msg) :=
    (congrArg (fun q : Code E (List Bytes) => fixed G.ora (q.via (primitives F fun _ => 0))) (bind_pure _).symm).trans
      (yields_marks F T N c.log f.origin f.msg (ev := fun q => fixed G.ora (q.via (primitives F fun _ => 0))) (fun _ _ => rfl) pure)
  have test : fixed G.cells ((unmarked F T N f c).via fun z => call (Sum.inl z)) = .pure
      (((Sign.Valid (hashOf G.low.top) f.origin.key (f.msg, f.sig) ∧ weight f.sig.h ≤ 55) ∧
        (model F T N).Protects c.log (strictAt 4) f.origin) ∧ f.sig.ct ∉ marksVal F T N G.ora c.log f.origin f.msg) :=
    (fixed_inl ..).trans (Yields.fixed ((yields_then (yields_then (Sign.yields_verify ora _ _ _) _) _).bind
      (yields_then (Yields.of_fixed listed) _)))
  refine (Up.fin_on ..).trans (congrArg (· true) ((Yields.fixed ((Yields.of_fixed test).bind
    ((Sign.yields_digest cell _ _).bind (yields_then (yields_loop (Sign.yields_digest cell _) _ []) _)))).trans
      (congrArg PMF.pure ?_)))
  have join {p q r : Prop} {_ : Decidable p} {_ : Decidable q} {_ : Decidable r} (h : p ∧ q ↔ r) :
      (decide p && decide q) = decide r := by rw [Bool.eq_iff_iff]; simpa using h
  exact join (and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => h rfl, fun h _ => h⟩)
theorem mark_last (d : G.Dealt) (h : G.Noted c l H s p w) (f : Forgery types) :
    G.finMark f (c, l) ≤ G.rightMark.fin f (H, ((G.pk, s), p), G.low.up w) := by
  rw [mark_fin]
  by_cases win : G.WinsMark c l f
  swap
  · simp [win]
  obtain ⟨⟨⟨⟨valid, light⟩, prot⟩, new⟩, apart, strict⟩ := win
  have origin := h.late.rel.origin prot
  rw [h.late.rel.pub] at strict
  rw [origin] at valid
  refine (PMF.coe_le_one ..).trans (Eq.ge ((val_pure ..).trans ?_))
  rw [if_pos light]
  refine (gives_mu G.pk f.msg _ _ _ _).trans ((val_pure ..).trans ?_)
  refine (congrArg (G.low.blind.fin · _) (if_neg fun u => new (h.excused origin strict u))).trans ((G.low.blind_fin w _
    (fun x a y b => no_clash apart (h.late.rel.global.inputs x a) (h.late.rel.global.inputs y b))
      ⟨d.short, d.lists.le, h.late.rel.opened_le apart⟩ nofun).trans ?_)
  have yes : Sign.forgesOf (hashOf G.low.top) G.low.keys.table.pk (some (f.msg, f.sig)) [] = true :=
    decide_eq_true ⟨valid, List.not_mem_nil⟩
  rw [yes]
  simp
theorem mark_dead (q : Prog (Move (scheme F T N)) (Moves F T N) (Forgery types)) :
    ∀ c l, ¬ Apart F l → Hop.val G.leftGame.host G.finMark q (c, l) = 0 := by
  induction q with
  | ret a => exact fun c l u => (val_ret ..).trans ((mark_fin a).trans (by simp [show ¬ G.WinsMark c l a from fun v => u v.2.1]))
  | draw q k ih => exact fun c l u => (val_draw ..).trans ((congrArg _ (funext fun b => ih b c l u)).trans (avg_const ..))
  | ask x k ih => exact fun c l u => (val_ask ..).trans (move_dead u x _ fun r c' l' v => ih r c' l' v)
theorem mark_run (d : G.Dealt) (q : Prog (Move (scheme F T N)) (Moves F T N) (Forgery types)) : ∀ c l H s p w, G.Noted c l H s p w →
    Hop.val G.leftGame.host G.finMark q (c, l) ≤ Hop.val G.rightMark.host G.rightMark.fin q (H, ((G.pk, s), p), G.low.up w) := by
  induction q with
  | ret a => exact fun c l H s p w h => (val_ret ..).trans_le ((mark_last d h a).trans_eq (val_ret ..).symm)
  | draw q k ih =>
    exact fun c l H s p w h => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b c l H s p w h).trans_eq (val_draw ..).symm)
  | ask x k ih =>
    exact fun c l H s p w h => (val_ask ..).trans_le ((mark_move d.sound h x _ _ (fun r c' l' v => mark_dead (k r) c' l' v)
      fun r c' l' H' s' p' w' h' => ih r c' l' H' s' p' w' h').trans_eq (val_ask ..).symm)

/-! ## The first step -/
def _root_.Graupel.Mirror.unpicked : Picked := ⟨fun _ _ => none, []⟩
variable (G)
theorem mark_relay (z : Oracle) (Y pk u) : Hop.val (Up.beside G.side G.low.marked.host) Y (relay T N C z) (((pk, unwatched), unpicked), u) =
    Y (G.ora z) (((pk, unwatched), unpicked), u) := by
  have top (z Y) : Hop.val (Up.beside G.side G.low.marked.host) Y (call (Sum.inl (Wide.Call.ora z))) (((pk, unwatched), unpicked), u) =
      Y (G.below z) (((pk, unwatched), unpicked), u) :=
    (val_call (Up.beside G.side G.low.marked.host) (Sum.inl (Wide.Call.ora z)) ..).trans ((marked_ask ..).trans (below_ora ..))
  cases z
  case coinCommit tid i o => exact (val_map ..).trans (top (.inr (.coin tid i, o)) _)
  case wCommit rid a i o => exact (val_map ..).trans (top (.inr (.w rid a i, o)) _)
  case gate => exact (val_call (Up.beside G.side G.low.marked.host) (Sum.inr _) ..).trans (avg_pure ..)
  all_goals exact top ..
theorem mark_first (Y) : avg G.rightMark.first Y = avg (fixed G.low.top (start engine)) fun κ => avg (unif _) fun a =>
    avg (unif (Party × Party → Key)) fun K =>
      let z := (rosters E T N C).targets.shared ((setup E T N C).whole κ) a
      let t := Table.above ⟨κ.table.toPublic, G.ora (.expandA κ.table.rho), G.ora (.halvesSk κ.table.seed), G.ora (.halvesOk κ.table.seed)⟩
      let s := dealt F T N t z.1 K
      Y ((t, fun i => if i ∈ C then some (s i) else none), ⟨⟨t, C.toList.map .corrupt⟩, s, fun _ => ⟨0, 0⟩⟩,
        ((LastMessage.key κ.table.rho κ.table.T, unwatched), unpicked),
        (κ.table, (floor E T N C).mem), ((κ, (held E T N C, z.2), []), fun _ => .new, fun _ => none), []) := by
  refine (first_under ..).trans ((first_under ..).trans ((first_under ..).trans ((G.ops_first _).trans ?_)))
  refine congrArg _ (funext fun κ => congrArg _ (funext fun a => (val_pure ..).trans ((val_pure ..).trans ?_)))
  refine (val_bind ..).trans ((G.mark_relay ..).trans ((val_bind ..).trans ((G.mark_relay ..).trans ((val_bind ..).trans ((G.mark_relay ..).trans ?_)))))
  refine (val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun K => (val_bind ..).trans ?_)))
  exact (val_call (Up.beside G.side G.low.marked.host) (Sum.inl (Wide.Call.pass (.add 0))) ..).trans
    ((marked_ask ..).trans ((G.below_add ..).trans (val_pure ..)))
theorem mark_start (κ a K) : let G' := G.again κ a K
    G'.Noted ⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F T N κ.table (shares T κ a) K, ()⟩ []
      ⟨⟨κ.table, C.toList.map .corrupt⟩, dealt F T N κ.table
        ((rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a).1 K, fun _ => ⟨0, 0⟩⟩ unwatched unpicked (floor E T N C) := by
  refine ⟨G.late_start κ a K, ⟨fun _ _ u => (u rfl).elim, fun _ _ _ _ _ _ m => ?_, fun _ _ _ _ m => ?_, nofun, nofun, nofun, nofun⟩,
    ⟨nofun, nofun⟩, nofun⟩
  all_goals obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e
theorem mark_eq (A) : ((Marked.ideal F T N C true).fix G.cells).worth A =
    avg G.leftGame.first fun y => Hop.val G.leftGame.host G.finMark (A y.1) y.2 := worth_last ..
theorem mark_worth (A : Given E → Prog (Move (scheme F T N)) (Moves F T N) (Forgery types)) :
    (avg G.leftGame.first fun y => Hop.val G.leftGame.host G.finMark (A y.1) y.2) ≤ G.rightMark.worth A +
      avg (fixed G.low.top (start engine)) fun κ => indB (decide (¬ (rosters E T N C).Short κ κ.table)) := by
  refine (G.left_first _).trans_le (le_of_le_of_eq ?_ (congrArg (· + _) (G.mark_first _)).symm)
  rw [← Hyb.avg_add, ← keyGen_below, Hyb.avg_map]
  refine avg_le_avg fun κ m => ?_
  by_cases short : (rosters E T N C).Short κ.below κ.below.table
  swap
  · refine le_add_left (le_of_le_of_eq (b := 1) ?_ (by simp [indB, short]))
    exact (avg_le_avg fun a _ => (avg_le_avg fun K _ => (avg_le_avg fun _ _ => PMF.coe_le_one ..).trans
      (avg_const ..).le).trans (avg_const ..).le).trans (avg_const ..).le
  refine le_add_right (avg_le_avg fun a _ => avg_le_avg fun K _ => ?_)
  have d : (G.again κ a K).Dealt := ⟨fun j a b => Option.isSome_iff_exists.2 ⟨_, if_pos ⟨rfl, rfl, a, b⟩⟩, held_e.2,
    (G.again_T κ a K).symm ▸ short⟩
  have e : (fun i => if i ∈ C then some (dealt F T N κ.table (shares T κ a) K i) else none) = fun i => if i ∈ C then
      some (dealt (E := E) F T N κ.table ((rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a).1 K i) else none := by
    funext i
    split_ifs with u
    · exact congrArg (fun x : RQ => some (dealt F T N κ.table (fun _ => x) K i)) (if_pos u).symm
    · rfl
  have k := mark_run d (A (κ.table, fun i => if i ∈ C then some (dealt F T N κ.table (shares T κ a) K i) else none)) _ _ _ _ _ _
    (G.mark_start κ a K)
  have t := G.keyGen_table m
  refine le_of_eq_of_le (congrArg (fun g => Hop.val ((ideal F T N .opened C true).fix g).host (fun f (s : Config (scheme F T N) × Seen E) =>
    ((Marked.ideal F T N C true).fix g).fin f s) _ _)
    (G.again_cells κ a K).symm) (k.trans_eq ?_)
  rw [e]
  refine (congrArg (fun g => let M := ((Low.blindOn (rosters E T N C) (links F T N C) 0 G.stream g).under
      (marking (rosters E T N C) caps) fun e => e.elim).under (toWide F T N C) G.side
    Hop.val M.host M.fin _ (_, _, (_, _), (_, _), _)) (G.again_low κ a K)).trans ?_
  exact congrArg (fun t : Table => let z := (rosters E T N C).targets.shared ((setup E T N C).whole κ.below) a
    Hop.val G.rightMark.host G.rightMark.fin (A (t, fun i => if i ∈ C then some (dealt F T N t z.1 K i) else none))
      (⟨⟨t, C.toList.map .corrupt⟩, dealt F T N t z.1 K, fun _ => ⟨0, 0⟩⟩, ((LastMessage.key κ.below.table.rho κ.below.table.T, unwatched), unpicked),
        (κ.below.table, (floor E T N C).mem),
        ((κ.below, (held E T N C, z.2), []), fun _ => .new, fun _ => none), [])) t.symm
end Ground

/-! ## One family of tables for both games -/
variable (F T N C)
def storedMark : Game (Given E) (Moves F T N) (Forgery types) :=
  (toWide F T N C).comp ((marking (rosters E T N C) caps).comp
    ((Reductions.control (rosters E T N C) (links F T N C) caps Sign.Output).comp
      ((store caps (rosters E T N C) (links F T N C) 0 (fun a _ _ => a) LastMessage.valid).comp (streams' (setup E T N C) true))))
theorem mark_ge (A : Given E → Prog (Move (scheme F T N)) (Moves F T N) (Forgery types)) :
    (storedMark F T N C).chance A ≤ (Marked.wideGame F T N C).chance (Marked.watched F T N C A) := by
  rw [storedMark, chance_comp, chance_comp, chance_comp, chance_comp, Marked.wideGame,
    Wide.game, chance_comp, composes]
  exact (Moment.renames.1 ..).symm.trans_le (streamed ..)
def leftPartMark : Up.Part (Marked.ideal F T N C true) (stored F T N C).ν :=
  ⟨place F T N C, reading F T N C, place_inj F T N C, place_law F T N C⟩
def rightPartMark : Up.Part (storedMark F T N C) (stored F T N C).ν :=
  ⟨fun | .inl z => .inl z | .inr (.inl e) => e.elim | .inr (.inr z) => .inr z,
    fun | .inl _ => id | .inr (.inl e) => e.elim | .inr (.inr _) => id,
    by rintro (a | a | a) (b | b | b) h <;> first | exact a.elim | exact b.elim | (cases h <;> rfl),
    fun | .inl _ => PMF.map_id _ | .inr (.inl e) => e.elim | .inr (.inr _) => PMF.map_id _⟩
variable {F T N C} (g : (z : Joint F T N C) → (stored F T N C).V z)
theorem mark_left (κ) : (leftPartMark F T N C).pull g = (ground g κ).cells :=
  have e (z : Cell) : @Eq z.Ans (reading F T N C z (g (place F T N C z))) ((ground g κ).cells z) := congrFun (left_fix g κ) z
  funext e
theorem mark_fix (κ) : (storedMark F T N C).fix ((rightPartMark F T N C).pull g) = (ground g κ).rightMark := by
  refine (fix_comp (toWide F T N C) _ _).trans (congrArg (fun X => Up.Fix.under X (toWide F T N C) _) ((fix_comp ..).trans
    (congrArg₂ (fun X h => Up.Fix.under X (marking (rosters E T N C) caps) h) ((fix_comp ..).trans
    (congrArg₂ (fun X h => Up.Fix.under X (Reductions.control (rosters E T N C) (links F T N C) caps Sign.Output) h)
      ((fix_comp ..).trans (congrArg (Up.Fix.under _ (Two.Whole.store caps (rosters E T N C) (links F T N C) 0
        (fun (a : Sign.Output) _ _ => a) LastMessage.valid)) (funext fun z => ?_))) (funext fun e => e.elim)))
      (funext fun e => e.elim))))
  cases z <;> rfl
end Graupel.Mirror
namespace Graupel.Marked
open Graupel.Mirror Common
theorem mirrors : Mirrors := fun _ F T N C A _ _ _ => by
  have := countable_joint F T N C
  refine (Up.compare (leftPartMark F T N C) (rightPartMark F T N C) A A (longRows F T N C) fun g => ?_).trans
    (add_le_add (mark_ge F T N C A) (ENNReal.toReal_le_of_le_ofReal (by positivity) (longRows_le F T N C)))
  obtain ⟨κ, -⟩ := (fixed (fun z => g (topCell z)) (Two.Up.start engine)).support_nonempty
  rw [mark_fix g κ, long_fix g κ]
  exact (congrArg (fun h => ((ideal F T N C true).fix h).worth A) (mark_left g κ)).trans_le
    (((ground g κ).mark_eq A).trans_le ((ground g κ).mark_worth A))
end Graupel.Marked

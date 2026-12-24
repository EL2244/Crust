import Refine.Seed.Proof.BatchTop.Machine.NotesSim

/-! # Contexts and notes on both sides -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Machine

open Aeneas Aeneas.Std varve Classical Finset Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Plan Env Member Body Ctx Step Inbox Got Post Part Point Dealing Slot Host Scene Act active nameOf
  runOf frameOf countedOf seedOf context view under catchUp recorded seedsIn joinsIn trueDeal trueShare trueSlices trueRead
  keyPair capsule streamTo sharing parts dealing checked nodes valuesOf maskedOf extract slices note late)
open _root_.Seed.Phase.Real (In)
open _root_.Refine.Seed.Session (Wide rising parties present following packF unpackF setOfPoints words octets numbers sourceOf)
open _root_.Refine.Seed.SessionTop (Block ofBlock toBlock Posts fit vec ringOf ran Ct Vk Msg ctBytes tabled decoded)
open _root_.Refine.Seed.SessionTop.Proof.Machine (Bytes)
open _root_.Refine.Seed.Batch.Proof (Inv Core Many Joined Noted Under)
attribute [local irreducible] rising ofBlock toBlock List.ofFn vec keysWidth ranks squaresList

open _root_.Refine.Seed.Batch.Proof (Unjoined joinsAfter second runAfter fourth)

variable {st : setup.Setup} {G : Given st}

namespace Setting
variable {S : Setting G} (f : S.Fine)
include f

/-! ## Beside the seeds -/
section Reveal
variable (hl : S.m.last = some .reveal)
include hl
omit f in
theorem reads_noted {s : Step} (hs : s.noted) : Reads S.m s := ⟨_, hl, .inr (.inr (.inr ⟨rfl, hs⟩))⟩
theorem same_name : S.KA .join = ctxDown S.Nm S.m (S.K .join) ∧ S.KA .decide = ctxDown S.Nm S.m (S.K .decide) ∧
    S.KA .reveal = ctxDown S.Nm S.m (S.K .reveal) := by
  obtain ⟨a1, a2, a3, -⟩ := KA_reveal hl
  obtain ⟨b1, b2, b3, -⟩ := K_reveal hl
  rw [a1, a2, a3, b1, b2, b3, name_d f]
  exact ⟨rfl, rfl, rfl⟩
theorem joinsIn_down : joinsIn S.qA S.d (under S.iA (.name (nameOf S.qA S.d))).1 =
    joinsDown (joinsIn S.q S.m (under S.i (.name (nameOf S.q S.m))).1) := by
  rw [← (KA_reveal hl).1, ← (K_reveal hl).1]
  funext l
  simp only [joinsIn, joinsDown, activeA (a := S.d) rfl, activeB (n := S.m) rfl, under_one, underA_one]
  split
  swap
  · rfl
  rcases pair f (reads_noted hl (s := .join) rfl) (congrArg _ (same_name f hl).1) l with ⟨p1, p2⟩ | ⟨x', x, p1, p2, p3⟩ <;>
    rw [p1, p2]
  · rfl
  have e1 := bodyA_of (S := S) (s := .join) (l := l) p3
  have e2 := got_body (T := S.T) (y := S.y) (known := S.g.known) (m := S.m) (j := S.j) S.Nm .join l x
  simp only [Option.map_some]
  generalize bodyOf S.H st S.π S.d .join l x' = u at e1 ⊢
  generalize gotUp S.h S.T S.g.known S.m S.j .join l x = v at e2 ⊢
  obtain ⟨u, u'⟩ := u
  obtain ⟨v, v'⟩ := v
  dsimp only at e1 e2
  subst e1 e2
  rcases bodyA_join (T := S.T) (y := S.y) (m := S.m) (j := S.j) x l with ⟨h1, e⟩ | e <;> rw [e]
  · exact congrArg some (SessionTop.Proof.Machine.ofBlock_toBlock (P_bytes f.bytes p2).1 h1).symm
  · rfl
theorem unjoined_iff : Unjoined S.qA S.d S.iA ↔ Unjoined S.q S.m S.i := by
  unfold Unjoined
  rw [joinsIn_down f hl, activeA (a := S.d) rfl, activeB (n := S.m) rfl]
  refine and_congr Option.map_eq_none_iff (or_congr Iff.rfl (exists_congr fun l => and_congr_right fun _ => ?_))
  exact Option.map_eq_none_iff
theorem joinsAfter_down : joinsAfter S.qA S.d S.iA = (joinsAfter S.q S.m S.i).map joinsDown := by
  unfold joinsAfter
  rw [joinsIn_down f hl]
  by_cases c : Unjoined S.q S.m S.i
  · rw [if_pos c, if_pos ((unjoined_iff f hl).2 c)]; rfl
  · rw [if_neg c, if_neg (mt (unjoined_iff f hl).1 c)]
    show (S.m.joins.map joinsDown <|> _) = _
    cases S.m.joins <;> rfl
theorem joined_after : ∀ L ∈ joinsAfter S.q S.m S.i, Joined S.H S.A (joinsDown L) := fun L hL => by
  unfold joinsAfter at hL
  cases e : S.m.joins with
  | some M => rw [e] at hL; exact joined f L (by rw [e]; split at hL <;> exact hL)
  | none =>
    rw [e] at hL
    split at hL
    · cases hL
    obtain rfl := Option.some.inj hL
    rw [← joinsIn_down f hl]
    exact Batch.Proof.joined_of (m := S.d) (Batch.Proof.active_planOf ..) fun a =>
      ‹¬ _› ((unjoined_iff f hl).1 ⟨congrArg (Option.map joinsDown) e, .inr a⟩)
theorem run_after : contextOf st (runAfter S.qA S.d S.iA) = contextOf st (ctxDown S.Nm S.m (runAfter S.q S.m S.i)) ∧
    ((joinsAfter S.q S.m S.i).isSome → runAfter S.qA S.d S.iA = ctxDown S.Nm S.m (runAfter S.q S.m S.i)) := by
  have r := run_dn f (n := { S.m with joins := joinsAfter S.q S.m S.i }) rfl rfl (joined_after f hl)
  have e : runAfter S.qA S.d S.iA = .run (runOf S.qA (S.dn { S.m with joins := joinsAfter S.q S.m S.i })) := by
    rw [runAfter, joinsAfter_down f hl]; rfl
  rw [e]
  exact ⟨r.1, fun a => congrArg Ctx.run (Prod.ext r.1 (r.2 a))⟩
omit f hl in
theorem after_some (h : ¬ Unjoined S.q S.m S.i) : (joinsAfter S.q S.m S.i).isSome := by
  rw [joinsAfter, if_neg h]; cases S.m.joins <;> rfl
variable {R : Prop} (hR : R → ¬ Repeats S.H st (ground G) S.π S.d S.c S.t S.b)
include hR
theorem second_sim : S.Sim R (second S.qA S.d S.iA) (second S.q S.m S.i) := by
  obtain ⟨a1, a2, -⟩ := KA_reveal hl
  obtain ⟨b1, b2, -⟩ := K_reveal hl
  obtain ⟨c1, c2, -⟩ := same_name f hl
  have := note_sim f (reads_noted hl rfl) rfl c2 (.inr hl) hR
    (late_sim f (reads_noted hl rfl) rfl c1 (.inr hl) hR (sim_self f))
  rwa [a1, a2, b1, b2] at this
theorem fourth_sim (h : ¬ Unjoined S.q S.m S.i) : S.Sim R (fourth S.qA S.d S.iA) (fourth S.q S.m S.i) := by
  obtain ⟨-, -, -, a1, a2, -⟩ := KA_reveal hl
  obtain ⟨-, -, -, b1, b2, -⟩ := K_reveal hl
  have r := (run_after f hl).2 (after_some h)
  have := late_sim f (reads_noted hl (s := .state) rfl) rfl (by rw [a2, b2, r]) (.inr hl) hR
    (late_sim f (reads_noted hl (s := .deal) rfl) rfl (by rw [a1, b1, r]) (.inr hl) hR
      ((second_sim f hl hR).joins (joinsAfter S.q S.m S.i)))
  rwa [a1, a2, b1, b2, ← joinsAfter_down f hl] at this
omit hR in
/-- The digest of the noted dealings, for a state that has noted those of the late notes. -/
theorem recorded_sim {a n} (h : S.Sim R a n) (h1 : n.seen .deal = (catchUp S.q S.m S.i).seen .deal)
    (h3 : ∀ L ∈ n.joins, Joined S.H S.A (joinsDown L)) (h4 : ∀ l, (n.seen .deal l).isSome → n.joins.isSome) :
    recorded S.qA a = recorded S.q n := by
  obtain ⟨_, e⟩ := S.H_eq
  have ea : recorded S.qA a = recorded S.qA (S.dn n) := by rw [h.eq]; rfl
  rw [ea]
  unfold recorded
  rw [activeA (a := S.dn n) h.out, activeB h.out]
  refine (counted_is e f.ok _ fun l hp => if_neg fun k => hp (mem_parties k)).trans ?_
  rw [(run_dn f h.batch h.out h3).1, q_counted]
  refine congrArg (fun u => S.h (.counted (_, u))) (funext fun l => ?_)
  by_cases hA : l ∈ S.A
  swap
  · rw [if_neg hA, if_neg hA]; rfl
  rw [if_pos hA, if_pos hA]
  rcases h.notes.cases f h.out h.squares .deal l with ⟨c1, c2, -⟩ | ⟨x, k, c1, -, -, -, c2, c3, -⟩
  · rw [c1, c2]; rfl
  have lc : (catchUp S.q S.m S.i).last ≠ none := by
    obtain ⟨_, _, u, -⟩ := Batch.Proof.catchUp_shape S.q S.m S.i
    rw [u]; exact hl ▸ nofun
  have jk : junk S.T S.Nm S.vk S.j S.b S.y S.g l = match n.seen .deal l with
      | some (_, .malformed ..) => some x.id | _ => none := by
    unfold junk
    dsimp only
    rw [if_pos hl, ← h1, BatchTop.trailTo, if_neg lc]
    dsimp only
    rw [← h1, c2, Option.isSome_some, if_pos rfl, show (S.t.first .deal l <|> _) = some x from c1]
    split <;> simp_all
  rw [c2] at jk
  rw [c2, c3]
  rcases bodyA_deal (T := S.T) (y := S.y) (m := S.m) (j := S.j) x l with ⟨d, u, cn⟩ | u <;> rw [u] at jk ⊢
  · exact congrArg some ((if_neg (by rw [jk]; nofun)).trans
      (id_dn f (hl ▸ nofun) h.batch h.out h3 (h4 l (by rw [c2]; rfl)) hA cn))
  · exact congrArg some (if_pos jk)
omit hR in
theorem recorded_down : recorded S.qA (catchUp S.qA S.d S.iA) = recorded S.q (catchUp S.q S.m S.i) := by
  obtain ⟨_, _, e, e'⟩ := Batch.Proof.catchUp_shape S.q S.m S.i
  by_cases c : Unjoined S.q S.m S.i
  · obtain ⟨_, _, u, u'⟩ := Batch.Proof.second_shape S.q S.m S.i
    rw [Batch.Proof.catchUp_first, if_pos ((unjoined_iff f hl).2 c), Batch.Proof.catchUp_first S.q, if_pos c]
    refine recorded_sim f hl (second_sim f hl (R := False) nofun) (by rw [Batch.Proof.catchUp_first, if_pos c]) ?_ fun l k => ?_
    · rw [u]; exact joined f
    · rw [u] at k ⊢
      dsimp only at k
      rw [u'] at k
      cases g : S.t.first .deal l with
      | none => rw [f.good.unseen _ l g] at k; cases k
      | some x => exact (first_noted f g).2.2 rfl
  · obtain ⟨_, _, u, -⟩ := Batch.Proof.fourth_shape S.q S.m S.i
    rw [Batch.Proof.recorded_fourth _ _ _ c, Batch.Proof.recorded_fourth _ _ _ (mt (unjoined_iff f hl).1 c)]
    refine recorded_sim f hl (fourth_sim f hl (R := False) nofun c) ?_ ?_ fun l _ => ?_
    · rw [e]; exact (e'.trans (if_neg c)).symm
    · rw [u]; exact joined_after f hl
    · rw [u]; exact after_some c
omit hR in
theorem same_counted : S.KA .spread = ctxDown S.Nm S.m (S.K .spread) ∧ S.KA .gather = ctxDown S.Nm S.m (S.K .gather) := by
  obtain ⟨-, -, -, -, -, a1, a2⟩ := KA_reveal hl
  obtain ⟨-, -, -, -, -, b1, b2⟩ := K_reveal hl
  rw [a1, a2, b1, b2, recorded_down f hl]
  exact ⟨rfl, rfl⟩
theorem catchUp_sim : S.Sim R (catchUp S.qA S.d S.iA) (catchUp S.q S.m S.i) := by
  by_cases c : Unjoined S.q S.m S.i
  · rw [Batch.Proof.catchUp_first, if_pos ((unjoined_iff f hl).2 c), Batch.Proof.catchUp_first S.q, if_pos c]
    exact second_sim f hl hR
  have c' := mt (unjoined_iff f hl).1 c
  obtain ⟨-, -, -, -, -, a1, a2⟩ := KA_reveal hl
  obtain ⟨-, -, -, -, -, b1, b2⟩ := K_reveal hl
  obtain ⟨c1, c2⟩ := same_counted f hl
  have := note_sim f (reads_noted hl rfl) rfl c2 (.inr hl) hR
    (late_sim f (reads_noted hl rfl) rfl c1 (.inr hl) hR (fourth_sim f hl hR c))
  rw [a1, a2, b1, b2, Batch.Proof.recorded_fourth _ _ _ c, Batch.Proof.recorded_fourth _ _ _ c'] at this
  rw [Batch.Proof.catchUp_first, if_neg c', Batch.Proof.catchUp_first S.q, if_neg c]
  exact this
end Reveal

omit f in
theorem reads_some {s} (hs : Reads S.m s) : S.m.last ≠ none := let ⟨_, h, _⟩ := hs; by rw [Option.mem_def.1 h]; nofun
theorem context_both {s} (hs : Reads S.m s) : contextOf st (S.KA s) = contextOf st (ctxDown S.Nm S.m (S.K s)) ∧
    ((s ≠ .deal ∧ s ≠ .state) ∨ (if S.m.last = some .reveal then catchUp S.q S.m S.i else S.m).joins.isSome →
      S.KA s = ctxDown S.Nm S.m (S.K s)) := by
  by_cases hl : S.m.last = some .reveal
  swap
  · rw [K_early hl, KA_early hl, if_neg hl]; exact early_context f hl (reads_some hs) s
  obtain ⟨c1, c2, c3⟩ := same_name f hl
  obtain ⟨c4, c5⟩ := same_counted f hl
  obtain ⟨-, -, -, a1, a2, -⟩ := KA_reveal hl
  obtain ⟨-, -, -, b1, b2, -⟩ := K_reveal hl
  obtain ⟨_, _, e, -⟩ := Batch.Proof.catchUp_shape S.q S.m S.i
  have r := run_after f hl
  rw [if_pos hl, e]
  obtain ⟨u, hu, k⟩ := hs
  obtain rfl := Option.some.inj (hl.symm.trans hu)
  cases s
  case join => exact ⟨congrArg _ c1, fun _ => c1⟩
  case decide => exact ⟨congrArg _ c2, fun _ => c2⟩
  case reveal => exact ⟨congrArg _ c3, fun _ => c3⟩
  case spread => exact ⟨congrArg _ c4, fun _ => c4⟩
  case gather => exact ⟨congrArg _ c5, fun _ => c5⟩
  case deal => rw [a1, b1]; exact ⟨r.1, fun a => r.2 (a.resolve_left fun a => a.1 rfl)⟩
  case state => rw [a2, b2]; exact ⟨r.1, fun a => r.2 (a.resolve_left fun a => a.2 rfl)⟩
  all_goals simp [Step.noted] at k
/-- The contexts under which the round reads have one digest on both sides, and are one context but for a run with no
joins. -/
theorem context_digest {s} (hs : Reads S.m s) : contextOf st (S.KA s) = contextOf st (ctxDown S.Nm S.m (S.K s)) :=
  (context_both f hs).1
theorem context_same {s} (hs : Reads S.m s)
    (h : (s ≠ .deal ∧ s ≠ .state) ∨ (if S.m.last = some .reveal then catchUp S.q S.m S.i else S.m).joins.isSome) :
    S.KA s = ctxDown S.Nm S.m (S.K s) := (context_both f hs).2 h
/-- Before a seed leaves, the member reads each step's posts under its context. -/
theorem view_up (h : S.m.last ≠ some .reveal) (s l) : S.X s l = (S.P s l).map (gotUp S.h S.T S.g.known S.m S.j s l) := by
  rw [← under_one, K_early h]; rfl
omit f in
theorem viewA (h : S.m.last ≠ some .reveal) (s l) : S.XA s l = (S.PA s l).map (bodyOf S.H st S.π S.d s l) := by
  rw [← underA_one, KA_early h]; rfl
theorem view_down (h : S.m.last ≠ some .reveal) {s} (hs : Reads S.m s) (l) :
    (S.XA s l).map (·.1) = (S.P s l).map (bodyA S.T S.y S.m S.j s l) := by
  rw [viewA h]
  rcases pair f hs (context_digest f hs) l with ⟨p1, p2⟩ | ⟨x', x, p1, p2, p3⟩ <;> rw [p1, p2]
  · rfl
  · exact congrArg some (bodyA_of p3)
theorem view_same (h : S.m.last ≠ some .join ∧ S.m.last ≠ some .reveal) {s} (hs : Reads S.m s) (l) :
    S.XA s l = (S.P s l).map (bodyOf S.H st S.π S.d s l) := by
  rw [viewA h.2, show S.PA s l = S.P s l from posts_same f h hs (context_digest f hs) l]
theorem last_sim {R : Prop} (hR : R → ¬ Repeats S.H st (ground G) S.π S.d S.c S.t S.b) {s} (hl : S.m.last = some s)
    (hs : s.noted) : S.Sim R (note S.qA S.d S.iA (context S.qA S.d s) s) (note S.q S.m S.i (context S.q S.m s) s) := by
  have h : S.m.last ≠ some .reveal := by rw [hl]; rintro ⟨⟩; cases hs
  have r : Reads S.m s := ⟨s, hl, .inl rfl⟩
  have I := inv_rest f
  have hp : S.t.posted = some s := (I.posted h).trans hl
  have k : S.KA s = ctxDown S.Nm S.m (S.K s) := context_same f r (by
    rw [if_neg h]
    by_cases c : s ≠ .deal ∧ s ≠ .state
    · exact .inl c
    have c' : s = .deal ∨ s = .state := by rwa [not_and_or, not_not, not_not] at c
    have := I.framed (c'.elim (fun e => .inl (e ▸ hp)) fun e => .inr (.inl (e ▸ hp)))
    exact .inr (by simpa [d, down, bare] using this))
  rw [← K_early h, ← KA_early h]
  exact note_sim f r hs k (.inl hl) hR (sim_self f)
theorem note_down (hr : ¬ Repeats S.H st (ground G) S.π S.d S.c S.t S.b) {s} (hl : S.m.last = some s) (hs : s.noted) :
    note S.qA S.d S.iA (context S.qA S.d s) s = S.dn (note S.q S.m S.i (context S.q S.m s) s) :=
  (last_sim f (R := True) (fun _ => hr) hl hs).full trivial
/-- The late notes agree but for the marks of second posts, and on these too if no post repeats a digest. -/
theorem catchUp_seen (hl : S.m.last = some .reveal) :
    catchUp S.qA S.d S.iA = { S.dn (catchUp S.q S.m S.i) with twice := (catchUp S.qA S.d S.iA).twice } :=
  (catchUp_sim f hl (R := False) nofun).eq
theorem catchUp_down (hr : ¬ Repeats S.H st (ground G) S.π S.d S.c S.t S.b) (hl : S.m.last = some .reveal) :
    catchUp S.qA S.d S.iA = S.dn (catchUp S.q S.m S.i) := (catchUp_sim f hl (R := True) fun _ => hr).full trivial
theorem catchUp_joined (hl : S.m.last = some .reveal) : ∀ L ∈ (catchUp S.q S.m S.i).joins, Joined S.H S.A (joinsDown L) := by
  obtain ⟨_, _, e, -⟩ := Batch.Proof.catchUp_shape S.q S.m S.i
  rw [e]; exact joined_after f hl
theorem seeds_down (hl : S.m.last = some .reveal) : seedsIn S.qA S.d S.XA = seedsIn S.q S.m S.X := by
  have eA : S.XA .reveal = (under S.iA (S.KA .reveal)).1 .reveal := by rw [(KA_reveal hl).2.2.1]; rfl
  have eB : S.X .reveal = (under S.i (S.K .reveal)).1 .reveal := by rw [(K_reveal hl).2.2.1]; rfl
  funext l
  simp only [seedsIn, activeA (a := S.d) rfl, activeB (n := S.m) rfl, eA, eB, under_one, underA_one]
  split
  swap
  · rfl
  rcases pair f (s := .reveal) ⟨_, hl, .inl rfl⟩ (congrArg _ (same_name f hl).2.2) l with ⟨p1, p2⟩ | ⟨x', x, p1, p2, p3⟩ <;>
    rw [p1, p2]
  · rfl
  have e1 := bodyA_of (S := S) (s := .reveal) (l := l) p3
  have e2 := got_body (T := S.T) (y := S.y) (known := S.g.known) (m := S.m) (j := S.j) S.Nm .reveal l x
  simp only [Option.map_some]
  generalize bodyOf S.H st S.π S.d .reveal l x' = u at e1 ⊢
  generalize gotUp S.h S.T S.g.known S.m S.j .reveal l x = v at e2 ⊢
  obtain ⟨u, u'⟩ := u
  obtain ⟨v, v'⟩ := v
  dsimp only at e1 e2
  subst e1 e2
  rcases bodyA_reveal (T := S.T) (y := S.y) (m := S.m) (j := S.j) x l with ⟨u, e⟩ | e <;> rw [e] <;> rfl
theorem notes_note {s} (hl : S.m.last = some s) (hs : s.noted) : S.Notes (note S.q S.m S.i (context S.q S.m s) s) :=
  (last_sim f (R := False) nofun hl hs).notes
theorem notes_catchUp (hl : S.m.last = some .reveal) : S.Notes (catchUp S.q S.m S.i) :=
  (catchUp_sim f hl (R := False) nofun).notes
/-- The trails after the round differ in parts alone, and the game's trail gives the same state. -/
theorem trail_alike {m' : Member F (τ G)} (hn : S.Notes m') (hl : m'.last ≠ none) :
    Alike (Batch.trailTo S.H st (ground G) S.π S.d S.c S.t S.b (S.dn m')) (S.trailTo m') := by
  rw [trailTo, BatchTop.trailTo, if_neg hl]
  refine ⟨rfl, rfl, fun s l => ?_⟩
  simp only [Batch.trailTo]
  cases e : S.t.first s l with
  | some x => rfl
  | none =>
    rcases (hn s l).2 e with v | ⟨x, hx, -, k, v⟩
    · simp [dn, down, v]
    · have : ((S.dn m').seen s l).isSome := by simp [dn, down, v, e, Option.mem_def.1 hx]
      rw [if_pos this, v, Option.isSome_some, if_pos rfl]
      exact posts_alike f (P_active hx).2 (congrArg _ k) l
theorem dn_trail {m' : Member F (τ G)} (hn : S.Notes m') (hl : m'.last ≠ none) :
    S.dn m' = down S.h S.T S.Nm [] m' (S.trailTo m') S.j := by
  rw [dn, down_known, trailTo, BatchTop.trailTo, if_neg hl]
  refine congrArg (fun u => ({ bare m' with seen := u } : Member F (types st))) (funext fun s => funext fun l => ?_)
  dsimp only
  cases m'.seen s l <;> rfl
end Setting

end Refine.Seed.BatchTop.Proof.Machine

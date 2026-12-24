import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreSane
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreRelog
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreReplyA
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreJoinStart
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFed
/-! # A step on bytes is the step on the input that both sides read -/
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
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (readAt auditOn replyOf markOf listOf innerOf)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core.Both (entry_of)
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
    · rw [seatRead, if_pos (e₁ ▸ bt), readAt, e₁, e₂, e₃, e₄]; rfl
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
  refine .inr ⟨c₂, fun e => ?_⟩
  beta_reduce
  rw [show keyForm W i t d a.proc.rid e y = _ from (if_neg c₁).trans (if_neg c₂)]; split
  exacts [.inr ⟨_, _, _, _, _, rfl⟩, .inl rfl]
namespace Both
theorem truly_nothing (c c' : Seat G) (k) (x : Given G) : (truly i c c' k x .nothing : Work W _) = pure .nothing := by
  rcases x with x | _
  · cases x <;> rfl
  · rfl
/-- The run p ends as q does, but for the log of hashes. -/
def Alike (p q : PMF ((Said G × Books W) × Under G)) : Prop := ∀ y B σ, q = .pure ((y, B), σ) → ∃ l, Akin l B.chest.seen ∧ p = .pure ((y, logged' l B), σ)
theorem Alike.of_eq {p q : PMF ((Said G × Books W) × Under G)} (e : p = q) : Alike p q := fun _ B _ h => ⟨B.chest.seen, .refl _, e.trans h⟩
/-- On the input x the shadow c says nothing, ends as o, and logs no identifier or nonce. -/
def Mute (w : Both W) (i : Party G) (c : Seat G) (o : Option (Seat G)) (x : Given G) : Prop := ∃ l, Akin l w.B.chest.seen ∧
  mocks w.g w.B i (c.take W i (w.B.desk i).armed x) w.B.chest w.σ = .pure ((o.map (.nothing, ·, none), { w.B.chest with seen := l }), w.σ)
theorem Mute.of {c x} {o : Option (Seat G)} (e : c.take W i (w.B.desk i).armed x = pure (o.map (.nothing, ·, none))) : w.Mute i c o x := ⟨_, .refl _, by rw [e]; exact mocks_pure ..⟩
theorem giving_same {x x'} {o : Option (Seat G)} (hr : (w.B.desk i).procs p = some a') (r : w.Mute i (w.B.mended i a') o x) (r' : w.Mute i (w.B.mended i a') o x') :
    Alike (acts w.g (giving i (.inr (.give p x'))) w.B w.σ) (acts w.g (giving i (.inr (.give p x))) w.B w.σ) := by
  let y : Said G × Desk G := o.elim ({}, w.mendedDesk i) fun b =>
    (spoke' .nothing (w.B.mended i a') b none, placed (w.mendedDesk i) p (some (aged (w.B.mended i a') b)))
  have one {x c} (r : mocks w.g w.B i ((w.B.mended i a').take W i (w.B.desk i).armed x) w.B.chest w.σ = .pure ((o.map (.nothing, ·, none), c), w.σ)) :
      acts w.g (giving i (.inr (.give p x))) w.B w.σ = .pure ((y.1, { w.B with desk := update w.B.desk i y.2, chest := c }), w.σ) := by
    have r' : mocks w.g w.B i ((w.mendedDesk i).step W i (.inr (.give p x))) w.B.chest w.σ = .pure (((y.1, y.2), c), w.σ) := by
      simp only [Desk.step, Desk.give, hr, Option.map_some]
      rw [mocks_then _ r]; cases o <;> exact mocks_pure ..
    rw [acts_give hr r']
    cases o <;> simp only [y, Option.elim, hr, Option.map_some, update_self, truly_nothing] <;> exact (acts_then _ (acts_pure ..)).trans (acts_pure ..)
  obtain ⟨l, A, r⟩ := r; obtain ⟨l', A', r'⟩ := r'
  intro _ _ _ e
  cases pure_inj ((one r).symm.trans e)
  exact ⟨l', A'.trans A.symm, one r'⟩
theorem reads_same (h : w.Inv m) (A : w.s.Good) (hr : (w.B.desk i).procs p = some a') (ok : w.ProcOk i a a') (y : Feed) :
    Alike (acts w.g (giving i (.inr (.give p (seatRead W w.g i (w.B.mended i a') y)))) w.B w.σ)
      (acts w.g (giving i (.inr (.give p (seatRead W w.g i a y)))) w.B w.σ) := by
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
  · have no (x) : c.take W i (w.B.desk i).armed x = pure none := by
      have dead : ¬ c.proc.live := el ▸ lv
      rcases x with x | _
      swap; · exact if_neg fun u => dead u.1
      by_cases bt : isBatch c.proc.t
      · rw [take_batch bt]; unfold Proc.take; rw [if_pos dead]; rfl
      · refine (if_neg fun u => bt (isBatch_iff.trans u)).trans ?_
        split
        exacts [if_neg fun u => dead u.1, if_neg fun u => dead u.1, rfl]
    refine giving_same (o := none) hr ?_ ?_ <;> rw [e] <;> exact .of (no _)
  by_cases rp : ∃ z, y = .reply z
  swap
  · refine .of_eq (congrArg (fun x => acts w.g (giving i (.inr (.give p x))) w.B w.σ) ?_)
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
      simp only [filed, readAt, Proc.reads, et]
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
  · rw [rd' c et dp er rd, rd' a rfl rfl rfl rfl, same]; exact .of_eq rfl
  rw [rd' c et dp er rd, rd' a rfl rfl rfl rfl]
  have drop (u : c.proc.depth = 0 ∨ c.proc.waits) : c.take W i (w.B.desk i).armed (.layer .drop) = pure (some (.nothing, dropOf c, none)) := by
    by_cases bt : isBatch c.proc.t
    · rw [take_batch bt, Proc.take, if_neg (by rw [el]; exact not_not.2 lv), if_pos u]; rfl
    · exact (if_neg fun u => bt (isBatch_iff.trans u)).trans (if_pos ⟨el ▸ lv, u⟩)
  by_cases wa : a.proc.waits
  swap
  · have no (en) : c.take W i (w.B.desk i).armed (F en) = pure none := by
      by_cases bt : isBatch c.proc.t
      · obtain v | ⟨_, _, _, _, _, v⟩ := form en <;> rw [v, take_batch bt] <;> simp [Proc.take, wt, wa, dp, c₃]
      · obtain v | ⟨_, _, _, _, _, v⟩ := form en <;> rw [v] <;> refine (if_neg fun u => bt (isBatch_iff.trans u)).trans (if_neg fun u => ?_)
        exacts [u.2.elim (fun q => c₃ (dp ▸ q)) fun q => wa (wt ▸ q), wa (wt ▸ u.2)]
    refine giving_same (o := none) hr ?_ ?_ <;> rw [e] <;> exact .of (no _)
  obtain ⟨o, H, fo, -, -, at', -, -, -, -, em, sn, -, dH, nil, gave, -⟩ := ok.waiting lv wa
  by_cases du : dueIn w.g w.K w.B i c mk
  swap
  · have no (en) : w.Mute i c (some (dropOf c)) (F en) := by
      obtain v | ⟨_, _, _, _, _, v⟩ := form en <;> rw [v]
      · exact .of (drop (.inr (wt ▸ wa)))
      · refine ⟨_, ?_, right_bad (el ▸ lv) (wt ▸ wa) h.static.shown (by rw [sh.1, fo.2.2]; exact h.static.uses at'.uses) (.inr (.inl du))⟩
        exact ⟨fun _ _ _ => by simp, fun _ _ => by simp⟩
    refine giving_same (o := some (dropOf c)) hr ?_ ?_ <;> rw [e] <;> exact no _
  obtain ⟨z, lz, ez⟩ := (sn.stage at'.2.2.1 at'.mem).2.2.2.2.2.2.2.2.2.1
  rw [← em] at lz
  have sp : w.Spoke a.proc.th i (w.msg o H) := by
    by_cases n : H = []
    · exact nil n
    rw [dueIn, if_neg (by rw [dp, dH]; simpa using n), eh, et, dp, dH, sh.1, fo.1, fo.2.2] at du
    exact (h.spoken A at' n (.inr ⟨gave n, du.1⟩)).1
  have := lastOf_mended (i := i) ok.1 (b := w.B) lz (by rw [ez]; exact sp)
  rw [e, show lastOf a.proc.memory 0 = some z from lz] at this
  rw [entry_of this, entry_of lz]; exact .of_eq rfl

/-! ## One step -/
/-- A step keeps the tasks of the processes but at a start that passes its tests, and keeps each share that it stores under its name. -/
theorem desk_step (w : Both W) (i x) : let y := (w.left i x).1
    (∀ q c, y.2.procs q = some c → (∃ q' c', (w.S.desk i).procs q' = some c' ∧ c.proc.t = c'.proc.t ∧ c.proc.parts = c'.proc.parts) ∨
      Admitted w.g c.proc.t c.proc.parts ∧ cohorts w.g c.proc.t ⊆ (w.left i x).2.seen ∧ (∃ z, heldIn W (w.S.desk i).named i c.proc.t c.proc.parts = some z) ∧
      y.1.trusts = if i ∈ c.proc.t.parties then none else (W.shape c.proc.parts c.proc.t.committee (target c.proc.t)).bind fun x => (keyIn c.proc.t).map (x.2, ·)) ∧
    ∀ key ∈ y.1.stored, ∃ z, (y.1.name, key, z) ∈ y.2.named := by
  let d := w.S.desk i
  let P (y : Said G × Desk G) : Prop := (∀ q c, y.2.procs q = some c → ∃ q' c', d.procs q' = some c' ∧ c.proc.t = c'.proc.t ∧ c.proc.parts = c'.proc.parts) ∧
    ∀ key ∈ y.1.stored, ∃ z, (y.1.name, key, z) ∈ y.2.named
  have same : P ({}, d) := ⟨fun q c u => ⟨q, c, u, rfl, rfl⟩, nofun⟩
  have fin {x} (h : P (w.left i x).1) := And.intro (fun q c u => Or.inl (b := Admitted w.g c.proc.t c.proc.parts ∧ cohorts w.g c.proc.t ⊆ (w.left i x).2.seen ∧
    (∃ z, heldIn W (w.S.desk i).named i c.proc.t c.proc.parts = some z) ∧ (w.left i x).1.1.trusts = if i ∈ c.proc.t.parties then none else
      (W.shape c.proc.parts c.proc.t.committee (target c.proc.t)).bind fun x => (keyIn c.proc.t).map (x.2, ·)) (h.1 q c u)) h.2
  have give (p x) : Leaves P (d.give W i p x) := by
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
  rcases x with c | ⟨q, t, s, pt⟩ | ⟨q, q'⟩ | ⟨q, z⟩ | ⟨q, y⟩
  · cases c <;> exact fin same
  · rcases e : d.holds W i t pt with _ | y
    · exact fin (by rw [left, Desk.step, e]; exact same)
    by_cases c : d.procs q = none ∧ t.Ok ∧ i ∈ everyone t
    swap; · exact fin (by rw [left, Desk.step, e]; dsimp only; rw [if_neg c]; exact same)
    by_cases ad : Admitted w.g t pt
    swap; · exact fin (by rw [left, Desk.step, e]; dsimp only; rw [if_pos c, left_then _ (left_admits ..), if_pos (by simpa using ad)]; exact same)
    intro y'
    let tu : Option (Bytes × KeyInfo) := if i ∈ t.parties then none else (W.shape pt t.committee (target t)).bind fun x => (keyIn t).map (x.2, ·)
    let a (u : Dig) (cs : List Ct) : Seat G := ⟨{ t := t, source := s, nonce := u, parts := pt }, y.2, y.1, fun j => (((Moves.placed t (mates i t)).zip cs).lookup j).getD 0⟩
    have L : ∃ u cs, ∃ s' : Mid G, cohorts w.g t ⊆ s'.seen ∧ w.left i (.inr (.start q t s pt)) =
        ((({ word := .nonce u, cts := cs, trusts := tu } : Said G), { d with procs := update d.procs q (some (a u cs)) }), s') := by
      rw [left, Desk.step, e]; dsimp only
      rw [if_pos c, left_then _ (left_admits ..), if_neg (by simpa using ad), left_then _ ((runs_wish ..).trans (does_nonce ..)), lefts, runs_bind]
      exact ⟨_, _, _, fun _ m => (holds_runs _ _ _).seen (.tail _ (List.mem_append_left _ m)), rfl⟩
    obtain ⟨u, cs, s', sub, L⟩ := L
    simp only [y', L]
    refine ⟨fun p c v => ?_, nofun⟩
    by_cases k : p = q
    · subst k; rw [update_self] at v; cases v; exact .inr ⟨ad, sub, ⟨y, e⟩, rfl⟩
    · rw [update_of_ne k] at v; exact .inl ⟨p, c, v, rfl, rfl⟩
  · refine fin ⟨fun p c v => ?_, nofun⟩
    replace v : (if d.procs q' = none then { d with procs := update d.procs q' (d.procs q) } else d).procs p = some c := v
    split_ifs at v
    · by_cases k : p = q'
      · subst k; dsimp only at v; rw [update_self] at v; exact ⟨q, c, v, rfl, rfl⟩
      · dsimp only at v; rw [update_of_ne k] at v; exact ⟨p, c, v, rfl, rfl⟩
    · exact ⟨p, c, v, rfl, rfl⟩
  · exact fin (leaves_runs (give q z) _)
  · refine fin (leaves_runs (P := P) (p := d.step W i (.inr (.feed q y))) ?_ _)
    rw [Desk.step]
    refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (give ..) fun _ u => ?_
    exact u
theorem onto_step (h : w.Inv m) (hi : i ∉ G.corrupt) (x) {B : Books W} {d z u us fx op} {L : Log (layered W)} :
    Onto w ⟨w.g, ⟨L, update w.S.desk i (w.left i x).1.2⟩, (w.left i x).2, B, d, z, u, us, fx, op, w.K⟩ := by
  refine .of rfl rfl (fun j => ?_) (holds_runs ..) (sends_runs _ _) (grows_runs h.static.fallen hi _ (still_desk ..).1)
  show _ <+: (update w.S.desk i (w.left i x).1.2 j).named
  by_cases c : j = i
  · subst c; rw [update_self]; exact leaves_runs (g := w.g) (i := j) (named_step (W := W) (i := j) (w.S.desk j) x) w.s
  · rw [update_of_ne c]
theorem kept_step (h : w.Inv m) (k : w.Kept) (hi : i ∉ G.corrupt) (x) (tr : Trusted (w.seats i run x).log) {B : Books W} {d z u us fx op m'}
    (J : Inv ⟨w.g, w.seats i run x, (w.left i x).2, B, d, z, u, us, fx, op, w.K⟩ m') : Kept ⟨w.g, w.seats i run x, (w.left i x).2, B, d, z, u, us, fx, op, w.K⟩ := by
  have gr := (holds_runs (W := W) (g := w.g) i ((w.S.desk i).step W i x) w.s).seen
  have V := onto_step h hi x (B := B) (d := d) (z := z) (u := u) (us := us) (fx := fx) (op := op) (L := (w.seats i run x).log)
  obtain ⟨s₁, s₂⟩ := desk_step w i x
  refine ⟨fun j p a e => ?_, fun j r x' y n e key ek => ?_⟩
  · by_cases c : j = i
    swap; · exact (k.1 j p a (by simpa only [seats, update_of_ne c] using e)).mono gr V
    subst c
    obtain ⟨q, a', e', e₁, e₂⟩ | ⟨ad, sub, ⟨y, hd⟩, tu⟩ := s₁ p a (by simpa only [seats, update_self] using e)
    · rw [e₁, e₂]; exact (k.1 j q a' e').mono gr V
    obtain ⟨name, sh, cs⟩ := heldIn_iff.1 hd
    refine Titled.mono (w := w) ⟨ad, sub, name, sh, fun key ek => ?_⟩ (fun _ => id) V
    by_cases mp : j ∈ a.proc.t.parties
    · obtain ⟨c | c, -⟩ | ⟨key', z', c, -, lk, -⟩ := cs
      · cases c.symm.trans ek
      · exact (c mp).elim
      cases c.symm.trans ek
      exact ⟨j, h.record hi (OnBytes.Core.lookup_mem lk)⟩
    · rw [if_neg mp, sh, show keyIn a.proc.t = some key from ek] at tu
      obtain ⟨j', r', x', y', n', m', st, nm⟩ := tr [] j run x _ [] w.S.log.events rfl (name, key) tu
      exact ⟨j', (show y'.name = name from nm) ▸ k.2 j' r' x' y' n' m' key st⟩
  · rcases List.mem_cons.1 e with e | e
    · obtain ⟨rfl, -, -, rfl, -⟩ := Event.step.inj e
      obtain ⟨z', mz⟩ := s₂ key ek
      exact J.record hi (y := z') (by simpa only [seats, update_self] using mz)
    obtain ⟨o, v, H, z', e₁, e₂, e₃⟩ := k.2 j r x' y n e key ek
    exact ⟨o, v, H, z', e₁, V.at' _ _ _ _ e₂, e₃⟩
theorem steps_fed (all : ∀ x, (∀ p y, x ≠ .inr (.feed p y)) → w.Steps i run x m) (h : w.Inv (m + 1)) (f : w.Fine) (hi : i ∉ G.corrupt) (x) :
    w.StepsFed i run x m := fun R cl ft bu cp => by
  have S₀ : w.Sane w.s.seen := ⟨fun _ => id, fun _ => ⟨f.1.1, f.2.1⟩⟩
  have fine {B : Books W} {d z u us fx op} (S : w.Sane (w.left i x).2.seen) (J : Inv ⟨w.g, w.seats i run x, (w.left i x).2, B, d, z, u, us, fx, op, w.K⟩ m) :
      Fine ⟨w.g, w.seats i run x, (w.left i x).2, B, d, z, u, us, fx, op, w.K⟩ :=
    ⟨⟨(S.2 R.1).1, R.2⟩, fun y my => ((S.2 R.1).2 y my).mono (fun _ => id) (onto_step h hi x), kept_step h f.2.2 hi x cp.2.2 J⟩
  by_cases nf : ∀ p y, x ≠ .inr (.feed p y)
  · have S := sane_left h S₀ f.2.2 hi nf fun p z a e _ => (cp.2.1 i run p z (w.left i x).1.1 [] (by subst e; exact .head _)).elim
    obtain ⟨B, d, z, u, us, fx, op, e, J⟩ := all x nf ⟨(S.2 R.1).1, R.2⟩ cl ft bu cp.1
    have ch : B.chest = (w.left i x).2.toChest := J.static.chest
    refine ⟨B, d, z, u, us, fx, op, Eq.trans ?_ e, ch ▸ .refl _, ?_⟩
    · rcases x with _ | _ | _ | _ | _
      exacts [rfl, rfl, rfl, rfl, (nf _ _ rfl).elim]
    · rw [show logged' (w.left i x).2.seen { B with log := _ } = _ from logged_eq ch B.chest.seen _]; exact ⟨J, fine S J⟩
  simp only [not_forall, not_not] at nf
  obtain ⟨p, y, rfl⟩ := nf
  let x : Given G := ((w.S.desk i).procs p).elim (.layer .pass) fun a => seatRead W w.g i a y
  let z := w.left i (.inr (.give p x))
  have L : w.left i (.inr (.feed p y)) = (({ z.1.1 with word := printed i (formOf W) (z.1.2.face p y) (z.1.2.byPlace i p z.1.1.word) }, z.1.2), z.2) := by
    have : lefts W w.g i (((w.S.desk i).procs p).elim (pure (.layer .pass)) fun a => a.reads W i y) w.s = (x, w.s) := by
      simp only [x]; cases (w.S.desk i).procs p
      exacts [rfl, left_reads y]
    rw [left, Desk.step, left_then _ this, lefts, runs_bind]; rfl
  have S := sane_left (x := .inr (.give p x)) h S₀ f.2.2 hi nofun fun q x' a e hl => by
    cases e; simp only [x, hl]; exact legible_read y
  replace fine := fun {B d z u us fx op} => @fine B d z u us fx op (by rw [L]; exact S)
  simp only [seats, L] at R cl ft bu cp fine ⊢
  obtain ⟨B, d, z', u, us, fx, op, e, J⟩ := all (.inr (.give p x)) nofun ⟨(S.2 R.1).1, R.2⟩ cl ft (budget_relog bu) (caps_relog cp.1)
  have ch : B.chest = z.2.toChest := J.static.chest
  have fc : (B.desk i).face p y = z.1.2.face p y := by
    have := J.procs i hi p
    simp only [seats, update_self] at this
    obtain ⟨u, u'⟩ | ⟨c, c', u, u', ok⟩ := this
    · simp only [Desk.face, u', show z.1.2.procs p = none from u]
    · simp only [Desk.face, u', show z.1.2.procs p = some c from u, Option.elim, ok.1.2.2.2.face]
  have fp (wd) : (B.desk i).byPlace i p wd = z.1.2.byPlace i p wd := by
    have := J.procs i hi p
    simp only [seats, update_self] at this
    obtain ⟨u, u'⟩ | ⟨c, c', u, u', ok⟩ := this
    · cases wd <;> simp only [Desk.byPlace, u', show z.1.2.procs p = none from u]
    · have et : c'.proc.t = c.proc.t := by rw [ok.1.2.2.1]
      cases wd <;> simp only [Desk.byPlace, u', show z.1.2.procs p = some c from u, Option.elim, et, ok.1.public.1]
  obtain ⟨x', l, A, r, e'⟩ : ∃ x' l, Akin l B.chest.seen ∧
      mocks w.g w.B i (((w.B.desk i).procs p).elim (pure (.layer .pass)) fun a => (w.B.mended i a).reads W i y) w.B.chest w.σ = .pure ((x', w.B.chest), w.σ) ∧
      acts w.g (giving i (.inr (.give p x'))) w.B w.σ = .pure ((z.1.1, logged' l B), d, z', u, us) := by
    rcases h.procs i hi p with ⟨hl, hr⟩ | ⟨a, a', hl, hr, ok⟩
    · exact ⟨x, _, .refl _, by simp only [x, hl, hr]; exact mocks_pure .., e⟩
    · obtain ⟨l, A, e'⟩ := reads_same h f.1 hr ok y z.1.1 B _ (by simpa only [z, x, hl, Option.elim] using e)
      exact ⟨_, l, A, by simp only [hr]; exact right_reads _ y, e'⟩
  refine ⟨logged' l B, d, z', u, us, fx, op, ?_, ch ▸ A, ?_⟩
  · unfold stepping
    refine (acts_then _ (acts_get ..)).trans ((acts_then _ (acts_lift _ r)).trans ?_)
    exact (acts_then _ e').trans ((acts_then _ (acts_get ..)).trans ((acts_then _ (acts_get ..)).trans (by rw [← fc, ← fp]; exact acts_pure ..)))
  · rw [logged_eq ch]; exact ⟨Inv.relog J, fine (Inv.relog J)⟩
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core

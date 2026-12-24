import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreReplyTake
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreTip
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreStore
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CorePlain
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreBack
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreReplyA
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
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (took' lastIn partOf Passes' echoIn madeBy lookup_mem)
variable {w : Both W} {m : ℕ} {i j : Party G} {run p : ℕ} {a a' b b' : Seat G} {o : Origin G} {v th : Dig} {H : Path G} {r : Broadcast G}
  {handed : Bool → Party G → Vals} {tags : Party G → Mac}

/-! # Parts of the step on a reply -/
theorem Shadow.aged (h : Shadow a a') (h' : Shadow b b') : Shadow (aged a b) (aged a' b') ∧ stamp a' b' = stamp a b :=
  ⟨⟨h'.1, h'.2.1, (h.2.2.aged h'.2.2).1⟩, (h.2.2.aged h'.2.2).2⟩
theorem Shadow.task (h : Shadow a a') : a'.proc.t = a.proc.t ∧ a'.proc.th = a.proc.th ∧ a'.proc.rid = a.proc.rid ∧ a'.proc.past = a.proc.past ∧
    a'.proc.live = a.proc.live ∧ a'.proc.sown i = a.proc.sown i := by rw [h.2.2.1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Shadow.drop (h : Shadow a a') : Shadow (dropOf a) (dropOf a') := ⟨h.1, h.2.1, h.2.2.live false⟩
theorem last_shadow {q q' : Proc G} (s : OnBytes.Core.Shadow q q') : lastAt i q' = lastAt i q := by
  have e : q'.t = q.t := by rw [s.1]
  rw [lastAt, lastAt, s.last, s.public.1, e]
theorem Shadow.gone (h : Shadow a a') {q q' : Proc G} (s : OnBytes.Core.Shadow q q') : Shadow (goneOn i a q) (goneOn i a' q') :=
  ⟨h.1, h.2.1, by rw [goneOn, goneOn, last_shadow s]; exact s.live _⟩
theorem ends_kin {y y' : Response G} (k : Kin y y') (n : ∀ m, y ≠ .sent m) (h : Shadow a a') {q q' : Proc G} (s : OnBytes.Core.Shadow q q') :
    (endsAt a' q' y').1 = (endsAt a q y).1 ∧ Shadow (endsAt a q y).2 (endsAt a' q' y').2 ∧ (∀ m, y' ≠ .sent m) ∧ (∀ z, (endsAt a q y).1 ≠ .sealed z) ∧
      ((endsAt a q y).2 = { a with proc := { q with live := false } } ∨ (endsAt a q y).2 = dropOf a ∨
        (endsAt a q y).2 = { a with proc := q } ∧ isBatch q.t ∧ ready q.memory) := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := OnBytes.Core.ends_kin k n s
  have e : q'.t = q.t := by rw [s.1]
  unfold endsAt; rw [e]; split_ifs with c
  · exact ⟨e₁, ⟨h.1, h.2.1, e₂⟩, e₃, e₄, e₅.elim (fun u => .inl (by rw [u])) fun u => .inr (.inr ⟨by rw [u.1], c, u.2⟩)⟩
  · refine ⟨?_, h.drop, e₃, fun z => by unfold confirmed; dsimp only; split <;> nofun, .inr (.inl rfl)⟩
    obtain ⟨u, v⟩ | ⟨_, _, u, v, l⟩ := s.2.phases 0 <;> simp only [confirmed, u, v]
    simp only [Option.any_some, l.result]
theorem truly_plain {key r h t s l u} {wd : Word G} (n : ∀ z, wd ≠ .sealed z) : (truly i a b key (.layer (.reply r h t s l u)) wd : Work W _) = pure wd := by
  cases wd <;> first | rfl | exact (n _ rfl).elim
theorem mem_madeOn {κ : Ring G} {y : Out G × Memory G} {c x} (e : y.1.1 = .sent c) : 
    x ∈ madeOn W i κ v 0 y ↔ i ∈ echoIn y.2 0 ∧ ∃ k, x = (κ k, i, k, v, W.said (faceOf y.2 0) i (c.entry k)) := by
  simp only [madeOn, madeBy, e]
  split_ifs with u
  · simp [u, eq_comm, formOf]
  · simp [u]
theorem madeOn_quiet {κ : Ring G} {y : Out G × Memory G} (n : ∀ c, y.1.1 ≠ .sent c) : madeOn W i κ v 0 y = [] := by
  unfold madeOn madeBy; split
  exacts [(n _ ‹_›).elim, rfl]
namespace Both
theorem left_snd {x} (hl : (w.S.desk i).procs p = some a) : (w.left i (.inr (.give p x))).2 = (lefts W w.g i (a.take W i (w.S.desk i).armed x) w.s).2 := by
  rcases e : lefts W w.g i (a.take W i (w.S.desk i).armed x) w.s with ⟨_ | ⟨wd, c, y⟩, s'⟩
  exacts [by rw [left_none hl e], by rw [left_some hl e]]
/-- An open message is said, with its tags. -/
theorem Inv.spoken (h : w.Inv m) (A : w.s.Good) (a : w.At j o v H) (ne : H ≠ []) (op : w.Open j o v H) :
    w.Spoke v j (w.msg o H) ∧ (j ∈ echoOf (w.A o H).2 → ∀ k, (o.ring k, j, k, v, W.said (faceOf (w.A o H).2 0) j ((w.msg o H).entry k)) ∈ w.B.made) := by
  obtain ⟨g, u⟩ := op.resolve_left ne
  obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 g
  obtain ⟨o', r, H', a', -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, q⟩ := h.records.view v j f a.2.1 e
  obtain ⟨rfl, rfl⟩ := At.same A.1 h.static.seen a a'
  rw [if_pos u] at q; exact ⟨q.1, q.2.1⟩
/-- On the hash of an open message the tags toward its party are the same on both sides. -/
theorem Inv.made_iff (h : w.Inv m) (A : w.s.Good) (a : w.At i o v H) (op : w.Open i o v H) (sn : w.Sent o H) (mj : j ∈ echoOf (w.A o H).2) (hj : j ∉ G.corrupt) {e} :
    (o.ring j, j, i, v, e) ∈ w.s.made ↔ (o.ring j, j, i, v, e) ∈ w.B.made := by
  refine ⟨fun u => (h.tags.mine _ _ _ _ _ hj u).elim id ?_, fun u => h.tags.theirs u⟩
  rintro ⟨o', H', a', ne, g, ec, rfl, er⟩
  obtain ⟨et, -, -, -, ln, -⟩ := a.across A.1 a'
  have ne' : H ≠ [] := fun c => ne (List.length_eq_zero_iff.1 (by rw [← ln, c]; rfl))
  rw [er]
  by_cases deep : isBatch o.t ∨ 2 ≤ H.length
  · obtain ⟨o₁, H₁, a₁, op₁, -⟩ := h.all_open A a ne' deep op j (mem_sdiff.2 ⟨(Core.Sent.stage a.2.2.1 a.mem sn).2.2.2.2.2.2.2.1 mj, a'.2.1⟩)
    obtain ⟨rfl, rfl⟩ := At.same A.1 h.static.seen a' a₁
    exact (h.spoken A a' ne op₁).2 ec i
  obtain ⟨kb, short⟩ := not_or.1 deep
  obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 g
  obtain ⟨o₁, r, H₁, a₁, -, -, s₁, -, -, -, -, -, -, -, -, -, -, -, q, -⟩ := h.records.view v j f hj e
  obtain ⟨rfl, rfl⟩ := At.same A.1 h.static.seen a' a₁
  have one : H₁ = [] := List.length_eq_zero_iff.1 (by simp at ln; omega)
  have kb' : ¬ isBatch o'.t := et ▸ kb
  have zero := ((Goes.stage kb' a'.2.2.1 a'.mem (s₁.goes kb')).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [one]; rfl)).2.1
  rw [show w.msg o' _ = _ from congrArg (fun y : Out G × Memory G => bodyOf y.1.1) (run_keyed kb').1, zero]
  exact q kb' one i
/-- More tags that were made before. -/
theorem Inv.remade (h : w.Inv m) {new} (u : ∀ y ∈ new, y ∈ w.s.made) : Inv { w with s := { w.s with made := new ++ w.s.made } } m := by
  obtain ⟨st, nm, so, sl, rc, tg, ph, rn, pr⟩ := h
  exact ⟨{ st with fits := st.fits.congr ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, fun _ => id, fun _ => id⟩ }, { nm with }, { so with }, { sl with }, { rc with }, { tg with
    mine := fun c j k v e hj q => tg.mine c j k v e hj ((List.mem_append.1 q).elim (u _) id), theirs := fun _ c => List.mem_append_right _ (tg.theirs c),
    given := fun j o v H a g c k => List.mem_append_right _ (tg.given j o v H a g c k) }, { ph with }, { rn with }, pr⟩
/-- The log of hashes, the notes on kinds and the calls for wide integers grow. -/
abbrev kinded (s : Mid G) (new : Seen G) (ks : List (Dig × Bool)) (as : List (Party G × Source × Dig)) : Notes G :=
  { notes s with seen := new ++ s.seen, kinds := ks, asked := as ++ s.asked }
section
variable {new : Seen G} {ks : List (Dig × Bool)} {as : List (Party G × Source × Dig)} (A : Seen.Apart (new ++ w.s.seen)) (tr : True' w.g new []) (no : ∀ c v, (.inr (.inl c), v) ∉ new)
  (kd : ∀ y ∈ ks, y ∈ w.s.kinds ∨ Kind (new ++ w.s.seen) y.1 y.2)
include A tr no in
theorem Inv.wide (h : w.Inv m) {x wd y} : w.Wider (kinded w.s new ks as) (w.S.log.add (.step i run x wd [])) (update w.S.desk i (placed (w.S.desk i) p none y)) :=
  { h.wider A tr (later_step ..) (recs_placed w.S.desk none y) no with
    cold := fun _ _ _ _ _ _ => id, fits := (h.static.fits.hashed h.names.roles A).congr ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, fun _ => id, fun _ => id⟩ }
include kd in
theorem Inv.kinds (h : w.Inv m) {L dS dB} (V : w.Wider (kinded w.s new ks as) L dS) : (w.ext (kinded w.s new ks as) L dS dB).Names :=
  h.names_ext V rfl rfl h.names.single (fun _ => .inl) kd (fun _ => .inl) (fun _ => .inl) (fun _ => .inl) fun _ => .inl
include A tr no kd in
/-- A step that sends nothing under a seal: the logs grow and the process moves on. -/
theorem quiet_end (h : w.Inv m) (hi : i ∉ G.corrupt) {x} {y : Said G} (n : y.stored = none) :
    let w₀ := w.grown i p (kinded w.s new ks as) (.step i run x y [])
    w₀.ProcOk i b b' → w₀.Descends i b → Inv ⟨w.g, ⟨w.S.log.add (.step i run x y []), update w.S.desk i (placed (w.S.desk i) p (some b))⟩, noted w.s (kinded w.s new ks as),
      { w.booked i p b' (noted w.s (kinded w.s new ks as)).toChest with log := w.B.log.add (.step i run x y []) }, w.d, w.z, w.u, w.used, w.fedX, w.opened, w.K⟩ m := by
  intro w₀ ok line
  have V := h.wide (i := i) (p := p) (run := run) (x := x) (wd := y) (y := none) (ks := ks) (as := as) A tr no
  have := (h.grow V (h.kinds kd V) (h.stores_grown V n)).seat (p := p) A hi ok line
  rwa [seated_grown h.static.log] at this
end
/-- A step of a process that waits in its run: what the line of its party gives. -/
theorem Inv.stepped (h : w.Inv m) (hl : (w.S.desk i).procs p = some a) (ok : w.ProcOk i a a') (lv : a.proc.live) (wt : a.proc.waits) {N x wd c st nm y y'}
    (V : w.Wider N (w.S.log.add (.step i run x ⟨wd, c, some (a.proc.t, a.proc.rid, a.proc.age), st, nm, none⟩ [])) (update w.S.desk i (placed (w.S.desk i) p none y))) :
    let w₀ := w.grown i p N (.step i run x ⟨wd, c, some (a.proc.t, a.proc.rid, a.proc.age), st, nm, none⟩ []) y y'
    w₀.Aged i a.proc.rid (a.proc.age + 1) ∧ (w₀.Line i a.proc.rid → (∀ v₀ o th H ts msg, w₀.At i o th H →
        (.inl (.opening th ts msg), v₀) ∈ w₀.s.seen → (w.B.said.lookup (v₀, i)).isSome → o.x.rid = a.proc.rid → a.proc.age < w.opened (v₀, i)) ∧
      ¬ w.B.Gave .failed a.proc.rid i ∧ ∀ v' o' H', w.B.Gave .view v' i → w₀.At i o' v' H' → o'.x.rid = a.proc.rid → H'.length + 1 ≤ a.proc.age) := by
  intro w₀
  obtain ⟨o, H, fo, -, -, at', -, -, -, ag, em, sn, age, dp, -, gave, -⟩ := ok.waiting lv wt
  have ea : ages w₀.S.log i a.proc.rid = a.proc.age :: ages w.S.log i a.proc.rid := ages_step ..
  have er₀ : o.x.rid = a.proc.rid := by rw [← fo.2.1]; rfl
  refine ⟨fun k u => ?_, fun ln => ?_⟩
  · rw [ea]; exact (Nat.lt_succ_iff_lt_or_eq.1 u).elim (fun u => .tail _ (ag k u)) fun e => e ▸ .head _
  obtain ⟨fresh, old⟩ : a.proc.age ∉ ages w.S.log i a.proc.rid ∧ w.Line i a.proc.rid := List.nodup_cons.1 (ea ▸ ln)
  refine ⟨fun v₀ o₀ th H' ts msg a₀ op s er => ?_, fun g => ?_, fun v' o' H' g a₀ er => ?_⟩
  · obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 s
    rcases h.tags.true v₀ i y at'.2.1 u with ⟨o₁, H₀, a₁, -⟩ | ⟨v₁, o₁, th₀, H₀, b₁, ts₀, m₀, X, bg, -, ld, -⟩
    · exact ((a₁.ext V).ne_led V.apart op .first).elim
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := Led.unique V.apart (V.seen bg.2.2.2.2.2.2.2) op (ld.mono V.seen) .first
    obtain ⟨rfl, rfl⟩ := At.same (w := w₀) V.apart V.true (bg.1.ext V) a₀
    obtain ⟨-, -, -, -, -, -, ag', ln'⟩ := h.phases.opened _ _ _ _ _ _ _ _ bg s
    rw [er] at ag' ln'
    by_contra c
    rcases (not_lt.1 c).lt_or_eq with c | c
    · have := ((ln' old).1 p a hl lv (by omega) rfl c).2.1
      rw [em] at this; exact (Core.Sent.stage at'.2.2.1 at'.mem sn).2.2.2.1 this
    · exact fresh (ag' _ (by omega))
  · obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 g
    obtain ⟨o₁, v, H', -, -, -, -, -, -, -, -, ag', -, bd, -⟩ := h.records.fail _ _ f at'.2.1 e
    by_cases c : a.proc.age < H'.length + 2
    · exact fresh (ag' _ c)
    · have := bd old _ _ _ (gave fun e => by subst e; simp at age; omega) at' er₀
      omega
  · obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 g
    obtain ⟨o₁, r, H₁, a₁, -, -, -, -, ag', -⟩ := h.records.view _ _ f at'.2.1 e
    obtain ⟨rfl, rfl⟩ := At.same (w := w₀) V.apart V.true (a₁.ext V) a₀
    by_contra c
    exact fresh (er ▸ ag' _ (by omega))
/-- The tests of the reply r at party i on the hash u. -/
def Tests (w : Both W) (i : Party G) (o : Origin G) (u : Dig) (r : Broadcast G) (handed : Bool → Party G → Vals) (H : Path G) : Prop :=
  ∀ y ∈ lastOf (w.A o H).2 0, let l := if y.2.2.1 then handed false else r.list
    (y.2.1 → l i = y.2.2.2.entry i) ∧ ∀ k ∈ y.1.erase i, k ∉ G.corrupt → (o.ring k, k, i, u, W.said (faceOf (w.A o H).2 0) k (l k)) ∈ w.B.made
/-- The inner step on both sides. -/
theorem Inv.inner (h : w.Inv m) (A : w.s.Good) (sh : Shadow a a') (fo : Follows i o a) (es : a.share = o.share) (sf : w.Shifted o a')
    (at' : w.At i o a.proc.th H) (em : a.proc.memory = (w.A o H).2) (sn : w.Sent o H) (dp : a.proc.depth = H.length + 1) (op : w.Open i o a.proc.th H)
    (said : w.Spoke a.proc.th i (w.msg o H)) (q : isBatch o.t → r.request.1 = []) (s : Mid G) (ed : s.made = w.s.made) :
    let a'' := w.B.mended i a'; let H' : Path G := (r, handed, th) :: H
    let y := Hop.eval (leftAns W w.g w.K i a.ring (streams w.g w.K o) a.proc.th (faceOf a.proc.memory 0) s) (stepOf W i a r handed tags (coinsOf w.g i a.proc r.sid) (wideFor w.g i a.proc th))
    let y' := Hop.eval (rightAns w.g w.K w.B i a''.ring a''.proc.th (faceOf a''.proc.memory 0)) (stepOf W i a'' r handed tags (OnBytes.Core.blank a''.proc i) 0)
    Kin y.1.1 y'.1.1 ∧ Shade y.2.1 y'.2.1 ∧ y'.2.2.map (·.1) = y.2.2.map (·.1) ∧ (¬ isBatch o.t → ∀ b ∈ y'.2.1.batch, b.own.streams = shift w.K o) ∧
      ((∀ c, y.1.1 ≠ .sent c) ∧ ¬ ready y.2.1 ∨ y.1.1 = (w.A o H').1.1 ∧ y.2.1 = (w.A o H').2 ∧ y.2.2 = w.wrote o H' ∧
        w.Tests i o a.proc.th r handed H) := by
  intro a'' H'
  have sm := sh.mended (i := i) w.B
  have st := Core.Sent.stage at'.2.2.1 at'.mem sn
  have own : Owned i a.proc.memory := em ▸ at'.1 ▸ owned_at at'.2.2.1 at'.mem
  obtain ⟨y₀, my, ey₀⟩ := st.2.2.2.2.2.2.2.2.2.1
  have last : lastOf a''.proc.memory 0 = lastOf a.proc.memory 0 := lastOf_mended sh (em ▸ my) (ey₀ ▸ said)
  have made {j e} (mj : j ∈ echoIn a.proc.memory 0) (hj : j ∉ G.corrupt) : (o.ring j, j, i, a.proc.th, e) ∈ w.s.made ↔ (o.ring j, j, i, a.proc.th, e) ∈ w.B.made :=
    h.made_iff A at' op sn (by rw [← st.2.2.2.2.2.2.2.2.1]; exact em ▸ mj) hj
  obtain ⟨t₁, t₂, t₃, -⟩ := sm.task (i := i)
  let ok : Party G → Vals → Mac → Bool := passing W w.g w.K w.s.made i o.ring a.proc.th (faceOf a.proc.memory 0)
  let ok' : Party G → Vals → Mac → Bool := passing W w.g w.K w.B.made i o.ring a.proc.th (faceOf a.proc.memory 0)
  have alike : ∀ j ∈ (echoIn a.proc.memory 0).erase i, ∀ e, ok' j e (tags j) = ok j e (tags j) := fun j mj e => decide_eq_decide.2 (and_congr_left' (or_congr_right' fun hj => (made (mem_erase.1 mj).2 hj).symm))
  have eL : leftAns W w.g w.K i a.ring (streams w.g w.K o) a.proc.th (faceOf a.proc.memory 0) s = answers (ora w.g) (streams w.g w.K o) (fun _ _ => 0) ok := by
    rw [leftAns, ed, fo.2.2]
  have eR : rightAns w.g w.K w.B i a''.ring a''.proc.th (faceOf a''.proc.memory 0) = answers (ora w.g) 0 (fun _ _ => 0) ok' := by
    rw [rightAns, sm.1, fo.2.2, t₂, sm.2.2.2.face 0]
  have tests (ps : Passes' a.proc.memory 0 i r handed tags ok) : w.Tests i o a.proc.th r handed H := fun y₁ m₁ => by
    have m₂ : y₁ ∈ lastOf a.proc.memory 0 := em ▸ m₁
    obtain ⟨u₁, u₂⟩ := ps y₁ m₂
    refine ⟨u₁, fun k mk hk => (made ?_ hk).1 (by have := (of_decide_eq_true (u₂ k mk)).1.resolve_left hk; rwa [em] at this)⟩
    rw [echoIn, show lastOf a.proc.memory 0 = some y₁ from m₂]; exact (mem_erase.1 mk).2
  have xi : o.x.i = i := at'.1
  rw [eL, eR]
  unfold stepOf
  rw [t₁, t₃, fo.1]
  by_cases kb : isBatch o.t
  · simp only [if_pos kb, eval_map]
    have rc : Seat.recs a i = mine o.recs o.x.i := by rw [mine_recs, Seat.recs, fo.1, es, Origin.recs, xi]
    have kin := OnBytes.Core.shade_step (D := formOf W) (o := ora w.g) (κ := streams w.g w.K o) (τ := fun _ _ => 0) (ok := ok)
      (c := coinsOf w.g i a.proc r.sid) (κ' := 0) (τ' := fun _ _ => 0) (ok' := ok') (c' := OnBytes.Core.blank a''.proc i) (k := 0) (y := .inr (.reply r handed tags))
      (l := Seat.recs a i) (l' := Seat.recs a'' i) sm.2.2.2 (by rw [Seat.recs, Seat.recs, t₁, List.map_map, List.map_map]; rfl) (fun _ _ _ u => by cases u; exact ⟨last, alike⟩) own
    refine ⟨kin.1, kin.2, by first | trivial | rfl, fun u => (u kb).elim, ?_⟩
    by_cases ps : Passes' a.proc.memory 0 i r handed tags ok
    · have P := OnBytes.Core.reply_pass (D := formOf W) (o := ora w.g) (κ := streams w.g w.K o) (τ := fun _ _ => 0) (l := Seat.recs a i)
        (c := coinsOf w.g i a.proc r.sid) own ps
      have cn : coinsOf w.g i a.proc r.sid = OnBytes.Core.coinsAt (seenBy w.g w.K o.x.i o.ring) o.t o.x (flat H) r := by
        rw [coinsOf, fo.1, fo.2.1]; exact if_congr (and_congr (by rw [dp, flat_nil]; simp) (by rw [xi])) rfl rfl
      have bc : w.A o H' = _ := (on_batch kb).trans (OnBytes.Core.batch_cons (e := (r, handed)) (H := flat H) (q kb))
      rw [← on_batch kb, ← em, ← cn, ← rc, OnBytes.Core.calm, ← streams_batch kb, xi] at bc
      exact .inr ⟨P.1.trans (by rw [bc]; rfl), P.2.1.trans (by rw [bc]; rfl), (wrote_batch kb).symm, tests ps⟩
    · have F := OnBytes.Core.reply_fail (D := formOf W) (o := ora w.g) (κ := streams w.g w.K o) (τ := fun _ _ => 0) (l := Seat.recs a i)
        (c := coinsOf w.g i a.proc r.sid) own ps
      refine .inl ⟨fun m u => ?_, by rw [F.2.1, em]; exact st.2.2.2.1⟩
      rcases F.1 with v | ⟨_, v⟩ <;> cases u.symm.trans v
  · simp only [if_neg kb]
    have kin := shade_replied (ω := ora w.g) (σ := streams w.g w.K o) (τ := fun _ _ => 0) (ok := ok) (σ' := 0) (τ' := fun _ _ => 0) (ok' := ok')
      (t := o.t) (share := a.share) (share' := a''.share) (rid := a.proc.rid) (wd := wideFor w.g i a.proc th) (wd' := 0) (r := r) (h := handed) (tags := tags) sm.2.2.2 own last alike
    refine ⟨kin.1, kin.2.1, kin.2.2.1, fun _ b mb => ?_, ?_⟩
    · obtain ⟨b₀, m₀, e₀⟩ := kin.2.2.2 b mb
      rw [e₀]; exact sf.mend w.B i kb b₀ m₀
    by_cases ps : Passes' a.proc.memory 0 i r handed tags ok
    · have P := replied_pass (ω := ora w.g) (σ := streams w.g w.K o) (σ' := streams w.g w.K o) (τ := fun _ _ => 0) (t := o.t)
        (share := a.share) (rid := a.proc.rid) (wd := wideFor w.g i a.proc th) own ps
      have em' : a.proc.memory = (keyRun w.g o (streams w.g w.K o) H).2.1 := em.trans (congrArg (·.2) (run_keyed kb).1)
      have kc := key_cons (e := (r, handed, th)) (sn.goes kb)
      have wi : wideAt w.g o a.proc.memory th = wideFor w.g i a.proc th := by rw [wideAt, wideFor, fo.1, ← fo.2.1]; rfl
      rw [← em', wi, ← es, xi, show o.x.rid = a.proc.rid by rw [← fo.2.1]; rfl] at kc
      obtain ⟨k₁, k₂⟩ := run_keyed (w := w) (H := H') kb
      rw [k₁, k₂, kc]
      exact .inr ⟨P.1, congrArg (·.1) P.2.1, congrArg (·.2) P.2.1, tests ps⟩
    · rw [replied_fail own ps]
      exact .inl ⟨nofun, by rw [em]; exact st.2.2.2.1⟩
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core

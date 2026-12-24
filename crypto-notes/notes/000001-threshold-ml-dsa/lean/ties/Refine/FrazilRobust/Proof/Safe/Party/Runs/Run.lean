import Refine.FrazilRobust.Proof.Safe.Party.Runs.Batch
/-! # Ready, the run for u and its pass return -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Work
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open seed_engine (Abort)
open seed_engine.keys (Keys)
open seed_engine.run (Run)
open frazil.key (Share)
open Common (Bytes)
open frazil_robust.ahead (Ahead)
open frazil_robust.batch (Layout Opening)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Batch (deg node shown preparers IsWire IsShown)
open Refine.SeedEngineFirm (Member IsCrew FirmOk deadK deadF deadP deadL)
open Refine.SeedEngineFirm.Proof.Safe (Mems now_eq)
open Refine.SeedEngineFirm.Dispute (Dying IsDead HoldsAll Carries)
open Refine.RobustRuns (On)
open Refine.FrazilRobust.Proof.Parts (source_sizes inSlotOf_le of_its_slot length_flatMap_eq length_flatMap_le)
variable {α β σ : Type} {b : Bench} {u : ℕ} {r : Run} {x : Member} {L : Layout} {O : Opening}

theorem laid_length {κ slot m count len : ℕ} {f : ℕ → List ℕ} (h : ∀ a < count, (f (κ * a + slot)).length = m * len) :
    (FrazilRobust.laid κ slot m count len f).length = m * (len * count) := by
  rw [FrazilRobust.laid, length_flatMap_eq _ _ (len * count) fun c hc => ?_, List.length_range, Nat.mul_comm]
  rw [length_flatMap_eq _ _ len fun a ha => ?_, List.length_range]
  have := Nat.mul_le_mul_right len (List.mem_range.1 hc)
  rw [List.length_take, List.length_drop, h a (List.mem_range.1 ha)]
  rw [Nat.succ_mul, Nat.mul_comm c] at this
  omega
theorem held_at {A : Ahead} (h : ∀ y < A.nonces.val.length, (heldNonce A y).isSome) {a} (m : a ∈ A.nonces.val.reduceOption.zipIdx) :
    heldNonce A a.2 = some a.1 := by
  have e : A.nonces.val = A.nonces.val.reduceOption.map some := by
    have : ∀ o ∈ A.nonces.val, o.isSome := fun o k => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem k
      simpa [heldNonce, hi] using h i hi
    generalize A.nonces.val = l at this
    induction l with
    | nil => rfl
    | cons o l ih =>
      obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.1 (this o (by simp))
      rw [List.reduceOption_cons_of_some, List.map_cons, ← ih fun o k => this o (by simp [k])]
  rw [heldNonce, e, List.getElem?_map, List.mem_zipIdx_iff_getElem?.1 m]; rfl
theorem sent_le (a : Site) (part j : ℕ) : a.sent part j ≤ 1536 := by unfold Site.sent places; split_ifs <;> omega
theorem atPass_le (hp : Robust b.group.profile) {y n} (d : b.Drew y n) (f : b.Formed y n) : (sentAtPass b y n).length ≤ 2 ^ 20 := by
  have := hp.numbers
  have := sent_le (b.site y) 0 b.me
  have := sent_le (b.site y) 1 b.me
  obtain ⟨_, -, -, -, dg⟩ := hp.row
  unfold sentAtPass
  split_ifs with m
  · have := d.2.2.2.2
    rw [if_pos m] at this
    have k := length_flatMap_le (elsK n.keys.val.val) kBytes 32 fun _ _ => by simp [kBytes]
    simp only [Shown.bytes, List.length_append]
    generalize ((elsK n.keys.val.val).flatMap kBytes).length = z at k ⊢
    simp only [Bench.centres, Site.centres, pack, le_length, List.length_map, List.length_range, bytes, nats, elsK, d.1.1, n.salt.val.property] at k ⊢
    simp; omega
  · simp only [bytes, List.length_append, List.length_map, f.2.2 m, Site.size, n.salt.val.property]
    split at dg <;> simp [dg] <;> omega
  · simp

variable [X : Ext] {aes : Cipher} (Ou : Outside aes) (hu : u < 2 ^ 62) (Li : Live b.holder u) (F : FitBench b)
include Ou hu Li F
theorem ready_goes (e : b.work.stage = .Batch r L) (h : InBatch aes b.holder.share b.holder.keys b.work.source b.work.kits.val.val.length r L x)
    (now : x.now = .Locked) (hc : ∀ x ∈ b.shelf, x.source.rid = b.work.source.rid → x.source = b.work.source) (reply : Slice U8) :
    Goes (ready r L reply) b (Stepped aes b u) := by
  have W := Ou.1.words
  have no (e) : Stepped aes b u (.error e) b := ⟨mid_self Li, fun _ c => nomatch c⟩
  obtain ⟨d, M⟩ := h.whole (.inl now)
  have B := h.plan
  have hs := F.source.1
  obtain ⟨s1, s2, s3, s4, s5⟩ := source_sizes (robust Li) hs
  have dg : b.degree = deg x.plan := by rw [Bench.degree, ← B.ok.2.2.1]; rfl
  refine asks (h.on.finish W Ou.1.cipher Ou.2.1 reply) fun ⟨o, r'⟩ k => passed (fun g q => ?_) no
  obtain ⟨y, R, p, pu, po⟩ := k g q
  have rep := Served.replied_of (x := x.mem.publics) (p ▸ pu ▸ R.store.publics) B fun _ => h.on.last (d ▸ M)
  refine .get (.inside .test (fun _ _ => demands ⟨h.kits (.inr now), rep.1, hc, fun y _ => rep.2 y, fun l m w k => ?_⟩ (.becomes ?_)) no)
  · obtain ⟨a1, a2, a3⟩ := B.verdicts l m w k
    exact dg ▸ p ▸ has_bits R (p ▸ a1) (po _ a3 ▸ h.on.kept (d ▸ M) a1.1 a2)
  generalize ht : Bench.mk _ _ _ = t
  have kin : Kin b t := ht ▸ ⟨rfl, fun x m => (List.mem_append.1 m).elim (fun k => .inr ⟨x, k, rfl⟩) fun k => .inl (by rw [List.mem_singleton.1 k])⟩
  have eh : t.holder = b.holder := ht ▸ rfl
  refine ite (fun _ => .modify (.pure ⟨mid_of Li eh (kin_trans kin (kin_ended t)), by rintro _ ⟨⟩; exact ⟨trivial, by simp⟩⟩)) fun ne => ?_
  have len := F.nonces.1.resolve_left ne
  have st := F.stage
  rw [e] at st
  obtain ⟨_, ph, rfl⟩ := spec_imp_exists (h.on.phase W)
  have all := st.2.2.2 (now ▸ ph) ne
  obtain ⟨Q, G, eq, P⟩ := opened W (firm Li) (valid Li) (serves Li) hs (len ▸ List.length_pos_iff.2 ne)
  refine .inside (P := (· = (Q, G))) (.call (by rw [eq]; exact (spec_ok _).2 fun _ q => by cases q; rfl)) ?_
    fun _ => ⟨mid_of Li eh kin, fun _ c => nomatch c⟩
  rintro _ rfl
  refine coins_then W hu (eh ▸ Li) fun c s Ls => ?_
  have mid : Mid b u { t with holder.signer := s } := ⟨⟨by rw [eh], Ls.mono (by omega)⟩, kin⟩
  have no' (e) : Stepped aes b u (.error e) { t with holder.signer := s } := ⟨mid, fun _ c => nomatch c⟩
  refine .inside (.call (RobustRuns.open_spec W Ou.1.cipher Ou.2.1 (either Li) P.ok.1 ⟨(P.ok.1.online P.ok.2.1).unlinked.1, P.replies.1, P.plain.1⟩ c _ _))
    (fun run ⟨z, on, z1, z2⟩ => demands (fun a m => ?_) (.inside (P := fun r => ∃ z, On aes r z ∧ z.plan = G ∧ z.now = .Working ∧ z.stage = .Ready ∧ z.done = 0)
      (Ends.foldlM (fun _ r => ∃ z, On aes r z ∧ z.plan = G ∧ z.now = .Working ∧ z.stage = .Ready ∧ z.done = 0) ⟨z, on, z1, z2⟩ ?_) ?_ no')) no'
  · rw [on.plan, z1]
    exact ⟨(P.rows a m).2.2.1.1.1, (P.rows a m).2.2.1.1.2.2⟩
  · have rows := (programs_holds W _ _ _ (robust Li) hs).2.2.2.1 Q G eq
    have m8 := degree_le Li
    have dG : deg G = b.degree := by rw [Bench.degree, ← P.ok.2.2.1]; rfl
    have give {r w n} {l : alloc.vec.Vec U64} (k : ∃ z, On aes r z ∧ z.plan = G ∧ z.now = .Working ∧ z.stage = .Ready ∧ z.done = 0)
        (a : Gave G w (.Z 17#usize) n) (hl : l.val.length = b.degree * n) :
        Ends (ask (Run.give_wide r w l)) fun r => ∃ z, On aes r z ∧ z.plan = G ∧ z.now = .Working ∧ z.stage = .Ready ∧ z.done = 0 := by
      obtain ⟨z, on, rfl, z2, z3, z4⟩ := k
      exact .ask (spec_mono (on.give W a.1 a.2 z3 (by omega) (dG ▸ hl)) fun _ ⟨_, _, k⟩ => ⟨_, k, rfl, z2, z3, z4⟩)
    rintro i hi r k
    obtain ⟨a1, a2, a3, -⟩ := P.rows _ (List.getElem_mem hi)
    have lt : Q.rows.val.zipIdx[i].2 < b.work.source.slots.val := by simp at hi ⊢; omega
    generalize Q.rows.val.zipIdx[i] = a at *
    have c := inSlotOf_le (count := b.work.source.order.attempts.val) (s := a.2) s1
    have held (j) (hj : j < inSlotOf b.work.source.order.attempts.val b.work.source.slots.val a.2) := all _ (of_its_slot lt hj)
    have l1 := laid_length (κ := b.work.source.slots.val) (slot := a.2) (m := b.degree) (len := 2816) (f := fun y => (heldNonce b.work y).elim [] (nats ·.x.val.val)) fun j hj => by
      obtain ⟨n, en, f⟩ := held j hj
      simp only [show _ = some n from en, Option.elim, nats, List.length_map, f.1.1]
    have l2 := laid_length (κ := b.work.source.slots.val) (slot := a.2) (m := b.degree) (len := 256) (f := fun y => (heldNonce b.work y).elim [] fun n => negWide (nats n.drawn.r.val)) fun j hj => by
      obtain ⟨n, en, -⟩ := held j hj
      simp only [show _ = some n from en, Option.elim, nats, negWide, List.length_map, (F.nonces.2 _ n en).2.2.1]
    have big (n) (hn : n ≤ 2816) : b.degree * (n * inSlotOf b.work.source.order.attempts.val b.work.source.slots.val a.2) < 2 ^ 32 :=
      (Nat.mul_le_mul m8 (Nat.mul_le_mul hn (c.trans s4))).trans_lt (by norm_num)
    refine (give k a1 (by rw [words_length (l1 ▸ big _ le_rfl), l1])).bind fun _ k => (give k a3 (by rw [words_length (l2 ▸ big _ (by omega)), l2])).bind
      fun _ k => give k a2 ?_
    have V := Li.fit.holds.share.vectors.ring
    have : a.2 < b.holder.share.ring.val.length := V.1 ▸ lt.trans_le s2
    rw [keyPlanes, wordsOf_nats, getElem!_pos b.holder.share.ring.val _ this, (V.2 _ (List.getElem_mem this)).1, degree_eq Li]; rfl
  · rintro run ⟨z, on, z1, z2, -⟩
    refine sends_then Ou on (either Li) no' fun out r2 v ov v1 len _ _ v4 _ => .modify (.pure ⟨mid, ?_⟩)
    rintro _ ⟨⟩
    exact ⟨⟨v, ov, by rw [kin.1, v1, z1]; exact eq, by simp [v4, z2]⟩, len.trans (by omega)⟩
theorem passes_goes (all : b.AllFormed) (e) {t : Bench} (h : t.holder = b.holder ∧ t.shelf = b.shelf ∧ t.work.source = b.work.source ∧
    t.work.nonces = b.work.nonces) : Goes (passes e) t (Stepped aes b u) := by
  obtain ⟨e1, e2, e3, e4⟩ := h
  refine .get (.inside (P := fun _ => True) (.plainly fun _ _ => trivial) (fun i _ => .becomes (.pure ⟨mid_of Li e1 ⟨e3, fun x m => .inr ?_⟩, ?_⟩))
    fun _ => ⟨mid_of Li e1 (kin_of e3 e2), fun _ c => nomatch c⟩)
  · exact e2 ▸ from_modify (by intro; rfl) i x m
  rintro _ ⟨⟩
  have few := (F.source.2 _ rfl).1
  refine ⟨trivial, (length_flatMap_le _ _ (2 ^ 20) fun a m => ?_).trans_lt ?_⟩
  · rw [e4] at m
    have len : b.work.nonces.val.length = b.work.source.order.attempts.val := F.nonces.1.resolve_left fun c => by simp [c] at m
    have ea := held_at (fun y hy => let ⟨_, k, _⟩ := all y (len ▸ hy); Option.isSome_iff_exists.2 ⟨_, k⟩) m
    have lt : a.2 < b.work.source.order.attempts.val := by
      by_contra c
      rw [heldNonce, List.getElem?_eq_none (by omega)] at ea; cases ea
    obtain ⟨n, en, f⟩ := all _ lt
    obtain rfl : n = a.1 := Option.some.inj (en.symm.trans ea)
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, h, m⟩ := t
    dsimp only at e1 e3
    subst e1 e3
    exact atPass_le (by exact robust Li) (by exact F.nonces.2 _ _ en) (by exact f)
  · have := List.reduceOption_length_le b.work.nonces.val
    rw [List.length_zipIdx, e4]; omega
theorem inRun_goes (e : b.work.stage = .Run r O) (h : InRun aes b.holder.keys b.work.source r O) (reply : Slice U8) :
    Goes (inRun r O reply) b (Stepped aes b u) := by
  have W := Ou.1.words
  have no (e) : Stepped aes b u (.error e) b := ⟨mid_self Li, fun _ c => nomatch c⟩
  obtain ⟨x, on, eq, -⟩ := h
  have P := runPlan W (firm Li) (valid Li) (serves Li) F.source.1 eq
  obtain ⟨c, e1, e2⟩ := P.check.2
  have st := F.stage
  rw [e] at st
  refine .get (phase_then Ou on (asks (on.take W Ou.1.cipher Ou.2.1 (Served.coined Ou.2.2.1) (either Li) reply)
    fun ⟨o, r'⟩ ⟨⟨z, y⟩, m, oy, p, _, _, T⟩ => phase_then Ou oy ?_))
  dsimp only at m oy p T ⊢
  have nj : x.now ≠ .Joining := fun c => nomatch P.ok.2.1.symm.trans (on.acts.joining (now_eq c nofun).2).1
  have full (k : (∃ e, z = .error e) → x.now = .Working) (n : y.now = .Closed) : Sheets.Filled y.plan y.mem.publics := by
    rcases T with ⟨_, q, rfl | q'⟩ | ⟨j, -⟩ | ⟨-, -, -, M, q | ⟨v, -⟩⟩
    · simp [k ⟨_, q⟩] at n
    · simp [q'] at n
    · exact absurd j nj
    · simp [q] at n
    · exact fun u hu => ⟨oy.last (by rw [p, ← RobustRuns.On.ended e1 e2 v, ← p]; exact M) hu, oy.values hu⟩
  refine ite (fun ⟨_, n, _⟩ => .becomes (.pure ⟨mid_of Li rfl (kin_of rfl rfl), by rintro _ ⟨⟩; exact ⟨⟨y, oy, p ▸ eq, full fun _ => n⟩, by simp⟩⟩))
    fun _ => passed (fun _ q => ?_) no
  subst q
  cases z
  · exact m.elim
  obtain ⟨-, -, d, M, -⟩ := (T.resolve_left fun ⟨_, c, _⟩ => nomatch c).resolve_left fun c => nj c.1
  have tells := SeedEngineFirm.Proof.tellsFirm W _ y oy.ok oy.acts
  have rest {t : Bench} (h : t.holder = b.holder ∧ t.shelf = b.shelf ∧ t.work.source = b.work.source ∧ t.work.nonces = b.work.nonces)
      {f : Slice Digest → Acts Bench Bytes} (hf : ∀ v, r'.done.val < v.val.length → Goes (f v) t (Stepped aes b u)) : Goes (do
        let passed ← inside (ask (seed_engine.run.firm.Run.has_passed r' O.check))
        if passed then
          let views ← inside (ask (seed_engine.run.firm.Run.views r'))
          f views
        else
          let y ← sends r' b.holder.keys
          modify fun b => { b with work.stage := .Run y.2 O }
          pure y.1) t (Stepped aes b u) := by
    have mid := mid_of Li h.1 (kin_of h.2.2.1 h.2.1)
    refine asks (tells.2.2.2.2.2 O.check).1 fun _ _ => ite (fun _ => asks tells.2.2.2.1 fun v k => hf v ?_) fun _ =>
      sends_then Ou oy (either Li) (fun _ => ⟨mid, fun _ c => nomatch c⟩) fun out r2 v ov v1 len _ _ v4 v5 => .modify (.pure ⟨mid, ?_⟩)
    · have := congrArg List.length k
      rw [List.length_map, oy.acts.logs.1] at this
      rw [oy.acts.view.2.2.1]; omega
    · rintro _ ⟨⟩
      exact ⟨⟨v, ov, by rw [h.2.2.1, v1, p]; exact eq, fun n => by rw [v5 (.inr (v4 ▸ n))]; exact full (fun ⟨_, c⟩ => nomatch c) (v4 ▸ n)⟩,
        len.trans (by omega)⟩
  have rows : ∀ a ∈ O.rows.val.zipIdx, a.1.shown.val < r'.store.publics.val.length ∧ Frazil.Sized
      (256 * inSlotOf b.work.source.order.attempts.val b.work.source.slots.val a.2) (2 ^ 17) ((heardIn r'.store.publics).wide a.1.shown.val) := fun a m => by
    have s := p ▸ (P.rows a m).2.2.2
    exact Served.wide_of (shows oy) s (oy.replies M s.1 (by rw [p, (P.early _ (List.fst_mem_of_mem_zipIdx m)).2]; exact d))
  refine ite (fun _ => asks tells.2.2.2.2.1 fun _ _ => .inside (P := fun _ => True) (.plainly fun _ _ => trivial) (fun K _ => .becomes
    (rest (by exact ⟨rfl, rfl, rfl, rfl⟩) fun v k => demands ⟨rows, k⟩ (.modify (passes_goes Ou hu Li F st.1 _ (by exact ⟨rfl, rfl, rfl, rfl⟩))))) no)
    fun _ => rest ⟨rfl, rfl, rfl, rfl⟩ fun v k => demands ⟨rows, k⟩ (.modify (passes_goes Ou hu Li F st.1 _ (by exact ⟨rfl, rfl, rfl, rfl⟩)))
theorem stepped_goes (B : Busy aes b.holder.share b.holder.keys b.work u) (reply : Slice U8)
    (hc : Early b.work ∨ ∀ x ∈ b.shelf, x.source.rid = b.work.source.rid → x.source = b.work.source) :
    Goes (stepped aes reply) b fun r b' => After aes b u b' ∧ Brief r := by
  have ending {x : Acts Bench Bytes} (h : Goes x b (Stepped aes b u)) :
      Goes (tryCatch x fun e => do modify Bench.ended; throw e) b fun r b' => After aes b u b' ∧ Brief r :=
    h.catch' (fun a t ⟨m, k⟩ => ⟨⟨m.1, (k a rfl).1, m.2⟩, fun _ c => by cases c; exact (k a rfl).2⟩)
      fun _ t ⟨m, _⟩ => .modify (.throw ⟨⟨m.1, trivial, kin_trans m.2 (kin_ended t)⟩, fun _ c => nomatch c⟩)
  refine .get ?_
  have B' := B
  unfold Busy at B
  dsimp only
  split <;> rename_i e
  · rw [e] at B
    obtain ⟨x, h⟩ := B
    refine ending (round_goes Ou hu Li F.source.1 h reply fun n => ready_goes Ou hu Li F e h n (hc.resolve_left ?_) reply)
    rintro ⟨_, _, q, k⟩
    cases e.symm.trans q
    obtain ⟨_, ph, rfl⟩ := spec_imp_exists (h.on.phase Ou.1.words)
    simp [n, k] at ph
  · rw [e] at B
    exact ending (inRun_goes Ou hu Li F e B reply)
  · exact .throw ⟨⟨signed_self Li, B'.mono (by omega), kin_of rfl rfl⟩, fun _ c => nomatch c⟩

end Refine.FrazilRobust.Proof.Work

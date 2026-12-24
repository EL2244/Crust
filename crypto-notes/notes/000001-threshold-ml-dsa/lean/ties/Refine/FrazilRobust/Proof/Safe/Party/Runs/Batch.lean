import Refine.FrazilRobust.Proof.Safe.Party.Runs.Busy
import Refine.SeedEngine.Proof.Name
import Refine.SeedEngineFirm.Proof.Tally
import Refine.SeedEngineFirm.Proof.Crew
import Refine.FrazilRobust.Proof.Calls
/-! # Join and the rounds of a batch return -/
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
open Refine.FrazilRobust.Proof.Parts (source_sizes inSlotOf_le of_its_slot length_flatMap_eq)
variable {α β σ : Type} [X : Ext] {aes : Cipher} {b : Bench} {u : ℕ} {r : Run} {x : Member} {L : Layout}

omit X in
theorem plain_of {t s G} (B : BatchPlan t s L G) : G.link = none ∧ AllReplies G ∧ ¬ SeedEngineFirm.IsAudit G :=
  ⟨B.ok.2.2.2.2, B.replies, (B.ok.1.batch B.ok.2.1).alone.1⟩
omit X in
theorem words_length {l : List ℕ} (h : l.length < 2 ^ 32) : (wordsOf l).val.length = l.length := by
  rw [wordsOf, Batch.words, Batch.toVec_val (by simpa using h), List.length_map]
omit X in
theorem each {s : σ} {l : List α} {f : α → Acts σ β} (h : ∀ a ∈ l, Goes (f a) s fun o t => t = s ∧ ∃ c, o = .ok c) :
    Goes (l.mapM f) s fun o t => t = s ∧ ∃ c, o = .ok c := by
  induction l with
  | nil => exact .pure ⟨rfl, _, rfl⟩
  | cons a l ih =>
    rw [List.mapM_cons]
    refine (h a (by simp)).bind ?_ (by rintro _ _ ⟨-, _, ⟨⟩⟩)
    rintro _ _ ⟨rfl, -⟩
    exact (ih fun a m => h a (by simp [m])).bind (by rintro _ _ ⟨rfl, -⟩; exact .pure ⟨rfl, _, rfl⟩) (by rintro _ _ ⟨-, _, ⟨⟩⟩)
omit X in
theorem mems_of (h : On aes r x) (n : x.now = .Working) (s : x.stage = .Ready) : Mems x.plan x.me x.mem x.done x.done x.done :=
  (((h.good.2 (now_eq n nofun).1).2.2 (now_eq n nofun).2).2.1 s).mems

variable (O : Outside aes) (hu : u < 2 ^ 62)
include O hu
theorem joins_goes {h : holder.Holder} (L : Live h u) (salt) (request : Slice U8) :
    Goes (joins salt request) h fun r h' => h' = { h with signer := h'.signer, crew := h'.crew } ∧ Live h' (u + 512) ∧
      ∀ a, r = .ok a → Busy aes h.share h.keys a.1 u ∧ Early a.1 ∧ a.2.length < 2 ^ 50 ∧ a.1.source.order.attempts.val ≤ 128 := by
  have W := O.1.words
  have E := either L
  refine .get (.inside (P := Formed) (.call (spec_mono ((SeedEngine.Proof.requests_holds W).2.1 request) fun o q a e => by subst e; exact q.1))
    (fun q hq => ?_) fun _ => ⟨rfl, L.mono (by omega), fun _ c => nomatch c⟩)
  refine .inside (P := fun _ => True) (.call (spec_mono (SeedEngine.Proof.admission_holds q _ salt E).2 fun _ _ _ _ => trivial)) (fun _ _ => ?_)
    fun _ => ⟨rfl, L.mono (by omega), fun _ c => nomatch c⟩
  refine .inside .test (fun _ _ => ?_) fun _ => ⟨rfl, L.mono (by omega), fun _ c => nomatch c⟩
  have few : q.salts.val.length < 2 ^ 32 := by
    have := Batch.Proof.members_le q.preparers.val
    have := Batch.Proof.members_le q.outsiders.val
    rw [hq.2]; exact (Finset.card_union_le ..).trans_lt (by omega)
  refine asks ((SeedEngineFirm.Proof.births_holds W).1 q _ few) fun birth hb => demands (by rw [hb.2.2.2.1]; exact hq.1.trans (by omega)) ?_
  refine .inside (P := fun s => IsSource h.share.group s ∧ s.birth = birth) (.plainly fun s e => sourceOf_ok e) (fun s hs => ?_) fun _ => ⟨rfl, L.mono (by omega), fun _ c => nomatch c⟩
  obtain ⟨l, G, e, B⟩ := laid W (firm L) (valid L) (serves L) hs.1
  refine .inside (P := (· = (l, G))) (.call (by rw [e]; exact (spec_ok _).2 fun _ q => by cases q; rfl)) ?_ fun _ => ⟨rfl, L.mono (by omega), fun _ c => nomatch c⟩
  rintro _ rfl
  have rest (c) (hc : SeedEngineFirm.Staffed h.keys.terms c.preparers.val ∧ c.preparers.val.testBit h.keys.me.val ∧
      IsCrew h.keys (bytes h.share.group.kid.val) c.preparers.val c) (ec : c.preparers = q.preparers) : Goes (do
        becomes { h with crew := c }
        let coins ← nextCoins
        let x ← inside (call (seed_engine.run.firm.Run.start_firm h.keys c salt (q, sliceOf (vec [])) G coins))
        pure ((⟨s, .Batch x.1 l, digestOf (zeros 64), digestOf (zeros 64), vec [], ⟨vec []⟩, vec [], none, false, false⟩ : Ahead), bytes x.2.val)) h
      fun r h' => h' = { h with signer := h'.signer, crew := h'.crew } ∧ Live h' (u + 512) ∧
        ∀ a, r = .ok a → Busy aes h.share h.keys a.1 u ∧ Early a.1 ∧ a.2.length < 2 ^ 50 ∧ a.1.source.order.attempts.val ≤ 128 := by
    have L' : Live { h with crew := c } u := ⟨⟨L.fit.holds, L.fit.layer, L.fit.table⟩, L.signer, L.roster, hc⟩
    refine .becomes ((coins_goes L' W hu).bind ?_ (by rintro _ _ ⟨⟨_, ⟨⟩⟩, -⟩))
    rintro coins t ⟨-, et, Lt⟩
    have end' : t = { h with signer := t.signer, crew := t.crew } ∧ Live t (u + 512) := ⟨by rw [et], Lt.mono (by omega)⟩
    refine .inside (.call (RobustRuns.start_spec W O.1.cipher O.2.1 E B.ok.1 (plain_of B) coins (B.ok.2.2.1 ▸ RobustRuns.manned hc.1 hc.2.2) salt hq.1 _))
      (fun a ⟨len, x, on, p, cr, ask, now⟩ => .pure ⟨end'.1, end'.2, ?_⟩) fun _ => ⟨end'.1, end'.2, fun _ c => nomatch c⟩
    rintro _ ⟨⟩
    obtain ⟨_, e, rfl⟩ := spec_imp_exists (on.phase W)
    refine ⟨⟨x, on, p ▸ B, ⟨fun d m => ?_, ask⟩, by simp [now], by simp [now]⟩, ⟨_, _, rfl, now ▸ e⟩, by simp [len], hs.1.body.1.1⟩
    obtain rfl : c = d := Option.some.inj (cr.symm.trans m)
    rw [p, preparers, B.ok.2.2.2.1, hs.2, hb.2.2.1, ← ec]
    exact hc.2.2
  refine ite (fun e => value (rest _ L.crew e)) fun _ => .inside (P := fun c => (SeedEngineFirm.Staffed h.keys.terms c.preparers.val ∧
    c.preparers.val.testBit h.keys.me.val ∧ IsCrew h.keys (bytes h.share.group.kid.val) c.preparers.val c) ∧ c.preparers = q.preparers)
    (.call (spec_mono ((SeedEngineFirm.Proof.crewed_holds W).1 _ _ _ (me_lt L) fun _ => ⟨E.keyed, E.fit.sets⟩) fun o k c e => ?_))
    (fun c k => rest c k.1 k.2) fun _ => ⟨rfl, L.mono (by omega), fun _ c => nomatch c⟩
  subst e
  split at k
  swap; · cases k
  rename_i g
  obtain ⟨_, ⟨⟩, i⟩ := k
  rw [i.names.1]
  exact ⟨⟨g.1, g.2.1, i⟩, UScalar.eq_of_val_eq i.names.1⟩

omit O hu X in
/-- Gifts change the points alone. -/
def Same (x y : Member) : Prop := y.plan = x.plan ∧ y.crew = x.crew ∧ y.asked = x.asked ∧ y.now = x.now ∧ y.stage = x.stage ∧
  y.done = x.done ∧ (x.now ≠ .Working → y = x)
variable (Li : Live b.holder u) (hs : IsSource b.group b.work.source)
include Li hs
theorem covers_goes (h : On aes r x) (B : BatchPlan b.holder.keys.terms b.work.source L x.plan)
    (w : x.now = .Working → x.stage = .Ready ∧ b.work.kits.val.val.length = b.work.source.order.kits.val) {l} (hl : l ∈ L.kits.val.zipIdx) (s) :
    Goes (covers b r l) s fun o t => t = s ∧ ∃ r' y, o = .ok r' ∧ On aes r' y ∧ Same x y := by
  obtain ⟨⟨a1, a2⟩, -, a3, -⟩ := B.kits l hl
  have a4 := B.covered l.1 (List.fst_mem_of_mem_zipIdx hl)
  have dg : b.degree = deg x.plan := by rw [Bench.degree, ← B.ok.2.2.1]; rfl
  unfold covers
  rw [h.plan, dg]
  refine phase_then O h (demands a1.1 (ite (fun ⟨n, d⟩ => ?_) fun _ => .pure ⟨rfl, _, _, rfl, h, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩))
  have d : x.done = (node x.plan l.1.covered.val).ready.val := by rw [← h.acts.view.2.2.1, d]
  have M := mems_of h n (w n).1
  refine demands ⟨a1.2.2, (w n).2, fun a m => ?_⟩ (asked (spec_mono (h.give O.1.words a1 a2 (w n).1 d.le ?_)
    fun r' ⟨v, _, k⟩ => ⟨rfl, _, _, rfl, k, rfl, rfl, rfl, rfl, rfl, rfl, fun c => absurd n c⟩))
  · obtain ⟨⟨_, q, sq⟩, kp⟩ := a3 a m
    refine ⟨has_wide h.acts q (h.source B.ok.2.1 M q (a4 a m).1), Served.lifted_of (shows h) (a3 a m) fun v k => h.replies M ?_ (d ▸ (a4 a m).2 v k)⟩
    exact (List.mem_append.1 k).elim (fun k => (sq v (by simpa using k)).1) fun k => (kp v (by simpa using k)).1
  · have := source_sizes (robust Li) hs
    have := inSlotOf_le (count := b.work.source.order.kits.val) (s := l.2) this.1
    have : deg x.plan ≤ 8 := dg ▸ degree_le Li
    rw [words_length (by rw [Batch.planes_length]; nlinarith), Batch.planes_length]
omit hs in
theorem rooted_goes {n} (h : InBatch aes b.holder.share b.holder.keys b.work.source n r L x) (now : x.now = .Locked) :
    Goes (rooted r L) b fun o t => ∃ root s N, o = .ok root ∧ root.length = 64 ∧ t = { b with holder.signer := s, work.nonces := N } ∧
      Live { b.holder with signer := s } (u + 1) := by
  obtain ⟨d, M⟩ := h.whole (.inl now)
  have B := h.plan
  have dg : b.degree = deg x.plan := by rw [Bench.degree, ← B.ok.2.2.1]; rfl
  refine .get (demands ⟨(Served.replied_of (shows h.on) B fun _ => h.on.last (d ▸ M)).1, fun k hk a ha l m => ?_⟩
    (coins_then O.1.words hu Li fun c s Ls => (each fun a _ => ?_).bind ?_ (by rintro _ _ ⟨-, _, ⟨⟩⟩)))
  · obtain ⟨⟨_, q, -⟩, -⟩ := B.lifts k hk a ha l m
    exact dg ▸ has_wide h.on.acts q (h.on.source B.ok.2.1 M q (B.sprung k hk a ha l m))
  · refine ite (fun _ => ?_) fun _ => .pure ⟨rfl, _, rfl⟩
    obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 (Served.commit_some O.2.2.1 ..)
    rw [e]
    exact .bind (P := fun o t => t = _ ∧ ∃ c, o = .ok c) ⟨_, bind_tc_ok .., rfl, _, rfl⟩ (by rintro _ _ ⟨rfl, -⟩; exact .pure ⟨rfl, _, rfl⟩)
      (by rintro _ _ ⟨-, _, ⟨⟩⟩)
  · rintro _ _ ⟨rfl, -⟩
    exact .modify (.pure ⟨_, s, _, rfl, by simp [rootOf, digest], rfl, Ls⟩)
omit O hu Li hs in
/-- The end of a step in a batch or run. -/
def Stepped (aes : Cipher) (b : Bench) (u : ℕ) (r : Except Abort Bytes) (t : Bench) : Prop :=
  Mid b u t ∧ ∀ a, r = .ok a → Busy aes b.holder.share b.holder.keys t.work (u + 512) ∧ a.length < 2 ^ 50
omit hs in
theorem closing {t : Bench} (e : t.holder = b.holder ∧ t.shelf = b.shelf ∧ t.work.source = b.work.source) {y : Bytes × Run}
    (h : InBatch aes b.holder.share b.holder.keys b.work.source t.work.kits.val.val.length y.2 L x) (hy : y.1.length < 2 ^ 49) : Goes (do
      let φ ← phaseOf y.2
      let b ← get
      inside (demand (y.1.length < 2 ^ 60))
      let root ← if φ = .Locked ∧ b.work.nonces.val ≠ [] then rooted y.2 L else pure []
      modify fun b => { b with work.stage := .Batch y.2 L }
      pure (y.1 ++ root)) t (Stepped aes b u) := by
  obtain ⟨e1, e2, e3⟩ := e
  refine phase_then O h.on (.get (demands (by omega) (ite (fun c => (rooted_goes O hu (e1 ▸ Li) (e1 ▸ e3 ▸ h) c.1).bind ?_ ?_) fun _ =>
    value (.modify (.pure ⟨mid_of Li e1 (kin_of e3 e2), ?_⟩)))))
  · rintro _ _ ⟨root, s, N, ⟨⟩, len, rfl, Ls⟩
    refine .modify (.pure ⟨⟨⟨by rw [e1], Ls.mono (by omega)⟩, kin_of e3 e2⟩, ?_⟩)
    rintro _ ⟨⟩
    exact ⟨⟨x, e3 ▸ h⟩, by rw [List.length_append]; omega⟩
  · rintro _ _ ⟨_, _, _, ⟨⟩, -⟩
  · rintro _ ⟨⟩
    exact ⟨⟨x, e3 ▸ h⟩, by simp; omega⟩
/-- A reply before the lock. -/
theorem round_goes (h : InBatch aes b.holder.share b.holder.keys b.work.source b.work.kits.val.val.length r L x) (reply : Slice U8)
    (hf : x.now = .Locked → Goes (ready r L reply) b (Stepped aes b u)) : Goes (inBatch aes r L reply) b (Stepped aes b u) := by
  have W := O.1.words
  have no (e) : Stepped aes b u (.error e) b := ⟨mid_self Li, nofun⟩
  obtain ⟨c, e1, -, -, e2, -⟩ := (h.plan.ok.1.batch h.plan.ok.2.1).tally
  refine phase_then O h.on (ite hf fun nl => .get (asks (h.on.take W O.1.cipher O.2.1 (Served.coined O.2.2.1) (either Li) reply)
    fun ⟨o, r'⟩ ⟨⟨z, y⟩, m, on, p, cr, ask, T⟩ => phase_then O on ?_))
  dsimp only at m on p cr ask T ⊢
  have B := p ▸ h.plan
  have crew : (∀ c ∈ y.crew, IsCrew b.holder.keys (bytes b.holder.share.group.kid.val) (preparers y.plan) c) ∧ y.asked = none :=
    ⟨fun c k => p ▸ h.crew.1 c (cr c k), ask.trans h.crew.2⟩
  have whole (k : (∃ e, z = .error e) → x.now = .Joining ∨ x.now = .Working ) (n : y.now = .Locked ∨ y.now = .Closed) : Whole y := by
    rcases T with ⟨_, q, rfl | q'⟩ | ⟨-, q⟩ | ⟨-, -, -, M, q | ⟨v, -⟩⟩
    · rcases k ⟨_, q⟩ with k | k <;> simp [k] at n
    · simp [q'] at n
    · rcases q with q | q | q <;> simp [q] at n
    · simp [q] at n
    · exact ⟨p ▸ RobustRuns.On.ended e1 e2 v, M⟩
  refine ite (fun ⟨_, n, k⟩ => value (closing O hu Li (y := ([], r')) ⟨rfl, rfl, rfl⟩ ⟨on, B, crew, by rcases n with n | n <;> simp [n], whole fun _ => k⟩
    (by simp))) fun _ => passed (fun _ q => ?_) no
  subst q
  cases z
  · exact m.elim
  have rest {t : Bench} (e : t.holder = b.holder ∧ t.shelf = b.shelf ∧ t.work.source = b.work.source)
      (k : y.now = .Working ∨ y.now = .Locked → t.work.kits.val.val.length = b.work.source.order.kits.val) {g : Bytes × Run → Acts Bench Bytes}
      (hg : ∀ z w, InBatch aes b.holder.share b.holder.keys b.work.source t.work.kits.val.val.length z.2 L w → z.1.length < 2 ^ 49 →
        Goes (g z) t (Stepped aes b u)) :
      Goes (do let c ← get; let r ← L.kits.val.zipIdx.foldlM (covers c) r'; let y ← sends r b.holder.keys; g y) t (Stepped aes b u) := by
    obtain ⟨t1, t2, t3⟩ := e
    have st : y.now = .Working → y.stage = .Ready := fun n => by
      rcases T with ⟨_, ⟨⟩, -⟩ | ⟨-, q | q | q⟩ | ⟨-, q, -⟩
      exacts [by simp [q] at n, by simp [q] at n, q.2, q]
    have no' (e) : Stepped aes b u (.error e) t := ⟨mid_of Li t1 (kin_of t3 t2), nofun⟩
    refine .get ((Goes.foldlM (fun _ r s => s = t ∧ ∃ w, On aes r w ∧ Same y w) (fun _ _ => False) ⟨rfl, y, on, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
      ?_).bind ?_ fun _ _ => False.elim)
    · rintro i hi r s ⟨rfl, w, ow, w1, w2, w3, w4, w5, w6, w7⟩
      refine (covers_goes O hu (t1 ▸ Li) (by rw [Bench.group, t1, t3]; exact hs) ow (by rw [t1, t3, w1]; exact B)
        (fun n => ⟨w5 ▸ st (w4 ▸ n), t3 ▸ k (.inl (w4 ▸ n))⟩) (List.getElem_mem hi) s).mono ?_
      rintro _ _ ⟨rfl, _, v, rfl, ov, v1, v2, v3, v4, v5, v6, v7⟩
      exact ⟨rfl, v, ov, v1.trans w1, v2.trans w2, v3.trans w3, v4.trans w4, v5.trans w5, v6.trans w6, fun n => (v7 (w4 ▸ n)).trans (w7 n)⟩
    rintro r s ⟨rfl, w, ow, w1, w2, w3, w4, -, -, w7⟩
    refine sends_then O ow (either Li) no' fun out r2 v ov v1 len v2 v3 v4 v5 => hg _ v ⟨ov, by rw [v1, w1]; exact B,
      by rw [v1, v2, v3, w1, w2, w3]; exact crew, by rw [v4, w4]; exact k, fun n => ?_⟩ len
    rw [v4, w4] at n
    rw [v5 (w4 ▸ n), w7 (by rcases n with n | n <;> simp [n])]; exact whole nofun n
  refine ite (fun ⟨_, n⟩ => .modify (rest (t := drawnAll aes b) ⟨rfl, rfl, rfl⟩ (fun _ => ?_) fun z w k l => closing O hu Li (by exact ⟨rfl, rfl, rfl⟩) k l))
    fun n => rest ⟨rfl, rfl, rfl⟩ (fun q => h.kits ?_) fun z w k l => closing O hu Li ⟨rfl, rfl, rfl⟩ k l
  · have := source_sizes (robust Li) hs
    simp only [drawnAll]
    rw [Batch.toVec_val (by simp; omega)]; simp
  · rcases T with ⟨_, ⟨⟩, -⟩ | ⟨j, k | k | k⟩ | ⟨k, -⟩
    exacts [by simp [k] at q, by simp [k] at q, absurd ⟨j, k.1⟩ n, .inl k]

end Refine.FrazilRobust.Proof.Work

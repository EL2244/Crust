import Refine.FrazilRobust.Proof.Safe.Party.Sheets.Ready
import Refine.FrazilRobust.Proof.Batch
import Refine.FrazilRobust.Proof.Batch.Base
import Refine.FrazilRobust.Proof.Items
import Refine.FrazilRobust.Proof.Safe.Served.Dense
/-! # The rows of a check that has failed -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Sheets
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Batch Refine.SeedEngineFirm
open seed_engine.program (Plan Wire Public)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.account.record (Record Sent)
open seed_engine.firm.mirror (Mirror)
open frazil_robust.batch (Layout Opening)
open Refine.SeedEngineFirm.Proof (firmMirrored_holds given_holds named_holds plains_holds runRows_holds)

/-! ## Given wires -/
theorem planes_bounded {m n c : ℕ} (hm : Degree m) (hn : 1 ≤ n) (f : ℕ → GR m n) : Bounded (m * c) (2 ^ n) (planes c f) := by
  refine ⟨by simp [planes, List.length_flatMap], fun x hx => ?_⟩
  obtain ⟨k, hk, this⟩ := List.mem_flatMap.1 hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 this
  have s := SeedEngine.Proof.coordsOn_spec (SeedEngine.Proof.monic_G hm n) (SeedEngine.Proof.degree_G hm hn) (f i)
  exact s.2.1 _ (bang_mem ((List.mem_range.1 hk).trans_eq s.1.symm))
theorem laid_bounded {κ slot m count len B : ℕ} {f : ℕ → List ℕ} (h : ∀ a < count, Bounded (m * len) B (f (κ * a + slot))) :
    Bounded (m * (len * count)) B (FrazilRobust.laid κ slot m count len f) := by
  refine ⟨?_, fun x hx => ?_⟩
  · rw [FrazilRobust.laid, List.length_flatMap, List.map_congr_left (g := fun _ => len * count) fun c hc => ?_]
    · simp
    rw [List.length_flatMap, List.map_congr_left (g := fun _ => len) fun a ha => ?_]
    · simp [Nat.mul_comm]
    have := Nat.mul_le_mul_left len (show c + 1 ≤ m from List.mem_range.1 hc)
    rw [List.length_take, List.length_drop, (h a (List.mem_range.1 ha)).1, Nat.mul_comm m]
    rw [Nat.mul_succ] at this; omega
  · simp only [FrazilRobust.laid, List.mem_flatMap] at hx
    obtain ⟨c, -, a, ha, hx⟩ := hx
    exact (h a (List.mem_range.1 ha)).2 x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
section
variable (W : Words64) {t s Q P} (R : RunPlan t s Q P)
include W R
theorem give_one {M g} (hM : IsMirror M g) (e : g.plan = P) {w n} (hw : Gave P w (.Z 17#usize) n) {l : List ℕ} (hl : Bounded (degreeOf t * n) (2 ^ 17) l) :
    Ends (ask (Mirror.give_wide M w (wordsOf l))) fun M' => ∃ g', IsMirror M' g' ∧ Later g g' ∧ (g'.mem.points w.val).There ∧
      M'.provers = M.provers ∧ M'.words = M.words := by
  subst e
  obtain ⟨F, -, rfl, -, -, bits⟩ := R.ok
  have d := (SeedEngine.Proof.degree_of F.terms).1
  have n19 : n ≤ 2 ^ 19 := hw.1.2.2 ▸ count_le R.sizes.2.2.2.2.2 w.val
  have le : l.length < 2 ^ 32 := by rw [hl.1]; rcases d with d | d | d <;> rw [d] <;> omega
  have v : nats (wordsOf l).val = l := (nats_wordsOf (by scalar_tac)).trans (by
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun x hx => Nat.mod_eq_of_lt ((hl.2 x hx).trans (by norm_num)))
  refine .ask (spec_mono (((given_holds W M g (firmMirrored_holds _ F) hM).1 w hw.1.1).2.2.1 (wordsOf l) 17 _ hw.2
    ⟨⟨_, hw.1.2.1, by simp, by simp, by simp, fun c => by rcases d with d | d | d <;> simp [Batch.deg, d] at c⟩,
      by rw [← nats_length, v, hl.1, hw.1.2.2]; rfl, fun x hx => hl.2 _ (v ▸ List.mem_map_of_mem hx), rfl⟩ ?_) fun M' k =>
    ⟨_, k.1, ⟨rfl, rfl, rfl, rfl, fun u tu => ?_⟩, by simp [Glass.setPoint, Batch.Vec.There], k.2⟩)
  · have : ¬ FromSmall g.plan w.val := fun ⟨_, _, c, _⟩ => by rw [hw.2] at c; cases c
    have c : checkBits g.plan = 17 := by rw [checkBits, F.kind.2.2.2.1]; exact bits
    simp [Batch.heldBits, hw.1.2.1, this, Batch.held, c]
  · by_cases c : u = w.val
    · simp [c, Glass.setPoint, Batch.Vec.There]
    · simpa [Glass.setPoint, Function.update_of_ne c] using tu
theorem give_ends {M g} (hM : IsMirror M g) (e : g.plan = P) {x minus key : ℕ → List ℕ}
    (h : ∀ k < Q.rows.val.length, Bounded (degreeOf t * 2816) (2 ^ 17) (key k) ∧ ∀ a < inSlotOf s.order.attempts.val s.slots.val k,
      Bounded (degreeOf t * 2816) (2 ^ 17) (x (s.slots.val * a + k)) ∧ Bounded (degreeOf t * 256) (2 ^ 17) (minus (s.slots.val * a + k))) :
    Ends (giveRows Mirror.give_wide s (degreeOf t) Q x minus key M) fun M' => ∃ g', IsMirror M' g' ∧ Later g g' ∧
      (∀ a ∈ Q.rows.val, (g'.mem.points a.x.val).There ∧ (g'.mem.points a.key.val).There) ∧ M'.provers = M.provers ∧ M'.words = M.words := by
  refine (Ends.foldlM (fun k M' => ∃ g', IsMirror M' g' ∧ Later g g' ∧ (∀ a ∈ Q.rows.val.take k, (g'.mem.points a.x.val).There ∧
    (g'.mem.points a.key.val).There) ∧ M'.provers = M.provers ∧ M'.words = M.words) ⟨g, hM, ⟨rfl, rfl, rfl, rfl, fun _ => id⟩, by simp, rfl, rfl⟩ ?_).mono
    fun M' k => by simpa using k
  rintro k hk M1 ⟨g1, a1, b1, c1, d1⟩
  have hk' : k < Q.rows.val.length := by simpa using hk
  obtain ⟨r1, r2, r3, -⟩ := R.rows _ (List.getElem_mem hk)
  simp only [List.getElem_zipIdx, Nat.zero_add] at r1 r2 r3 ⊢
  refine (give_one W R a1 (b1.1.trans e) r1 (laid_bounded fun a ha => ((h k hk').2 a ha).1)).bind fun M2 ⟨g2, a2, b2, c2, d2⟩ => ?_
  refine (give_one W R a2 (b2.1.trans (b1.1.trans e)) r3 (laid_bounded fun a ha => ((h k hk').2 a ha).2)).bind fun M3 ⟨g3, a3, b3, _, d3⟩ => ?_
  refine (give_one W R a3 (b3.1.trans (b2.1.trans (b1.1.trans e))) r2 (h k hk').1).mono fun M4 ⟨g4, a4, b4, c4, d4⟩ =>
    ⟨g4, a4, b1.trans (b2.trans (b3.trans b4)), fun a ha => ?_, d4.1.trans (d3.1.trans (d2.1.trans d1.1)), d4.2.trans (d3.2.trans (d2.2.trans d1.2))⟩
  rw [List.take_succ_eq_append_getElem hk', List.mem_append, List.mem_singleton] at ha
  have up := (b2.trans (b3.trans b4)).2.2.2.2
  rcases ha with ha | rfl
  exacts [⟨up _ (c1 a ha).1, up _ (c1 a ha).2⟩, ⟨(b3.trans b4).2.2.2.2 _ c2, c4⟩]
omit W in
theorem lays (b) : Lays s (bent P b) Q := fun r hr => let k := (R.rows r hr).2.2.1.1
  ⟨k.1.trans_eq Proof.Mirror.bent_len.symm, by rw [Proof.Mirror.bent_count]; exact k.2.2⟩
theorem tally_ends : Ends (ask (seed_engine.firm.lanes.Plan.last_tally P)) fun x => x.1.val < 256 := by
  obtain ⟨-, k, ek, r⟩ := R.check
  refine .ask (spec_mono ((named_holds W).2.2.1 P R.ok.1.laid (by simp [ek])) fun ⟨a, _⟩ q => ?_)
  have := R.ok.1.kind.2.2.2.2.2
  have e : a = k.commit := q.1.trans (by rw [ek]; rfl)
  subst e; show k.commit.val < 256; omega
end

variable [X : Ext] {aes : Cipher}
theorem opening_ends (W : Words64) {g t s} (hg : FirmGroup g) (ht : Valid t) (hs : Frazil.Serves t g.profile) (hu : IsSource g s) :
    Ends (call (Opening.new t s)) fun x => Opening.new t s = .ok (.Ok x) ∧ RunPlan t s x.1 x.2 := by
  rcases Nat.eq_zero_or_pos s.order.attempts.val with z | z
  · exact .call (by rw [unopened W hg ht hs hu z]; exact (spec_ok _).2 nofun)
  · obtain ⟨Q, G, e, p⟩ := opened W hg ht hs hu z
    exact .call (by rw [e]; exact (spec_ok _).2 fun _ c => by cases c; exact ⟨rfl, p⟩)
variable (O : Outside aes) {S : Type} {I : Sent S} {sent : S}
include O
/-- The sheet on prover j, at a holder or a shadow. -/
theorem rows_spec {keys full n R closed msg} (h : Checking aes keys full n R) (hn : n < 2 ^ 10) (j : Usize) (T : SeedEngineFirm.Tells I sent closed msg)
    (hf : closed = true → full) : rowsSheet I R j keys sent ⦃ x => (∀ s, x.1 = .Ok s → Shadow R.terms j.val s) ∧ Checking aes keys full (n + 1) x.2 ∧
      x.2.terms = R.terms ⦄ := by
  obtain ⟨s, Q, y, P, ec, hM, serves, stars, fill, given, wait, words, v1, v2, v3⟩ := h
  have W := O.1.words
  obtain ⟨F, run, et, -, rowed, -⟩ := P.ok
  obtain ⟨c0, k, ek, -⟩ := P.check
  have c0 : R.check.val = 0 := ec ▸ c0
  let p : Page := ⟨R.terms, j.val, ownerOf keys, .empty, []⟩
  let u : Reading := ⟨keys, y, [bytes R.rid.val], R.record, closed, msg⟩
  have en : (sliceOf (vec [R.rid])).val.map (bytes ·.val) = u.names := by rw [sliceOf_val, toVec_val (by simp)]; rfl
  obtain ⟨z, ez, later, ep, room⟩ := rows_some W O.1.cipher O.2.1 (Served.coined O.2.2.1) (u := u) P hM serves en stars (fun c => fill (hf c)) given
    (p.note (u.title 1 0))
  have rm : z.2.1.Room 0 := by
    have : entries (p.note (u.title 1 0)).book = 0 := by simp [p, Page.note, entries, Prove.Book.empty, Prove.Book.sizes]
    refine ⟨by rw [ep]; exact (et ▸ F.terms : Valid R.terms), by omega, ?_⟩
    rw [ep]
    simp [p, u, Page.note, Reading.title, Log.bytes, logIn, List.length_flatten, Function.comp_def]
    omega
  unfold rowsSheet
  refine spec_bind ((plains_holds W).1 R.terms j keys) fun a ha => spec_bind ((runRows_holds W _ aes O.1.cipher O.2.1 S I sent a p R.mirror u _ ha hM F rowed
    serves T en v1 (v2.trans (by norm_num)) (by omega)).1 R.check z wait (by simpa [Reading.check, c0, ek, u, p] using ez) rm) ?_
  rintro ⟨r, a', M'⟩ ⟨-, q1, q2, q3, -, q5⟩
  refine (spec_ok _).2 ⟨fun b e => ?_, ⟨s, Q, z.2.2, later.1 ▸ P, ec, q2, later.1 ▸ serves, later.2.2.2.1.trans stars,
    fun c => by rw [later.1, later.2.2.1]; exact fill c, fun a ha => ⟨later.2.2.2.2 _ (given a ha).1, later.2.2.2.2 _ (given a ha).2⟩,
    by rw [Glass.bent, later.1, later.2.1]; exact q3, by dsimp only at q5 ⊢; omega, v1, v2, v3⟩, rfl⟩
  cases r <;> cases e
  exact ⟨_, q1, by rw [ep]; rfl, rm, by rw [ep]; rfl⟩
/-- The case on a check, from a source that gives the shadow on the replies u. -/
theorem check_ends {g t s} (hg : FirmGroup g) (ht : Valid t) (hs : Frazil.Serves t g.profile) (hu : IsSource g s) {full : Prop} {last : Bytes}
    (hl : last.length = 64) (texts : Bytes) (h : ∀ Q G, Opening.new t s = .ok (.Ok (Q, G)) → ∃ views u, (∀ v ∈ views, v.length = 64) ∧
      (full → Filled G u) ∧ ∀ done : Usize, I.shadow sent done ⦃ Shades G views u done.val ⦄) :
    Ends (checkShadow I t s last texts sent) fun c => c.1.length < 2 ^ 20 ∧ Checking aes none full 0 c.2 ∧ c.2.terms = t := by
  have W := O.1.words
  have d := (SeedEngine.Proof.degree_of ht).1
  refine (opening_ends W hg ht hs hu).bind fun ⟨Q, G⟩ ⟨e, P⟩ => (tally_ends W P).bind fun tally ht => ?_
  obtain ⟨views, u, -, fill, sh⟩ := h Q G e
  refine (Ends.call (P := fun a => (IsMirror a.1 (.onReplies G u) ∧ a.1.provers.val = 0 ∧ a.1.words.val = []) ∧
    a.2.views.val ≠ [] ∧ a.2.views.val.length ≤ 256 ∧ a.2.opened.val.length < 2 ^ 16) (spec_mono (sh tally.1) fun r k a c => ?_)).bind
    fun ⟨M, r⟩ ⟨⟨m1, m2, m3⟩, r1, r2, r3⟩ => Ends.test.bind fun _ _ => (Ends.demand ⟨m1.plan.1 ▸ lays P _, r2.trans_lt (by norm_num), r3.trans (by norm_num)⟩).bind fun _ _ => ?_
  · subst c
    unfold Shades logAt at k
    dsimp only at k
    split at k
    swap
    · exact k.elim
    rename_i c
    have v := congrArg (·.views.length) k.2
    have o := congrArg (·.opened.length) k.2
    simp only [logIn, List.length_map, List.length_take, bytes_length] at v o
    exact ⟨k.1, List.ne_nil_of_length_pos (by omega), by omega, o ▸ c.2⟩
  have zero (n) : Bounded n (2 ^ 17) (List.replicate n 0) := ⟨by simp, by simp⟩
  refine (give_ends W P m1 rfl fun _ _ => ⟨zero _, fun _ _ => ⟨planes_bounded d (by omega) _, zero _⟩⟩).bind fun M' ⟨y, a, b, c, p1, p2⟩ =>
    .pure ⟨?_, ⟨s, Q, y, b.1 ▸ P, rfl, a, nofun, b.2.2.2.1, fun f => by rw [b.1, b.2.2.1]; exact fill f, c, ⟨by simp [p1, m2], by simp [p2, m3]⟩,
      by simp [p2, m3], r1, r2.trans (by norm_num), r3⟩, rfl⟩
  simp [headOf, besideOf, digest, IsSource.bytes_length hu, hl, Log.bytes, logIn, List.length_flatten, Function.comp_def]
  dsimp only at r2 r3
  omega

end Refine.FrazilRobust.Proof.Sheets

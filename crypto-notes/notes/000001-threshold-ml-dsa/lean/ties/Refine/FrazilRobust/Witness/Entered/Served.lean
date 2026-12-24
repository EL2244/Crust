import Refine.FrazilRobust.Proof.Safe.Served
import Refine.FrazilRobust.Witness.Met
import Refine.FrazilRobust.Proof.Letter
import Refine.FrazilRobust.Proof.Coordinator.Sets
import Refine.SeedEngineFirm.Proof.Party
/-! # A coordinator sends the request of a batch -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Served
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.key (Group)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngineFirm (Board IsRoster)
open frazil_robust.coordinator (Coordinator)
open Refine.Frazil.Witness (zero_expands)
variable {g : Group} {t : Terms} {O : Office} {k : ℕ}

/-! ## What waits to be sent -/
def load (l : List Part) : ℕ := (l.map (·.2.length + 1)).sum
theorem load_le {a b : List Part} (h : a.Sublist b) : load a ≤ load b := (h.map _).sum_le_sum fun _ _ => Nat.zero_le _
/-- Nothing rides again, little is owed, and letters ask for few answers. -/
def Slim (k : ℕ) (O : Office) : Prop := (∀ l ∈ O.again, l = []) ∧ (∀ l ∈ O.owed, load l ≤ k) ∧ (∀ l ∈ O.riding, load l ≤ k) ∧ ∀ c ∈ O.counted, c ≤ 256
theorem at_or {α : Type} [Inhabited α] {P : α → Prop} {l : List α} (h : ∀ x ∈ l, P x) (d : P default) (j : ℕ) : P l[j]! := by
  by_cases c : j < l.length
  · rw [getElem!_pos l j c]; exact h _ (List.getElem_mem c)
  · rwa [getElem!_neg l j c]
theorem all_set {α : Type} {P : α → Prop} {l : List α} (h : ∀ x ∈ l, P x) {a} (d : P a) (j : ℕ) : ∀ x ∈ l.set j a, P x :=
  fun x m => (List.mem_or_eq_of_mem_set m).elim (h x) (· ▸ d)
theorem sent (h : Slim k O) (w U) {kind} (hk : Answered kind) (b) : ∃ a o c r, Slim k { O with again := a, owed := o, counted := c, riding := r } ∧
    (O.send w U kind b).1 =
      { O with again := a, owed := o, counted := c, riding := r, work := w, asked := U, number := O.number + 1, written := O.written ||| U } := by
  unfold Office.send
  extract_lets x
  suffices ∃ a o c r, Slim k { O with again := a, owed := o, counted := c, riding := r } ∧
      x.1 = { O with again := a, owed := o, counted := c, riding := r } from let ⟨a, o, c, r, s, e⟩ := this; ⟨a, o, c, r, s,
      congrArg (fun N : Office => { N with work := w, asked := U, number := O.number + 1, written := N.written ||| U }) e⟩
  refine List.foldlRecOn (motive := fun x : Office × _ => ∃ a o c r, Slim k { O with again := a, owed := o, counted := c, riding := r } ∧
    x.1 = { O with again := a, owed := o, counted := c, riding := r }) _ _ ⟨_, _, _, _, h, rfl⟩ ?_
  rintro ⟨_, _⟩ ⟨a, o, c, r, ⟨s1, s2, s3, s4⟩, rfl⟩ j -
  have e := at_or s1 rfl j.1
  have m := at_or (P := (load · ≤ k)) s2 (Nat.zero_le _) j.1
  dsimp only at e m ⊢
  refine ⟨_, _, _, _, ⟨all_set s1 rfl _, all_set s2 ?_ _, all_set s3 ?_ _, all_set s4 ?_ _⟩, rfl⟩ <;> rw [e, List.nil_append]
  · exact (load_le (List.drop_sublist ..)).trans m
  · rw [List.filter_append, List.filter_singleton, decide_eq_false (not_not.2 hk), cond_false, List.append_nil]
    exact (load_le (List.filter_sublist.trans (List.take_sublist ..))).trans m
  · exact List.countP_le_length.trans (by simp)
theorem loads {L : List (List Part)} (h : ∀ l ∈ L, load l ≤ k) : load L.flatten ≤ L.length * k := by
  induction L with
  | nil => simp [load]
  | cons l L ih =>
    have := ih fun x m => h x (by simp [m])
    have := h l (by simp)
    simp only [load, List.flatten_cons, List.map_append, List.sum_append, List.length_cons, Nat.add_mul] at *
    omega
theorem blanks (b : Bytes) : ∀ k, (joinUp (List.replicate k [] ++ [b])).length = 3 * k + b.length
  | 0 => by simp [joinUp]
  | k + 1 => by
    have := blanks b k
    cases k <;> simp_all [List.replicate_succ, joinUp]
    omega
/-- A coordinator that has lost nothing and holds no item. -/
structure Early (O : Office) : Prop where
  counts : O.drawn ≤ 2 ∧ O.number ≤ 2 ∧ O.score = ⟨0, 0, 0, 0, 0, 0, [0, 0, 0], 0, 0, 0, 0⟩ ∧ ∀ c ∈ O.stays, c = 0
  stock : O.docket = [] ∧ O.certificates = [] ∧ O.batches = [] ∧ O.free = [[], [], []]
theorem room {B} (fit : FitOffice g t B O) (h : Early O) (s : Slim 2 O) : Room O := by
  have n := fit.fixed.1.row.numbers
  have l := fit.holders
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at l
  have a := loads s.2.1
  have b := loads s.2.2.1
  have c := loads (k := 0) fun x m => by rw [s.1 x m]; rfl
  obtain ⟨c1, c2, c3, c4⟩ := h.counts
  obtain ⟨d1, d2, d3, d4⟩ := h.stock
  refine ⟨fun x m => ?_, ?_⟩
  · rw [c3] at m
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self] at m
    rcases m with (m | m) | m
    exacts [by omega, by omega, c4 x m ▸ Nat.two_pow_pos _]
  · simp only [load] at a b c
    simp only [d1, d2, d3, d4, List.flatten_append, List.map_append, List.sum_append, List.map_nil, List.sum_nil, List.length_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil]
    omega

variable [X : Ext] {aes : Cipher} (out : Outside aes)
include out
theorem requested (hg : FirmGroup g) (ht : Valid t) (hs : Serves t g.profile) {U : U32} (hU : U.val < 2 ^ g.profile.n.val ∧ g.profile.t.val ≤ card U.val)
    {salts : Slice Digest} (hl : salts.val.length = card U.val) {o : items.Order} (ho : InBounds o ∧ o.attempts.val = 2) (k) :
    Sure (requests g t U salts o 1 k) fun y => ∃ r L, y.1.stage = .Batch r L false := by
  have W := out.1.words
  have := rising_le U.val
  rw [requests, test_pos ⟨by simp [ho.2], by simp, hl, ho.1⟩, pure_bind]
  refine (Sure.ask ((SeedEngineFirm.Proof.births_holds W).1 _ _ (by rw [toVec_val] <;> simp only [hl, card] <;> omega))).bind fun b ⟨b1, b2, b3, b4, _⟩ => ?_
  dsimp only at b1 b2 b3 b4
  generalize salted _ = late at b4
  have e := bytes_bytesOf (b := bodyOf { o with late := late }) (by have := usize_big; rw [bodyOf_length]; omega)
  have h : IsSource g ⟨b, { o with late := late }, digestOf (SeedEngineFirm.birthName b), word (card U.val - 2 * g.profile.f.val)⟩ :=
    ⟨⟨b1, b2⟩, ⟨ho.1, by rw [b4, e]⟩, by rw [crew, b3]; exact hU, bytes_digestOf (by simp [SeedEngineFirm.birthName, digest]),
      by rw [crew, b3]; exact word_val (by unfold card; omega)⟩
  obtain ⟨L, G, u, p⟩ := laid W hg ht hs h
  refine (Sure.demand (by rw [IsSource.body_length h]; decide)).bind fun _ _ => ?_
  rw [sourceOf_eq h, plainly_ok, pure_bind]
  refine Sure.bind (P := (· = (L, G))) ⟨_, by rw [u]; exact bind_tc_ok .., rfl⟩ ?_
  rintro _ rfl
  exact (Sure.ask ((SeedEngineFirm.Proof.desksStart_holds W G p.ok.1).1 _).1).bind fun r _ => .pure ⟨_, _, rfl⟩
/-- All preparers send their salts. -/
theorem salts_in {B C o U} (sv : FrazilRobust.Served g t B C) (is : IsOffice g t B C O) (fit : FitOffice g t B O) (early : Early O)
    (few : O.drawn ≤ 1 ∧ O.number ≤ 1) (slim : Slim 1 O) (job : O.work = .salts o U) (ho : InBounds o ∧ o.attempts.val = 2)
    (hU : g.profile.t.val ≤ card U) (calm : O.choice.audited.val = 1 ∧ O.broken = false) :
    ∃ C N w, FrazilRobust.Served g t B C ∧ IsOffice g t B C N ∧ N.work = .batch w ∧ Room N ∧ N.Unclashed := by
  have n := fit.fixed.1.row.numbers
  have big := usize_big
  obtain ⟨rfl, alone⟩ : U = O.asked ∧ ¬ O.beside.isSome := by simpa [job, calm.2, FitWork] using fit.work.1
  have lt : O.asked < 2 ^ g.profile.n.val := Nat.right_le_or.trans_lt fit.queue.1
  have l32 : O.asked < 2 ^ 32 := lt.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  let parts (j : ℕ) : List Bytes := List.replicate (O.counted[j]! - 1) [] ++ [zeros 64]
  have short (j) : (joinUp (parts j)).length ≤ 1000 := by
    have := at_or slim.2.2.2 (Nat.zero_le _) j
    rw [blanks, zeros, List.length_replicate]; omega
  let L : List coordinator.Answer := (List.range g.profile.n.val).map fun j => ⟨word j, C.number, bytesOf (joinUp (parts j))⟩
  have eL : (sliceOf (vec L)).val = L := by rw [sliceOf_val, toVec_val (by simp [L]; omega)]
  have each : L.map replyIn = (List.range g.profile.n.val).map fun j => (j, O.number, joinUp (parts j)) := by
    rw [List.map_map]
    refine List.map_congr_left fun j m => ?_
    have := List.mem_range.1 m
    have := short j
    simp only [Function.comp, replyIn, word_val (n := j) (by omega), bytes_bytesOf (b := joinUp (parts j)) (by omega), show O.number = C.number.val from congrArg Office.number is.rest]
  have fair : (Call.round (sliceOf (vec L))).Fair := by
    rintro _ ⟨⟩
    rw [eL]
    refine (List.sum_le_card_nsmul _ 1001 (List.forall_mem_map.2 (List.forall_mem_map.2 fun j _ => ?_))).trans_lt (by simp; omega)
    have := short j
    have := congrArg List.length (bytes_bytesOf (b := joinUp (parts j)) (by omega))
    simp only [bytes, List.length_map] at this ⊢
    omega
  have heard (j) (m : j ∈ rising O.asked) : (O.gather g (L.map replyIn)).2.at j = zeros 64 := by
    have hj := rising_lt lt m
    have pos := fit.parts.2 (by simp [job]) j m
    have : O.partsFrom (L.map replyIn) j = some (parts j) := by
      rw [Office.partsFrom, each]
      rcases e : List.find? .. with _ | a
      · simpa using List.find?_eq_none.1 e _ (List.mem_map_of_mem (List.mem_range.2 hj))
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some e)
      obtain rfl : i = j := by simpa using List.find?_some e
      have := split_join (parts i) fun x m => by simp [parts] at m; simp [m]
      rw [show (parts i).length = O.counted[i]! by simp only [parts, List.length_append, List.length_replicate, List.length_singleton]; omega] at this
      simp only [Option.map_some, this]
      rw [Option.filter_some, if_pos, Option.getD_some]
      refine decide_eq_true ?_
      simp only [parts]
      cases O.counted[i]! - 1 <;> simp [List.replicate_succ]
    rw [Office.gather, Option.not_isSome_iff_eq_none.1 alone]
    simp [Got.at, hj, (List.mem_filter.1 m).2, this, parts]
  obtain ⟨a, b, ex, ha, hb⟩ : ∃ a b, (O.gather g (L.map replyIn)).1 = { O with owed := a, riding := b } ∧ (∀ l ∈ a, load l ≤ 2) ∧ ∀ l ∈ b, load l ≤ 2 := by
    rw [Office.gather, Option.not_isSome_iff_eq_none.1 alone]
    refine ⟨_, _, rfl, fun l m => ?_, fun l m => ?_⟩ <;> obtain ⟨i, h, rfl⟩ := List.mem_mapIdx.1 m
    · have := at_or (P := (load · ≤ 1)) slim.2.2.1 (Nat.zero_le _) i
      have := slim.2.1 _ (List.getElem_mem h)
      split <;> simp only [load, List.map_append, List.sum_append] at * <;> omega
    · have := slim.2.2.1 _ (List.getElem_mem h)
      split
      exacts [Nat.zero_le _, by omega]
  generalize eg : (O.gather g (L.map replyIn)).2 = got at heard
  have clear : (got.blame (rising O.asked) fun j => (got.at j).length ≠ 64).any = 0 := by
    have (f : ℕ → Prop) : those (rising O.asked) (fun j => (got.at j).length ≠ 64 ∧ f j) = 0 := by
      rw [those, List.filter_eq_nil_iff.2 fun j m => by simp [heard j m, zeros]]; rfl
    simp only [Got.blame, Blamed.any, this, Nat.or_self]
  have all : ((rising O.asked).map got.at).filter (·.length = 64) = (rising O.asked).map got.at :=
    List.filter_eq_self.2 (List.forall_mem_map.2 fun j m => by simp [heard j m, zeros])
  let M : Office := ({ O with owed := a, riding := b, work := .none }.draw ((rising O.asked).map got.at).flatten).1
  obtain ⟨y, ey, r, K, st⟩ := requested out fit.fixed.1 fit.fixed.2.1 fit.fixed.2.2.1 (U := Script.set O.asked) (by rw [set_val l32]; exact ⟨lt, hU⟩)
    (salts := sliceOf (vec (((rising O.asked).map got.at).map digestOf))) (by
      have := rising_le O.asked
      rw [set_val l32, sliceOf_val, toVec_val] <;> simp [card]; omega) ho
    (salted ({ O with owed := a, riding := b, work := .none }.draw ((rising O.asked).map got.at).flatten).2)
  obtain ⟨a', o', c', r', s, es⟩ := sent (O := M) (k := 2) ⟨slim.1, ha, hb, slim.2.2.2⟩ (.batch y.1) O.asked (kind := 1) (by simp [Answered]) [y.2]
  have run : (rounds g t B C.roster (L.map replyIn)).run O = .ok (.ok (M.send (.batch y.1) O.asked 1 [y.2]).2, (M.send (.batch y.1) O.asked 1 [y.2]).1) := by
    rw [rounds, acts_bind, acts_get, bind_tc_ok]
    dsimp only
    rw [test_pos (by simp [job]), acts_bind, inside_run, thenMap, map_eq_pure_bind, run_pure, bind_tc_ok, pure_bind]
    dsimp only
    rw [acts_bind, inside_run, ex, eg, job, Office.go, Office.request]
    dsimp only
    rw [if_pos clear, all, calm.1, run_of_ok (a := some y) (by rw [unless', ey]; exact bind_tc_ok ..), thenMap, map_eq_pure_bind, run_pure, bind_tc_ok, pure_bind]
    dsimp only [Option.elim]
    rw [if_neg fun c => by rw [es] at c; exact absurd (calm.2.symm.trans c.1) (by simp), acts_bind, becomes_run, bind_tc_ok]
    rfl
  have full := room fit early ⟨slim.1, fun l m => (slim.2.1 l m).trans (by omega), fun l m => (slim.2.2.1 l m).trans (by omega), slim.2.2.2⟩
  obtain ⟨z, ez, -, k⟩ := spec_imp_exists (rounds_holds aes out.1 g t B C O _ is fit full (fair _ rfl) _ (eL.symm ▸ run))
  refine ⟨z.2, _, y.1, sv.call is full (by simp [Office.Unclashed, job]) fair (by rw [Call.call, ez]; exact bind_tc_ok ..), k.1, rfl,
    room k.2.1 (es ▸ ⟨⟨Nat.succ_le_succ few.1, Nat.succ_le_succ few.2, early.counts.2.2⟩, early.stock⟩) (es ▸ s), fun w e => ?_⟩
  cases e
  exact ⟨by rw [es]; simp [M, Office.draw, early.stock.2.2.1], by simp [st]⟩
/-- **A coordinator enters a batch** under N different keys for claims. -/
theorem entered {p} (hp : Robust p) {keys : List Bytes} (hk : keys.length = p.n.val ∧ Apart keys) : ∃ g t B C O w, g.profile = p ∧
    FrazilRobust.Served g t B C ∧ IsOffice g t B C O ∧ O.work = .batch w ∧ Room O ∧ O.Unclashed := by
  have n := hp.numbers
  have big := usize_big
  let z (n : Usize) := Array.repeat n 0#u8
  let H : holder.Holders := ⟨z _, vec (keys.map bytesOf)⟩
  have eH : H.claims.val = keys.map bytesOf := toVec_val (by simp; omega)
  have size (x) (m : x ∈ keys) : x.length = 2592 := (hk.2.2 x m).1.trans (by decide +kernel)
  have back (x) (m : x ∈ keys) : bytes (bytesOf x).val = x := bytes_bytesOf (by rw [size x m]; omega)
  have few : Few H.claims.val := by
    refine (List.sum_le_card_nsmul _ 2596 (eH ▸ List.forall_mem_map.2 (List.forall_mem_map.2 fun x m => ?_))).trans_lt (by simp [eH]; omega)
    rw [← bytes_length, back x m, size x m]
  obtain ⟨_ | g, -, hg⟩ := spec_imp_exists (Frazil.Proof.group_new_on p (Array.make 3#usize [digestOf (holdersDigest H), z _, z _])
    (z _) (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)) hp (Frazil.Proof.Keys.reds.2 (by
      intro y hy
      obtain ⟨a, ha, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      rw [Array.repeat_val] at ha
      rw [List.eq_of_mem_replicate ha, Array.repeat_val] at hx
      rw [List.eq_of_mem_replicate hx]; decide)))
  · exact absurd hg zero_expands
  obtain ⟨hg, rfl, names, -⟩ := hg
  have ht := valid_met hp g.holders
  obtain ⟨_, e0, k0⟩ := spec_imp_exists (newOffice_holds aes out.1 g _ H ⟨1#usize, 0#usize, 1#usize, 1#usize⟩ (z _) few ht { hg with row := trivial })
  rw [if_pos ⟨⟨by rw [eH, owned, List.map_map, List.map_congr_left (f := _ ∘ bytesOf) (g := id) back, List.map_id]; exact hk.2, hp, ⟨rfl, rfl, rfl⟩, rfl, by simp [eH, hk.1], by
    rw [(List.cons.inj names).1, bytes_digestOf (by simp [holdersDigest, digest])]⟩, by simp [Scheduled]⟩] at k0
  obtain ⟨C, rfl, is, fit⟩ := k0
  have sv := FrazilRobust.Served.new hg ht few rfl e0
  generalize eO : Office.mk .. = O at is fit
  have early : Early O := by subst eO; exact ⟨⟨by simp, by simp, rfl, fun _ => List.eq_of_mem_replicate⟩, rfl, rfl, rfl, rfl⟩
  have blank {l : List Part} (m : l ∈ List.replicate g.profile.n.val []) : l = [] := List.eq_of_mem_replicate m
  have full := room fit early (by
    subst eO; exact ⟨fun _ => blank, fun _ m => blank m ▸ Nat.zero_le _, fun _ m => blank m ▸ Nat.zero_le _, fun _ m => by simp [List.eq_of_mem_replicate m]⟩)
  have every : card (everyone g.profile) = g.profile.n.val := by
    rw [card, Bureau.sorted_ext (k := List.range g.profile.n.val) (Frazil.Proof.rising_sorted _) List.pairwise_lt_range fun j => by
      simp only [Frazil.Proof.mem_rising, Bureau.testBit_everyone, decide_eq_true_eq, List.mem_range]; omega, List.length_range]
  have eU : O.choice.preparers.val &&& O.active g = everyone g.profile := by
    subst eO
    refine Bureau.bits_ext fun j => ?_
    simp [Office.active, Office.unnamed, setOf, set_val ((Bureau.everyone_lt g.profile).trans_le (Nat.pow_le_pow_right (by omega) (by omega : _ ≤ 32)))]
  obtain ⟨o, eo, ho⟩ : ∃ o, O.order g 2 false = .ok (o, everyone g.profile) ∧ InBounds o ∧ o.attempts.val = 2 := by
    unfold Office.order
    rw [eU]
    dsimp only
    rw [need, if_pos (by subst eO; simp [Office.Busy, every]; omega)]
    refine ⟨_, rfl, ?_⟩
    have (a κ : ℕ) : min a (512 / κ * κ) ≤ 512 := (Nat.min_le_right ..).trans (Nat.div_mul_le_self ..)
    simp only [InBounds]
    rw [word_val (by omega), word_val ((this ..).trans_lt (by omega)), word_val ((Nat.min_le_right ..).trans_lt (by omega))]
    exact ⟨⟨by omega, this .., Nat.min_le_right .., by omega⟩, rfl⟩
  obtain ⟨⟨r, C'⟩, e1, k1⟩ := spec_imp_exists ((officeStarts_holds aes out.1 g _ _ C O is fit full).1 2#usize false).2
  rw [Office.prepare, show (2#usize).val = 2 from rfl, eo] at k1
  rcases r with _ | _ <;> try exact k1.elim
  obtain ⟨a, b, c, d, s, es⟩ := sent (O := { O with signing := false }.oweAbandon (everyone g.profile)) (k := 1) (by
    subst eO
    refine ⟨fun _ => blank, fun l m => ?_, fun _ m => blank m ▸ Nat.zero_le _, fun _ m => by simp [List.eq_of_mem_replicate m]⟩
    obtain ⟨i, h, rfl⟩ := List.mem_mapIdx.1 m
    split <;> simp [load]) (.salts o (everyone g.profile)) (everyone g.profile) (kind := 0) (by simp [Answered]) [[]]
  have k := k1.2
  dsimp only [Functor.map, Except.map] at k
  rw [es] at k
  obtain ⟨C, N, w, h⟩ := salts_in out (sv.call (x := .prepare 2#usize false) is full (by subst eO; simp [Office.Unclashed]) nofun
    (by rw [Call.call, e1]; exact bind_tc_ok ..)) k.1 k.2.1 (by subst eO; exact ⟨⟨Nat.zero_le _, by simp [Office.oweAbandon], early.counts.2.2⟩, early.stock⟩)
    (by subst eO; exact ⟨Nat.zero_le _, le_rfl⟩) s rfl ho (by omega) (by subst eO; exact ⟨rfl, rfl⟩)
  exact ⟨g, _, _, C, N, w, rfl, h⟩
/-- The same from seeds. -/
theorem served_entered {p} (hp : Robust p) {seeds : List Bytes} (hs : seeds.length = p.n.val) (h : ∃ keys, seeds.mapM keyOf = some keys ∧ Apart keys) :
    ∃ g t B C O w, g.profile = p ∧ FrazilRobust.Served g t B C ∧ IsOffice g t B C O ∧ O.work = .batch w ∧ Room O ∧ O.Unclashed := by
  obtain ⟨keys, e, apart⟩ := h
  refine entered out hp ⟨hs ▸ ?_, apart⟩
  clear apart hs
  induction seeds generalizing keys with
  | nil => cases e; rfl
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨_, -, v, e, rfl⟩ := e
    exact congrArg (· + 1) (ih v e)

end Refine.FrazilRobust.Proof.Served

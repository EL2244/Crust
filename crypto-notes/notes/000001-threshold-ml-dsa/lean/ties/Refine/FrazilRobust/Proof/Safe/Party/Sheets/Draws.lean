import Refine.FrazilRobust.Proof.Safe.Party.Sheets.Rows
import Refine.FrazilRobust.Proof.Safe.Served.Basic
import Refine.FrazilRobust.Proof.Safe.Served.Shadows
/-! # Lanes that a holder draws again -/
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
open Refine.SeedEngineFirm.Proof (firmMirrored_holds mirrors_holds laneCalls_holds)
variable [X : Ext] {aes : Cipher} {sh : Share} {k : Keys} {s : items.Source} {G : Plan}

omit X in
theorem _root_.Refine.FrazilRobust.Holds.seeded (H : Holds sh k) : SeedEngineFirm.Seeded k := ⟨H.keys.1.keyed, H.keys.1.sets⟩
theorem layout_ends (W : Words64) {g t} (hg : FirmGroup g) (ht : Valid t) (hs : Frazil.Serves t g.profile) (hu : IsSource g s) :
    Ends (call (Layout.new g.profile t s)) fun x => Shaped s x.1 ∧ BatchPlan t s x.1 x.2 := by
  obtain ⟨L, G, e, p⟩ := laid W hg ht hs hu
  exact .call (by rw [e]; exact (spec_ok _).2 fun _ c => by cases c; exact ⟨(programs_holds W g t s hg.row hu).2.2.1 L G e, p⟩)
omit X in
theorem run_there {y names w a c v} (F : Framed G) (hw : w < G.nodes.val.length) (r : (node G w).ring = .Bit ∨ ∃ n, (node G w).ring = .Z n)
    (e : runOf G (allDrawn aes G k y) names w a c = some v) : v.There := by
  unfold runOf at e
  dsimp only at e
  split_ifs at e with d q <;> cases e
  swap
  · nofun
  rw [q] at d ⊢
  rw [← (Proof.Mirror.mask_wire F hw).2.1] at r
  rcases r with r | ⟨n, r⟩
  · obtain ⟨_, _, h⟩ := d.1
    simp only [allDrawn, drawnOn, h, Batch.total, r, if_true, SeedEngineFirm.lanesOf]
    simp [Batch.Vec.There]
  · exact Proof.Mirror.lanes_two d.1 r
omit X in
theorem mapM_each {α β : Type} {f : α → Option β} {l v} (h : l.mapM f = some v) : List.Forall₂ (fun a b => f a = some b) l v := by
  induction l generalizing v with
  | nil => cases h; exact .nil
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, e, u, h, rfl⟩ := h
    exact .cons e (ih h)
variable (O : Outside aes)
include O
/-- Runs of lanes have the words of their ring. -/
theorem runs_ends (F : FirmOk G) (hk : SeedEngineFirm.Seeded k) (e : k.terms = G.terms) {runs : List (ℕ × ℕ × ℕ)} (hl : runs.length < 2 ^ 32)
    (h : ∀ r ∈ runs, r.1 < G.nodes.val.length ∧ 0 < r.2.2 ∧ r.2.1 + r.2.2 < 2 ^ 32) :
    Ends (runsOf k s G runs) (List.Forall₂ (fun r d => ((node G r.1).ring = .Bit → (bitsIn d).length = deg G * ((r.2.2 + 63) / 64)) ∧
      ∀ n, (node G r.1).ring = .Z n → (wideIn d).length = deg G * r.2.2) runs) := by
  have W := O.1.words
  have M := firmMirrored_holds G F
  have big := F.lengths.1
  unfold cap at big
  have ev : (sliceOf (vec (runs.map fun r => (word r.1, word r.2.1, word r.2.2)))).val = runs.map fun r => (word r.1, word r.2.1, word r.2.2) := by
    rw [sliceOf_val, toVec_val (by simpa)]
  have w (r) (m : r ∈ runs) : (word r.1).val = r.1 ∧ (word r.2.1).val = r.2.1 ∧ (word r.2.2).val = r.2.2 :=
    have := h r m; ⟨word_val (by omega), word_val (by omega), word_val (by omega)⟩
  refine (Ends.ask (mirrors_holds W G M).1).bind fun Q q => (Ends.ask ((laneCalls_holds W _ aes O.1.cipher O.2.1 Q _ k _ M q.1
    (fun _ c => by cases c; exact ⟨hk, e⟩)).2 _ (by rw [ev]; simpa [cap]) ?_)).bind fun d hd => ?_
  · rw [ev]
    intro r m
    obtain ⟨a, ma, rfl⟩ := List.mem_map.1 m
    obtain ⟨w1, w2, w3⟩ := w a ma
    rw [w1, w2, w3]; exact h a ma
  rw [if_neg (by simp [Glass.holder]), ev] at hd
  generalize hv : List.mapM (m := Option) _ _ = o at hd
  rcases hd with ⟨hd⟩ | _
  swap
  · exact (Ends.plainly (P := fun _ => False) nofun).bind nofun
  have each := mapM_each hv
  have l1 := each.length_eq
  have l2 := hd.length_eq
  simp only [List.length_map, List.length_zip] at l1 l2
  refine (Ends.plainly (P := (· = _)) fun a c => (Except.ok.inj c).symm).bind ?_
  rintro _ rfl
  refine (Ends.demand (by omega)).bind fun _ _ => .pure (List.forall₂_iff_get.2 ⟨by omega, fun i h1 h2 => ?_⟩)
  have a := (List.forall₂_iff_get.1 hd).2 i h2 (by simp; omega)
  have b := (List.forall₂_iff_get.1 each).2 i (by simpa) (by omega)
  obtain ⟨w1, w2, w3⟩ := w _ (List.getElem_mem h1)
  simp only [List.get_eq_getElem, List.getElem_zip, List.getElem_map, w1, w2, w3, Glass.holder] at a b ⊢
  have lt := (h _ (List.getElem_mem h1)).1
  refine ⟨fun r => ?_, fun n r => ?_⟩
  · obtain ⟨x, c, -, p⟩ := (r ▸ a).bit (run_there F.toFramed lt (.inl r) b)
    rw [c]; exact p.1
  · obtain ⟨x, _, c, -, -, p, -⟩ := (r ▸ a).z (run_there F.toFramed lt (.inr ⟨n, r⟩) b)
    rw [c]; exact p
/-- The row that some bytes name. -/
theorem lane_ok {t L} (B : BatchPlan t s L G) (b : Bytes) : Ends (rowIn s G b) fun row => (match row with
    | .Word r => r = .K ∨ r = .L 22#usize
    | .Carried r _ => r = .Z 22#usize
    | _ => True) ∧ ∀ w i, row = .Lane w i → w.val < G.nodes.val.length ∧ i.val + 1 < 2 ^ 32 := by
  refine Ends.test.bind fun _ _ => Ends.bind (Served.last_sure O B).ends fun x h => ?_
  split
  · exact .pure ⟨trivial, nofun⟩
  split
  · rename_i c
    have m : ∀ r ∈ x.2.val, r = .K ∨ r = .L 22#usize := fun r q => by simpa using (Served.tally_rings B).subset (h.2 ▸ q)
    exact .pure ⟨m _ (bang_mem c.2.1), nofun⟩
  split
  swap
  · split
    exacts [.pure ⟨rfl, nofun⟩, .plainly nofun]
  refine (Ends.ask ((SeedEngineFirm.Proof.named_holds O.1.words).1 G _ _ B.ok.1.toFramed)).bind fun y e => .plainly fun a q => ?_
  rcases f : y.filter (·.2.2 = none) with _ | z <;> rw [f] at q <;> cases q
  refine ⟨trivial, fun w i c => ?_⟩
  cases c
  rw [(Option.filter_eq_some_iff.1 f).1] at e
  dsimp only at e
  split at e
  swap
  · cases e
  rename_i lt
  have := (B.ok.1.nodes _ lt.1).2.2.1
  have w : z.1 = word (number ((b.drop 1).take 4)) := by
    split at e
    · cases e; rfl
    · split at e <;> cases e; rfl
    · cases e; rfl
    · cases e
  exact ⟨w ▸ lt.1, by have := lt.2; unfold cap at *; omega⟩
variable (H : Holds sh k)
include H
theorem verdicts_ends {sources : List items.Source} (hs : ∀ x ∈ sources, IsSource sh.group x) {kits : List ((ℕ × ℕ) × ℕ)} (hl : kits.length ≤ 16)
    (h : ∀ x ∈ kits, x.2 < 128 ∧ ∃ y ∈ sources[x.1.1]?, x.1.2 < y.order.kits.val) : Ends (verdictParts sh k sources kits) fun _ => True := by
  refine (Ends.foldlM (fun _ _ => True) trivial fun i hi out _ => ?_)
  have hi' : i < sources.length := by simpa using hi
  have u := hs _ (List.getElem_mem hi')
  simp only [List.getElem_zipIdx, Nat.zero_add, verdictsFrom]
  split
  · exact .pure trivial
  refine (layout_ends O.1.words H.share.group H.keys.1.valid H.keys.2.1 u).bind fun ⟨L, G⟩ ⟨S, B⟩ => ?_
  have κ := (IsSource.slots u H.share.group.row).1
  have one (x) (m : x ∈ kits.zipIdx.filter (·.1.1.1 = i)) : x.1.1.2 ≤ 512 ∧ ∃ n, IsWire G (L.kits.val[slotOf sources[i] x.1.1.2]?.elim 0 fun l =>
      (nats l.verdicts.val)[x.1.2]!) .Bit n := by
    obtain ⟨m, e⟩ := List.mem_filter.1 m
    obtain ⟨c, y, hy, lt⟩ := h _ ((List.mem_zipIdx' m).2 ▸ List.getElem_mem _)
    rw [of_decide_eq_true e, Option.mem_def, List.getElem?_eq_getElem hi'] at hy
    cases hy
    have sl : slotOf sources[i] x.1.1.2 < L.kits.val.length := by
      have := Nat.mod_lt x.1.1.2 κ; have := Nat.mod_le x.1.1.2 sources[i].slots.val
      rw [S.slots.2, slotOf]; omega
    have len := (S.kits _ (List.getElem_mem sl)).2.2
    refine ⟨by have := u.body.1.2.1; omega, inSlotOf sources[i].order.kits.val sources[i].slots.val (slotOf sources[i] x.1.1.2), ?_⟩
    rw [List.getElem?_eq_getElem sl, Option.elim_some, getElem!_pos _ _ (by simpa [len])]
    simp only [nats, List.getElem_map]
    exact (B.verdicts (_, _) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem sl)) _ (List.getElem_mem _)).1
  refine (runs_ends O B.ok.1 H.seeded B.ok.2.2.1.symm ?_ ?_).bind fun d hd => (Ends.demand fun v hv => ?_).bind fun _ _ => .pure trivial
  · have := List.length_filter_le (fun x : ((ℕ × ℕ) × ℕ) × ℕ => decide (x.1.1.1 = i)) kits.zipIdx
    simp only [List.length_map, List.length_zipIdx] at this ⊢; omega
  · intro r m'
    obtain ⟨x, m, rfl⟩ := List.mem_map.1 m'
    have := Nat.div_le_self x.1.1.2 sources[i].slots.val
    exact ⟨(one x m).2.choose_spec.1, Nat.one_pos, by have := (one x m).1; dsimp only; omega⟩
  · obtain ⟨r, m', q⟩ := Served.from_left hd hv
    obtain ⟨x, m, rfl⟩ := List.mem_map.1 m'
    rw [q.1 (one x m).2.choose_spec.2.1, Batch.deg, B.ok.2.2.1]; simp
omit X O H in
theorem blocks {α β : Type} {f : α → List β} {Q : ℕ → β → Prop} {l : List α} (h : ∀ a ∈ l, (f a).length = 11 ∧ ∀ x ∈ (f a).zipIdx, Q x.2 x.1) (n : ℕ) :
    ∀ x ∈ (l.flatMap f).zipIdx (11 * n), Q (x.2 % 11) x.1 := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    intro x hx
    rw [List.flatMap_cons, List.zipIdx_append, (h a (by simp)).1, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨x, i⟩ := x
      obtain ⟨p, q, e⟩ := List.mem_zipIdx hx
      have := (h a (by simp)).1
      dsimp only
      rw [show i % 11 = i - 11 * n by omega, e]
      exact (h a (by simp)).2 (_, _) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem _))
    · exact ih (fun b m => h b (by simp [m])) (n + 1) x (by rwa [Nat.mul_succ])
theorem nonces_ends (hu : IsSource sh.group s) {l : List ℕ} (hl : l.length ≤ 128) (h : ∀ y ∈ l, y < s.order.attempts.val) (b) {A}
    (R : Recalls (degreeOf k.terms) A) : Ends (nonceParts sh k s l b A) fun x => x.length = l.length ∧ ∀ v ∈ x, v.length = degreeOf k.terms * 2816 := by
  refine (layout_ends O.1.words H.share.group H.keys.1.valid H.keys.2.1 hu).bind fun ⟨L, G⟩ ⟨S, B⟩ => Ends.test.bind fun _ hb => ?_
  have κ := (IsSource.slots hu H.share.group.row).1
  have top := hu.body.1.1
  have one (y) (hy : y < s.order.attempts.val) : (drawnFor s L y).length = 11 ∧ ∀ x ∈ (drawnFor s L y).zipIdx,
      (x.1.1 < G.nodes.val.length ∧ 0 < x.1.2.2 ∧ x.1.2.1 + x.1.2.2 < 2 ^ 32) ∧ (∃ n, (node G x.1.1).ring = .Z n) ∧ x.1.2.2 = if x.2 < 5 then 1280 else 1536 := by
    have sl : slotOf s y < L.nonces.val.length := by
      have := Nat.mod_lt y κ; have := Nat.mod_le y s.slots.val
      rw [S.slots.1, slotOf]; omega
    have l0 := (S.nonces _ sl 0 (by omega)).1
    have l1 := (S.nonces _ sl 1 (by omega)).1
    have := Nat.div_le_self y s.slots.val
    simp only [drawnFor, List.range_succ, List.range_zero, List.nil_append, List.flatMap_append, List.flatMap_singleton, List.zipIdx_append, List.length_append,
      List.length_map, l0, l1, List.mem_append, true_and]
    rintro ⟨x, i⟩ (m | m) <;> obtain ⟨p, q, e⟩ := List.mem_zipIdx m <;> simp only [List.length_map, l0, l1] at q <;> dsimp only <;> rw [e, List.getElem_map]
    · obtain ⟨⟨n, w, -⟩, -⟩ := B.lifts _ sl 0 (by omega) _ (List.getElem_mem (n := i - 0) (by omega))
      exact ⟨⟨w.1, by simp [Frazil.places], by simp [Frazil.places]; omega⟩, ⟨n, w.2.1⟩, by simp [Frazil.places]; omega⟩
    · obtain ⟨⟨n, w, -⟩, -⟩ := B.lifts _ sl 1 (by omega) _ (List.getElem_mem (n := i - (0 + (5 + 0))) (by omega))
      exact ⟨⟨w.1, by simp [Frazil.places], by simp [Frazil.places]; omega⟩, ⟨n, w.2.1⟩, by simp [Frazil.places]; omega⟩
  dsimp only
  generalize hq : List.filter _ (l.zip _) = q
  have sub : q.length ≤ 128 ∧ ∀ x ∈ q, x.1 < s.order.attempts.val := by
    subst hq
    exact ⟨(List.length_filter_le ..).trans (by simp; omega), fun x m => h _ (List.of_mem_zip (List.mem_of_mem_filter m)).1⟩
  have all := blocks (l := q) (f := fun x => drawnFor s L x.1) (Q := fun i r => (r.1 < G.nodes.val.length ∧ 0 < r.2.2 ∧ r.2.1 + r.2.2 < 2 ^ 32) ∧
    (∃ n, (node G r.1).ring = .Z n) ∧ r.2.2 = if i < 5 then 1280 else 1536) (fun x m => one _ (sub.2 x m)) 0
  refine (runs_ends O B.ok.1 H.seeded B.ok.2.2.1.symm ((Served.flat_le fun x m => (one _ (sub.2 x m)).1.le).trans_lt (by omega)) fun r m => ?_).bind
    fun d hd => (Ends.demand ?_).bind fun _ _ => .pure ⟨by simp, fun v hv => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    exact (all (_, i) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi))).1
  · rintro ⟨v, i⟩ m
    obtain ⟨-, hi, ev⟩ := List.mem_zipIdx m
    have hi' := hi.trans_eq ((Nat.zero_add _).trans hd.length_eq.symm)
    obtain ⟨-, ⟨n, r⟩, e⟩ := all (_, i) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi'))
    have := ((List.forall₂_iff_get.1 hd).2 i hi' (by omega)).2 n r
    rw [List.get_eq_getElem, List.get_eq_getElem, e, Batch.deg, B.ok.2.2.1] at this
    exact ev ▸ this
  · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hv
    have pl (f : ℕ → GR (degreeOf k.terms) 17) : (planes 2816 f).length = degreeOf k.terms * 2816 := by simp [planes, List.length_flatMap]
    rw [lessWide, List.length_zipWith, nonceTold, nonceFrom, nonceFrom, pl, List.getElem_mapIdx]
    have hi' : i < l.length := by simpa using hi
    cases e : recalled A s l[i] (textAt b i) with
    | none => simp [pl]
    | some x =>
      simp only [recalled, Option.bind_eq_some_iff, Option.filter_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, heldNonce,
        Option.join_eq_some_iff] at e
      obtain ⟨n, ⟨a, ⟨ha, -⟩, hn⟩, t, rfl⟩ := e
      have := congrArg List.length t
      have le := Nat.mul_le_mul_left 30752 (show i + 1 ≤ l.length from hi')
      simp only [bytes_length, textAt, List.length_take, List.length_drop] at this
      obtain c | c := (R a ha).2 n (List.mem_of_getElem? hn)
      · rw [c] at this; simp at this; omega
      · simp [c.2]

end Refine.FrazilRobust.Proof.Sheets

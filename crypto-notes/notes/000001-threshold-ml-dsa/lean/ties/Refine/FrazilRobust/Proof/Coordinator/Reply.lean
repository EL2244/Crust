import Refine.FrazilRobust.Proof.Coordinator.Opened
import Refine.FrazilRobust.Proof.Coordinator.Next
import Refine.SeedEngine.Proof.Wide
/-! # The reply and the picks of a step -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

omit X in
theorem add_masks_spec (s : Slice U64) (terms : Slice seed_engine.large.Six) (h : s.val.length ≤ terms.val.length) (hs : RedP s.val) (ht : RedSix terms.val) :
    coordinator.run.add_masks s terms ⦃ r => nats r.val = (nats s.val).mapIdx fun i x => (x + (sixCoeffs ((elsSix terms.val).getD i 0))[0]!) % Large.P ⦄ := by
  unfold coordinator.run.add_masks coordinator.run.add_masks_loop
  refine index_loop _ (fun k (y : Slice U64) => nats y.val = changedTo k (fun i x => (x + (sixCoeffs ((elsSix terms.val).getD i 0))[0]!) % Large.P) id (nats s.val))
    _ _ _ _ (by simp) (by rw [changedTo_zero, List.map_id]) ?_ ?_
  · intro i it it' y hi e hy
    simp only [coordinator.run.add_masks_loop.body, e, bind_tc_ok]
    have hi : i.val < s.val.length := by simpa using hi
    have iy : i.val < y.val.length := by have := congrArg List.length hy; simp at this; omega
    have it : i.val < terms.val.length := by omega
    step as ⟨x, hx⟩
    step as ⟨w, hw⟩
    step as ⟨z, hz⟩
    have ex : x.val = s.val[i.val].val := by rw [hx, map_at! hy _ iy, changedTo_at (by simpa using hi)]; simp [nats]
    have rw' : RedP w.val := hw ▸ ht _ (List.getElem_mem it)
    step with Large.prime_add x z (ex ▸ hs _ (List.getElem_mem _)) (hz ▸ rw' _ (List.getElem_mem _)) as ⟨u, hu⟩
    step as ⟨y1, hy1⟩
    refine ⟨_, rfl, ?_⟩
    rw [changedTo_succ (by simpa using hi), ← hy, hy1, Slice.set_val_eq, nats, List.map_set, hu, ex,
      show (elsSix terms.val).getD i.val 0 = elSix w by simp [elsSix, it, hw], Large.sixCoeffs_elSix w rw', hz]
    simp [nats]
  · intro it it' y e hy
    simp only [coordinator.run.add_masks_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rwa [changedTo_all (by simp)] at hy⟩
omit X in
/-- The masked numbers of the last n named positions, and the reply. -/
def sumsOf (c : Course) (n : ℕ) : List ℕ :=
  (List.range n).map fun i => (c.voices.map fun v => (sixCoeffs (v.sent[4]!.p.getD (c.picks.length - n + i) 0))[0]!).sum % Large.P
omit X in
def replyOf (c : Course) (sums : List ℕ) : Bytes :=
  (if c.tale.steps = [] then (List.range 2).flatMap fun b => kBytes (c.voices.map (·.sent[0]!.k.getD b 0)).sum else []) ++ pack 49 sums
omit X in
theorem sumsOf_fit (c : Course) (n : ℕ) : Bounded n Large.P (sumsOf c n) :=
  ⟨by simp [sumsOf], fun x m => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 m; exact Nat.mod_lt _ (by decide)⟩
omit X in
theorem numbers_spec (hr : IsCourse r c) (n : Usize) (hn : n.val ≤ c.picks.length) (hv : ∀ v ∈ c.voices, v.sent[4]!.p.length = c.picks.length) :
    Run.numbers r n ⦃ s => nats s.val = sumsOf c n.val ⦄ := by
  unfold Run.numbers Run.numbers_loop
  have lp := hr.1.length_eq; have lv := hr.2.1.length_eq
  step as ⟨z, hz, _⟩
  have : n.val ≤ r.picks.len.val := by simp; omega
  step as ⟨a, ha⟩
  have ea : a.val = c.picks.length - n.val := by simpa [lp] using ha
  refine over_loop c.voices _ (fun l (s : alloc.vec.Vec U64) => nats s.val = (List.range n.val).map fun i =>
    (l.map fun v => (sixCoeffs (v.sent[4]!.p.getD (c.picks.length - n.val + i) 0))[0]!).sum % Large.P) _ _ _ (by simpa using lv) (by simp [hz, nats]) ?_ ?_
  · intro j it it' s hj e hs
    simp only [Run.numbers_loop.body, e, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut]
    have jr : j.val < r.signers.val.length := by omega
    step as ⟨w, hw⟩
    have k4 := kinds_val.2.2.2.1
    have : (UScalar.cast .Usize story.MASK).val < w.sent.length := by rw [k4]; simp
    step as ⟨o, ho⟩
    have k := (rel_at hr.2.1 j.val jr).says.at _ (hw ▸ this)
    simp only [← hw, ← ho] at k
    rw [k4, getElem!_pos c.voices _ hj] at k
    have lo := k.lengths.2.trans (hv _ (List.getElem_mem hj))
    have : a.val ≤ o.p.length := by show _ ≤ o.p.val.length; omega
    step as ⟨y, hy, _⟩
    have ls : s.val.length = n.val := by simpa using congrArg List.length hs
    step with add_masks_spec s.slice y (by show s.val.length ≤ _; rw [hy, List.length_drop]; omega) (Large.redP_of_nats fun x m => by
      rw [show nats s.slice.val = _ from hs] at m
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 m; exact Nat.mod_lt _ (by decide)) (fun x m => k.2 x (List.mem_of_mem_drop (hy ▸ m))) as ⟨s1, h1⟩
    refine ⟨_, rfl, h1.trans ?_⟩
    rw [show nats s.slice.val = _ from hs]
    refine List.ext_getElem (by simp) fun i _ _ => ?_
    simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_range, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Nat.mod_add_mod, hy, ← k.1, both, elsSix, List.map_drop, List.getD_eq_getElem?_getD, List.getElem?_drop, ea]
  · intro it it' s e hs
    simp only [Run.numbers_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hs⟩
omit X in
theorem replyOf_length (c : Course) (sums : List ℕ) : (replyOf c sums).length = (if c.tale.steps = [] then 64 else 0) + (sums.length * 49 + 7) / 8 := by
  unfold replyOf
  split <;> simp [List.range_succ, kBytes, Large.pack_length']
  omega
omit X in
theorem reply_spec (W : Words64) (hr : IsCourse r c) (hv : ∀ v ∈ c.voices, v.sent[0]!.k.length = 2) (s : Slice U64) (hs : s.val.length ≤ 16) (red : RedP s.val) :
    Run.reply r s ⦃ x => bytes x.val = replyOf c (nats s.val) ⦄ := by
  unfold Run.reply replyOf
  have M := usize_max W
  have es : r.story.steps.val.isEmpty = true ↔ c.tale.steps = [] := by rw [← hr.reads.tale]; simp [tale]
  have coin (b : Usize) (hb : b.val < 2) : Run.impl.coin r b ⦃ x => elK x = (c.voices.map (·.sent[0]!.k.getD b.val 0)).sum ⦄ :=
    sum_spec story.COIN kinds_val.1 (by omega) hr.2.1 b fun v m => hv v m ▸ hb
  step as ⟨b, hb⟩
  refine spec_bind (Pₘ := fun o : alloc.vec.Vec U8 => bytes o.val =
    if c.tale.steps = [] then (List.range 2).flatMap fun b => kBytes (c.voices.map (·.sent[0]!.k.getD b 0)).sum else []) ?_ fun o ho => ?_
  · split
    · step with coin 0#usize (by simp) as ⟨k, hk⟩
      step with SeedEngine.Proof.encodeK_spec k (.new U8) (by simp; omega) as ⟨o, ho⟩
      step with coin 1#usize (by simp) as ⟨k1, hk1⟩
      refine spec_mono (SeedEngine.Proof.encodeK_spec k1 o (by rw [← bytes_length, ho]; simp [kBytes]; omega)) fun x hx => ?_
      rw [hx, ho, hk, hk1, if_pos (es.1 (hb ▸ ‹_›))]; simp [List.range_succ]
    · rw [spec_ok, if_neg (mt es.2 (hb ▸ ‹_›))]; rfl
  · refine spec_mono (SeedEngine.Proof.put_wide_spec W o s 49#usize (by rw [← bytes_length, ho]; split <;> simp [List.range_succ, kBytes]) (by omega) (by simp))
      fun x hx => by rw [hx, ho, Large.map_mod_P red]; rfl
omit X in
theorem note_spec (W : Words64) (hr : IsCourse r c) {n H} (hc : FitCourse g c n H) (s : story.Step) (picks : alloc.vec.Vec frazil.view.Picked) {l}
    (hp : List.Forall₂ IsChosen picks.val l) (lp : l.length ≤ 16) (sums : Slice U64) (ls : sums.val.length ≤ 16) (shown : alloc.vec.Vec U8) :
    Run.note r s picks sums shown ⦃ r' => IsCourse r' { c with picks := c.picks ++ l, tale := { c.tale with
      steps := c.tale.steps ++ [Stride.mk (bytes s.d.val) s.masked.val s.released.val]
      hashes := c.tale.hashes ++ l.map (·.pick.ct), numbers := c.tale.numbers ++ nats sums.val, shown := bytes shown.val } } ⦄ := by
  unfold Run.note Run.note_loop
  have M := usize_max W; have sz := hc.sizes; have l1 := hr.1.length_eq; have l2 := hp.length_eq
  have e := hr.reads.tale
  have e1 : r.story.steps.val.length = c.tale.steps.length := by rw [← e]; simp [tale]
  have e2 : r.story.hashes.val.map (bytes ·.val) = c.tale.hashes := congrArg Tale.hashes e
  have e3 : r.story.numbers.val.length = c.tale.numbers.length := by rw [← e]; simp [tale]
  have : r.story.steps.val.length < Usize.max := by omega
  step as ⟨v, hv⟩
  refine spec_bind (over_loop l _ (fun k (h : alloc.vec.Vec (Array U8 48#usize)) => h.val.map (bytes ·.val) = c.tale.hashes ++ k.map (·.pick.ct))
    (fun h => h.val.map (bytes ·.val) = c.tale.hashes ++ l.map (·.pick.ct)) _ _ (by simpa using l2) (by simpa using e2) ?_ ?_) fun h hh => ?_
  · intro i it it' h hi e' hh
    simp only [Run.note_loop.body, e', bind_tc_ok]
    have : i.val < picks.val.length := by omega
    step as ⟨p, ep⟩
    have : h.val.length < Usize.max := by have := congrArg List.length hh; simp at this; omega
    step as ⟨h1, eh⟩
    exact ⟨_, rfl, by rw [eh, List.map_append, hh, List.map_append, List.append_assoc, ep]; simpa using ((List.forall₂_iff_get.1 hp).2 _ ‹_› hi).2.2.2.1⟩
  · intro it it' h e' hh
    simp only [Run.note_loop.body, e', bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hh⟩
  step with append_spec r.picks picks (by omega) as ⟨v2, _, h2, _⟩
  step with extend_spec' core.clone.CloneU64 (fun _ => rfl) r.story.numbers sums (by omega) as ⟨v3, h3⟩
  exact Reads.course { hr.reads with tale := by rw [← e] at hh ⊢; simp [tale, hv, hh, h3], picks := h2 ▸ List.rel_append hr.1 hp }
omit X in
/-- The pick at a position, if its attempt is kept. -/
def pickOf (g : Group) (O : Office) (c : Course) (shown : Bytes) (i : ℕ) : Option (Option Chosen) := (O.kept c.positions[i]!.1).elim (some none) fun k =>
  (shiftOf shown c.tale.first i).map (chosen (matrix g) c.mu fun a => (nats k.w.val)[a.val]!)
omit X in
theorem mem_tags {i} (hi : i < c.positions.length) : (0, c.positions[i]!.1) ∈ loose O ++ (aside none ++ tags c) :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (get_mem hi)))))
omit X in
theorem position_name (hr : IsCourse r c) {i} (hi : i < r.positions.val.length) : ident r.positions.val[i].1 = c.positions[i]!.1 := by
  rw [← map_at! hr.reads.positions i hi]
theorem pick_at_spec (h : St g t B R a none C O (tags c)) (hr : IsCourse r c) (shown : Slice U8) (i : Usize) (hi : i.val < c.positions.length) {y}
    (e : pickOf g O c (bytes shown.val) i.val = some y) : coordinator.run.Coordinator.pick_at C r shown i ⦃ o => Option.Rel IsChosen o y ⦄ := by
  unfold coordinator.run.Coordinator.pick_at
  have : i.val < r.positions.val.length := by rw [← hr.reads.positions] at hi; simpa [Desk.pairs] using hi
  step as ⟨x, x', hx⟩
  have ex : ident x = c.positions[i.val]!.1 := by rw [← position_name hr this, ← hx]
  step with attempt_spec h x (ex ▸ mem_tags hi) as ⟨o, ho⟩
  obtain ⟨k, hk, -, hw, -⟩ := h.inv.kept (mem_tags (O := O) hi)
  rw [pickOf, hk, Option.elim_some, Option.map_eq_some_iff] at e
  obtain ⟨s, es, rfl⟩ := e
  rw [ho, ex, hk]
  obtain ⟨aes, S⟩ := h.sound
  refine try_some ?_
  rw [h.group, ← hr.reads.mu]
  refine (@Frazil.Proof.picks_holds X.toFrazil aes S g h.ground.on).2.2.2.1 _ _ _ _ _ _ _ _ h.is.fixed.2.2.2.1 ?_
    (by rw [← es, ← hr.reads.tale]; rfl)
  rw [IsDigits, deref_val]
  refine List.ext_getElem (by rw [nats_length, List.length_ofFn, hw.1]) fun j k1 k2 => ?_
  rw [List.getElem_ofFn, getElem!_pos _ j k1, ZMod.val_cast_of_lt]
  obtain ⟨z, m, ez⟩ := List.mem_map.1 (List.getElem_mem k1)
  exact ez ▸ hw.2 z m
theorem picks_spec (h : St g t B R a none C O (tags c)) (hr : IsCourse r c) (shown : Slice U8) (n : Usize) (hn : c.picks.length + n.val ≤ c.positions.length)
    (h16 : c.positions.length ≤ 16) {l} (e : (List.range' c.picks.length n.val).mapM (pickOf g O c (bytes shown.val)) = some l) :
    coordinator.run.Coordinator.picks C r shown n ⦃ p x => List.Forall₂ IsChosen p.val l.reduceOption ∧
      bytes x.val = l.reduceOption.flatMap (challengeBytes ·.pick) ⦄ := by
  unfold coordinator.run.Coordinator.picks coordinator.run.Coordinator.picks_loop
  have M := h.ground.max; have lp := hr.1.length_eq
  have el := Desk.Proof.mapM_eq e
  have ll : l.length = n.val := by simpa using (congrArg List.length el).symm
  have : (52#usize).val * n.val ≤ Usize.max := by simp; omega
  step as ⟨i, hi⟩
  have : r.picks.len.val + n.val ≤ Usize.max := by simp; omega
  step as ⟨b, hb⟩
  have eb : b.val = c.picks.length + n.val := by simpa [lp] using hb
  refine index_loop _ (fun k (s : alloc.vec.Vec frazil.view.Picked × alloc.vec.Vec U8) => c.picks.length ≤ k ∧
    List.Forall₂ IsChosen s.1.val (l.take (k - c.picks.length)).reduceOption ∧ s.2.val.length ≤ 52 * s.1.val.length ∧
    bytes s.2.val = (l.take (k - c.picks.length)).reduceOption.flatMap (challengeBytes ·.pick)) _ _ _ _ (by simp; omega)
    (by simp [lp, alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro k it it' ⟨p, x⟩ hk e' ⟨k0, k1, k2, k3⟩
    simp only [coordinator.run.Coordinator.picks_loop.body, e', bind_tc_ok]
    have lt : k.val - c.picks.length < l.length := by omega
    have ek : pickOf g O c (bytes shown.val) k.val = some l[k.val - c.picks.length] := by
      have := map_at el (k.val - c.picks.length) (by simp; omega)
      rwa [List.getElem_range', Nat.one_mul, Nat.add_sub_cancel' k0, List.getElem_map] at this
    step with pick_at_spec h hr shown k (by omega) ek as ⟨o, ho⟩
    rw [show k.val + 1 - c.picks.length = k.val - c.picks.length + 1 by omega, take_step _ lt, List.reduceOption_append]
    dsimp only at k1 k2 k3
    have lp' : p.val.length ≤ 16 := k1.length_eq ▸ (List.reduceOption_length_le _).trans (by simp; omega)
    generalize l[k.val - c.picks.length] = y at ho
    cases ho with
    | none => exact (spec_ok _).2 ⟨_, rfl, by omega, by simpa using k1, k2, by simpa using k3⟩
    | some ho =>
      step with (Frazil.Proof.digests_holds h.ground.words).2.2.2.2.1 _ _ x ho.2 (by omega) as ⟨x1, h1⟩
      have : p.val.length < Usize.max := by omega
      step as ⟨p1, e1⟩
      have := congrArg List.length h1
      rw [challengeBytes, ← ho.2.2.2.1] at this
      exact ⟨_, rfl, by omega, e1 ▸ List.rel_append k1 (.cons ho .nil), by simp [e1] at this ⊢; omega, by simp [h1, k3]⟩
  · rintro it it' ⟨p, x⟩ e' ⟨-, k1, -, k3⟩
    simp only [coordinator.run.Coordinator.picks_loop.body, e', bind_tc_ok, spec_ok]
    rw [List.take_of_length_le (by omega)] at k1 k3
    exact ⟨_, rfl, k1, k3⟩

end Refine.FrazilRobust.Proof.Bureau

import Refine.SeedEngine.Proof.OnSlots.Laws
/-! # Plans with parts and claims by slot: Verdict -/
noncomputable section
namespace Refine.SeedEngine.Batch.OnSlots.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {r : run.Run} {x : Party} {P : Plan} {f : Folds}
open Verdict

/-- d holds the tested wires of a ring, and its blinds are there. -/
def Kept (x : Party) (f : Folds) (d : store.Data) (σ : Check.Claimed) : Prop :=
  if BySlot f then Slots.Holds x.plan f.ring (2 * f.by_slot.val.length) (Check.Slots.tested x.plan f x.mem σ.all) d ∧
    ∀ a ∈ f.by_slot.val, (x.mem.points a.blinds.val).There ∧ (x.mem.points a.common.val).There
  else Ready x f ∧ Weighted x f d (x.testedIn (f, σ))
def Tested (x : Party) (t : List store.Data) : Prop := x.Prepares → x.claims.length = x.plan.folds.val.length ∧ t.length = x.claims.length ∧
  ∀ i (h1 : i < x.plan.folds.val.length) (h2 : i < x.claims.length) (h3 : i < t.length), Kept x x.plan.folds.val[i] t[i] x.claims[i]

theorem weighed_spec (W : Words64) (h : Runnable x.plan) (R : Runs r x) (i : Usize) (hi : i.val < x.claims.length)
    (hf : i.val < x.plan.folds.val.length) (e : f = x.plan.folds.val[i.val]) (lv : x.plan.weighed.val + f.blocks.val.length ≤ x.done)
    (T : TestsThere x f) : run.Run.weighed r i ⦃ d => Kept x f d x.claims[i.val] ⦄ := by
  have um := umax W
  have ep := R.fixed.1
  have mem : f ∈ x.plan.folds.val := e ▸ List.getElem_mem hf
  obtain ⟨nx, nr⟩ := no_link h R
  have hc : i.val < r.claims.val.length := R.claims.1 ▸ hi
  have C := R.claims.2.2 i.val hc x.claims[i.val] (List.getElem?_eq_getElem hi)
  rw [getElem!_pos x.plan.folds.val _ hf, ← e, min_eq_right (by omega)] at C
  unfold TestsThere at T
  unfold Kept
  by_cases c : BySlot f
  · rw [if_pos c] at T
    simp only [if_pos c]
    obtain ⟨d, ed, hd⟩ := spec_imp_exists ((((Check.Slots.Proof.spread_holds W).2.2 _ f (spread h mem c).1 _ _ R.store).2.2 _ _
      ((held_all c).1 C)).2.2 fun a ha => (T a ha).1)
    rw [(Slots.Proof.blinds_holds W r f (sited h R mem c) (ep ▸ (spread h mem c).2)).1 i _ d (by rw [ep, e]; exact List.getElem?_eq_getElem hf)
      (List.getElem?_eq_getElem hc) nr (ep ▸ ed)]
    refine (spec_ok _).2 ⟨⟨hd, ?_⟩, fun a ha => (T a ha).2⟩
    unfold Check.Slots.tested
    split <;> exact nofun
  rw [if_neg c] at T
  simp only [if_neg c]
  rw [held_one c] at C
  have I := ringIn h mem c
  obtain ⟨c1, c2, c3⟩ := I.counts
  have sl := h.plain.slots_bounds
  have Y : Ready x f := ⟨mem, lv, T.1, T.2, by simp [nx], by simp [nx, h.batch.2.1]⟩
  have there := tested_there x.mem _ C
  have key : run.Run.tested r i ⦃ d =>
      IsVec (deg x.plan) 1 f.ring (f.tested.val * (1 + f.further.val.length)) d (x.testedIn (f, x.claims[i.val])) ∧
      (x.testedIn (f, x.claims[i.val])).There ⦄ := by
    unfold run.Run.tested
    rw [ep]
    step as ⟨g, hg⟩
    obtain rfl : f = g := e.trans hg.symm
    step as ⟨d, hd⟩
    step with ((checkedOn_holds W _ h.plain f (List.mem_append_left _ mem) (single h mem c).1 _ _ R.store).2.2 _ _ (hd ▸ C)).2 T.1 as ⟨rows, hr⟩
    step as ⟨n, hn⟩
    have hn : n.val = 1 + f.further.val.length := by simpa using hn
    step as ⟨short, hb⟩
    step as ⟨u, _⟩
    step as ⟨v, _⟩
    step as ⟨i4, hi4⟩
    have hi4 : i4.val = if short then 1 else 0 := by cases short <;> simp_all
    have : i4.val < 2 := by split at hi4 <;> omega
    step as ⟨w, _⟩
    step as ⟨b, hh⟩
    subst hh
    step as ⟨o, ho⟩
    have ho : o.val = 1 := by simpa using ho
    step as ⟨m, hm⟩
    rw [c3, if_neg (no_gaps h _), Nat.sub_zero] at hr
    simp only [nr, Party.testedIn, nx]
    exact (spec_ok _).2 ⟨hr, there⟩
  unfold run.Run.weighed
  step with key as ⟨d, h1, h2⟩
  rw [ep]
  step as ⟨g, hg⟩
  obtain rfl : f = g := e.trans hg.symm
  step as ⟨b, hb⟩
  split <;> rename_i q
  · exact (spec_ok _).2 ⟨Y, weighted_alone I mem (by simpa [hb] using q) h1 h2⟩
  step as ⟨g', hg'⟩
  obtain rfl : f = g' := hg.trans hg'.symm
  exact spec_mono (weigh_slots_spec I R mem (by simpa [hb] using q) h1 h2) fun d hd => ⟨Y, hd⟩

section
variable (W : Words64) (h : Runnable x.plan) (R : Runs r x) {k : keys.Keys} (F : Paired k) (fit : x.On k) {w : terms.Weight}
  (hw : IsWeight x.plan.terms (preparers x.plan) x.me 0 w) (t : Slice store.Data) (T : Tested x t.val)
include W h R hw T
theorem parts_spec (rank : Usize) (hr : rank.val < (allTargets x.plan).length) (i : Usize) (hi : i.val < x.plan.folds.val.length) :
    run.Run.verdict_term r i t rank w ⦃ p => IsPart (checkRings x.plan)[i.val]! 1 p
      (if x.Prepares then (x.plan.folds.val.zip x.claims).map (blinded x rank.val) else (checkRings x.plan).map (.zero · 1))[i.val]! ⦄ := by
  have e : (checkRings x.plan)[i.val]! = x.plan.folds.val[i.val].ring := by simp [checkRings, hi]
  have ep := R.fixed.1
  unfold run.Run.verdict_term
  rw [ep]
  step as ⟨f, hf⟩
  have mem : f ∈ x.plan.folds.val := hf ▸ List.getElem_mem hi
  step with prepares_spec h.plain R as ⟨b, hb⟩
  rw [e, ← hf]
  split <;> rename_i c
  · obtain ⟨t1, t2, t3⟩ := T (hb.1 c)
    step as ⟨d, hd⟩
    have a := t3 i.val hi (by omega) (by omega)
    rw [← hf, ← hd, Kept] at a
    rw [if_pos (hb.1 c), getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_zip, ← hf, blinded]
    by_cases q : BySlot f
    · rw [if_pos q] at a ⊢
      have := (Slots.Proof.blinds_holds W r f (sited h R mem q) (ep ▸ (spread h mem q).2)).2 x.mem _ d rank w (ep ▸ R.store) a.2 (ep ▸ a.1) (ep ▸ hr)
      rwa [ep, R.fixed.2.1] at this
    · rw [if_neg q] at a ⊢
      exact blinded_spec W (ringIn h mem q) R a.1 hw hr d rank rfl a.2
  · rw [if_neg (mt hb.2 c), getElem!_pos _ _ (by simpa [checkRings])]
    simp only [checkRings, List.getElem_map, ← hf]
    exact zero_spec _ (ring_of h.plain mem)
include F fit
theorem toward_spec (rank v : Usize) (hr : rank.val < (allTargets x.plan).length) (hv : v.val = (allTargets x.plan)[rank.val]) {b : Bytes}
    (e : toTarget k x rank.val = some b) (out : alloc.vec.Vec U8) (rings : alloc.vec.Vec Ring) (hg : rings.val = checkRings x.plan)
    (ho : out.val.length < 2 ^ 58) {β : Type} {g : alloc.vec.Vec U8 → Result β} {post}
    (hf : ∀ o, bytes o.val = bytes out.val ++ b → o.val.length = out.val.length + eachBytes (checkRings x.plan) → g o ⦃ post ⦄) : (do
      let p ← run.Run.toward r k t (rank, v) w
      let o ← run.put_all out p.deref rings.deref
      g o) ⦃ post ⦄ := by
  obtain ⟨l, e1, rfl⟩ := Option.map_eq_some_iff.1 e
  rw [getElem!_pos (allTargets x.plan) _ hr, ← hv] at e1
  have v1 : v.val < x.plan.terms.n.val := h.plain.target_lt (hv ▸ List.getElem_mem hr)
  have := h.plain.n_le
  have l2 := h.plain.each_le
  have l4 := h.plain.rings_le
  have lr : (checkRings x.plan).length = x.plan.folds.val.length := by simp [checkRings]
  generalize hz : (if x.Prepares then (x.plan.folds.val.zip x.claims).map (blinded x rank.val) else (checkRings x.plan).map (Vec.zero · 1)) = z at e1
  have lz : z.length = (checkRings x.plan).length := by
    rw [← hz]; split
    · rename_i c; simp [lr, (T c).1]
    · simp
  apply spec_bind (Pₘ := fun p => AreParts (checkRings x.plan) p.val l)
  · unfold run.Run.toward
    dsimp only
    apply spec_bind (Pₘ := fun p => AreParts (checkRings x.plan) p.val z)
    · unfold run.Run.toward_loop
      refine index_loop _ (fun j (p : alloc.vec.Vec terms.Part) => p.val.length = j ∧
        ∀ i (h : i < p.val.length), IsPart (checkRings x.plan)[i]! 1 p.val[i] z[i]!) _ _ _ _ (by simp) (by simp) ?_ ?_
      · rintro i it it' p hi e ⟨I, J⟩
        have hi : i.val < x.plan.folds.val.length := by simpa [R.fixed.1] using hi
        simp only [run.Run.toward_loop.body, e, bind_tc_ok]
        refine spec_bind (parts_spec W h R hw t T rank hr i hi) fun a ha => ?_
        step as ⟨p', hp⟩
        refine ⟨_, rfl, by simp [hp, I], fun j hj => ?_⟩
        simp only [hp, List.getElem_append]
        split
        · exact J j _
        · obtain rfl : j = i.val := by simp [hp] at hj; omega
          simpa [hz] using ha
      · rintro it it' p e ⟨I, J⟩
        simp only [run.Run.toward_loop.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by simpa [R.fixed.1, lr] using I, lz, J⟩
    intro p hp
    step as ⟨_, _⟩
    step as ⟨b, hb⟩
    simp only [hb, if_true, bind_tc_ok]
    step as ⟨_, _⟩
    step as ⟨b, hb⟩
    simp only [hb, if_true, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    step with ends_spec h.plain R v (by omega) as ⟨ends, he⟩
    have n := fit.2.2.1
    step with Parts.cover_spec W k _ p.slice z ends.deref (UScalar.cast .U8 v) r.g l (by have := F.me; rw [n] at this; omega) F.marks (fun a ha => by
      have m : a.val ∈ (listed (preparers x.plan ||| 2 ^ v.val)).erase x.me := he ▸ List.mem_map_of_mem (by simpa using ha)
      obtain ⟨m1, m2⟩ := ((listed_nodup _).mem_erase_iff).1 m
      have : a.val < x.plan.terms.n.val := by
        by_contra c
        have := Nat.testBit_lt_two_pow ((Nat.or_lt_two_pow h.plain.preparers_lt (Nat.pow_lt_pow_right (by norm_num) v1)).trans_le
          (Nat.pow_le_pow_right (by norm_num) (not_lt.1 c)))
        rw [(mem_listed.1 m2).2] at this
        cases this
      exact ⟨by omega, by rw [F.pairs, n]; exact this, fun c => m1 (by rw [c, fit.1])⟩) hp
      (by rw [deref_val, he, R.view.1, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp; omega)]; exact e1) as ⟨s, hs⟩
    exact hs
  intro p hp
  step with put_all_spec W h.plain.degree out p.deref rings.deref (v := l) (fun a ha => h.plain.rings_whole (by simpa [hg] using ha))
    (by simpa [hg] using l2) (by simpa [hg] using hp) ho as ⟨o, h1, h2⟩
  exact hf o (by simpa [hg] using h1) (by simpa [hg, lr] using h2)
theorem toward_all_spec (out kept : alloc.vec.Vec U8) (ho : out.val = []) (hk : kept.val = []) {a : List Bytes} {b : Bytes}
    (ha : ((ranks x.plan).filter fun v => x.Prepares ∧ holder x.plan v ≠ x.me).mapM (toTarget k x) = some a)
    (hb : toTarget k x ((allTargets x.plan).idxOf x.me) = some b) : run.Run.toward_all r k t w out kept
      ⦃ o c => bytes o.val = a.flatten ∧ bytes c.val = b ∧ b.length = eachBytes (checkRings x.plan) ⦄ := by
  have key : ∀ {l : List ℕ} {a}, l.mapM (toTarget k x) = some a →
      (∀ v ∈ l, (toTarget k x v).isSome) ∧ a.flatten = l.flatMap fun v => (toTarget k x v).getD [] := by
    intro l
    induction l with
    | nil => intro a e; cases e; simp
    | cons v l ih =>
      intro a e
      cases c : toTarget k x v <;> cases d : l.mapM (toTarget k x) <;> simp [c, d] at e
      simp [← e, c, ih d]
      exact (ih d).1
  obtain ⟨a1, a2⟩ := key ha
  have := h.plain.targets_le
  have l2 := h.plain.each_le
  have mi := List.idxOf_lt_length_of_mem R.bounds.1
  have em := R.fixed.2.1
  unfold run.Run.toward_all
  step as ⟨ts, hts⟩
  step as ⟨rs, hrs⟩
  rw [R.fixed.1] at hts hrs
  have lt : ts.val.length = (allTargets x.plan).length := by rw [← hts, nats_length]
  unfold run.Run.toward_all_loop
  refine index_loop _ (fun j (s : alloc.vec.Vec U8 × alloc.vec.Vec U8) => s.1.val.length ≤ 7872 * j ∧
    bytes s.1.val = (((List.range j).filter fun v => x.Prepares ∧ holder x.plan v ≠ x.me).flatMap fun v => (toTarget k x v).getD []) ∧
    if (allTargets x.plan).idxOf x.me < j then bytes s.2.val = b ∧ b.length = eachBytes (checkRings x.plan) else s.2.val = [])
    _ _ _ _ (by simp) (by simp [ho, hk]) ?_ ?_
  · rintro i it it' ⟨o, c⟩ hi e ⟨I0, I, J⟩
    have hi : i.val < (allTargets x.plan).length := by simpa [lt] using hi
    have hh : holder x.plan i.val = (allTargets x.plan)[i.val] := getElem!_pos (allTargets x.plan) _ hi
    simp only [run.Run.toward_all_loop.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    have hv' : v.val = (allTargets x.plan)[i.val] := by simp [← hts, hv, nats]
    rw [List.range_succ, List.filter_append, List.flatMap_append]
    dsimp only at *
    split <;> rename_i d
    · have ei : (allTargets x.plan).idxOf x.me = i.val := by rw [← em, ← d, hv']; exact (listed_nodup _).idxOf_getElem _ hi
      rw [if_neg (by omega)] at J
      refine toward_spec W h R F fit hw t T i r.me hi (d ▸ hv') (ei ▸ hb) c rs hrs (by simp [J]) fun c' h1 h2 =>
        (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, ?_, ?_⟩
      · simp [I, hh, ← hv', d, em]
      · rw [J] at h1 h2
        rw [if_pos (by omega)]
        exact ⟨h1, by rw [← show bytes c'.val = b from h1, bytes_length]; simpa using h2⟩
    · have ne : holder x.plan i.val ≠ x.me := fun g => d (UScalar.eq_of_val_eq (by omega))
      have ei : (allTargets x.plan).idxOf x.me ≠ i.val := fun g => ne (by rw [hh]; simp only [← g]; exact List.getElem_idxOf mi)
      have J' : if (allTargets x.plan).idxOf x.me < i.val + 1 then bytes c.val = b ∧ b.length = eachBytes (checkRings x.plan) else c.val = [] := by
        rwa [if_congr (Q := (allTargets x.plan).idxOf x.me < i.val) (by omega) rfl rfl]
      refine spec_bind (prepares_spec h.plain R) fun p hp => ?_
      split <;> rename_i g
      · step as ⟨u, hu⟩
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (a1 i.val (List.mem_filter.2 ⟨List.mem_range.2 hi, by simp [hp.1 g, ne]⟩))
        refine toward_spec W h R F fit hw t T i u hi (by rw [hu, ← hv, hv']) hz o rs hrs (by omega) fun o' h1 h2 =>
          (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, ?_, J'⟩
        simp [h1, I, hp.1 g, ne, hz]
      · exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, by simp [I, mt hp.2 g], J'⟩
  · rintro it it' ⟨o, c⟩ e ⟨_, I, J⟩
    simp only [run.Run.toward_all_loop.body, e, bind_tc_ok]
    rw [vec_len_val, lt] at I J
    rw [if_pos mi] at J
    exact (spec_ok _).2 ⟨_, rfl, by rw [a2]; exact I, J⟩
end
theorem kept_kept {d σ} (h : Kept x f d σ) : Kept { x with kept := [] } f d σ := by
  unfold Kept at *
  split <;> rename_i c
  · rw [if_pos c] at h; exact h
  · rw [if_neg c] at h
    exact h.imp_left fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩
theorem verdict_message (O : Others) (W : Words64) {X : seed_engine.Ext} {aes : Cipher} (A : Aes X aes) (L : Aligns X) (h : Runnable x.plan)
    (R : Runs r x) {k : keys.Keys} (F : Paired k) (fit : x.On k) (hs : x.stage = .Prepared) {a : Move Bytes} (e : verdict aes k x = .ok a) :
    run.Run.verdict r k ⦃ o r' => Ends Same (.Ok o) { r' with stage := .Verdict } (a.1, { a.2 with stage := .Verdict }) ⦄ := by
  have um := umax W
  unfold verdict at e
  generalize hy : (if x.Prepares then { x with mem := drawn aes x.plan k .Blind x.rid x.mem } else x) = y at e
  simp only [need_bind, draws_bind, halts_pure] at e
  obtain ⟨N, outs, e1, kept, e2, rfl⟩ := e
  have ep : y.plan = x.plan := by rw [← hy]; split <;> rfl
  have es : y.stage = .Prepared := by rw [← hy]; split <;> exact hs
  have fit : y.On k := by rw [← hy]; split <;> exact fit
  have key : run.Run.all_tested r k ⦃ t r1 => Runs r1 y ∧ Tested y t.val ⦄ := by
    unfold run.Run.all_tested
    step with prepares_spec h.plain R as ⟨b, hb⟩
    split <;> rename_i c
    swap
    · rw [if_neg (mt hb.2 c)] at hy
      exact (spec_ok _).2 ⟨hy ▸ R, fun p => absurd (hy ▸ p) (mt hb.2 c)⟩
    rw [if_pos (hb.1 c)] at hy
    step with O.draws W X aes A L r.plan k r.store x.mem .Blind r.rid (R.fixed.1 ▸ h.plain.sourced) (R.fixed.1 ▸ h.draw) F
      (by rw [fit.2.2.1, ep, R.fixed.1]) (R.fixed.1 ▸ R.store) as ⟨s, S⟩
    rw [R.fixed.1, R.fixed.2.2.2.1] at S
    have R1 : Runs { r with store := s } y := hy ▸ ⟨R.fixed, R.view, S, R.link, R.claims, R.coins, R.waiting, R.tables, R.panels, R.bounds, R.unused, R.seals⟩
    obtain ⟨n1, n4⟩ := N (hy ▸ hb.1 c)
    have l2 : y.plan.folds.val.length ≤ 6 := by simpa [checkRings, ep] using h.plain.rings_le
    apply spec_bind (Pₘ := fun t => Tested y t.val)
    swap
    · exact fun t ht => (spec_ok _).2 ⟨R1, ht⟩
    unfold run.Run.all_tested_loop
    refine index_loop _ (fun j (t : alloc.vec.Vec store.Data) => t.val.length = j ∧ ∀ i (h1 : i < y.plan.folds.val.length) (h2 : i < y.claims.length)
      (h3 : i < t.val.length), Kept y y.plan.folds.val[i] t.val[i] y.claims[i]) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' t hi e ⟨I, J⟩
      have hi : i.val < y.plan.folds.val.length := by simpa [R.fixed.1, ep] using hi
      simp only [run.Run.all_tested_loop.body, e, bind_tc_ok]
      refine spec_bind (weighed_spec W (ep ▸ h) R1 i (n1 ▸ hi) hi rfl (n4 _ (List.getElem_mem hi)).1 (n4 _ (List.getElem_mem hi)).2) fun d hd => ?_
      step as ⟨t', ht⟩
      refine ⟨_, rfl, by simp [ht, I], fun j h1 h2 h3 => ?_⟩
      simp only [ht, List.getElem_append]
      split
      · exact J j _ _ _
      · obtain rfl : j = i.val := by simp [ht] at h3; omega
        simpa using hd
    · rintro it it' t e ⟨I, J⟩
      simp only [run.Run.all_tested_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, fun _ => ⟨n1, by simpa [R.fixed.1, n1, ep] using I, J⟩⟩
  rw [← ep] at h
  unfold run.Run.verdict
  step with key as ⟨t, r1, R1, T⟩
  step with weight_spec W h.plain R1 r1.plan.parties.preparers 0#usize (R1.fixed.1 ▸ h.plain.preparers_lt) h.plain.slots_bounds.1 as ⟨w, r2, hw, R2, _⟩
  rw [R1.fixed.1] at hw
  step with verdict_bytes_spec W r2.plan (R2.fixed.1 ▸ h.plain) as ⟨i, hi⟩
  step as ⟨v, hv⟩
  have := Nat.mul_le_mul (show i.val ≤ 7872 by rw [hi, R2.fixed.1]; exact h.plain.each_le)
    (show v.val.length ≤ 31 by rw [← nats_length, hv, R2.fixed.1]; exact h.plain.targets_le)
  step as ⟨j, _⟩
  simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
  step with wipe_spec as ⟨c, hc⟩
  have R3 : Runs { r2 with kept := .new U8 } { y with kept := [] } :=
    ⟨R2.fixed, ⟨R2.view.1, R2.view.2.1, R2.view.2.2.1, rfl, R2.view.2.2.2.2⟩, R2.store, R2.link, R2.claims, R2.coins, R2.waiting, R2.tables,
      R2.panels, ⟨R2.bounds.1, R2.bounds.2.1, by simp [es], by simp [es]⟩, R2.unused, R2.seals⟩
  step with toward_all_spec (x := { y with kept := [] }) W h R3 F fit hw t.deref
    (fun p => by rw [deref_val]; exact (T p).imp_right (.imp_right fun g i a b c => kept_kept (g i a b c))) _ c (with_capacity_val ..) hc e1 e2
    as ⟨o, c', h1, h2, h3⟩
  simp only [alloc.vec.Vec.clear, bind_tc_ok]
  exact (spec_ok _).2 ⟨h1, R2.fixed, ⟨R2.view.1, rfl, R2.view.2.2.1, h2, R2.view.2.2.2.2⟩, { R2.store with stars := .nil }, ⟨.none, nofun⟩,
    ⟨rfl, Nat.zero_le _, nofun⟩, R2.coins, R2.waiting, R2.tables, R2.panels, ⟨R2.bounds.1, R2.bounds.2.1, fun _ => h3, nofun⟩, R2.unused, R2.seals⟩

end Refine.SeedEngine.Batch.OnSlots.Proof

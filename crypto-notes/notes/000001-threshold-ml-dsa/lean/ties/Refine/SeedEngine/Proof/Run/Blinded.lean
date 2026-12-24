import Refine.SeedEngine.Proof.Run.Short
import Refine.SeedEngine.Proof.Rings.Lanes
import Refine.SeedEngine.Proof.Large
/-! # A run: tested wires times blinds -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Proof
open Refine.Mldsa (Gives read)
variable {r : run.Run} {x : Party}
namespace Verdict
variable {f : Folds}

/-- What Verdict reads in one ring. -/
structure Ready (x : Party) (f : Folds) : Prop where
  mem : f ∈ x.plan.folds.val
  level : x.plan.weighed.val + f.blocks.val.length ≤ x.done
  opened : Check.OpenThere x.plan f x.mem
  blinds : ∀ w ∈ f.blinds :: f.further.val, (x.mem.points w.val).There
  link : (∀ y ∈ x.link, GapNeeds x.plan y x.mem) ∧ x.link.isSome = x.plan.link.isSome

theorem ring_of {P : Plan} (h : Regular P) (hf : f ∈ P.folds.val) : CheckRing f.ring := h.rings_whole (List.mem_map_of_mem hf)
theorem no_gap {P : Plan} {ring : Ring} (h1 : ring ≠ .F) (h2 : ring ≠ .P26) : ¬ ∃ t, GapIn P ring t := fun ⟨t, _, e⟩ => by
  unfold gapRing at e
  split at e
  exacts [h1 e.symm, h2 e.symm]
/-- The rows of all slots. -/
theorem counts {P : Plan} (h : RunOk P) (hf : f ∈ P.folds.val) : f.further.val.length < P.terms.slots.val ∧ f.tested.val ≤ 3 ∧
    Check.testedCount f = (f.tested.val - if ∃ t, GapIn P f.ring t then 1 else 0) * (1 + f.further.val.length) := by
  have key : ∀ {R : Type} [CommRing R] (C : Check.Checks R), Check.FoldsOk C P f →
      f.further.val.length < P.terms.slots.val ∧ (f.last.isSome → f.further.val.length = 0) := fun C c => by
    refine ⟨c.further.1, fun l => ?_⟩
    obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 l
    have b := c.last
    rw [e] at b
    have d := c.counts.2
    have := c.further.1
    have := h.check.1 (by by_contra n; rw [if_neg fun t => n t.1] at d; exact b.1 d)
    omega
  have c := h.check.2 f (List.mem_append_left _ hf)
  have ⟨a, b⟩ : f.further.val.length < P.terms.slots.val ∧ (f.last.isSome → f.further.val.length = 0) := by
    split at c
    · exact key _ c
    · refine ⟨by have := c.further; omega, fun l => ?_⟩
      obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 l
      have b := c.ring.last
      rw [e] at b
      rw [b.2.1]; rfl
    · exact key _ c.1
    · exact key _ c
    · exact key _ c.1
    · exact key _ c
  have t := (h.blinds f hf).1
  refine ⟨a, by split_ifs at t <;> omega, ?_⟩
  rw [t, Nat.add_sub_cancel, Check.testedCount]
  split_ifs with l
  · rw [b l]
  · simp
  · simp

/-- The ring over 2^n has one blind for each slot, and one tested wire in each if there are several. -/
theorem countsL {P : Plan} (h : RunOk P) (hf : f ∈ P.folds.val) {n : Usize} (e : f.ring = .L n) :
    f.further.val.length + 1 = P.terms.slots.val ∧ (f.further.val.length = 0 ∨ f.tested.val = 1) := by
  have c := h.check.2 f (List.mem_append_left _ hf)
  have t := (h.blinds f hf).1
  rw [e] at c t
  refine ⟨c.further, ?_⟩
  have b := c.ring.last
  cases l : f.last with
  | some a => rw [l] at b; exact .inl (by rw [b.2.1]; rfl)
  | none => exact .inr (by simpa [l, Check.order, nats, c.small.2.1, no_gap (P := P) (ring := .L n) nofun nofun] using t)
theorem countsSix {P : Plan} (h : RunOk P) (hf : f ∈ P.folds.val) (e : f.ring = .Six) : f.further.val = [] := by
  have c := h.check.2 f (List.mem_append_left _ hf)
  rw [e] at c
  exact c.2
theorem countsLarge {P : Plan} (h : RunOk P) (hf : f ∈ P.folds.val) (e : f.ring = .Large6) : f.further.val = [] := by
  have c := h.check.2 f (List.mem_append_left _ hf)
  rw [e] at c
  exact c.2.1
/-- What the steps of Verdict need of a ring with one claim. -/
structure RingIn (P : Plan) (f : Folds) : Prop where
  plain : Regular P
  one : f.by_slot.val = []
  blinds : BlindsOk P f
  counts : f.further.val.length < P.terms.slots.val ∧ f.tested.val ≤ 3 ∧
    Check.testedCount f = (f.tested.val - if ∃ t, GapIn P f.ring t then 1 else 0) * (1 + f.further.val.length)
  wide : ∀ n, f.ring = .L n → (f.further.val = [] ∨ f.further.val.length + 1 = P.terms.slots.val) ∧ (f.further.val.length = 0 ∨ f.tested.val = 1)
  six : f.ring = .Six ∨ f.ring = .Large6 → f.further.val = []
theorem ringIn {P : Plan} (h : RunOk P) (hf : f ∈ P.folds.val) : RingIn P f :=
  ⟨h.plain.toRegular, (h.plain.whole.2.2.1 f hf).1, h.blinds f hf, counts h hf, fun _ e => (countsL h hf e).imp_left .inr,
    fun e => e.elim (countsSix h hf) (countsLarge h hf)⟩
/-- The weight that the tested wire of slot s gets before the blinds. -/
def early (x : Party) (f : Folds) (n s : ℕ) : Lam n := if f.further.val ≠ [] ∧ 1 ≤ s ∧ s < x.plan.terms.slots.val then weightZ x.plan.terms n (preparers x.plan) x.me s else 1
/-- d holds the tested wires v. In the ring over 2^n those of further slots carry their weights. -/
def Weighted (x : Party) (f : Folds) (d : store.Data) (v : Vec) : Prop := match f.ring with
  | .L n => ∃ a, d = .L a ∧ a.val.length = f.tested.val * (1 + f.further.val.length) ∧ (v.ls n.val).length = a.val.length ∧
      ∀ s, (a.val.map (elL n.val)).getD s 0 = (v.ls n.val).getD s 0 * early x f n.val s
  | ring => IsVec (deg x.plan) 1 ring (f.tested.val * (1 + f.further.val.length)) d v ∧ v.There
theorem powers (h : Regular x.plan) (R : Runs r x) (hf : f ∈ x.plan.folds.val) {n : Usize} (e : f.ring = .L n) :
    1 ≤ n.val ∧ n.val ≤ 41 ∧ ArePowersL (deg x.plan) n.val r.z.val := by
  have m : Ring.L n ∈ checkRings x.plan := e ▸ List.mem_map_of_mem (f := (·.ring)) hf
  obtain ⟨a, b⟩ := RingOk.bits (.inr (h.rings_whole m).ok)
  have p := R.unused.1
  rw [Powers, bits_of_fold _ h m, if_neg (by omega)] at p
  exact ⟨a, b, p⟩
theorem weight_slot {t : keys.Terms} (h : Valid t) {n U j : ℕ} (h1 : 1 ≤ n) (hU : U < 2 ^ t.n.val) (hj : j < t.n.val) (s : ℕ) :
    embedL (degree_of h).1 h1 (weight (pointG _ n) (inG _ n (Words.Rings.slotNum t s)) U j) = weightZ t n U j s := by
  have hm := (degree_of h).1
  have hd := (degree_of h).2
  have sl : 1 ≤ t.slots.val := (Words.Rings.valid_bounds h).2.1
  have pt : ∀ l, embedL hm h1 (pointG _ n l) = pointZ _ n l := fun l => embedL_digits hm h1 _
  have es : digits (zetaL (degreeOf t) n) (Words.Rings.slotNum t s) = slotZ t n s := by
    unfold Words.Rings.slotNum slotZ; split <;> simp
  rw [weightZ, weight, weight, map_prod]
  refine Finset.prod_congr rfl fun l hl => ?_
  obtain ⟨ne, hl⟩ := Finset.mem_erase.1 hl
  have := Finset.mem_range.1 (members_subset hU hl)
  have u : IsUnit (pointG (degreeOf t) n j - pointG _ n l) := unit_inG hm (by omega) (by omega) (by omega)
  rw [map_mul, map_sub, pt, embedL_digits, es, ← pt j, ← pt l, ← map_sub]
  exact congrArg _ (inverse_eq (by rw [← map_mul, Ring.mul_inverse_cancel _ u, map_one])).symm
theorem weigh_slots_spec (h : RingIn x.plan f) (R : Runs r x) (hf : f ∈ x.plan.folds.val) (more : f.further.val ≠ []) {d v}
    (hd : IsVec (deg x.plan) 1 f.ring (f.tested.val * (1 + f.further.val.length)) d v) (t : v.There) :
    run.Run.weigh_slots r f.ring d ⦃ d' => Weighted x f d' v ⦄ := by
  unfold run.Run.weigh_slots Weighted
  rcases ring_of h.plain hf with e | e | ⟨n, e, -⟩ | e | e | e <;> simp only [e] at hd ⊢ <;> try exact (spec_ok _).2 ⟨hd, t⟩
  obtain ⟨n1, n2, z⟩ := powers h.plain R hf e
  obtain ⟨c1, c2⟩ := h.wide n e
  have c1 := c1.resolve_left more
  obtain ⟨a, rfl, rfl, -, la, -⟩ := hd.lam t
  have V := h.plain.terms
  have me := me_lt h.plain R
  have fit := points_fit V
  have room : x.plan.terms.slots.val ≤ a.val.length := by
    have := h.blinds.2.1
    have := Nat.mul_le_mul_right (1 + f.further.val.length) this
    omega
  rw [R.fixed.1, Vec.ls_two]
  refine spec_bind (Pₘ := fun b : alloc.vec.Vec lam.Lam => b.val.length = a.val.length ∧
    ∀ s, (b.val.map (elL n.val)).getD s 0 = (a.val.map (elL n.val)).getD s 0 * early x f n.val s) ?_
    fun b hb => (spec_ok _).2 ⟨b, rfl, hb.1.trans la, by simp [hb.1], hb.2⟩
  unfold run.Run.weigh_slots_loop
  refine span_loop stepsSize _ (fun k (b : alloc.vec.Vec lam.Lam) => b.val.length = a.val.length ∧ ∀ s, (b.val.map (elL n.val)).getD s 0 =
    (a.val.map (elL n.val)).getD s 0 * if s < k then early x f n.val s else 1) _ _ _ _ ⟨rfl, fun s => ?_⟩ ?_ ?_
  · split
    · rename_i c; rw [early, if_neg fun d => by simp at c; omega, mul_one]
    · rw [mul_one]
  · rintro s it it' b h1 h2 nx ⟨lb, g⟩
    have h1 : 1 ≤ s.val := h1
    have lt : s.val < b.val.length := by omega
    simp only [run.Run.weigh_slots_loop.body, nx, bind_tc_ok]
    refine spec_bind (Words.Rings.slot_val x.plan.terms s V h2) fun u hu => ?_
    refine spec_bind (Words.Rings.g_lagrange R.fixed.2.2.2.2 x.plan.parties.preparers r.me u fit h.plain.preparers_lt
      (hu ▸ Words.Rings.slotNum_lt V h2) (R.fixed.2.1 ▸ me) (me_lt32 h.plain R)) fun w hw => ?_
    step as ⟨l, el⟩
    refine spec_bind (Polys.lam_embed h.plain.degree _ w n n1 (by omega) (by rwa [deref_val])) fun y hy => ?_
    refine spec_bind (Polys.lam_times l y n (by omega)) fun p hp => ?_
    step as ⟨_, back, _, eb⟩
    refine .inl ⟨_, rfl, by simp [eb, lb], fun j => ?_⟩
    rw [eb, alloc.vec.Vec.set_val_eq, List.map_set]
    by_cases c : j = s.val
    · subst c
      have := g s.val
      rw [if_neg (lt_irrefl _), mul_one, List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, ← el] at this
      rw [List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_set_self, hp.2, hy.2, if_pos (Nat.lt_succ_self _), ← this, early, if_pos ⟨more, h1, h2⟩,
        ← embedL_eq h.plain.degree n1, hw _ (by omega), hu, R.fixed.2.1]
      exact congrArg _ (weight_slot V n1 h.plain.preparers_lt me _)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c), ← List.getD_eq_getElem?_getD, g j]
      exact congrArg _ (if_congr (by omega) rfl rfl)
  · rintro it it' b nx ⟨lb, g⟩
    simp only [run.Run.weigh_slots_loop.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, lb, fun s => (g s).trans ?_⟩
    split
    · rfl
    · rename_i c; rw [early, if_neg fun d => by simp at c; omega]

theorem weighted_alone (h : RingIn x.plan f) (hf : f ∈ x.plan.folds.val) (c : f.further.val = []) {d v}
    (hd : IsVec (deg x.plan) 1 f.ring (f.tested.val * (1 + f.further.val.length)) d v) (t : v.There) : Weighted x f d v := by
  unfold Weighted
  rcases ring_of h.plain hf with e | e | ⟨n, e, -⟩ | e | e | e <;> simp only [e] at hd ⊢ <;> try exact ⟨hd, t⟩
  obtain ⟨a, rfl, rfl, -, la, -⟩ := hd.lam t
  exact ⟨a, rfl, la, by simp [Vec.ls_two], fun s => by rw [Vec.ls_two, early, if_neg fun d => d.1 c, mul_one]⟩

theorem tested_there {P : Plan} (y : Mem) (σ : Check.Claimed) {l c} (h : Check.Claims P f l c σ) : (Check.tested P f y σ).There := by
  cases σ <;> exact nofun

theorem eq_ok {α : Type} {m : Result α} {a : α} (h : m ⦃ r => r = a ⦄) : m = ok a := by
  obtain ⟨_, e, rfl⟩ := spec_imp_exists h
  exact e
theorem defaultF : fq.F.Insts.CoreDefaultDefault.default = ok fq.F.ZERO := by
  simp [fq.F.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default, fq.F.ZERO]; rfl
/-- The rows of each slot, and then its gap. -/
theorem beside_at {T R : Type} (W : Words64) (copy : core.marker.Copy T) (zero : core.default.Default T) (hc : ∀ a, copy.cloneInst.clone a = ok a)
    {z : T} (hz : zero.default = ok z) (good : T → Prop) (el : T → R) (a b : Slice T) (k n : Usize) (hk : k.val ≤ 3) (hn : n.val ≤ 32)
    (la : a.val.length = k.val * n.val) (lb : b.val.length = n.val) (ra : ∀ u ∈ a.val, good u) (rb : ∀ u ∈ b.val, good u) {g : ℕ → R}
    (eb : b.val.map el = (List.range n.val).map g) : run.beside copy zero a b k n ⦃ v => v.val.length = (k.val + 1) * n.val ∧
      (∀ u ∈ v.val, good u) ∧ v.val.map el = (List.range n.val).flatMap fun s => ((a.val.map el).drop (k.val * s)).take k.val ++ [g s] ⦄ := by
  refine spec_mono (helps_holds.2.2.1 W T copy zero z hc hz a b k n (by rw [cap_eq]; omega) hn la.ge) fun v hv => ⟨?_, fun u hu => ?_, ?_⟩
  · rw [hv, Terms.length_flatMap _ (k.val + 1) _ fun s hs => ?_, List.length_range]
    have := Nat.mul_le_mul_left k.val (show s + 1 ≤ n.val from List.mem_range.1 hs)
    simp only [List.length_append, List.length_take, List.length_drop, la, List.length_singleton]
    rw [Nat.mul_succ] at this
    omega
  · obtain ⟨s, hs, hu⟩ := List.mem_flatMap.1 (hv ▸ hu)
    rcases List.mem_append.1 hu with c | c
    · exact ra u (List.mem_of_mem_drop (List.mem_of_mem_take c))
    · rw [List.mem_singleton.1 c, List.getD_eq_getElem _ _ (by have := List.mem_range.1 hs; omega)]
      exact rb _ (List.getElem_mem _)
  · rw [hv, List.map_flatMap]
    refine List.flatMap_congr fun s hs => ?_
    have hs : s < b.val.length := by have := List.mem_range.1 hs; omega
    have := List.getElem_of_eq eb (i := s) (by simpa using hs)
    simp only [List.getElem_map, List.getElem_range] at this
    simp [List.map_take, List.map_drop, hs, this]

theorem tested_spec (O : Others) (W : Words64) (h : RunOk x.plan) (R : Runs r x) (i : Usize) (hi : i.val < x.claims.length)
    (hf : i.val < x.plan.folds.val.length) (e : f = x.plan.folds.val[i.val]) (Y : Ready x f) : run.Run.weighed r i ⦃ d =>
      Weighted x f d (x.testedIn (f, x.claims[i.val])) ⦄ := by
  have um := umax W
  have ep := R.fixed.1
  obtain ⟨c1, c2, c3⟩ := counts h Y.mem
  have sl := h.plain.slots_bounds
  have hc : i.val < r.claims.val.length := R.claims.1 ▸ hi
  have C := R.claims.2.2 i.val hc x.claims[i.val] (List.getElem?_eq_getElem hi)
  rw [getElem!_pos x.plan.folds.val _ hf, ← e, min_eq_right (by have := Y.level; omega), Holding, if_pos (ringIn h Y.mem).one] at C
  have T := tested_there x.mem _ C
  have key : run.Run.tested r i ⦃ d =>
      IsVec (deg x.plan) 1 f.ring (f.tested.val * (1 + f.further.val.length)) d (x.testedIn (f, x.claims[i.val])) ∧
      (x.testedIn (f, x.claims[i.val])).There ⦄ := by
    unfold run.Run.tested
    rw [ep]
    step as ⟨g, hg⟩
    obtain rfl : f = g := e.trans hg.symm
    step as ⟨c, hc⟩
    step with ((O.checked W _ h.plain h.check f (List.mem_append_left _ Y.mem) _ _ R.store).2.2 _ _ (hc ▸ C)).2 Y.opened as ⟨rows, hr⟩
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
    have hm : m.val = 1 + f.further.val.length := by rw [hm, ho, hn, one_mul]
    obtain ⟨L, -⟩ := R.link
    unfold Party.testedIn
    have Y1 := Y.link.1
    have Y2 := Y.link.2
    have lk := h.link
    generalize r.link = a at L
    generalize x.link = b at L Y1 Y2
    cases L with
    | none =>
      rw [if_neg (by rw [← Y2]; simp)] at lk
      rw [c3, if_neg fun ⟨t, g, _⟩ => by simp [lk] at g, Nat.sub_zero] at hr
      exact (spec_ok _).2 ⟨hr, T⟩
    | @some s y L =>
      have Y2 : x.plan.link.isSome = true := Y2.symm
      rw [if_pos Y2] at lk
      dsimp only
      step with linked_spec _ _ lk.1.ties as ⟨b1, b2, h1, _⟩
      by_cases G : ∃ t, GapIn x.plan f.ring t
      swap
      · rw [if_neg (mt h1.1 G), if_neg G]
        rw [c3, if_neg G, Nat.sub_zero] at hr
        exact (spec_ok _).2 ⟨hr, T⟩
      rw [if_pos (h1.2 G), if_pos G]
      rw [c3, if_pos G] at hr
      step as ⟨i7, hi7⟩
      have hi7 : i7.val = if short then 1 else 0 := by cases short <;> simp_all
      step with O.gaps _ _ _ _ _ i7 m ⟨W, h.plain, lk.1, R.store⟩ L (Y1 y rfl) (by split at hi7 <;> omega) (by omega) as ⟨gaps, hg⟩
      have p := (h.blinds f Y.mem).2.1
      by_cases S : f.ring = .P26
      · rw [if_pos (hb.2 S)] at hi7 ⊢
        rw [if_pos S]
        rw [S] at hr
        rw [hi7] at hg
        replace hg : IsVec _ 1 .P26 m.val gaps (.p26 ((List.range m.val).map (gapOfP x.plan y x.mem))) := hg
        step as ⟨a, ha⟩
        step as ⟨b, hb⟩
        step as ⟨k, hk⟩
        obtain ⟨r1, r2, r3⟩ := hr.p26Of
        obtain ⟨g1, g2, g3⟩ := hg.p26Of
        rw [← ha] at r1 r2 r3
        rw [← hb] at g1 g2 g3
        refine spec_bind (beside_at W _ _ (fun _ => rfl) (eq_ok fp.P.default_spec) (fun a : fp.P => RedS a.val) elP a b k n (by omega) (by omega)
          (by rw [r3 T, hk, hn]) (by rw [g3 nofun, hm, hn]) r2 g2 (g := gapOfP x.plan y x.mem) (by rw [hn, ← hm]; exact g1)) fun v ⟨v1, v2, v3⟩ => ?_
        exact (spec_ok _).2 ⟨⟨S, by rw [v1, hn, hk, Nat.sub_add_cancel p], v2, by rw [elsP, v3, hn, hk, ← r1]; rfl⟩, nofun⟩
      · have F : f.ring = .F := by_contra fun F => no_gap F S G
        rw [if_neg (mt hb.1 S)] at hi7 ⊢
        rw [if_neg S]
        rw [F] at hr
        rw [hi7] at hg
        replace hg : IsVec _ 1 .F m.val gaps (.f ((List.range m.val).map (gapOf x.plan y x.mem))) := hg
        step as ⟨a, ha⟩
        step as ⟨b, hb⟩
        step as ⟨k, hk⟩
        obtain ⟨r1, r2, r3⟩ := hr.fsOf
        obtain ⟨g1, g2, g3⟩ := hg.fsOf
        rw [← ha] at r1 r2 r3
        rw [← hb] at g1 g2 g3
        refine spec_bind (beside_at W _ _ (fun _ => rfl) defaultF (fun a : fq.F => Red a.val) elF a b k n (by omega) (by omega)
          (by rw [r3 T, hk, hn]) (by rw [g3 nofun, hm, hn]) r2 g2 (g := gapOf x.plan y x.mem) (by rw [hn, ← hm]; exact g1)) fun v ⟨v1, v2, v3⟩ => ?_
        exact (spec_ok _).2 ⟨⟨F, by rw [v1, hn, hk, Nat.sub_add_cancel p], v2, by rw [elsF, v3, hn, hk, ← r1]; rfl⟩, nofun⟩
  unfold run.Run.weighed
  step with key as ⟨d, h1, h2⟩
  rw [ep]
  step as ⟨g, hg⟩
  obtain rfl : f = g := e.trans hg.symm
  step as ⟨b, hb⟩
  split <;> rename_i c
  · exact (spec_ok _).2 (weighted_alone (ringIn h Y.mem) Y.mem (by simpa [hb] using c) h1 h2)
  step as ⟨g', hg'⟩
  obtain rfl : f = g' := hg.trans hg'.symm
  exact weigh_slots_spec (ringIn h Y.mem) R Y.mem (by simpa [hb] using c) h1 h2

theorem wipedK {z} : zeroize.Zeroize.Blanket.zeroize k.K.Insts.ZeroizeDefaultIsZeroes z ⦃ _ => True ⦄ := by
  show k.K.Insts.CoreDefaultDefault.default ⦃ _ => True ⦄
  simp [k.K.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default]
theorem wipedF {z} : zeroize.Zeroize.Blanket.zeroize fq.F.Insts.ZeroizeDefaultIsZeroes z ⦃ _ => True ⦄ := by
  show fq.F.Insts.CoreDefaultDefault.default ⦃ _ => True ⦄
  simp [fq.F.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default]
/-- The blinds of one target in slot s, and the tested wires of that slot. -/
theorem cuts {T β : Type} (W : Words64) (a b : Slice T) (n s k : Usize) {c m rank : ℕ} (hn : n.val ≤ 3) (hs : s.val < m) (hm : m ≤ 16)
    (ha : a.val.length = n.val * c) (hk : k.val = n.val * rank) (hr : rank < c) (hb : b.val.length = n.val * m)
    {g : Slice T → Slice T → Result β} {post} (hg : ∀ u v, u.val = a.val.drop (n.val * rank) → v.val = (b.val.drop (n.val * s.val)).take n.val →
      v.val.length ≤ u.val.length → g u v ⦃ post ⦄) : (do
      let u ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) a { start := k }
      let i1 ← n * s
      let i2 ← s + 1#usize
      let i3 ← n * i2
      let v ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) b { start := i1, «end» := i3 }
      g u v) ⦃ post ⦄ := by
  have := umax W
  have := Nat.mul_le_mul_left n.val (show rank + 1 ≤ c from hr)
  have := Nat.mul_le_mul_left n.val (show s.val + 1 ≤ m from hs)
  have := Nat.mul_le_mul hn hm
  rw [Nat.mul_succ] at *
  step as ⟨u, hu⟩
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have e : n.val * j.val = n.val * s.val + n.val := by rw [hj]; rfl
  step as ⟨l, hl⟩
  step as ⟨v, hv⟩
  refine hg u v (by rw [hu, hk]) (by rw [hv, List.slice, hi, hl, e, Nat.add_sub_cancel_left]) ?_
  rw [hu, hv, List.slice, List.length_take, List.length_drop (l := a.val)]
  omega
theorem dot_cut {R : Type} [CommRing R] (B T : List R) {a b c : ℕ} (hB : a + c ≤ B.length) (hT : b + c ≤ T.length) :
    dot (B.drop a) ((T.drop b).take c) = ∑ i ∈ Finset.range c, B.getD (a + i) 0 * T.getD (b + i) 0 := by
  let _ : Inhabited R := ⟨0⟩
  rw [Residue.dot_eq _ _ (n := c) (by simp; omega)]
  exact Finset.sum_congr rfl fun i hi => by
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop, List.getElem?_take, Finset.mem_range.1 hi, if_true, List.getD_eq_getElem?_getD]; rfl
theorem map_getD {T R : Type} [Zero R] (φ : T → R) {l : List T} {i : ℕ} (h : i < l.length) : (l.map φ).getD i 0 = φ l[i] := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map]

variable (W : Words64) (h : RingIn x.plan f) (R : Runs r x) (Y : Ready x f) {w : terms.Weight}
  (hw : IsWeight x.plan.terms (preparers x.plan) x.me 0 w) {σ : Check.Claimed} {rank : ℕ} (hr : rank < (allTargets x.plan).length)
include W h R Y hw hr
theorem blinded_k_spec (e : f.ring = .K) (t : Slice k.K) (a : Usize) (ha : a.val = f.tested.val * rank) (ht : elsK t.val = (x.testedIn (f, σ)).ks)
    (hl : t.val.length = f.tested.val * (1 + f.further.val.length)) :
    run.Run.blinded_k r f t a w ⦃ p => IsPart .K 1 p (x.blinded rank (f, σ)) ⦄ := by
  have um := umax W
  obtain ⟨c1, c2, -⟩ := h.counts
  have sl := h.plain.slots_bounds
  unfold run.Run.blinded_k
  simp only [Party.blinded, e, weightsAt]
  step as ⟨n, hn⟩
  have hn : n.val = 1 + f.further.val.length := by simpa using hn
  rw [← hn, ← ht]
  let g (s : ℕ) : K := dot ((x.mem.points (nats (f.blinds :: f.further.val))[s]!).ks.drop
    (f.tested.val * rank)) (((elsK t.val).drop (f.tested.val * s)).take f.tested.val) * weightE x.plan.terms (preparers x.plan) x.me s
  apply spec_bind (Pₘ := fun z => elK z = ∑ s ∈ Finset.range n.val, g s)
  · unfold run.Run.blinded_k_loop
    refine index_loop _ (fun j z => elK z = ∑ s ∈ Finset.range j, g s) _ _ _ _ (by simp) (by simp [elK_zero]) ?_ ?_
    · intro s it it' z hs e' I
      simp only [run.Run.blinded_k_loop.body, e', bind_tc_ok]
      apply spec_bind (Pₘ := fun y => elK y = weightE x.plan.terms (preparers x.plan) x.me s.val)
      · split <;> rename_i c
        · rw [c]; exact (spec_ok _).2 hw.k
        · exact hw.place.1 ▸ slot_weight_spec h.plain R.core w.panel s (hw.place.1 ▸ h.plain.preparers_lt) (by omega)
      intro y hy
      refine spec_bind (blinds_spec f s (by omega)) fun b ⟨b1, b2⟩ => ?_
      obtain ⟨i1, i2, i3⟩ := h.blinds.2.2 b b1
      refine spec_bind (point_is R.store b i1) fun d hd => spec_bind (dataK_spec d) fun u hu => ?_
      rw [i2, i3, e] at hd
      obtain ⟨d1, d2⟩ := hd.ksOf
      refine cuts W u t f.tested s a c2 (hn ▸ hs) (by omega) (hu ▸ d2 (Y.blinds b b1)) ha hr hl fun p q hp hq hpq => ?_
      step with blinds_holds.1 p q hpq as ⟨y1, h1⟩
      step as ⟨y2, h2⟩
      step as ⟨y3, h3⟩
      refine ⟨_, rfl, ?_⟩
      rw [Finset.sum_range_succ, h3, I, h2, h1, hy, hp, hq]
      simp only [g, ← b2, ← d1, hu, elsK, List.map_drop, List.map_take]
    · intro it it' z e' I
      simp only [run.Run.blinded_k_loop.body, e', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, I⟩
  intro z hz
  step with encodeK_spec z (.with_capacity U8 32#usize) (by simp [um]) as ⟨o, ho⟩
  refine spec_bind (Pₘ := fun _ => True) wipedK fun _ _ => ?_
  exact (spec_ok _).2 (Terms.isPart_k rfl (by simp [ho, hz, g]))
theorem blinded_f_spec (e : f.ring = .F) (t : Slice fq.F) (a : Usize) (ha : a.val = f.tested.val * rank) (ht : elsF t.val = (x.testedIn (f, σ)).fs)
    (rt : RedF t.val) (hl : t.val.length = f.tested.val * (1 + f.further.val.length)) :
    run.Run.blinded_f r f t a w ⦃ p => IsPart .F 1 p (x.blinded rank (f, σ)) ⦄ := by
  have um := umax W
  obtain ⟨c1, c2, -⟩ := h.counts
  have sl := h.plain.slots_bounds
  unfold run.Run.blinded_f
  simp only [Party.blinded, e, weightsAt]
  step as ⟨n, hn⟩
  have hn : n.val = 1 + f.further.val.length := by simpa using hn
  rw [← hn, ← ht]
  let g (s : ℕ) : F := dot ((x.mem.points (nats (f.blinds :: f.further.val))[s]!).fs.drop
    (f.tested.val * rank)) (((elsF t.val).drop (f.tested.val * s)).take f.tested.val) * inF (weightQ (preparers x.plan) x.me s)
  apply spec_bind (Pₘ := fun z => IsF z (∑ s ∈ Finset.range n.val, g s))
  · unfold run.Run.blinded_f_loop
    refine index_loop _ (fun j (z : run.Run × fq.F) => z.1 = r ∧ IsF z.2 (∑ s ∈ Finset.range j, g s)) _ _ _ _ (by simp)
      ⟨rfl, by simpa using isF_zero⟩ ?_ ?_
    · rintro s it it' ⟨r', z⟩ hs e' ⟨er, I⟩
      obtain rfl : r = r' := er.symm
      simp only [run.Run.blinded_f_loop.body, e', bind_tc_ok]
      apply spec_bind (Pₘ := fun y => y.1 = r ∧ IsQ y.2 (weightQ (preparers x.plan) x.me s.val))
      · split <;> rename_i c
        · rw [c]; exact (spec_ok _).2 ⟨rfl, hw.residue⟩
        · step with lagrange_atQ_spec w.panel r.me s (me_lt32 h.plain R) (by omega) as ⟨y, hy⟩
          rw [hw.place.1, R.fixed.2.1] at hy
          exact hy
      rintro ⟨r', y⟩ ⟨er, hy⟩
      obtain rfl : r = r' := er.symm
      refine spec_bind (blinds_spec f s (by omega)) fun b ⟨b1, b2⟩ => ?_
      obtain ⟨i1, i2, i3⟩ := h.blinds.2.2 b b1
      refine spec_bind (point_is R.store b i1) fun d hd => spec_bind (dataF_spec d) fun u hu => ?_
      rw [i2, i3, e] at hd
      obtain ⟨d1, d0, d2⟩ := hd.fsOf
      refine cuts W u t f.tested s a c2 (hn ▸ hs) (by omega) (hu ▸ d2 (Y.blinds b b1)) ha hr hl fun p q hp hq hpq => ?_
      step with blinds_holds.2 p q hpq (fun z hz => d0 z (hu ▸ List.mem_of_mem_drop (hp ▸ hz)))
        (fun z hz => rt z (List.mem_of_mem_drop (List.mem_of_mem_take (hq ▸ hz)))) as ⟨y1, h1⟩
      step with scaleF_spec y1 y h1.1 hy.1 as ⟨y2, h2⟩
      step with plusF_spec z y2 I.1 h2.1 as ⟨y3, h3⟩
      refine ⟨_, rfl, rfl, h3.1, ?_⟩
      rw [Finset.sum_range_succ, h3.2, I.2, h2.2, h1.2, hy.2, hp, hq]
      simp only [g, ← b2, ← d1, hu, elsF, List.map_drop, List.map_take]
    · rintro it it' ⟨_, z⟩ e' I
      simp only [run.Run.blinded_f_loop.body, e', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, I.2⟩
  intro z hz
  simp only [lift, bind_tc_ok]
  step with toVec_spec core.clone.CloneU32 (fun _ => rfl) as ⟨o, ho⟩
  refine spec_bind (Pₘ := fun _ => True) wipedF fun _ _ => ?_
  rw [← hz.2]
  exact (spec_ok _).2 (Terms.isPart_f (x := [z]) (l := o) rfl (by simpa [RedF] using hz.1) (by simp [ho]))
theorem blinded_six_spec (e : f.ring = .Six) (t : Slice prime.Six) (a : Usize) (ha : a.val = f.tested.val * rank)
    (ht : elsSix t.val = (x.testedIn (f, σ)).sixes) (rt : RedSix t.val) (hl : t.val.length = f.tested.val * (1 + f.further.val.length)) :
    run.Run.blinded_six r f t a w ⦃ p => IsPart .Six 1 p (x.blinded rank (f, σ)) ⦄ := by
  have um := umax W
  obtain ⟨-, c2, -⟩ := h.counts
  have c0 := h.six (.inl e)
  have := h.plain.targets_le
  have room := Nat.mul_le_mul_left f.tested.val (show rank + 1 ≤ _ from hr)
  have := Nat.mul_le_mul c2 this
  rw [c0, List.length_nil, add_zero, mul_one] at hl
  rw [Nat.mul_succ] at room
  obtain ⟨i1, i2, i3⟩ := h.blinds.2.2 f.blinds (by simp)
  unfold run.Run.blinded_six
  simp only [Party.blinded, e, weightsAt, c0, List.length_nil, add_zero, Finset.range_one, Finset.sum_singleton, mul_zero, ← ht]
  refine spec_bind (point_is R.store f.blinds i1) fun d hd => spec_bind defaultSix_spec fun z hz => ?_
  rw [i2, i3, e] at hd
  obtain ⟨u, rfl, eu, lu, ru⟩ := hd.six (Y.blinds _ (by simp))
  refine spec_bind (Pₘ := fun y => IsSix y (∑ i ∈ Finset.range f.tested.val, (elsSix u.val).getD (a.val + i) 0 * (elsSix t.val).getD (0 + i) 0)) ?_
    fun y hy => spec_bind (scaleSix y w.prime hy hw.prime) fun p hp => ?_
  · unfold run.Run.blinded_six_loop
    refine index_loop _ (fun j y => IsSix y (∑ i ∈ Finset.range j, (elsSix u.val).getD (a.val + i) 0 * (elsSix t.val).getD (0 + i) 0))
      _ _ _ _ (by simp) (by simpa using hz) ?_ ?_
    · intro i it it' y hi nx I
      simp only [run.Run.blinded_six_loop.body, nx, bind_tc_ok, store.Data.six]
      step as ⟨j, hj⟩
      refine spec_bind (Slice.index_usize_spec _ j (by simp; omega)) fun b eb => spec_bind (Slice.index_usize_spec t i (by simp; omega)) fun c ec => ?_
      simp only [deref_val] at eb
      refine spec_bind (timesSix b c (isSix_self (eb ▸ ru _ (List.getElem_mem _))) (isSix_self (ec ▸ rt _ (List.getElem_mem _)))) fun q hq => ?_
      refine spec_bind (plusSix y q I hq) fun y' hy' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rwa [Finset.sum_range_succ, ← hj, zero_add, elsSix, elsSix, map_getD _ (by omega), map_getD _ (by omega), ← eb, ← ec]
    · intro it it' y nx I
      simp only [run.Run.blinded_six_loop.body, nx, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, I⟩
  simp only [lift, bind_tc_ok]
  step with toVec_spec core.clone.CloneU64 (fun _ => rfl) as ⟨o, ho⟩
  refine spec_bind (Pₘ := fun _ => True) (spec_mono defaultSix_spec fun _ _ => trivial) fun _ _ => (spec_ok _).2 (Terms.isPart_six rfl ?_)
  rw [List.flatMap_singleton, show (nats [f.blinds])[0]! = f.blinds.val from rfl, eu, ← ha]
  rw [show (Vec.six (elsSix u.val)).sixes = elsSix u.val from rfl, dot_cut _ _ (by simp [elsSix]; omega) (by simp [elsSix]; omega), ← hp.2,
    sixCoeffs_elSix p hp.1, ho]; simp
theorem blinded_large_spec (e : f.ring = .Large6) (t : Slice large.Six) (a : Usize) (ha : a.val = f.tested.val * rank)
    (ht : Large.elsSix t.val = (x.testedIn (f, σ)).large6s) (rt : Large.RedSix t.val) (hl : t.val.length = f.tested.val * (1 + f.further.val.length)) :
    run.Run.blinded_large r f t a w ⦃ p => IsPart .Large6 1 p (x.blinded rank (f, σ)) ⦄ := by
  have um := umax W
  obtain ⟨-, c2, -⟩ := h.counts
  have c0 := h.six (.inr e)
  have := h.plain.targets_le
  have room := Nat.mul_le_mul_left f.tested.val (show rank + 1 ≤ _ from hr)
  have := Nat.mul_le_mul c2 this
  rw [c0, List.length_nil, add_zero, mul_one] at hl
  rw [Nat.mul_succ] at room
  obtain ⟨i1, i2, i3⟩ := h.blinds.2.2 f.blinds (by simp)
  unfold run.Run.blinded_large
  simp only [Party.blinded, e, weightsAt, c0, List.length_nil, add_zero, Finset.range_one, Finset.sum_singleton, mul_zero, ← ht]
  refine spec_bind (point_is R.store f.blinds i1) fun d hd => spec_bind Large.defaultSix_spec fun z hz => ?_
  rw [i2, i3, e] at hd
  obtain ⟨u, rfl, eu, lu, ru⟩ := hd.large6 (Y.blinds _ (by simp))
  refine spec_bind (Pₘ := fun y => Large.IsSix y (∑ i ∈ Finset.range f.tested.val, (Large.elsSix u.val).getD (a.val + i) 0 * (Large.elsSix t.val).getD (0 + i) 0)) ?_
    fun y hy => spec_bind (Large.lagrangeP_spec w.panel r.me (R.fixed.2.1 ▸ me_lt32 h.plain R)) fun g hg =>
      spec_bind (Large.scaleSix y g hy (hw.place.1 ▸ R.fixed.2.1 ▸ hg)) fun p hp => ?_
  · unfold run.Run.blinded_large_loop
    refine index_loop _ (fun j y => Large.IsSix y (∑ i ∈ Finset.range j, (Large.elsSix u.val).getD (a.val + i) 0 * (Large.elsSix t.val).getD (0 + i) 0))
      _ _ _ _ (by simp) (by simpa using hz) ?_ ?_
    · intro i it it' y hi nx I
      simp only [run.Run.blinded_large_loop.body, nx, bind_tc_ok, store.Data.large]
      step as ⟨j, hj⟩
      refine spec_bind (Slice.index_usize_spec _ j (by simp; omega)) fun b eb => spec_bind (Slice.index_usize_spec t i (by simp; omega)) fun c ec => ?_
      simp only [deref_val] at eb
      refine spec_bind (Large.timesSix b c (Large.isSix_self (eb ▸ ru _ (List.getElem_mem _))) (Large.isSix_self (ec ▸ rt _ (List.getElem_mem _)))) fun q hq => ?_
      refine spec_bind (Large.plusSix y q I hq) fun y' hy' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rwa [Finset.sum_range_succ, ← hj, zero_add, Large.elsSix, Large.elsSix, map_getD _ (by omega), map_getD _ (by omega), ← eb, ← ec]
    · intro it it' y nx I
      simp only [run.Run.blinded_large_loop.body, nx, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, I⟩
  simp only [lift, bind_tc_ok]
  step with toVec_spec core.clone.CloneU64 (fun _ => rfl) as ⟨o, ho⟩
  refine spec_bind (Pₘ := fun _ => True) (spec_mono Large.defaultSix_spec fun _ _ => trivial) fun _ _ => (spec_ok _).2 (Terms.isPart_large6 rfl ?_)
  rw [List.flatMap_singleton, show (nats [f.blinds])[0]! = f.blinds.val from rfl, eu, ← ha]
  rw [show (Vec.large6 (Large.elsSix u.val)).large6s = Large.elsSix u.val from rfl, dot_cut _ _ (by simp [Large.elsSix]; omega) (by simp [Large.elsSix]; omega), ← hp.2,
    Large.sixCoeffs_elSix p hp.1, ho]; simp
theorem blinded_l_spec {n : Usize} (e : f.ring = .L n) (t : Slice lam.Lam) (a : Usize) (ha : a.val = f.tested.val * rank)
    (hl : t.val.length = f.tested.val * (1 + f.further.val.length)) (lt : ((x.testedIn (f, σ)).ls n.val).length = t.val.length)
    (ht : ∀ s, (t.val.map (elL n.val)).getD s 0 = ((x.testedIn (f, σ)).ls n.val).getD s 0 * early x f n.val s) :
    run.Run.blinded_l r f t (a, n) w ⦃ p => IsPart (.L n) 1 p (x.blinded rank (f, σ)) ⦄ := by
  have um := umax W
  obtain ⟨-, c2, -⟩ := h.counts
  obtain ⟨c0, c1⟩ := h.wide n e
  obtain ⟨n1, n2, z⟩ := powers h.plain R Y.mem e
  have sl := h.plain.slots_bounds
  have := h.plain.targets_le
  have room := Nat.mul_le_mul_left f.tested.val (show rank + 1 ≤ _ from hr)
  have := Nat.mul_le_mul c2 this
  have more : f.tested.val ≤ t.val.length := hl ▸ Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.mul_succ] at room
  have wire (b : Wire) (hb : b ∈ f.blinds :: f.further.val) : store.Store.point r.store b ⦃ d => ∃ u, d = .L u ∧
      (x.mem.points b.val).ls n.val = u.val.map (elL n.val) ∧ u.val.length = f.tested.val * (allTargets x.plan).length ⦄ := by
    obtain ⟨i1, i2, i3⟩ := h.blinds.2.2 b hb
    refine spec_mono (point_is R.store b i1) fun d hd => ?_
    rw [i2, i3, e] at hd
    obtain ⟨u, rfl, eu, -, lu, -⟩ := hd.lam (Y.blinds _ hb)
    exact ⟨u, rfl, by rw [eu, Vec.ls_two], lu⟩
  generalize hT : (x.testedIn (f, σ)).ls n.val = T at lt ht
  let g (s : ℕ) : Lam n.val := dot (((x.mem.points (nats (f.blinds :: f.further.val))[s]!).ls n.val).drop (f.tested.val * rank))
    ((T.drop (f.tested.val * s)).take f.tested.val) * weightZ x.plan.terms n.val (preparers x.plan) x.me s
  have goal : x.blinded rank (f, σ) = .two n.val [∑ s ∈ Finset.range (1 + f.further.val.length), g s] := by
    simp only [Party.blinded, e, weightsAt, hT, g]
  rw [goal]
  unfold run.Run.blinded_l
  refine spec_bind (wire f.blinds (by simp)) ?_
  rintro _ ⟨u, rfl, eu, lu⟩
  refine spec_bind (Pₘ := fun y => IsL n.val y (∑ i ∈ Finset.range f.tested.val, (u.val.map (elL n.val)).getD (a.val + i) 0 * T.getD (0 + i) 0)) ?_
    fun y hy => ?_
  · unfold run.Run.blinded_l_loop0
    refine index_loop _ (fun j y => IsL n.val y (∑ i ∈ Finset.range j, (u.val.map (elL n.val)).getD (a.val + i) 0 * T.getD (0 + i) 0))
      _ _ _ _ (by simp) (by simpa using Polys.lam_zero n.val) ?_ ?_
    · intro i it it' y hi nx I
      simp only [run.Run.blinded_l_loop0.body, nx, bind_tc_ok, store.Data.l]
      step as ⟨j, hj⟩
      refine spec_bind (Slice.index_usize_spec _ j (by simp; omega)) fun b eb => spec_bind (Slice.index_usize_spec t i (by simp; omega)) fun c ec => ?_
      simp only [deref_val] at eb
      refine spec_bind (Polys.lam_times b c n (by omega)) fun q hq => spec_bind (Polys.lam_plus y q n (by omega)) fun y' hy' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      have := ht i.val
      rw [map_getD _ (by omega), ← ec, early, if_neg fun d => d.1 (List.length_eq_zero_iff.1 (by have := d.2.1; omega)), mul_one] at this
      rwa [Finset.sum_range_succ, ← hj, zero_add, map_getD _ (by omega), ← eb, ← this, ← I.2, ← hq.2]
    · intro it it' y nx I
      simp only [run.Run.blinded_l_loop0.body, nx, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, I⟩
  refine spec_bind (Polys.lam_embed h.plain.degree _ w.ring n n1 (by omega) (by rwa [deref_val])) fun v hv => ?_
  refine spec_bind (Polys.lam_times y v n (by omega)) fun y0 h0 => ?_
  have first : elL n.val y * elL n.val v = g 0 := by
    simp only [g]
    rw [show (nats (f.blinds :: f.further.val))[0]! = f.blinds.val from rfl, eu, ← ha, mul_zero, dot_cut _ _ (by simp; omega) (by omega), hy.2, hv.2,
      ← hw.ring n.val n1 (by omega)]
    exact congrArg _ (intoL_along h.plain.degree n1 _)
  rw [first] at h0
  refine spec_bind (Pₘ := fun y => IsL n.val y (∑ s ∈ Finset.range (1 + f.further.val.length), g s)) ?_ fun y1 h1 => ?_
  · unfold run.Run.blinded_l_loop1
    refine index_loop _ (fun j y => IsL n.val y (∑ s ∈ Finset.range (1 + j), g s)) _ _ _ _ (by simp) (by simpa using h0) ?_ ?_
    · intro s it it' y hs nx I
      have hs : s.val < f.further.val.length := by simpa using hs
      have one : f.tested.val = 1 := c1.resolve_left (by omega)
      have ne : f.further.val ≠ [] := List.ne_nil_of_length_pos (by omega)
      have c0 := c0.resolve_left ne
      rw [one] at hl room ha
      simp only [run.Run.blinded_l_loop1.body, nx, bind_tc_ok]
      step as ⟨b, eb⟩
      refine spec_bind (wire b (eb ▸ List.mem_cons_of_mem _ (List.getElem_mem hs))) ?_
      rintro _ ⟨u', rfl, eu', lu'⟩
      rw [one] at lu'
      simp only [store.Data.l, bind_tc_ok]
      refine spec_bind (Slice.index_usize_spec _ a (by simp; omega)) fun p ep => ?_
      simp only [deref_val] at ep
      step as ⟨j, hj⟩
      have hj : j.val = 1 + s.val := hj
      refine spec_bind (Slice.index_usize_spec t j (by simp; omega)) fun c ec => ?_
      refine spec_bind (Polys.lam_times p c n (by omega)) fun q hq => spec_bind (Polys.lam_plus y q n (by omega)) fun y' hy' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      have := ht j.val
      rw [map_getD _ (by omega), ← ec, early, if_pos ⟨ne, by omega⟩, hj] at this
      have last : g (1 + s.val) = elL n.val p * elL n.val c := by
        simp only [g]
        rw [show (nats (f.blinds :: f.further.val))[1 + s.val]! = b.val by rw [add_comm]; simp [nats, hs, eb], eu', one, one_mul, one_mul,
          dot_cut _ _ (by simp; omega) (by omega), Finset.sum_range_one, add_zero, add_zero, this, mul_assoc, ← one_mul rank, ← ha,
          map_getD _ (by omega), ep]
      rwa [← add_assoc, Finset.sum_range_succ, last, ← I.2, ← hq.2]
    · intro it it' y nx I
      simp only [run.Run.blinded_l_loop1.body, nx, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩
  simp only [lift, bind_tc_ok]
  step with toVec_spec core.clone.CloneU64 (fun _ => rfl) as ⟨o, ho⟩
  refine spec_bind (Pₘ := fun _ => True) ((spec_ok _).2 trivial) fun _ _ => (spec_ok _).2 (Terms.isPart_l rfl n1 n2 ?_)
  rw [List.flatMap_singleton, Words.Rings.coords_elL n1 h1, ho]; simp
theorem blinded_spec (d : store.Data) (k : Usize) (hk : k.val = rank) (hd : Weighted x f d (x.testedIn (f, σ))) :
    run.Run.blinded r f d k w ⦃ p => IsPart f.ring 1 p (x.blinded rank (f, σ)) ⦄ := by
  have := umax W
  have := Nat.mul_le_mul h.counts.2.1 (show k.val ≤ 31 by have := h.plain.targets_le; omega)
  unfold run.Run.blinded
  step as ⟨a, ha⟩
  rw [empty_true h.one]
  simp only [bind_tc_ok, if_true]
  unfold Weighted at hd
  rcases ring_of h.plain Y.mem with e | e | ⟨n, e, -⟩ | e | e | e <;> rw [e] at hd ⊢ <;> dsimp only at hd ⊢
  · step as ⟨s, hs⟩
    exact blinded_k_spec W h R Y hw hr e s a (hk ▸ ha) (hs ▸ hd.1.ksOf.1) (hs ▸ hd.1.ksOf.2 hd.2)
  · step as ⟨s, hs⟩
    exact blinded_f_spec W h R Y hw hr e s a (hk ▸ ha) (hs ▸ hd.1.fsOf.1) (hs ▸ hd.1.fsOf.2.1) (hs ▸ hd.1.fsOf.2.2 hd.2)
  · obtain ⟨u, rfl, a1, a2, a3⟩ := hd
    simp only [store.Data.l, bind_tc_ok]
    exact blinded_l_spec W h R Y hw hr e u.deref a (hk ▸ ha) (by rwa [deref_val]) (by rwa [deref_val]) (by rwa [deref_val])
  · step as ⟨s, hs⟩
    exact blinded_six_spec W h R Y hw hr e s a (hk ▸ ha) (hs ▸ hd.1.sixOf.1) (hs ▸ hd.1.sixOf.2.1) (hs ▸ hd.1.sixOf.2.2 hd.2)
  · step as ⟨s, hs⟩
    obtain ⟨c1, c2, -⟩ := h.counts
    have := h.plain.slots_bounds
    refine spec_mono (blinded_p_at W r R.store f s a w (me_lt32 h.plain R) c2 (by omega) hr (hk ▸ ha) (hs ▸ hd.1.p26Of.2.1)
      (hs ▸ hd.1.p26Of.2.2 hd.2) fun b hb => ⟨e ▸ h.blinds.2.2 b hb, Y.blinds b hb⟩) fun p hp => ?_
    simpa only [Party.blinded, e, weightsAt, ← hd.1.p26Of.1, hs, hw.place.1, R.fixed.2.1] using hp
  · step as ⟨s, hs⟩
    exact blinded_large_spec W h R Y hw hr e s a (hk ▸ ha) (hs ▸ hd.1.largeOf.1) (hs ▸ hd.1.largeOf.2.1) (hs ▸ hd.1.largeOf.2.2 hd.2)

end Verdict

end Refine.SeedEngine.Batch.Proof

import Refine.SeedEngineFirm.Proof.Message.Toward
/-! # The pads of a round -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Message
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Vectors
open seed_engine.firm.crew (Crew)
open seed_engine.firm.pads (Label)
variable {all : List Load} {cnt : ℕ → ℕ} {me : ℕ} {a : Slice program.firm.Load} {v : ℕ → Vec}

/-- The pad of vector i toward holder l, and a part after the pads toward the holders O. -/
def padTo (c : Crew) (setup : Bytes) (r : ℕ) (g : Bytes) (all : List Load) (cnt : ℕ → ℕ) (me i l : ℕ) : Vec :=
  padOf (keyList c.pairs)[l]! (padInput setup r g (classAt all[i]!.ring) (2 ^ me + 2 ^ l)) all[i]!.ring (cnt i) (padAt all i (2 ^ me + 2 ^ l))
def shifted (pad : ℕ → ℕ → Vec) (all : List Load) (me : ℕ) (O : List ℕ) (i : ℕ) (v : Vec) : Vec :=
  (O.filter all[i]!.senders.testBit).foldl (fun v l => v.move (me < l) (pad i l)) v
theorem shifted_append (pad O O' i u) : shifted pad all me (O ++ O') i u = shifted pad all me O' i (shifted pad all me O i u) := by
  rw [shifted, List.filter_append, List.foldl_append]; rfl

theorem Padded.class_lt {ring : Batch.Ring} (h : Padded ring) : classOf ring < 4 := by
  rcases h with (rfl | rfl | rfl | rfl) | (rfl | rfl) | ⟨_, rfl | rfl, -⟩ <;> simp [classOf]
theorem one_shl {x : U32} {j : ℕ} (hj : j < 32) (h : x.val = 1 <<< j % U32.size) : x.val = 2 ^ j := by
  rw [h, Nat.one_shiftLeft, U32.size, U32.numBits]; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hj)

theorem keys_loop (W : Words64) (F : List.Forall₂ IsLoad a.val all) (m : Usize) (hm : m.val < 32) (D : Paddable all m.val cnt)
    (parts : Slice (Option terms.Part)) (h : Parted all (Has all m.val) cnt parts.val v) (c : Crew) (L : Label) (hc : classNo L.class < 4)
    (these : Slice Usize) (h4 : these.val.length ≤ 4) (hl : ∀ l ∈ these.val, l.val < 32 ∧ l.val < c.pairs.val.length ∧ m.val ≠ l.val) (keys sets) :
    run.firm.pad_these_loop0 L ⟨0#usize, these.len⟩ m these keys a parts c sets 0#usize ⦃ keys' sets' most => most.val ≤ 2 ^ 26 ∧
      ∀ j < these.val.length, let l := (nats these.val)[j]!
        bytes (keys'.val[j]!).val = (keyList c.pairs)[l]! ∧ (sets'.val[j]!).val = 2 ^ m.val + 2 ^ l ∧
        upTo all (2 ^ m.val + 2 ^ l) (classNo L.class) all.length ≤ most.val ⦄ := by
  unfold run.firm.pad_these_loop0
  refine index_loop _ (fun k (s : Array (Array U8 32#usize) 4#usize × Array U32 4#usize × Usize) => s.2.2.val ≤ 2 ^ 26 ∧ ∀ j < k,
    let l := (nats these.val)[j]!
    bytes (s.1.val[j]!).val = (keyList c.pairs)[l]! ∧ (s.2.1.val[j]!).val = 2 ^ m.val + 2 ^ l ∧
      upTo all (2 ^ m.val + 2 ^ l) (classNo L.class) all.length ≤ s.2.2.val) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨x, y, n⟩ hi e ⟨I1, I2⟩
    have hi : i.val < these.val.length := by simpa using hi
    obtain ⟨l1, l2, l3⟩ := hl _ (List.getElem_mem hi)
    have el : (nats these.val)[i.val]! = these.val[i.val].val := by simp [nats, hi]
    dsimp only at I1 I2
    simp only [run.firm.pad_these_loop0.body, e, bind_tc_ok]
    step as ⟨l, hl'⟩
    subst hl'
    step as ⟨key, hkey⟩
    step as ⟨b1, hb1⟩
    step as ⟨l, hl'⟩
    subst hl'
    step as ⟨b2, hb2⟩
    step as ⟨B, hB⟩
    step as ⟨_, back, _, hback⟩
    step as ⟨_, back', _, hback'⟩
    step as ⟨l, hl'⟩
    subst hl'
    refine spec_bind (pad_count_spec W F D parts h L.class hc _ l1 l3) fun k hk => ?_
    have eB : B.val = 2 ^ m.val + 2 ^ these.val[i.val].val := by rw [hB, UScalar.val_or, one_shl hm hb1, one_shl l1 hb2, pair_or l3]
    have top := D.upTo_le (2 ^ m.val + 2 ^ these.val[i.val].val) hc all.length
    have fin (n' : Usize) (h1 : n.val ≤ n'.val) (h2 : k.val ≤ n'.val) : ∀ j < i.val + 1, let l := (nats these.val)[j]!
        bytes ((back key).val[j]!).val = (keyList c.pairs)[l]! ∧ ((back' B).val[j]!).val = 2 ^ m.val + 2 ^ l ∧
          upTo all (2 ^ m.val + 2 ^ l) (classNo L.class) all.length ≤ n'.val := fun j hj => by
      have x4 : x.val.length = 4 := x.property
      have y4 : y.val.length = 4 := y.property
      simp only [hback, hback', Array.set_val_eq]
      by_cases d : j = i.val
      · subst d
        rw [el, getElem!_pos (x.val.set _ _) _ (by simp; omega), List.getElem_set_self, getElem!_pos (y.val.set _ _) _ (by simp; omega),
          List.getElem_set_self]
        exact ⟨by simp [keyList, hkey, l2], eB, by omega⟩
      · obtain ⟨j1, j2, j3⟩ := I2 j (by omega)
        refine ⟨?_, ?_, by omega⟩
        · simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm d)] using j1
        · simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm d)] using j2
    refine Gather.ite_spec (fun d => (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, fin k (le_of_lt d) le_rfl⟩)
      fun d => (spec_ok _).2 ⟨_, rfl, I1, fin n le_rfl (not_lt.1 d)⟩
  · rintro it it' ⟨x, y, n⟩ e I
    simp only [run.firm.pad_these_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩

theorem wipe_rows {T : Type} (inst : zeroize.Zeroize T) (h : ∀ x, ∃ y, inst.zeroize x = ok y) (v : alloc.vec.Vec (alloc.vec.Vec T)) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (alloc.vec.Vec.Insts.ZeroizeZeroize inst) v ⦃ _ => True ⦄ :=
  Parts.wipe_spec _ (fun x => let ⟨y, e, _⟩ := spec_imp_exists (Parts.wipe_spec inst h x); ⟨y, e⟩) v

theorem pad_these_spec (W : Words64) (B : Below) (F : List.Forall₂ IsLoad a.val all) (m : Usize) (hm : m.val < 32) (D : Paddable all m.val cnt)
    (parts : Slice (Option terms.Part)) (h : Parted all (Has all m.val) cnt parts.val v) (c : Crew) (L : Label) (hc : classNo L.class < 4)
    (these : Slice Usize) (h4 : these.val.length ≤ 4) (hl : ∀ l ∈ these.val, l.val < 32 ∧ l.val < c.pairs.val.length ∧ m.val ≠ l.val) (keys) :
    run.firm.pad_these (c, m, L) these keys a parts ⦃ _ r => Parted all (Has all m.val) cnt r.val fun i =>
      if classOf all[i]!.ring = classNo L.class then
        shifted (padTo c (bytes L.setup.val) L.round.val (bytes L.view.val) all cnt m.val) all m.val (nats these.val) i (v i) else v i ⦄ := by
  generalize hp : padTo c (bytes L.setup.val) L.round.val (bytes L.view.val) all cnt m.val = pad
  have el {j} (hj : j < these.val.length) : (nats these.val)[j]! = these.val[j].val := by simp [nats, hj]
  unfold run.firm.pad_these
  dsimp only
  refine spec_bind (keys_loop W F m hm D parts h c L hc these h4 hl keys _) ?_
  rintro ⟨x, y, most⟩ ⟨top, I⟩
  have x4 : x.val.length = 4 := x.property
  have y4 : y.val.length = 4 := y.property
  refine Gather.ite_spec (fun _ => ?_) fun z => (spec_ok _).2 (h.congr fun i hi g => ?_)
  swap
  · split <;> rename_i d
    swap; · rfl
    rw [shifted, List.filter_eq_nil_iff.2 fun l hl' b => ?_]; · rfl
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl'
    have hj : j < these.val.length := by simpa using hj
    have := (I j hj).2.2
    rw [getElem!_pos (nats these.val) j (by simpa using hj)] at this
    have ne := (hl _ (List.getElem_mem hj)).2.2
    have := (upTo_mono _ _ (show i + 1 ≤ all.length from hi)).trans this
    rw [upTo_succ (by simpa [nats] using ne) hi, if_pos ⟨g, d, b⟩] at this
    have := (D.each i hi g).2.2.1
    have : most.val = 0 := by simpa using z
    omega
  step as ⟨s, hs, ls⟩
  step as ⟨t, ht, lt⟩
  have hs : s.val = x.val.take these.val.length := by simpa [List.slice] using hs
  have ht : t.val = y.val.take these.val.length := by simpa [List.slice] using ht
  have ls : s.val.length = these.val.length := by rw [hs, List.length_take]; omega
  have lt : t.val.length = these.val.length := by rw [ht, List.length_take]; omega
  refine spec_bind (B.streams W L s t most (fun e => by rw [e] at hc; exact absurd hc (by decide)) (by omega) (by omega) (by omega)) ?_
  rintro ⟨bs, ws⟩ S
  dsimp only [uncurry'] at S
  have row {j} (hj : j < these.val.length) : (padRows L s.val t.val most.val)[j]? = some ((List.range most.val).map (padValue
      (keyList c.pairs)[these.val[j].val]! (padInput (bytes L.setup.val) L.round.val (bytes L.view.val) L.class
        (2 ^ m.val + 2 ^ these.val[j].val)) L.class)) := by
    obtain ⟨j1, j2, -⟩ := I j hj
    rw [el hj, getElem!_pos x.val _ (by omega)] at j1
    rw [el hj, getElem!_pos y.val _ (by omega)] at j2
    rw [padRows, List.getElem?_eq_getElem (by simp; omega), ← j1, ← j2]
    simp [hs, ht, nats]
  refine spec_bind (Pₘ := fun r : Slice (Option terms.Part) => Parted all (Has all m.val) cnt r.val fun i =>
    if classOf all[i]!.ring = classNo L.class then shifted pad all m.val (nats these.val) i (v i) else v i) ?_ fun r hr =>
      spec_bind (wipe_rows _ (fun _ => ⟨_, rfl⟩) _) fun _ _ => spec_bind (wipe_rows _ (fun _ => ⟨_, rfl⟩) _) fun _ _ => (spec_ok _).2 hr
  unfold run.firm.pad_these_loop1
  refine index_loop _ (fun k (r : Slice (Option terms.Part)) => Parted all (Has all m.val) cnt r.val fun i =>
    if classOf all[i]!.ring = classNo L.class then shifted pad all m.val ((nats these.val).take k) i (v i) else v i) _ _ _ _ (by simp)
    (h.congr fun i _ _ => by simp [shifted]) ?_ ?_
  · intro k it it' r hk e J
    have hk : k.val < these.val.length := by simpa using hk
    obtain ⟨l1, -, l3⟩ := hl _ (List.getElem_mem hk)
    have go (b : Slice U8) (w : Slice U32) (S : Streamed L.class (padValue (keyList c.pairs)[these.val[k.val].val]! (padInput (bytes L.setup.val)
        L.round.val (bytes L.view.val) L.class (2 ^ m.val + 2 ^ these.val[k.val].val)) L.class) most.val b w) : (do
        let r' ← run.firm.pad_toward a r (L.class, m, these.val[k.val]) (b, w)
        ok (ControlFlow.cont (it', r') : ControlFlow (Span × Slice (Option terms.Part)) (Slice (Option terms.Part)))) ⦃ o => ∃ r', o = .cont (it', r') ∧
          Parted all (Has all m.val) cnt r'.val fun i => if classOf all[i]!.ring = classNo L.class then
            shifted pad all m.val ((nats these.val).take (k.val + 1)) i (v i) else v i ⦄ := by
      refine spec_bind (pad_toward_spec W B.units F m D r J L.class hc _ l1 l3 b w S (el hk ▸ (I _ hk).2.2)) fun r' hr =>
        (spec_ok _).2 ⟨_, rfl, hr.congr fun i _ _ => ?_⟩
      rw [List.take_succ_eq_append_getElem (by simpa using hk), shifted_append]
      by_cases d : classOf all[i]!.ring = classNo L.class
      · simp only [d, true_and, if_true, shifted, nats, List.getElem_map, List.filter_singleton, ← hp, padTo, ← class_at d.symm]
        cases all[i]!.senders.testBit these.val[k.val].val <;> simp
      · simp only [d, false_and, if_false]
    simp only [run.firm.pad_these_loop1.body, e, bind_tc_ok, class_eq]
    have := row hk
    refine Gather.ite_spec (fun d => ?_) fun d => ?_
    · have d := of_decide_eq_true d
      rw [if_pos d] at S
      rw [← S.1, List.getElem?_map] at this
      obtain ⟨u, hu, eu⟩ := Option.map_eq_some_iff.1 this
      obtain ⟨lu, rfl⟩ := List.getElem?_eq_some_iff.1 hu
      step as ⟨l, hl'⟩
      step as ⟨u, hu'⟩
      simp only [lift, bind_tc_ok]
      subst hl' hu'
      exact go _ _ (by rw [d] at eu ⊢; rw [Streamed, deref_val]; exact eu)
    · have d : L.class ≠ .Bits := fun g => d (decide_eq_true g)
      rw [if_neg d] at S
      rw [← S.2, List.getElem?_map] at this
      obtain ⟨u, hu, eu⟩ := Option.map_eq_some_iff.1 this
      obtain ⟨lu, rfl⟩ := List.getElem?_eq_some_iff.1 hu
      step as ⟨l, hl'⟩
      simp only [lift, bind_tc_ok]
      step as ⟨u, hu'⟩
      subst hl' hu'
      refine go _ _ ?_
      rw [Streamed, deref_val]
      · exact eu
      · exact d
  · intro it it' r e J
    simp only [run.firm.pad_these_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at J⟩

/-- The other senders of the vectors with parts. -/
theorem others_spec (r : run.Run) (hm : r.me.val < 32) (F : List.Forall₂ IsLoad a.val all) (parts : Slice (Option terms.Part)) {has}
    (h : Parted all has cnt parts.val v) : run.firm.Run.pad_all_loop0 r ⟨0#usize, a.len⟩ a parts 0#u32 ⦃ U =>
      ∀ j, U.val.testBit j ↔ j ≠ r.me.val ∧ ∃ i < all.length, has i ∧ all[i]!.senders.testBit j ⦄ := by
  have la := F.length_eq
  unfold run.firm.Run.pad_all_loop0
  refine index_loop _ (fun k (U : U32) => ∀ j, U.val.testBit j ↔ j ≠ r.me.val ∧ ∃ i < k, has i ∧ all[i]!.senders.testBit j) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro i it it' U hi e I
    have hi : i.val < all.length := by simpa [la] using hi
    have hp : i.val < parts.val.length := h.1 ▸ hi
    simp only [run.firm.Run.pad_all_loop0.body, e, bind_tc_ok]
    step as ⟨o, ho⟩
    have g := part_at h hp
    rw [← ho] at g
    refine Gather.ite_spec (fun c => ?_) fun c => (spec_ok _).2 ⟨_, rfl, fun j => ?_⟩
    · refine spec_bind (load_at F i hi) fun y hy => ?_
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      step as ⟨i4, h4⟩
      refine ⟨_, rfl, fun j => ?_⟩
      rw [Gather.others_bit hm h1 h2 h3 h4, I, (fields hy).2.2.1, ← and_or_left, Nat.exists_lt_succ_right]
      simp only [g.1 c, true_and]
    · rw [I, Nat.exists_lt_succ_right]
      simp only [show ¬ has i.val from fun d => c (g.2 d), false_and, or_false]
  · intro it it' U e I
    simp only [run.firm.Run.pad_all_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [la] using I⟩

theorem pad_all_spec (W : Words64) (B : Below) (r : run.Run) (hm : r.me.val < 32) {s c} (e : r.firm = some s) (ec : s.crew = some c) (n : Usize)
    (F : List.Forall₂ IsLoad a.val all) (D : Paddable all r.me.val cnt) (hU : ∀ l ∈ all, l.senders < 2 ^ c.pairs.val.length)
    (parts : Slice (Option terms.Part)) (h : Parted all (Has all r.me.val) cnt parts.val v) :
    run.firm.Run.pad_all r n a parts ⦃ u => Parted all (Has all r.me.val) cnt u.val fun i => (besides all[i]!.senders r.me.val).foldl (init := v i)
      fun v l => v.move (r.me.val < l) (padTo c (bytes r.setup.val) n.val (bytes r.g.val) all cnt r.me.val i l) ⦄ := by
  have um := umax W
  have four : lanes.LANES.val = 4 := by simp [lanes.LANES]
  generalize hp : padTo c (bytes r.setup.val) n.val (bytes r.g.val) all cnt r.me.val = pad
  unfold run.firm.Run.pad_all
  simp only [state_eq e, bind_tc_ok, ec, holds_eq, if_true]
  refine spec_bind (others_spec r hm F parts h) fun U hU' => ?_
  step as ⟨O, hO⟩
  step as ⟨_, _⟩
  step as ⟨k, hk⟩
  have len : O.val.length ≤ 32 := by rw [← nats_length, hO]; exact listed_le _
  rw [four, vec_len_val] at hk
  step as ⟨k4, hk4⟩
  have small (j) (hj : j ∈ O.val) : j.val < 32 ∧ j.val < c.pairs.val.length ∧ r.me.val ≠ j.val := by
    obtain ⟨a1, a2⟩ := mem_listed.1 (hO ▸ List.mem_map_of_mem (f := (·.val)) hj : j.val ∈ listed U.val)
    obtain ⟨ne, i, hi, -, b⟩ := (hU' _).1 a2
    refine ⟨a1, ?_, ne.symm⟩
    by_contra d
    have := Nat.testBit_lt_two_pow ((hU all[i]! (by rw [getElem!_pos all i hi]; exact List.getElem_mem hi)).trans_le
      (Nat.pow_le_pow_right (by norm_num) (not_lt.1 d)))
    exact Bool.noConfusion (b.symm.trans this)
  refine spec_bind (Pₘ := fun (u : Slice (Option terms.Part) × _) => Parted all (Has all r.me.val) cnt u.1.val fun i =>
    shifted pad all r.me.val (nats O.val) i (v i)) ?_ ?_
  · unfold run.firm.Run.pad_all_loop1
    refine index_loop _ (fun t (u : Slice (Option terms.Part) × _) => Parted all (Has all r.me.val) cnt u.1.val fun i =>
      shifted pad all r.me.val ((nats O.val).take (4 * ((t + 3 - classOf all[i]!.ring) / 4))) i (v i)) _ _ _ _ (by simp)
      (h.congr fun i _ _ => by rw [show (0#usize).val + 3 - classOf all[i]!.ring = 3 - classOf all[i]!.ring from by simp,
        Nat.div_eq_of_lt (by omega)]; rfl) ?_ ?_
    · rintro t it it' ⟨u, keys⟩ ht e' I
      simp only [run.firm.Run.pad_all_loop1.body, e', bind_tc_ok]
      step as ⟨x, hx⟩
      refine spec_bind (Pₘ := fun cl => classNo cl = t.val % 4) ?_ fun cl hcl => ?_
      · step as ⟨cl, hcl⟩
        have : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 := by omega
        rw [hcl, ← hx]
        rcases this with d | d | d | d <;> simp [d, Array.make, classNo]
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      rw [four] at hz
      step as ⟨rest, h1, h2⟩
      have pick : (if rest.len < lanes.LANES then ok rest else core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Usize) rest ⟨lanes.LANES⟩ : Result (Slice Usize)) ⦃ these => these.val = rest.val.take 4 ⦄ := by
        split <;> rename_i d
        · exact (spec_ok _).2 (List.take_of_length_le (by simp [four] at d; omega)).symm
        · step as ⟨w, w1, w2⟩
          simp [w1, four]
      refine spec_bind pick fun these hthese => ?_
      have et : nats these.val = ((nats O.val).drop (4 * (t.val / 4))).take 4 := by simp [hthese, h1, hz, hy, nats]
      refine spec_bind (pad_these_spec W B F r.me hm D u I c ⟨r.setup, n, r.g, cl⟩ (by dsimp only; omega) these (by simp [hthese])
        (fun j hj => small j (List.mem_of_mem_drop (h1 ▸ List.mem_of_mem_take (hthese ▸ hj)))) keys) ?_
      rintro ⟨keys', u'⟩ J
      refine (spec_ok _).2 ⟨_, rfl, J.congr fun i hi g => ?_⟩
      have lt := (D.each i hi g).1.class_lt
      dsimp only
      rw [hp, hcl]
      split <;> rename_i d
      · rw [← shifted_append, et, show (t.val + 3 - classOf all[i]!.ring) / 4 = t.val / 4 by omega,
          show 4 * ((t.val + 1 + 3 - classOf all[i]!.ring) / 4) = 4 * (t.val / 4) + 4 by omega, List.take_add]
      · rw [show (t.val + 1 + 3 - classOf all[i]!.ring) / 4 = (t.val + 3 - classOf all[i]!.ring) / 4 by omega]
    · rintro it it' ⟨u, keys⟩ e' I
      simp only [run.firm.Run.pad_all_loop1.body, e', bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, I.congr fun i hi g => ?_⟩
      have lt := (D.each i hi g).1.class_lt
      rw [List.take_of_length_le (by rw [nats_length]; omega)]
  rintro ⟨u, keys⟩ J
  refine spec_bind (Pₘ := fun _ => True) ?_ fun _ _ => (spec_ok _).2 (J.congr fun i hi g => ?_)
  · unfold Array.Insts.ZeroizeZeroize.zeroize
    exact spec_bind (each_spec _ _ wipe_array _) fun _ _ => (spec_ok _).2 trivial
  · rw [shifted, hO, besides_eq, (listed_nodup _).erase_eq_filter, listed, listed, List.filter_filter, List.filter_filter]
    refine congrArg (List.foldl _ _) (List.filter_congr fun j _ => ?_)
    cases d : all[i]!.senders.testBit j
    · simp
    · rw [Bool.true_and, Bool.and_true, Bool.eq_iff_iff, hU', bne_iff_ne]
      exact ⟨(·.1), fun ne => ⟨ne, i, hi, g, d⟩⟩

end Refine.SeedEngineFirm.Proof.Message

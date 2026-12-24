import Refine.SeedEngineFirm.Proof.Plans.Offsets
import Refine.SeedEngineFirm.Proof.Loops
/-! # Words, bounds on streams and the bytes of a message -/
noncomputable section
namespace Refine.SeedEngineFirm.Plans
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Build (word vec most card word_val word_eq vec_eq vec_val most_append most_le le_most)
open Build.Code (eq_ok of_eq unc idx sidx)
open Refine.SeedEngine.Batch.Check (upto)
open Proof.Vectors (Spaced spaced)
open seed_engine.firm.words (Ask)
variable (W : Words64) {P : Plan} {r : ℕ}

/-- The values that plain places of the class c read, and the most that a bundle reads. -/
def plainIn (L : List Load) (c : ℕ) : ℕ := (((L.filter (classOf ·.ring = c)).filter (·.Plain)).map (·.count)).sum * if c = 0 then 8 else 1
def packIn (m : ℕ) (L : List Load) (c : ℕ) : ℕ := most (((L.filter (classOf ·.ring = c)).filter (·.Packed)).map (·.count * if c = 0 then m else 1))
theorem plainIn_snoc (L : List Load) (x : Load) (c : ℕ) :
    plainIn (L ++ [x]) c = plainIn L c + if x.Plain ∧ classOf x.ring = c then x.count * if c = 0 then 8 else 1 else 0 := by
  unfold plainIn
  generalize (if c = 0 then 8 else 1) = e
  by_cases a : classOf x.ring = c <;> by_cases b : x.Plain <;> simp [List.filter_append, a, b, Nat.add_mul]
theorem packIn_snoc (m : ℕ) (L : List Load) (x : Load) (c : ℕ) :
    packIn m (L ++ [x]) c = max (packIn m L c) (if x.Packed ∧ classOf x.ring = c then x.count * if c = 0 then m else 1 else 0) := by
  unfold packIn
  generalize (if c = 0 then m else 1) = e
  by_cases a : classOf x.ring = c <;> by_cases b : x.Packed <;> simp [List.filter_append, a, b, most_append, Build.most_cons]
theorem plainIn_le (L : List Load) (c : ℕ) : plainIn L c ≤ (L.map fun l => l.bytes + l.count).sum * 8 :=
  Nat.mul_le_mul ((((List.filter_sublist.trans List.filter_sublist).map _).sum_le_sum fun _ _ => Nat.zero_le _).trans
    (List.sum_le_sum fun _ _ => Nat.le_add_left ..)) (by split <;> omega)
theorem set_at (a : Array Usize 4#usize) (j v : Usize) (hj : j.val < 4) (c : ℕ) :
    (a.set j v).val[c]!.val = if c = j.val then v.val else a.val[c]!.val := by
  have : a.val.length = 4 := a.property
  split
  · subst c; simp [List.getElem?_set_self (show j.val < a.val.length by omega)]
  · simp [Ne.symm ‹_›]
theorem zeros_at {c : ℕ} (hc : c < 4) : (Array.repeat 4#usize 0#usize).val[c]!.val = 0 := by
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;> simp
theorem at_spec (a : Array Usize 4#usize) (j : Usize) (hj : j.val < 4) : Array.index_usize a j ⦃ x => x = a.val[j.val]! ⦄ := by
  have : a.val.length = 4 := a.property
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos a.val _ (by omega)]
theorem class_val (c : firm.pads.Class) : (IScalar.hcast .Usize (read_discriminant c : Isize)).val = classNo c := by
  cases c <;> simp [IScalar.hcast_val_eq, read_discriminant, firm.pads.Class.read_discriminant, classNo] <;>
    rcases System.Platform.numBits_eq with e | e <;> simp [e]

include W
theorem reach_inner (m n : Usize) (l : alloc.vec.Vec firm.Load) {L : List Load} (h : List.Forall₂ IsLoad l.val L)
    (hL : (L.map fun l => l.bytes + l.count).sum < 2 ^ 58) (hm : m.val ≤ 8) (hn : n.val = l.val.length) (o : Array Usize 4#usize) :
    firm.Plan.reach_loop0_loop0 ⟨0#usize, n⟩ o m l (Array.repeat 4#usize 0#usize) ⦃ a b => ∀ c < 4,
      a.val[c]!.val = max o.val[c]!.val (if c = 3 then 0 else packIn m.val L c) ∧ b.val[c]!.val = plainIn L c ⦄ := by
  have := umax W
  obtain ⟨rfl, cl⟩ := are_loads h
  unfold firm.Plan.reach_loop0_loop0
  refine each_loop l.val _ (fun k (x : Array Usize 4#usize × Array Usize 4#usize) => ∀ c < 4,
    x.1.val[c]!.val = max o.val[c]!.val (if c = 3 then 0 else packIn m.val (k.map loadOf) c) ∧ x.2.val[c]!.val = plainIn (k.map loadOf) c) _ _ _ hn
    (fun c hc => ⟨by simp [packIn], (zeros_at hc).trans (by simp [plainIn])⟩) ?_ ?_
  · rintro i it it' ⟨a, b⟩ k x hi hx - sub e hs
    dsimp only at hs
    have top := fun c => (plainIn_le _ c).trans (Nat.mul_le_mul_right 8
      ((((sub.sublist.map loadOf).map _).sum_le_sum fun _ _ => Nat.zero_le _).trans hL.le))
    have one : x.bytes.val + x.ask.count.val < 2 ^ 58 := (List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem (f := fun l : Load => l.bytes + l.count) (List.mem_map_of_mem (last_mem sub)))).trans_lt hL
    simp only [firm.Plan.reach_loop0_loop0.body, e, bind_tc_ok, unc, idx _ _ hi, hx, lift]
    have ec := (class_val _).trans (cl x (last_mem sub))
    generalize IScalar.hcast .Usize _ = j at *
    simp only [List.map_append, List.map_singleton, plainIn_snoc, packIn_snoc, plain_iff, packed_iff] at top ⊢
    simp only [show (loadOf x).ring = x.ring from rfl, show (loadOf x).count = x.ask.count.val from rfl, ← ec] at top ⊢
    cases q : x.carry <;> simp only [q, reduceCtorEq, exists_false, false_and, if_false, Nat.max_zero, Nat.add_zero, exists_apply_eq_apply', true_and] at top ⊢
    · refine ite_spec (fun c => ?_) fun c => (spec_ok _).2 ⟨_, rfl, fun d hd => ⟨?_, (hs d hd).2⟩⟩
      · have c : j.val < 3 := c
        refine spec_bind (at_spec a j (by omega)) ?_
        rintro _ rfl
        step as ⟨u, hu⟩
        have hu : u.val = if j.val = 0 then m.val else 1 := by
          rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 by omega) with e | e | e <;> simp [hu, e]
        have := Nat.mul_le_mul_left x.ask.count.val (show u.val ≤ 8 by rw [hu]; split <;> omega)
        step as ⟨v, hv⟩
        step as ⟨w, hw⟩
        step as ⟨y, hy⟩
        refine ⟨_, rfl, fun d hd => ⟨?_, (hs d hd).2⟩⟩
        rw [hy, set_at _ _ _ (by omega)]
        split
        · subst d; rw [hw, (hs _ hd).1, if_neg c.ne, if_neg c.ne, if_pos rfl, hv, hu, max_assoc]
        · rw [(hs d hd).1, if_neg (show ¬ j.val = d from Ne.symm ‹_›), Nat.max_zero]
      · have c : ¬ j.val < 3 := c
        rw [(hs d hd).1]
        split
        · rfl
        · rw [if_neg (by omega), Nat.max_zero]
    · refine ite_spec (fun c => ?_) fun c => (spec_ok _).2 ⟨_, rfl, fun d hd => ⟨(hs d hd).1, ?_⟩⟩
      · have c : j.val < 4 := c
        step as ⟨u, hu⟩
        have hu : u.val = if j.val = 0 then 8 else 1 := by
          rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 by omega) with e | e | e | e <;> simp [hu, e]
        have := Nat.mul_le_mul_left x.ask.count.val (show u.val ≤ 8 by rw [hu]; split <;> omega)
        step as ⟨v, hv⟩
        refine spec_bind (at_spec b j c) ?_
        rintro _ rfl
        have top := top j.val
        rw [if_pos rfl, ← hu, ← hv, ← (hs _ c).2] at top
        step as ⟨w, hw⟩
        step as ⟨y, hy⟩
        refine ⟨_, rfl, fun d hd => ⟨(hs d hd).1, ?_⟩⟩
        rw [hy, set_at _ _ _ c]
        split
        · subst d; rw [hw, (hs _ hd).2, if_pos rfl, hv, hu]
        · rw [(hs d hd).2, if_neg (Ne.symm ‹_›), Nat.add_zero]
      · have c : ¬ j.val < 4 := c
        rw [(hs d hd).2, if_neg (by omega), Nat.add_zero]
    · exact (spec_ok _).2 ⟨_, rfl, hs⟩
    · exact (spec_ok _).2 ⟨_, rfl, hs⟩
  · rintro it it' ⟨a, b⟩ e hs
    simp only [firm.Plan.reach_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
omit W in
theorem reach_last (a b : Array Usize 4#usize) : firm.Plan.reach_loop0_loop1 ⟨0#usize, 4#usize⟩ a b
    ⦃ x => ∀ c < 4, x.val[c]!.val = max a.val[c]!.val b.val[c]!.val ⦄ := by
  unfold firm.Plan.reach_loop0_loop1
  refine index_loop _ (fun k (x : Array Usize 4#usize) => ∀ c < 4, x.val[c]!.val = if c < k then max a.val[c]!.val b.val[c]!.val else a.val[c]!.val)
    _ _ _ _ (by simp) (fun c _ => rfl) (fun i it it' s hi e hs => ?_) fun it it' s e hs => ?_
  · have hi : i.val < 4 := hi
    simp only [firm.Plan.reach_loop0_loop1.body, e, bind_tc_ok, unc]
    refine spec_bind (at_spec s i hi) ?_
    rintro _ rfl
    refine spec_bind (at_spec b i hi) ?_
    rintro _ rfl
    step as ⟨w, hw⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, fun c hc => ?_⟩
    rw [hy, set_at _ _ _ hi]
    split
    · subst c; rw [hw, hs _ hi, if_neg (by omega), if_pos (by omega)]
    · rw [hs c hc]; exact if_congr (by omega) rfl rfl
  · simp only [firm.Plan.reach_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun c hc => (hs c hc).trans (if_pos hc)⟩
theorem reach_spec (h : Spaced P) (hr : rounds P < cap) : firm.Plan.reach P ⦃ x => nats x.val = (List.range 4).map (reach P) ⦄ := by
  have := umax W
  rw [cap_eq] at hr
  unfold firm.Plan.reach firm.Plan.reach_loop0
  refine spec_bind (terms_spec P) ?_
  rintro _ rfl
  refine spec_bind (small_spec _ h.terms.1) fun t ht => spec_bind (rounds_spec P) fun n hn => ?_
  have ht : t.m.val = deg P := ht.2.1
  step as ⟨N, hN⟩
  refine index_loop _ (fun k (x : Array Usize 4#usize) => 1 ≤ k ∧ ∀ c < 4, x.val[c]!.val = most ((List.range' 1 (k - 1)).map (reachIn P · c)))
    _ _ _ _ (by simp; omega) ⟨le_rfl, fun c hc => zeros_at hc⟩ (fun i it it' s hi e ⟨h1, hs⟩ => ?_) fun it it' s e ⟨_, hs⟩ => ?_
  · have h2 : i.val ≤ rounds P := by omega
    have top := (loads_lt h h1 h2).1
    simp only [firm.Plan.reach_loop0.body, e, bind_tc_ok, unc]
    refine spec_bind (loads_spec W h i h1 h2) fun l hl => ?_
    refine spec_bind (reach_inner W t.m _ l hl top (ht ▸ (deg_bounds h.terms.1).2) (by simp) s) ?_
    rintro ⟨a, b⟩ hab
    refine spec_bind (at_spec a 3#usize (by decide)) ?_
    rintro _ rfl
    refine spec_bind (cover_at_spec W (by rwa [deref_val]) top _ (by simp) h.terms.1 fun _ => loads_ring h h1 h2) fun u hu => ?_
    step as ⟨v, hv⟩
    step as ⟨a', ha⟩
    refine spec_bind (reach_last a' b) fun x hx => (spec_ok _).2 ⟨_, rfl, by omega, fun c hc => ?_⟩
    obtain ⟨e1, e2⟩ := hab c hc
    rw [show i.val + 1 - 1 = i.val - 1 + 1 by omega, List.range'_concat, List.map_append, most_append, ← hs c hc, hx c hc, ha,
      set_at _ _ _ (by decide), e2, show 1 + 1 * (i.val - 1) = i.val by omega]
    have : most ([i.val].map (reachIn P · c)) = max (plainIn (loads P i.val) c)
      (if c = 3 then coverAt (deg P) (loads P i.val) (loads P i.val).length else packIn (deg P) (loads P i.val) c) := Nat.max_zero _
    rw [this, ← hl.length_eq]
    by_cases q : c = 3
    · subst q
      rw [if_pos rfl] at e1
      rw [if_pos (by rfl), if_pos rfl, hv, hu, alloc.vec.Vec.len_val]
      rw [e1]
      show _ = max _ (max _ (coverAt _ _ l.length))
      omega
    · rw [if_neg q] at e1
      rw [if_neg (by exact q), if_neg q, e1, ht]
      omega
  · simp only [firm.Plan.reach_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hN, hn, Nat.add_sub_cancel] at hs
    exact Proof.map_of_get s.property hs
omit W in
theorem single_word (h : P.run = false) (p w : ℕ) : (single P p w).word = none := by
  unfold single; dsimp only; split_ifs <;> simp_all
omit W in
theorem worded_batch (h : P.run = false) : worded P r = [] := by
  unfold worded
  split
  · rfl
  rw [List.filter_eq_nil_iff.2 fun l hl => ?_, List.map_nil]
  rcases Proof.Vectors.mem_fold _ _ hl with c | ⟨p, -, w, rfl⟩
  · rw [(bundle_packed c).2, h]; simp
  · simp [single_word h]
omit W in
theorem ask_of {a : firm.Load} (h : classNo a.ask.class = classOf a.ring) : a.ask = askFor (loadOf a).ring (loadOf a).count (loadOf a).slots := by
  have : a.ask.class = (askFor a.ring 0 (0, 1)).class := classNo_inj.1 (h.trans (classNo_ask ..).symm)
  simp only [askFor, loadOf, Build.word_of_val] at this ⊢
  rw [← this]
theorem worded_spec (h : Spaced P) (r : Usize) (h2 : r.val ≤ rounds P) : firm.Plan.worded P r ⦃ x => x.val = worded P r.val ∧ x.val.length < 2 ^ 33 ⦄ := by
  have := umax W
  unfold firm.Plan.worded firm.Plan.worded_loop
  refine spec_bind (Pₘ := fun l : alloc.vec.Vec firm.Load => l.val.length < 2 ^ 33 ∧ (∀ a ∈ l.val, classNo a.ask.class = classOf a.ring) ∧
    worded P r.val = ((l.val.map loadOf).filter (·.word.isSome)).map fun l => askFor l.ring l.count l.slots) ?_ fun l ⟨ll, cl, hl⟩ => ?_
  · refine ite_spec (fun c => ite_spec (fun d => ?_) fun d => (spec_ok _).2 (by simp [worded_batch (Bool.eq_false_iff.2 d)]))
      fun c => (spec_ok _).2 (by simp [worded, show r.val = 0 by scalar_tac])
    have c : 1 ≤ r.val := c
    refine spec_mono (loads_spec W h r c h2) fun l hl => ⟨hl.length_eq ▸ (loads_lt h c h2).2, (are_loads hl).2, ?_⟩
    rw [worded, if_neg (by omega), (are_loads hl).1]
  rw [hl]
  refine each_loop l.val _ (fun k (x : alloc.vec.Vec Ask) => x.val = ((k.map loadOf).filter (·.word.isSome)).map
    (fun l => askFor l.ring l.count l.slots) ∧ x.val.length ≤ k.length) _ _ _ (by simp) ⟨rfl, by simp⟩
    (fun i it it' s k x hi hx hk sub e hs => ?_) fun it it' s e hs => ?_
  · simp only [firm.Plan.worded_loop.body, e, bind_tc_ok, unc, idx _ _ hi, hx, List.map_append, List.filter_append, List.length_append]
    refine ite_spec (fun c => ?_) fun c => (spec_ok _).2 ⟨_, rfl, by simpa [loadOf, show x.word = none by simpa using c] using hs.1, by omega⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, ?_, by simp [hy]; omega⟩
    rw [hy, hs.1, List.map_singleton, List.filter_cons_of_pos (by simpa [loadOf] using c), ask_of (cl x (last_mem sub))]
    rfl
  · simp only [firm.Plan.worded_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs.1, by omega⟩
omit W in
theorem committed_spec (r : Usize) : firm.Plan.committed P r ⦃ x => x.val = committed P r.val ⦄ := by
  unfold firm.Plan.committed committed
  refine spec_bind (commit_in_spec P r) fun o ho => ?_
  rw [← ho]
  cases o with
  | none => clear ho; simp only [UScalar.eq_equiv]; split <;> simp_all [lift, alloc.slice.Slice.into_vec]
  | some c => exact rings_of_spec c (commitIn_lt P ho.symm).1
omit W in
theorem committed_ok (h : Laid P) : (committed P r).length ≤ 4 ∧ ∀ x ∈ committed P r, CheckRing x := by
  unfold committed
  cases e : commitIn P r with
  | none => dsimp only [Option.elim]; split <;> simp [CheckRing]
  | some c => exact ringsOf_ok h (commitIn_lt P e).1
theorem asks_spec (h : Laid P) (r : Usize) (h2 : r.val ≤ rounds P) :
    firm.Plan.asks P r ⦃ l first => l.val = asks P r.val ∧ first.val = (worded P r.val).length ⦄ := by
  have := umax W
  have := (committed_ok (r := r.val) h).1
  unfold firm.Plan.asks firm.Plan.asks_loop asks
  refine spec_bind (worded_spec W (spaced h) r h2) fun o ⟨ho, lo⟩ => spec_bind (committed_spec r) fun R hR => ?_
  rw [← ho, ← hR]
  rw [← hR] at this
  refine spec_bind (each_loop R.val _ (fun k (x : alloc.vec.Vec Ask) => x.val = o.val ++ k.map fun ring => askFor ring (wordCount (deg P) ring 1) (0, 1))
    (fun x : alloc.vec.Vec Ask => x.val = o.val ++ R.val.map fun ring => askFor ring (wordCount (deg P) ring 1) (0, 1)) _ _ (by simp) (by simp)
    (fun i it it' s k x hi hx hk sub e hs => ?_) fun it it' s e hs => ?_) fun x hx => (spec_ok _).2 ⟨hx, by simp⟩
  · simp only [firm.Plan.asks_loop.body, e, bind_tc_ok, unc, idx _ _ hi, hx, ask_eq W h.terms x 1#usize (by decide)]
    have : s.val.length = o.val.length + i.val := by simp [hs, hk]
    step as ⟨y, hy⟩
    exact ⟨_, rfl, by rw [hy, hs, List.map_append, List.append_assoc]; rfl⟩
  · simp only [firm.Plan.asks_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
omit W in
theorem loadAt_le (L : List Load) (i j : ℕ) : loadAt L i j ≤ (L.map fun l => l.bytes + l.count).sum :=
  (((List.filter_sublist.trans (List.take_sublist ..)).map _).sum_le_sum fun _ _ => Nat.zero_le _).trans
    (List.sum_le_sum fun _ _ => Nat.le_add_right ..)
theorem sent_firm_spec (h : Laid P) (r j : Usize) (h1 : 1 ≤ r.val) (h2 : r.val ≤ rounds P) (hj : j.val < 32) :
    firm.Plan.sent_firm P r j ⦃ x => x.val = sentFirm P r.val j.val ⦄ := by
  have := umax W
  have top := (loads_lt (spaced h) h1 h2).1
  have := (tails_le h r.val).1
  unfold firm.Plan.sent_firm sentFirm
  refine spec_bind (loads_spec W (spaced h) r h1 h2) fun l hl => ?_
  refine spec_bind (load_at_spec W (by rwa [deref_val]) top _ (by simp) j hj) fun a ha => spec_bind (tails_spec W h r) ?_
  rintro ⟨b, c⟩ hb
  have hb : b.val = (tails P r.val).1 := congrArg (·.1) hb
  have := loadAt_le (loads P r.val) l.len.val j.val
  step as ⟨y, hy⟩
  rw [hy, ha, hb, ← hl.length_eq, alloc.vec.Vec.len_val]
/-- The bounds as an equation. -/
theorem reach_eq (h : Spaced P) (hr : rounds P < cap) : ∃ x, firm.Plan.reach P = ok x ∧ ∀ c < 4, x.val[c]!.val = reach P c := by
  obtain ⟨x, e, hx⟩ := spec_imp_exists (reach_spec W h hr)
  refine ⟨x, e, fun c hc => ?_⟩
  have l : x.val.length = 4 := x.property
  have := congrArg (·[c]!) hx
  simpa [nats, hc, show c < x.val.length by omega] using this

omit W in
theorem _root_.Refine.SeedEngineFirm.counts_holds : Counts := fun W _ h => ⟨reach_spec W (spaced h) h.lengths.2.2.2.2.2.1, fun r h2 =>
  ⟨asks_spec W h r h2, fun h1 j => sent_firm_spec W h r j h1 h2⟩⟩

end Refine.SeedEngineFirm.Plans

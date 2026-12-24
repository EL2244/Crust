import Refine.FrazilRobust.Proof.Rebuild.Expand
import Refine.FrazilRobust.Proof.Batch.Describe
import Refine.SeedEngine.Proof.Keys
/-! # Verdict bits, through runs of lanes -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Parts
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof Refine.SeedEngineFirm.Proof Finset
open seed_engine.firm.mirror (Mirror)
open seed_engine.program (Wire Plan)
open seed_engine.store (Data)

theorem words_bits (d : Data) : Data.words d ⦃ r => r.val = bitsIn d ⦄ := spec_mono (words_data d) fun _ e => by rw [e]; cases d <;> rfl
theorem image_spec {m : ℕ} (z : Array seed_engine.k.K 8#usize) (hm : Degree m) (hz : ArePowers m z) (x : Slice U64) (hx : x.val.length = m) :
    rebuild.image z x ⦃ r => elK r = lane m 1 x.val 0 ⦄ := by
  have h8 : m ≤ 8 := by rcases hm with h | h | h <;> omega
  unfold rebuild.image rebuild.image_loop
  step as ⟨p, hp⟩
  refine spec_bind (index_loop _ (fun i (u : zeroize.Zeroizing U8) => u.val.val < 2 ^ i ∧ ∀ c < i, u.val.val.testBit c = bit x.val (64 * c))
    (fun u => u.val.val < 2 ^ m ∧ ∀ c < m, u.val.val.testBit c = bit x.val (64 * c)) _ _ _ (by simp) (by simp [hp]) ?_ ?_) fun u ⟨u1, u2⟩ => ?_
  · rintro i it it' u hi e ⟨u1, u2⟩
    have hi : i.val < x.val.length := by simpa using hi
    simp only [rebuild.image_loop.body, e, bind_tc_ok, uncurry_apply_pair, sat x i hi, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨a, ha⟩
    have e1 : (UScalar.cast .U8 (x.val[i.val] &&& 1#u64)).val = (bit x.val (64 * i.val)).toNat := by
      rw [SeedEngine.Proof.bit_eq, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_mod_right, getElem!_pos x.val _ hi, UScalar.cast_val_eq, UScalar.val_and,
        ← SeedEngine.Proof.Gr.bit_val]
      exact Nat.mod_eq_of_lt (Nat.and_le_right.trans_lt (by simp))
    have p : 2 ^ i.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have q := (bit x.val (64 * i.val)).toNat_le
    have e2 : a.val = (bit x.val (64 * i.val)).toNat * 2 ^ i.val := by
      rw [ha, e1, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U8.size, U8.numBits]; nlinarith)
    have e3 := Scalar.or_high u1 e2
    refine ⟨_, rfl, by rw [e3, pow_succ]; nlinarith, fun c hc => ?_⟩
    rw [e3, add_comm, mul_comm, Nat.testBit_two_pow_mul_add _ u1]
    split
    · exact u2 c ‹_›
    · rw [show c = i.val by omega, Nat.sub_self]; cases bit x.val (64 * i.val) <;> rfl
  · rintro it it' u e h
    simp only [rebuild.image_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [hx] using h⟩
  · simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    refine spec_mono (embed_spec z _ hm hz u1) fun r hr => ?_
    rw [hr, inE, SeedEngine.Proof.digits_eq _ u1, lane]
    exact sum_congr rfl fun c hc => by simp [u2 c (mem_range.1 hc)]

variable [X : Ext] {k : Keys} {γ β : Type}
/-- The calls holder and runs, on the runs that a vector names. -/
theorem runs_tracks (s : items.Source) (G : Plan) (v : alloc.vec.Vec (Wire × Usize × Usize)) {l} (hv : v.val.map (fun a => (a.1.val, a.2.1.val, a.2.2.val)) = l)
    {next : Option (alloc.vec.Vec Data) → Result γ} {Q : γ → Except Abort β → Prop} {f : List Data → Calling β} (h0 : next none ⦃ y => Q y (.error .Order) ⦄)
    (h1 : ∀ d : alloc.vec.Vec Data, d.val.length = l.length → Tracks (next (some d)) Q (f d.val)) :
    Tracks (Mirror.holder G >>= fun M => Mirror.runs M k (Array.make 1#usize [s.rid]).to_slice v.deref >>= next) Q (runsOf k s G l >>= f) := by
  have e1 : sliceOf (vec (l.map fun r => (word r.1, word r.2.1, word r.2.2))) = v.deref := sliceOf_list (by simp [← hv, Function.comp_def])
  simp only [runsOf, bind_assoc, e1, sliceOf_list (s := (Array.make 1#usize [s.rid]).to_slice) (l := [s.rid]) (by simp)]
  refine .ask fun M e => .ask fun o e' => ?_
  rw [e, bind_tc_ok, e', bind_tc_ok]
  refine .clear (fun d e => .demand fun c => ?_) fun a e => ?_
  · obtain rfl : o = some d := by cases o <;> simp_all [orElse]
    rw [pure_bind]; exact h1 d c
  · obtain ⟨rfl, rfl⟩ : o = none ∧ a = .Order := by cases o <;> simp_all [orElse]
    exact h0
theorem put_verdicts_spec (W : Words64) (G : Programs) {sh} (H : Holds sh k) (b : Usize) (s : items.Source) (hs : IsSource sh.group s)
    (kits : Slice (Usize × Usize)) (cells : Slice Usize) (lc : cells.val.length = kits.val.length) (hc : ∀ c ∈ cells.val, c.val < 128)
    (hk : ∀ x ∈ kits.val, x.1 = b → x.2.val < s.order.kits.val) (z) (hm : Degree (degreeOf k.terms)) (hz : ArePowers (degreeOf k.terms) z)
    (out : Slice seed_engine.k.K) (lo : out.val.length = kits.val.length) :
    Tracks (rebuild.put_verdicts (sh, k) (b, s) (kits, cells) z out) (fun y r => Matches (fun _ x => elsK y.2.val = x ∧ y.2.val.length = kits.val.length) y.1 r)
      (verdictsFrom sh k ((kits.val.map pairIn).zip (nats cells.val)) (elsK out.val) (s, b.val)) := by
  have z0 := (source_sizes H.share.group.row hs).1
  have eh : ((kits.val.map pairIn).zip (nats cells.val)).zipIdx.filter (·.1.1.1 = b.val) =
      (picked kits.val b.val).map fun x => ((pairIn x.1, (nats cells.val)[x.2]!), x.2) := by
    rw [show ((kits.val.map pairIn).zip (nats cells.val)).zipIdx = kits.val.zipIdx.map fun x => ((pairIn x.1, (nats cells.val)[x.2]!), x.2) from
      List.ext_getElem (by simp [lc]) fun i h _ => by simp at h; simp [h.2], List.filter_map]
    rfl
  simp only [rebuild.put_verdicts, verdictsFrom, eh, frazil.key.Share.impl.group, bind_tc_ok]
  refine .step (among_spec kits b) fun ⟨v, v1⟩ ⟨a1, a2⟩ => ?_
  dsimp only at a1 a2
  have lv : v.val.length = (picked kits.val b.val).length := by simpa using congrArg List.length a1
  simp only [uncurry_apply_pair, alloc.vec.Vec.is_empty, bind_tc_ok, List.isEmpty_iff, List.map_eq_nil_iff, ← List.length_eq_zero_iff, lv, List.length_map]
  split
  · exact .pure ((spec_ok _).2 ⟨rfl, lo⟩)
  refine .call (fun ⟨L, P⟩ e => ?_) fun a e => by simp [e]
  have sh' := (G W _ k.terms s H.share.group.row hs).2.2.1 L P e
  simp only [e, branch_ok, bind_tc_ok, uncurry_apply_pair, lift, List.map_map]
  unfold rebuild.put_verdicts_loop0
  refine .step (index_loop _ (fun i (r : alloc.vec.Vec (Wire × Usize × Usize)) => r.val.map (fun a => (a.1.val, a.2.1.val, a.2.2.val)) =
    ((picked kits.val b.val).take i).map fun x => (L.kits.val[slotOf s x.1.2.val]?.elim 0 fun l => (nats l.verdicts.val)[(nats cells.val)[x.2]!]!,
      x.1.2.val / s.slots.val, 1)) (fun r => r.1 = s ∧ r.2.val.map (fun a => (a.1.val, a.2.1.val, a.2.2.val)) = (picked kits.val b.val).map fun x =>
      (L.kits.val[slotOf s x.1.2.val]?.elim 0 fun l => (nats l.verdicts.val)[(nats cells.val)[x.2]!]!, x.1.2.val / s.slots.val, 1)) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' r hi e h
    have hi : i.val < v.val.length := by simpa using hi
    have hi' := lv ▸ hi
    have hi1 : i.val < v1.val.length := by simpa [a2] using hi'
    obtain ⟨p1, p2⟩ := picked_at (List.getElem_mem hi')
    have e1 : v1.val[i.val] = (picked kits.val b.val)[i.val].1.2 := by simp [a2]
    have e0 : v.val[i.val].val = (picked kits.val b.val)[i.val].2 := by simpa [nats, hi, hi'] using congrArg (·[i.val]?) a1
    have c0 : v.val[i.val].val < cells.val.length := by rw [e0, lc]; exact (List.getElem?_eq_some_iff.1 p1).1
    have lr := congrArg List.length h
    have := v.property
    simp only [List.length_map, List.length_take] at lr
    simp only [rebuild.put_verdicts_loop0.body, e, bind_tc_ok, uncurry_apply_pair, vix, vat _ i hi, vat _ i hi1, sat _ _ c0]
    step with slot_spec' s _ z0 as ⟨t, ht⟩
    have lt : t.val < L.kits.val.length := by
      rw [ht, sh'.slots.2, e1]; exact slot_lt z0 (hk _ (List.mem_of_getElem? p1) (UScalar.eq_of_val_eq p2))
    have lw : cells.val[v.val[i.val].val].val < L.kits.val[t.val].verdicts.val.length := by
      rw [(sh'.kits _ (List.getElem_mem lt)).2.2]; exact hc _ (List.getElem_mem _)
    simp only [vat _ t lt, vat _ _ lw, bind_tc_ok]
    step as ⟨d, hd⟩
    step as ⟨r', hr⟩
    refine ⟨_, rfl, ?_⟩
    rw [hr, List.take_succ_eq_append_getElem hi', List.map_append, List.map_append, h, List.map_singleton, List.map_singleton, ← e1, ← ht, ← e0,
      List.getElem?_eq_getElem lt, Option.elim_some, nats_at c0, nats_at lw, hd]
    rfl
  · rintro it it' r e h
    simp only [rebuild.put_verdicts_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, rfl, by rwa [List.take_of_length_le (by simp [lv])] at h⟩
  rintro ⟨_, r⟩ ⟨rfl, hr⟩
  refine runs_tracks _ P r hr ((spec_ok _).2 rfl) fun d ld => .demand fun c => .pure ?_
  rw [List.length_map, ← lv] at ld
  unfold rebuild.put_verdicts_loop1
  refine spec_bind (index_loop _ (fun i (o : Slice seed_engine.k.K) => o.val.length = kits.val.length ∧ elsK o.val = ((((picked kits.val b.val).map fun x =>
    ((pairIn x.1, (nats cells.val)[x.2]!), x.2)).zip d.val).take i).foldl (fun out x => out.set x.1.2 (lane (degreeOf k.terms) 1 (bitsIn x.2) 0)) (elsK out.val))
    (fun o => o.val.length = kits.val.length ∧ elsK o.val = _) _ _ _ (by simp) ⟨lo, rfl⟩ ?_ ?_) fun o ⟨o1, o2⟩ => (spec_ok _).2 ⟨o2, o1⟩
  · rintro i it it' o hi e ⟨o1, o2⟩
    have hi : i.val < d.val.length := by simpa using hi
    have hv := ld ▸ hi
    have e0 : v.val[i.val].val = (picked kits.val b.val)[i.val].2 := by simpa [nats, hv, lv ▸ hv] using congrArg (·[i.val]?) a1
    have : v.val[i.val].val < o.val.length := by rw [e0, o1]; exact (List.getElem?_eq_some_iff.1 (picked_at (List.getElem_mem (lv ▸ hv))).1).1
    simp only [rebuild.put_verdicts_loop1.body, e, bind_tc_ok, uncurry_apply_pair, vix, vat _ i hi, vat _ i hv]
    refine spec_bind (words_bits _) fun w hw => spec_bind (image_spec z hm hz w (hw ▸ c _ (List.getElem_mem hi))) fun y hy => ?_
    step as ⟨o', ho⟩
    refine ⟨_, rfl, by simpa [ho] using o1, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simp; omega), List.foldl_append, ← o2, ho]
    simp [elsK, List.map_set, hy, hw, e0]
  · rintro it it' o e h
    simp only [rebuild.put_verdicts_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩
theorem verdicts_spec (W : Words64) (G : Programs) {sh} (H : Holds sh k) (s : Slice items.Source) (kits : Slice (Usize × Usize)) (cells : Slice Usize)
    (hs : ∀ x ∈ s.val, IsSource sh.group x) (lc : cells.val.length = kits.val.length) (hc : ∀ c ∈ cells.val, c.val < 128)
    (hk : ∀ x ∈ kits.val, ∃ y ∈ s.val[x.1.val]?, x.2.val < y.order.kits.val) :
    Runs (fun a y => elsK a.val.val = y ∧ a.val.val.length = kits.val.length) (rebuild.verdicts (sh, k) s kits cells)
      (verdictParts sh k s.val ((kits.val.map pairIn).zip (nats cells.val))) := by
  simp only [runs_iff, rebuild.verdicts, verdictParts, rebuild.verdicts_loop]
  refine .step (SeedEngine.Proof.small_spec _ H.keys.1.seeded.valid) fun e he => .step (SeedEngine.Proof.powers_spec e he) fun z hz =>
    .step (zeros_spec _ _ rfl _) fun v hv => .step (zeroize.Zeroizing.new_spec _ v) fun o ho => ?_
  refine .last (guarded _ _ _ (·.2) id (fun _ (y : zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K) × Res Unit) x =>
    elsK y.1.val.val = x ∧ y.1.val.val.length = kits.val.length) _ _ _ (by simp) (by simp [ho, hv, elsK, lc, SeedEngine.Proof.elK_zero]) ?_ ?_ ?_) ?_
  · rintro i it it' ⟨x, r⟩ y hi e rfl ⟨rfl, lx⟩
    have hi : i.val < s.val.length := by simpa using hi
    simp only [rebuild.verdicts_loop.body, e, bind_tc_ok, uncurry_apply_pair, core.result.Result.is_ok, if_true, sat s i hi,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, alloc.vec.Vec.deref_mut, List.getElem_zipIdx, zero_add]
    refine .last (put_verdicts_spec W G H i _ (hs _ (List.getElem_mem hi)) kits cells lc hc (fun u hu c => ?_) z he.1 hz x.val.slice lx)
      fun ⟨r, o⟩ y h => (spec_ok _).2 ⟨_, rfl, h⟩
    obtain ⟨y, y1, y2⟩ := hk u hu
    rw [c, List.getElem?_eq_getElem hi, Option.mem_def, Option.some.injEq] at y1
    exact y1 ▸ y2
  · rintro i it it' ⟨x, r⟩ y e rfl
    simp [rebuild.verdicts_loop.body, e, core.result.Result.is_ok]
  · rintro it it' ⟨x, r⟩ e
    simp [rebuild.verdicts_loop.body, e]
  · rintro _ (a | a) ⟨⟨x, r⟩, rfl, h⟩
    · obtain rfl := matches_err' h
      simp
    · obtain ⟨_, rfl, h⟩ := matches_ok' h
      simpa using h

end Refine.FrazilRobust.Proof.Parts

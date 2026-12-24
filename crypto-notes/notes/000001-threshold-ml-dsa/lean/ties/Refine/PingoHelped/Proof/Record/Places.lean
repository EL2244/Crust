import Refine.PingoHelped.Proof.Plans
import Refine.PingoHelped.Statement.Store
import Refine.PingoHelped.Proof.Own
/-! # Places, and the start of a coordinator -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)
open Refine.Pingo (run_bind run_need run_orElse run_done run_take run_pure run_map Reading branch_ok branch_err residual_err)

theorem Rc.sub_iff (a b : ℕ) : a &&& b = a ↔ ∀ i, a.testBit i → b.testBit i := by
  refine ⟨fun e i h => ?_, fun h => Nat.eq_of_testBit_eq fun i => ?_⟩
  · rw [← e, Nat.testBit_and, Bool.and_eq_true] at h; exact h.2
  · rw [Nat.testBit_and]; cases e : a.testBit i; exacts [rfl, h i e]
theorem Rc.bit_lt (a : U64) {i : ℕ} (h : a.val.testBit i) : i < 64 := by
  by_contra c
  rw [Nat.testBit_lt_two_pow ((show a.val < 2 ^ 64 from a.bv.isLt).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
  cases h
theorem Rc.andnot_zero (a b : U64) : a &&& ~~~b = 0#u64 ↔ ∀ i, a.val.testBit i → b.val.testBit i := by
  have bits : ∀ i, (a &&& ~~~b).val.testBit i = (a.val.testBit i && (decide (i < 64) && !b.val.testBit i)) := fun i => by
    show (a.bv &&& ~~~b.bv).getLsbD i = (a.bv.getLsbD i && (decide (i < 64) && !b.bv.getLsbD i))
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
  refine ⟨fun e i hi => ?_, fun e => UScalar.eq_of_val_eq (Nat.eq_of_testBit_eq fun i => ?_)⟩
  · have := bits i
    rw [e] at this
    simpa [hi, Rc.bit_lt a hi] using this
  · rw [bits]
    cases c : a.val.testBit i
    · simp
    · simp [e i c]
theorem Rc.all_bit (x : Plan) (i : ℕ) : x.all.testBit i ↔ i < x.row.N := by simp [Plan.all]
theorem Rc.rising_ext {a b : List ℕ} (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·)) (h : ∀ i, i ∈ a ↔ i ∈ b) : a = b :=
  List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => Nat.le_antisymm) (ha.imp Nat.le_of_lt) (hb.imp Nat.le_of_lt)
    ((List.perm_ext_iff_of_nodup (ha.imp Nat.ne_of_lt) (hb.imp Nat.ne_of_lt)).2 h)
theorem Rc.members_setOf {l : List ℕ} (h : l.Pairwise (· < ·)) (h64 : ∀ p ∈ l, p < 64) : members (setOf l) = l :=
  Rc.rising_ext (List.pairwise_lt_range.filter _) h fun i => by
    rw [members, List.mem_filter, List.mem_range, setOf_bit]; exact ⟨fun c => c.2, fun c => ⟨h64 i c, c⟩⟩

theorem rising_spec (l : Slice Usize) : key.rising l ⦃ r => Res (fun w (_ : Unit) => w.val = setOf (nats l.val)) r
    (if (nats l.val).Pairwise (· < ·) ∧ ∀ p ∈ nats l.val, p < 64 then .ok () else .error .Refused) ⦄ := by
  have lp : key.rising_loop ⟨0#usize, l.len⟩ l true 0#u64 ⦃ b w =>
      (b = true ↔ (nats l.val).Pairwise (· < ·) ∧ ∀ p ∈ nats l.val, p < 64) ∧ (b = true → w.val = setOf (nats l.val)) ⦄ := by
    unfold key.rising_loop
    refine index_loop _ (fun k (s : Bool × U64) => (s.1 = true ↔ (∀ i < k, (l.val[i]!).val < 64) ∧ ∀ i, i + 1 < k → (l.val[i]!).val < (l.val[i + 1]!).val) ∧
      (s.1 = true → s.2.val = setOf (nats (l.val.take k)))) _ _ _ _ (by simp) (by simp [setOf, nats]) ?_ ?_
    · rintro i it it' ⟨b, w⟩ hi e ⟨h1, h2⟩
      have hi : i.val < l.val.length := by simpa using hi
      dsimp only at h1 h2
      simp only [key.rising_loop.body, e, bind_tc_ok, lift, uncurry_apply_pair]
      step with Refine.Pingo.Sto.sget l i hi as ⟨x, hx⟩
      refine spec_bind (Pₘ := fun z : Span × Bool => z.1 = it' ∧ (z.2 = true ↔ x.val < 64 ∧ ∀ j, j + 1 = i.val → (l.val[j]!).val < x.val)) ?_ ?_
      · split
        · refine spec_bind (Pₘ := fun z : Bool => z = true ↔ ∀ j, j + 1 = i.val → (l.val[j]!).val < x.val) ?_
            fun z hz => (spec_ok _).2 ⟨rfl, by rw [hz]; exact ⟨fun c => ⟨by scalar_tac, c⟩, fun c => c.2⟩⟩
          split
          · exact (spec_ok _).2 ⟨fun _ j c => by scalar_tac, fun _ => rfl⟩
          · step as ⟨j, hj⟩
            step with Refine.Pingo.Sto.sget l j (by omega) as ⟨y, hy⟩
            step with Refine.Pingo.Sto.sget l i hi as ⟨z, hz⟩
            rw [hz, ← hx, decide_eq_true_eq, UScalar.lt_equiv, hy]
            exact ⟨fun c m e => by rwa [show m = j.val by omega], fun c => c _ (by scalar_tac)⟩
        · exact (spec_ok _).2 ⟨rfl, by simp; scalar_tac⟩
      rintro ⟨_, c⟩ ⟨rfl, hc⟩
      dsimp only at hc
      simp only [uncurry_apply_pair]
      step with Refine.Pingo.Sto.sget l i hi as ⟨x', hx'⟩
      step as ⟨m, hm⟩
      step with shl_one m (by omega) as ⟨y, hy⟩
      refine ⟨_, rfl, ?_, fun q => ?_⟩
      · rw [Bool.and_eq_true, h1, hc, Nat.forall_lt_succ_right, ← hx]
        refine ⟨fun ⟨⟨a1, a2⟩, a3, a4⟩ => ⟨⟨a1, a3⟩, fun j c => ?_⟩, fun ⟨⟨a1, a2⟩, a3⟩ => ⟨⟨a1, fun j c => a3 j (by omega)⟩, a2, fun j c => ?_⟩⟩
        · by_cases d : j + 1 = i.val
          · rw [d, ← hx]; exact a4 j d
          · exact a2 j (by omega)
        · have := a3 j (by omega); rwa [c, ← hx] at this
      · rw [Bool.and_eq_true] at q
        have := (hc.1 q.2).1
        rw [UScalar.val_or, h2 q.1, hy, hm, hx', ← hx, Nat.mod_eq_of_lt this, List.take_succ_eq_append_getElem hi, nats_append, setOf, setOf,
          List.foldl_append, hx, getElem!_pos l.val _ hi]
        rfl
    · rintro it it' ⟨b, w⟩ e ⟨h1, h2⟩
      simp only [key.rising_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      refine ⟨_, rfl, h1.trans ?_, by simpa using h2⟩
      have g (i : ℕ) (hi : i < l.val.length) : (l.val[i]!).val = (nats l.val)[i]'(by simpa [nats] using hi) := by
        rw [getElem!_pos l.val _ hi]; simp [nats]
      have ln : (nats l.val).length = l.val.length := by simp [nats]
      rw [and_comm, ← List.isChain_iff_pairwise, List.isChain_iff_getElem]
      refine and_congr ⟨fun c i hi => ?_, fun c i hi => ?_⟩ ⟨fun c p hp => ?_, fun c i hi => ?_⟩
      · rw [← g i (by omega), ← g (i + 1) (by omega)]; exact c i (by simp; omega)
      · have hi : i + 1 < l.val.length := by simpa using hi
        rw [g i (by omega), g (i + 1) hi]; exact c i (by omega)
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
        rw [← g i (by omega)]; exact c i (by simp; omega)
      · rw [g i (by simpa using hi)]; exact c _ (List.getElem_mem _)
  unfold key.rising
  step with lp as ⟨b, w, h1, h2⟩
  split
  · rename_i c; rw [if_pos (h1.1 c)]; exact (spec_ok _).2 (h2 c)
  · rename_i c; rw [if_neg (mt h1.2 c)]; exact (spec_ok _).2 rfl

theorem IsPlan.fields {p x} (h : IsPlan p x) : p.row.base.t.val = x.row.T ∧ p.row.base.n.val = x.row.N ∧ p.row.base.active.val = x.row.active ∧
    p.row.dealt = x.line.dealt ∧ p.row.stock = x.line.stock := ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2.2.1, h.1.2.2.2.2.2.1, h.1.2.2.1⟩

theorem placing : Placing := by
  intro hw g x set active hp hv
  obtain ⟨-, hall, hnamed, -, -, -, -, -, -, -, hcan, -⟩ := listed hw g.plan x hp hv
  have N := hv.small.row
  obtain ⟨nT, -, -, nd, -⟩ := hp.fields
  have no {c : Prop} (h : x.Admits (nats set.val) (nats active.val) → c) (n : ¬ c) : (ok (.Err .Refused) : Result (core.result.Result (alloc.vec.Vec Usize) Abort)) ⦃ r =>
      Res (fun v l => nats v.val = l) r (if x.Admits (nats set.val) (nats active.val) then .ok (placed (nats set.val) (nats active.val))
        else .error .Refused) ⦄ := by rw [if_neg (mt h n)]; exact (spec_ok _).2 rfl
  unfold key.Group.places rows.Plan.impl.row
  simp only [bind_tc_ok]
  step with rising_spec set as ⟨r, hr⟩
  split at hr <;> rename_i c1 <;> rcases r with s | e <;> first | exact hr.elim | skip
  swap
  · cases (show e = _ from hr); simp only [branch_err, bind_tc_ok, residual_err]
    exact no (fun a => ⟨a.2.1, fun p m => by have := a.2.2.2.1 p m; omega⟩) c1
  simp only [branch_ok, bind_tc_ok]
  step with rising_spec active as ⟨r, hr'⟩
  split at hr' <;> rename_i c2 <;> rcases r with a | e <;> first | exact hr'.elim | skip
  swap
  · cases (show e = _ from hr'); simp only [branch_err, bind_tc_ok, residual_err]
    exact no (fun a => ⟨a.2.2.2.2.1, fun p m => c1.2 p (a.2.2.2.2.2.1 m)⟩) c2
  have es : s.val = setOf (nats set.val) := hr
  have ea : a.val = setOf (nats active.val) := hr'
  simp only [branch_ok, bind_tc_ok]
  split
  · rename_i c; exact no (fun a => a.1) (by rw [← nd, c]; simp)
  rename_i c3
  have fit : key.fits g.plan a ⦃ b => (b = true ↔ if x.named then x.CanBeActive (setOf (nats active.val)) else nats active.val = []) ⦄ := by
    unfold key.fits
    rw [hnamed, bind_tc_ok]
    split
    · rw [hcan, ea]; simp
    · rw [spec_ok, decide_eq_true_eq, UScalar.eq_equiv, ea]
      refine ⟨fun z => List.eq_nil_iff_forall_not_mem.2 fun p m => ?_, fun z => by rw [z]; rfl⟩
      have := (setOf_bit _ p).2 m
      rw [z] at this; simp at this
  step with fit as ⟨b, hb⟩
  have ln : (nats set.val).length = set.val.length := by simp [nats]
  split
  · rename_i c; exact no (fun a => a.2.2.1) (by rw [ln, ← nT]; scalar_tac)
  rename_i c4
  have c4 : (nats set.val).length = x.row.T := by rw [ln, ← nT]; scalar_tac
  step with hall as ⟨w, ew⟩
  simp only [lift, bind_tc_ok, bne_iff_ne, ne_eq, Rc.andnot_zero, es, ea, ew, setOf_bit, Rc.all_bit]
  split
  · rename_i c; exact no (fun a => a.2.2.2.1) c
  rename_i c5
  split
  · rename_i c; exact no (fun a => a.2.2.2.2.2.1) c
  rename_i c6
  split
  swap
  · rename_i c; exact no (fun a => hb.2 a.2.2.2.2.2.2) c
  rename_i c7
  rw [if_pos ⟨by rw [← nd]; simpa using c3, c1.1, c4, not_not.1 c5, c2.1, not_not.1 c6, hb.1 c7⟩]
  step with alloc.slice.Slice.to_vec_spec core.clone.CloneUsize active (fun _ _ => rfl) as ⟨o, eo⟩
  have la : active.val.length ≤ 64 := by
    have := congrArg List.length (Rc.members_setOf c2.1 c2.2)
    rw [show (nats active.val).length = active.val.length by simp [nats]] at this
    exact this ▸ (List.length_filter_le ..).trans (by simp)
  have lp : key.Group.places_loop ⟨0#usize, set.len⟩ set a o ⦃ v => nats v.val = placed (nats set.val) (nats active.val) ⦄ := by
    unfold key.Group.places_loop
    refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => nats v.val = placed (nats (set.val.take k)) (nats active.val)) _ _ _ _ (by simp)
      (by rw [eo]; simp [placed, nats]; rfl) ?_ ?_
    · intro i it it' v hi e hv
      have hi : i.val < set.val.length := by simpa using hi
      have lv : v.val.length ≤ 64 + i.val := by
        have := congrArg List.length hv
        have f := List.length_filter_le (fun p => decide (p ∉ nats active.val)) (nats (set.val.take i.val))
        simp only [nats, placed, List.length_map, List.length_append, List.length_take] at this f
        omega
      simp only [key.Group.places_loop.body, e, bind_tc_ok, lift]
      step as ⟨p, ep⟩
      have mp : p.val ∈ nats set.val := ep ▸ List.mem_map_of_mem (List.getElem_mem _)
      have := c1.2 _ mp
      step as ⟨y, ey⟩
      have bit : y &&& 1#u64 = 0#u64 ↔ p.val ∉ nats active.val := by
        rw [← setOf_bit, ← ea, UScalar.eq_equiv, UScalar.val_and, ey]
        simp [Nat.testBit, Nat.and_one_is_mod, Nat.one_and_eq_mod_two]
      rw [List.take_succ_eq_append_getElem hi, nats_append, placed, List.filter_append, ← List.append_assoc, ← placed, ← hv, ← ep]
      split
      · rename_i c
        step as ⟨q, eq⟩
        have big := @usize_big
        step as ⟨v1, e1⟩
        exact ⟨_, rfl, by
          rw [e1, nats_append, eq, ← ep]
          exact congrArg _ (List.filter_eq_self.2 fun u m => by rw [List.mem_singleton.1 m]; exact decide_eq_true (bit.1 c)).symm⟩
      · rename_i c
        exact (spec_ok _).2 ⟨_, rfl, by have := mt bit.2 c; simp [nats] at this ⊢; exact this⟩
    · intro it it' v e hv
      simp only [key.Group.places_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by simpa using hv⟩
  step with lp as ⟨v, ev⟩
  exact ev

/-- The parties by place, as a map, with the lists of K. -/
theorem placed_map {Γ : Family} {x : Plan} (hv : x.Valid) (hr : x.row = Γ.row) {σ α : List ℕ} (h : x.Admits σ α) :
    ∃ S : Place Γ ↪ Party Γ, ofFn (S · |>.val) = placed σ α ∧ ∀ K : Signer Γ, K.S = S → K.named = x.named → K.signers = σ ∧ K.active = α := by
  obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := h
  have N := hv.small.row
  rw [hr] at h2 h3 N
  have mem (i : ℕ) : i ∈ placed σ α ↔ i ∈ σ := by
    simp only [placed, List.mem_append, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun c => c.elim (h5 ·) (·.1), fun c => (Classical.em (i ∈ α)).imp id (⟨c, ·⟩)⟩
  have nd : (placed σ α).Nodup := List.nodup_append.2 ⟨h4.imp Nat.ne_of_lt, (h1.imp Nat.ne_of_lt).filter _,
    fun a m b n e => by subst e; simp [m] at n⟩
  have ln : (placed σ α).length = Γ.row.T := h2 ▸ ((List.perm_ext_iff_of_nodup nd (h1.imp Nat.ne_of_lt)).2 mem).length_eq
  let S : Place Γ ↪ Party Γ := ⟨fun p => ⟨(placed σ α)[p.val]'(by rw [ln]; exact p.2), h3 _ ((mem _).1 (List.getElem_mem _))⟩,
    fun p q e => Fin.ext ((List.Nodup.getElem_inj_iff nd).1 (congrArg Fin.val e))⟩
  have eS : ofFn (S · |>.val) = placed σ α := List.ext_getElem (by simp [ln]) fun i _ _ => by rw [List.getElem_ofFn]; rfl
  refine ⟨S, eS, fun K e n => ?_⟩
  have eK : ofFn K.party = placed σ α := by rw [← eS, ← e]; rfl
  refine ⟨Rc.rising_ext (List.pairwise_lt_range.filter _) h1 fun i => ?_, ?_⟩
  · rw [mem_signers, ← mem, ← eK, List.mem_ofFn]
  · rw [Signer.active, n, eK]
    split at h6 <;> rename_i c
    · have := h6.2.1
      rw [size, Rc.members_setOf h4 fun p m => by have := h3 p (h5 m); omega, hr] at this
      rw [if_pos c, placed, ← this, List.take_left]
    · rw [if_neg c, h6]

/-- The group of K, for a key on a row of Table 1 of specs/glaze-helped.md. -/
theorem IsRecord.isGroup {Γ : Family} {g x y} (h : IsRecord g x y) (ho : x.line ∈ online) (hr : x.row = Γ.row) (hπ : Counts Γ.places) (K : Signer Γ)
    (e : K.named = x.named ∧ (K.online ↔ x.forms = 0) ∧ (K.free ↔ x.IsOpen) ∧ K.approvers = x.approvers ∧ K.kid = bytes g.kid.val ∧
      K.tr = bytes g.public.tr.val) : IsGroup g K := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := e
  obtain ⟨⟨-, k, -⟩, p1, p2, -, -, p5⟩ := h.plan.1
  refine ⟨⟨⟨hr ▸ h.row.1, hr ▸ (online_row ho).1⟩, h.row.2.1.symm, hπ⟩, ⟨?_, by rw [e2, p5], by rw [e3, Plan.IsOpen, hr, p2], by rw [e4, p1]⟩,
    by rw [e1]; exact h.row.2.2, e5.symm, e6.symm⟩
  rw [e1, Plan.named, decide_eq_true_eq, p5, ← k]
  cases g.plan.row.kind <;> simp

theorem Plan.Valid.online {x : Plan} (h : x.Valid) (f : x.forms = 0) (d : x.line.dealt = false) : x.Online := by
  rcases h with h | h | h
  · exact h
  · have := h.2.1; omega
  · have : ∀ l ∈ dealtLines, l.dealt = true := by decide
    rw [this _ h.1] at d; cases d

theorem opens : Opens := by
  intro hw Γ g x y set active ℓ hπ h hr
  have m64 := hw.max
  have most : pingo.params.MOST_ATTEMPTS = ok 65536#usize := Refine.Pingo.Sto.ok_of (by
    unfold pingo.params.MOST_ATTEMPTS
    have w : System.Platform.numBits = 64 := hw
    step as ⟨m, hm, _⟩
    rw [hm, Usize.size, Usize.numBits, UScalarTy.numBits, w]; rfl)
  have pf := h.plan.1.2.2.2.2.2
  unfold coordinator.Coordinator.new pingo.engine.Layout.count rows.Plan.impl.forms
  simp only [most, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ ℓ.blocks.val < 2 ^ 16 ∧ ℓ.attempts.val < 2 ^ 16) (by split <;> simp <;> scalar_tac) fun b hb => ?_
  split
  swap
  · rename_i c; exact (spec_ok _).2 (by rw [if_neg fun a => c (hb.2 ⟨a.2.2.1, a.2.2.2.1⟩)])
  rename_i c
  obtain ⟨l1, l2⟩ := hb.1 c
  split
  · exact (spec_ok _).2 (by rw [if_neg fun a => by have := a.1.2.1; scalar_tac])
  rename_i c1
  have : ℓ.blocks.val * ℓ.attempts.val < 2 ^ 32 := by nlinarith
  step as ⟨n, hn⟩
  split
  · exact (spec_ok _).2 (by rw [if_neg fun a => by have := a.2.2.2.2.1; scalar_tac])
  step as ⟨n', hn'⟩
  split
  · exact (spec_ok _).2 (by rw [if_neg fun a => by have := a.2.2.2.2.2; scalar_tac])
  step with placing hw g.val x set active h.plan.1 h.plan.2 as ⟨r, hp⟩
  split at hp <;> rename_i c4 <;> rcases r with v | e <;> first | exact hp.elim | skip
  swap
  · cases (show e = _ from hp); simp only [branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 (by rw [if_neg fun a => c4 a.2.1])
  have on := h.plan.2.online (by scalar_tac) c4.1
  have N := h.plan.2.small.row
  have l3 : set.val.length = x.row.T := by simpa [nats] using c4.2.2.1
  have l4 : active.val.length ≤ x.row.T := by
    have := (List.Nodup.subperm (c4.2.2.2.2.1.imp Nat.ne_of_lt) c4.2.2.2.2.2.1).length_le
    simpa [nats, l3] using this
  simp only [branch_ok, bind_tc_ok]
  step with own_request_spec hw set active ℓ (by simp; omega) (by simp; omega) as ⟨q, eq⟩
  simp only [vec_clone, bind_tc_ok, spec_ok]
  rw [if_pos ⟨on, c4, l1, l2, by scalar_tac, by scalar_tac⟩]
  obtain ⟨S, eS, hS⟩ := placed_map h.plan.2 (hr on) c4
  let K : Signer Γ := ⟨⟨S, ⟨0, by rw [← hr on]; omega⟩, bytes g.val.kid.val, bytes g.val.public.tr.val, fun _ => [], fun _ => [], fun _ => none,
    ℓ.blocks.val, ℓ.attempts.val⟩, x.named, true, decide x.IsOpen, x.approvers, fun _ => []⟩
  obtain ⟨s1, s2⟩ := hS K rfl rfl
  have rq : bytes q.val = K.request ℓ.blocks.val ℓ.attempts.val := by rw [eq, Signer.request, s1, s2]
  have z : bytes (Array.repeat 64#usize 0#u8).val = List.replicate 64 0 := by decide
  exact ⟨_, _, K, rfl, rfl, eS, rfl, rfl, rq, ⟨h.isGroup on.1 (hr on) hπ K ⟨rfl, iff_of_true rfl on.2.1, by simp [K], rfl, rfl, rfl⟩, hp.trans eS.symm, rq⟩,
    ⟨rfl, rfl, l1, l2, by scalar_tac, by scalar_tac⟩, ⟨z, z, z⟩, ⟨z, rfl, by simp⟩, .none⟩

end Refine.PingoHelped

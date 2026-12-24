import Refine.OutsideTables.Proof.Signer.Calls
/-! # The calls of a signer -/
noncomputable section
namespace Refine.OutsideTables.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open outside_tables.list (Lasting Attempt Step)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (signed residues chunk Chosen Try must drawn Sized)
open outside_tables.order (Order)
open outside_tables.signer (Signer Approval Held)
open Refine.Frazil (alter)
open ControlFlow
variable {G : Signer} {m : Memory}

theorem admitted_ok {x b r} (h : admitted x b = .ok r) : FitRecord r ∧ r.profile = x.profile ∧ x.profile.m.val ≤ x.me.val := by
  unfold admitted at h
  split at h
  · cases h
  generalize e : claimed _ _ _ = c at h
  rcases c with _ | r'
  · cases h
  rw [Except.bind] at h
  split_ifs at h with c
  cases h
  unfold claimed at e
  split_ifs at e with q
  cases e
  exact ⟨q.choose_spec.1, q.choose_spec.2.1, by omega⟩
theorem fit_new (p) : FitMemory p {} := by constructor <;> simp
theorem counted (v : alloc.vec.Vec Held) (b k : Usize) (hb : b.val < v.val.length) (hk : k.val < 3) (n : Usize) (out : Array Usize 4#usize)
    (small : (nats out.val)[k.val]! + n.val < 2 ^ 32) : Signer.held_loop0_loop0_loop0 ⟨0#usize, n⟩ v out b k ⦃ r =>
      nats r.val = (nats out.val).set k.val ((nats out.val)[k.val]! + ((List.range n.val).filter (Free v.val[b.val] k.val)).length) ⦄ := by
  have lo : (nats out.val).length = 4 := (nats_length _).trans out.property
  unfold Signer.held_loop0_loop0_loop0
  refine index_loop _ (fun j (r : Array Usize 4#usize) =>
    nats r.val = (nats out.val).set k.val ((nats out.val)[k.val]! + ((List.range j).filter (Free v.val[b.val] k.val)).length)) _ _ _ _ (by simp)
    (by simp [getElem!_pos (nats out.val) k.val (by omega)]) ?_ ?_
  · intro i it it' r hi e q
    have le : ((List.range i.val).filter (Free v.val[b.val] k.val)).length ≤ i.val := (List.length_filter_le ..).trans (by simp)
    simp only [Signer.held_loop0_loop0_loop0.body, e, bind_tc_ok, lift]
    step as ⟨h, eh⟩
    refine spec_bind (free_spec ..) fun c hc => ?_
    rw [show (UScalar.cast .U8 k).val = k.val by scalar_tac, eh] at hc
    step as ⟨x, hx⟩
    have ex : x.val = (nats out.val)[k.val]! + ((List.range i.val).filter (Free v.val[b.val] k.val)).length := by
      rw [hx, nats_at q, List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
    have one : (UScalar.cast_fromBool .Usize c).val = if c then 1 else 0 := by cases c <;> simp
    refine spec_bind (add_ok _ _ (by rw [one]; split <;> omega)) fun y hy => ?_
    step as ⟨a, ha⟩
    refine ⟨_, rfl, ?_⟩
    rw [ha, show nats (r.set k y).val = (nats r.val).set k.val y.val by simp [nats, List.map_set], q, List.set_set, hy, ex, one, List.range_succ,
      List.filter_append, List.length_append, Nat.add_assoc]
    cases c <;> simp_all
  · intro it it' r e q
    simp only [Signer.held_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, q⟩
/-- The free items of each kind in these batches. -/
def frees (l : List Held) (kind : ℕ) : ℕ := (l.map fun h => ((List.range (count h.order kind)).filter (Free h kind)).length).sum
theorem held_spec (h : Is G m) : Signer.held G ⦃ r => nats r.val = (List.range 3).map (frees m.stock) ++ [m.lists.length] ⦄ := by
  obtain ⟨-, h', f⟩ := h
  have st := h'.stock
  have cap := f.caps.1
  unfold Signer.held Signer.held_loop0
  refine index_loop _ (fun b (r : Array Usize 4#usize) => nats r.val = (List.range 3).map (frees (m.stock.take b)) ++ [m.lists.length] ∧
    ∀ k < 3, frees (m.stock.take b) k ≤ 512 * b) _ _ _ _ (by simp) ⟨by simp [nats, frees, List.range_succ, h'.lists.length_eq], by simp [frees]⟩ ?_ ?_
  · intro b it it' r hb e ⟨q, le⟩
    have hb : b.val < G.stock.val.length := by simpa using hb
    have fit := (f.stock.2 G.stock.val[b.val] (by rw [← st]; exact List.getElem_mem hb)).order
    have next k : frees (m.stock.take (b.val + 1)) k = frees (m.stock.take b.val) k +
        ((List.range (count G.stock.val[b.val].order k)).filter (Free G.stock.val[b.val] k)).length := by
      rw [frees, ← st, sum_take_succ _ _ hb]; rfl
    have most k (hk : k < 3) : count G.stock.val[b.val].order k ≤ 512 := by
      obtain ⟨a, c, d, -⟩ := fit
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      all_goals omega
    simp only [Signer.held_loop0.body, e, bind_tc_ok, Signer.held_loop0_loop0]
    refine spec_bind (index_loop _ (fun k (r : Array Usize 4#usize) => nats r.val = (List.range 3).map (fun j =>
      frees (m.stock.take (if j < k then b.val + 1 else b.val)) j) ++ [m.lists.length])
      (fun r => nats r.val = (List.range 3).map (frees (m.stock.take (b.val + 1))) ++ [m.lists.length]) _ _ _ (by simp) (by simpa using q) ?_ ?_)
      fun r' q' => (spec_ok _).2 ⟨_, rfl, q', fun k hk => ?_⟩
    · intro k it it' r hk e q
      have hk : k.val < 3 := hk
      simp only [Signer.held_loop0_loop0.body, e, bind_tc_ok]
      step as ⟨y, ey⟩
      have at' : (nats r.val)[k.val]! = frees (m.stock.take b.val) k.val := by rw [q]; simp [hk, List.getElem?_append_left]
      have := le _ hk
      have := most _ hk
      refine spec_bind (three _ k hk) fun n hn => ?_
      replace hn : n.val = count G.stock.val[b.val].order k.val := ey ▸ hn
      refine spec_bind (counted _ b k hb hk n r (by rw [← st] at cap; omega)) fun r' q' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [q', at', hn, ← next, q]
      obtain c | c | c : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
      all_goals simp [c, List.range_succ]
    · intro it it' r e q
      simp only [Signer.held_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [List.range_succ] using q⟩
    · have := le k hk
      have := ((List.length_filter_le (fun i => decide (Free G.stock.val[b.val] k i)) _).trans (List.length_range ..).le).trans (most k hk)
      rw [next]; omega
  · intro it it' r e ⟨q, _⟩
    simp only [Signer.held_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [← st])] at q⟩
theorem vec_eq (a b : alloc.vec.Vec Usize) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize a b = ok (decide (a.val = b.val)) := by
  have all : ∀ u v : List Usize, u.length = v.length →
      List.allM (fun x : Usize × Usize => core.cmp.PartialEqUsize.eq x.1 x.2) (u.zip v) = ok (decide (u = v)) := by
    intro u
    induction u with
    | nil => intro v h; cases v <;> simp_all [pure]
    | cons x u ih =>
      intro v h
      cases v with
      | nil => simp at h
      | cons y v => by_cases c : x = y <;> simp [c, ih v (by simpa using h), pure]
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  split
  · exact all _ _ ‹_›
  · rw [decide_eq_false fun e => by simp_all]
theorem withdraw_from_spec (W : Words64) (h : Is G m) (S : U64) : Signer.withdraw_from G S ⦃ (Then G ·
    (Memory.sweep { m with lists := m.lists.filter fun o => numbers G.s.record.profile o.S ≠ numbers G.s.record.profile S.val })) ⦄ := by
  have f := fit_lists h.2.2 (List.filter_sublist (p := fun o => numbers G.s.record.profile o.S ≠ numbers G.s.record.profile S.val))
  unfold Signer.withdraw_from
  refine spec_bind (numbers_spec W h.1.record.row S) fun N hN => spec_bind (sift_loop h.2.1 h.2.2
    (fun o => numbers G.s.record.profile o.S ≠ numbers G.s.record.profile S.val)
    (alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize ·.signers N) fun l o a _ => ?_) fun ⟨_, _, _, _, _, _⟩ ⟨q, h'⟩ =>
    spec_mono (sweep_spec h' (q ▸ f)) fun _ n => then_of h ⟨n.1.trans q, n.2⟩ (fit_sweep f)
  rw [vec_eq, spec_ok, Bool.eq_iff_iff, ← a.view.1, ← hN]
  simp only [ne_eq, decide_not, Bool.not_not, decide_eq_true_eq]
  exact ⟨congrArg nats, fun e => List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) e⟩
theorem salt_eq (a b : alloc.vec.Vec U8) : alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) := by
  rw [show alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 a b = core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a.deref b.deref by
    simp [alloc.vec.partial_eq.PartialEqVec.eq, core.slice.cmp.PartialEqSlice.eq, UScalar.eq_equiv], slice_eq]
  simp

end Refine.OutsideTables.Proof.Sign
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Sign
open outside_tables.signer (Signer Approval)

theorem signerStarts_holds [outside_tables.Ext] : SignerStarts := fun _ A => by
  refine ⟨fun r S ctx msg => ?_, fun x b hx => ?_⟩
  · unfold Approval.new frazil.key.Group.impl.tr
    rw [bind_tc_ok]
    refine spec_bind (Mldsa.mu_spec ..) fun o ⟨a, c⟩ => ?_
    cases o with
    | none => exact try_none rfl ((spec_ok _).2 ⟨a, nofun⟩)
    | some μ => exact try_some ((spec_ok _).2 ⟨a, fun _ e => by cases e; exact ⟨rfl, rfl, by rw [c μ rfl, muOf, bytes_length]; rfl⟩⟩)
  · unfold Signer.new
    refine spec_bind ((recorded_holds A.words).2.2.1 x b hx) fun r hr => ?_
    generalize e : admitted x _ = y at hr
    rcases y with _ | g <;> rcases r with r | _ <;> try exact hr.elim
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on]; exact (spec_ok _).2 hr
    obtain rfl : r = g := hr
    obtain ⟨f, p, me⟩ := admitted_ok e
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine spec_bind ((((stored_holds A.words).2.2.1 x).2.2.2.2 hx).2 _) fun l hl => spec_bind (Frazil.Proof.offsets_spec A _ f.group.1) fun t ht =>
      (spec_ok _).2 ⟨⟨⟨f, ht, ?_, p ▸ me, p ▸ hx.me⟩, ⟨⟨rfl, rfl⟩, rfl, rfl, .nil⟩, fit_new _⟩, rfl, rfl, hl⟩
    simpa [keyList, layerOf, p, hx.keys] using congrArg List.length hl
theorem signerTakes_holds [outside_tables.Ext] : SignerTakes := fun _ A G m b h => by
  refine ⟨fun fresh => ?_, join_spec A.words h b, take_step A.words h b⟩
  intro x
  simp only [Signer.impl.salt, lift, bind_tc_ok, ct.open, Sign.salt_eq, vec_clone]
  refine spec_bind (digest_spec _ _ (by constructor <;> decide +kernel)) fun d hd => spec_bind (to_vec_spec _) fun v hv => ?_
  rw [Array.val_to_slice] at hv
  have e : bytes v.val = x := by rw [hv, hd]; simp [x, joined, Rust.parts, ← low_byte]
  have same : v.val = G.drawn.val ↔ x = m.newest := by rw [← e, ← h.2.1.salt.2, bytes_injective.eq_iff]
  simp only [same, decide_eq_true_eq]
  split <;> rename_i c
  · exact (spec_ok _).2 ⟨rfl, rfl⟩
  · exact (spec_ok _).2 ⟨⟨v, rfl, e⟩, then_of h ⟨rfl, ⟨by simp [← e, hv], e⟩, h.2.1.live, h.2.1.stock, h.2.1.lists⟩
      ⟨h.2.2.caps, h.2.2.stock, h.2.2.lists, h.2.2.items⟩⟩
theorem signs_holds [outside_tables.Ext] : Signs := fun _ A _ _ a b _ h e => sign_spec A h a b e
theorem signerEnds_holds : SignerEnds := fun W G m h => by
  have f := fit_lists h.2.2 (List.nil_sublist _)
  refine ⟨rfl, (spec_ok _).2 (then_of h ⟨rfl, ⟨rfl, h.2.1.salt.2⟩, rfl, h.2.1.stock, h.2.1.lists⟩ (fit_drop h.2.2 _)),
    spec_mono (withdraw_spec h.2.1 h.2.2) fun _ n => then_of h n f, ?_, withdraw_from_spec W h, held_spec h⟩
  simp only [Signer.discard, alloc.vec.Vec.clear, bind_tc_ok]
  exact spec_bind (withdraw_spec h.2.1 h.2.2) fun _ n => (spec_ok _).2 (then_of h ⟨n.1, n.2.salt, n.2.live, rfl, n.2.lists⟩
    (fit_of h.2.2 (List.nil_sublist _) (List.nil_sublist _) nofun))

end Refine.OutsideTables.Proof

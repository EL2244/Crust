import Rust.NunatakStatelessKeygen.Funs.Keygen
import Refine.StatelessKeygen.Proof.EngineCheckFit
import Refine.StatelessKeygen.Proof.Constants
import Refine.StatelessKeygen.Proof.WriteBase
import Refine.StatelessKeygen.Proof.SeedsMake
import Refine.StatelessKeygen.Proof.KeyHash
import Refine.StatelessKeygen.Proof.KeyRho
/-! # MACs on proofs and ends, and final signatures -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP ControlFlow
open Refine.Stateless (Brief Words64 str8 ascii Gives)
open Check

theorem Check.given {α β : Type} {m : Result α} {a : α} {k : α → Result β} {P : β → Prop} (h : m = ok a) (hk : k a ⦃ P ⦄) :
    (m >>= k) ⦃ P ⦄ := by rwa [h, bind_tc_ok]

@[step] theorem proof_bytes_spec (p : engine.Proof) (hp : GoodProof p) :
    keygen.proof_bytes p ⦃ r => bytes r.val = (toProof p).bytes ∧ r.val.length ≤ 2449 ⦄ := by
  have big := usize_big
  exact spec_mono (proof_put_spec p (alloc.vec.Vec.new U8) hp (show 0 + 2449 ≤ Usize.max by omega)) fun r h => by simpa using h
@[step] theorem goes_on_spec (r : keygen.wire.Reply) : keygen.goes_on r ⦃ b => b = true ↔ (toReply r).GoesOn ⦄ := by
  cases r <;> simp [keygen.goes_on, toReply, Reply.GoesOn]
@[step] theorem replies_fit_spec (r : Slice (alloc.vec.Vec U32)) :
    keygen.replies_fit r ⦃ b => b = true ↔ RepliesFit (vectors r.val) ⦄ := by
  have big := usize_big
  have c : params.COMMIT_LEN.val = 1536 := by unfold params.COMMIT_LEN; rfl
  unfold keygen.replies_fit
  refine Check.choose (fun l => ?_) fun l => (spec_ok _).2 (iff_of_false nofun fun h => l ?_)
  swap
  · have := congrArg List.length h
    simp [vectors] at this; scalar_tac
  have l : r.val.length = 4 := by scalar_tac
  have e : RepliesFit (vectors r.val) ↔ (r.val[0]).val.length = 5635 ∧ (r.val[1]).val.length = 5635 ∧
      (r.val[2]).val.length = 5655 ∧ (r.val[3]).val.length = 1536 := by
    conv_lhs => rw [Stateless.four_list r.val l]
    simp [RepliesFit, vectors]
  rw [e, values_eq, rho_values_eq]
  step as ⟨v0, e0⟩
  refine Check.choose (fun c0 => ?_) fun c0 => (spec_ok _).2 (iff_of_false nofun fun h => c0 (by subst e0; scalar_tac))
  step as ⟨v1, e1⟩
  refine Check.choose (fun c1 => ?_) fun c1 => (spec_ok _).2 (iff_of_false nofun fun h => c1 (by subst e1; scalar_tac))
  step as ⟨v2, e2⟩
  step as ⟨n, en⟩
  refine Check.choose (fun c2 => ?_) fun c2 => (spec_ok _).2 (iff_of_false nofun fun h => c2 (by subst e2; scalar_tac))
  step as ⟨v3, e3⟩
  subst e0 e1 e2 e3
  simp only [decide_eq_true_eq]
  constructor <;> intro h <;> scalar_tac
theorem toProof_inj {a b : engine.Proof} (ha : GoodProof a) (hb : GoodProof b) : toProof a = toProof b ↔ a = b := by
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  obtain ⟨n, r⟩ := a; obtain ⟨m, s⟩ := b
  simp only [toProof, Proof.mk.injEq] at e
  have l : r.val.length = s.val.length := by simpa using congrArg List.length e.2
  rw [engine.Proof.mk.injEq]
  refine ⟨(elem_inj ha.1 hb.1).1 e.1, vec_ext.2 (List.ext_getElem l fun i h1 h2 => ?_)⟩
  have := congrArg (·[i]?) e.2
  simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.map_some,
    Option.some.injEq] at this
  exact (elem_inj (ha.2.2 _ (List.getElem_mem h1)) (hb.2.2 _ (List.getElem_mem h2))).1 this
@[step] theorem in_place_spec (proofs : Slice (Usize × engine.Proof × Std.Array U8 32#usize × Option (alloc.vec.Vec U8)))
    (pv : Slice Usize) (me : Usize) (own : engine.Proof) (hl : proofs.val.length = pv.val.length)
    (hg : ∀ x ∈ proofs.val, GoodProof x.2.1) (ho : GoodProof own) :
    keygen.in_place proofs pv me own ⦃ r => r = true ↔ (proofs.val.map toShown).map (·.1) = nats pv.val ∧
      ∀ x ∈ proofs.val.map toShown, x.1 = me.val → x.2.1 = toProof own ⦄ := by
  unfold keygen.in_place keygen.in_place_loop
  refine spec_mono (all_loop _ (fun k => ∀ h : k < proofs.val.length, proofs.val[k].1 = pv.val[k] ∧
    (proofs.val[k].1 = me → proofs.val[k].2.1 = own)) _ _ _ (by simp) ?_ ?_) fun r h => ?_
  · intro k it it' x _ hk e
    have hk : k.val < proofs.val.length := by simpa using hk
    have a := slice_at proofs k hk
    have b := slice_at pv k (hl ▸ hk)
    simp only [hk, forall_true_left]
    generalize proofs.val[k.val] = y at a ⊢
    generalize pv.val[k.val]'_ = z at b ⊢
    obtain ⟨h, p, t, s⟩ := y
    simp only [keygen.in_place_loop.body, e, bind_tc_ok, shared_ne]
    refine given a (given a (given b ?_))
    show (if (h != z) = true then ok (cont (it', false)) else if h = me then if decide (p ≠ own) = true then
      ok (cont (it', false)) else ok (cont (it', x)) else ok (cont (it', x))) ⦃ r => ∃ x', r = cont (it', x') ∧
        (x' = true ↔ x = true ∧ h = z ∧ (h = me → p = own)) ⦄
    split_ifs <;> exact (spec_ok _).2 ⟨_, rfl, by simp_all [UScalar.eq_equiv]⟩
  · intro it it' x e
    simp [keygen.in_place_loop.body, e]
  · rw [h]
    simp only [true_and, Slice.len_val, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine ⟨fun all => ⟨List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_, fun y hy c => ?_⟩, fun ⟨h1, h2⟩ j _ hj _ => ⟨?_, fun c => ?_⟩⟩
    · have h1 : i < proofs.val.length := by simpa using h1
      simp [toShown, nats, (all i (by simp) h1 h1).1]
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      exact congrArg toProof ((all j (by simp) hj hj).2 (UScalar.eq_of_val_eq c))
    · have hj : j < proofs.val.length := hj
      have := congrArg (·[j]?) h1
      simp only [nats, List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (hl ▸ hj), Option.map_some,
        Option.some.injEq] at this
      exact UScalar.eq_of_val_eq this
    · exact (toProof_inj (hg _ (List.getElem_mem _)) ho).1 (h2 _ (List.getElem_mem _) (congrArg (·.val) c))
@[step] theorem wipe_pair_spec (pair) : keygen.wipe_pair pair ⦃ _ => True ⦄ := Nunatak.array_zeroize_spec _ pair
theorem keys_at (a : Std.Array (Option (Std.Array U8 32#usize)) 4#usize) {i : ℕ} {x} (h : a.val[i]? = some x) :
    toKeys a i = x.map (bytes ·.val) := by simp [toKeys, h]

section
variable [Outside] {C : Calls} (law : Laws C)
include law
/-- The MAC on the bytes x. With x the bytes of a proof it is proofMac. -/
theorem proof_tag_spec (key ctx) (i j : Usize) (x : Slice U8) (hi : i.val < 4) (hj : j.val < 4) (hx : x.val.length < 2 ^ 30) :
    keygen.proof_tag key ctx i j x ⦃ r => ∀ p : Proof, bytes x.val = p.bytes →
      bytes r.val = C.proofMac (bytes key.val) (bytes ctx.val) i.val j.val p ⦄ := by
  have big := usize_big
  unfold keygen.proof_tag
  step as ⟨s, es⟩
  step as ⟨c0, e0⟩
  step as ⟨s1, es1⟩
  step with code_fixed_spec c0 s1 (by rw [e0, es1]; simp; omega) as ⟨c1, e1, l1⟩
  rw [e0, es1] at e1 l1
  simp only [List.length_nil, to_slice_val, Std.Array.length, Nat.zero_add] at l1
  have l1 : c1.bytes.val.length = 64 := by rw [l1]; simp
  step as ⟨a, ea⟩
  step as ⟨c2, e2, l2⟩
  step as ⟨b, eb⟩
  step as ⟨c3, e3, l3⟩
  step as ⟨c4, e4, l4⟩
  refine spec_mono (mac_spec law key s c4.bytes.deref (by rw [es]; simp) (by simp; omega)) fun r h p ep => ?_
  rw [h "proof" (by rw [es]; rfl), deref_val, e4, e3, e2, e1, ea, eb, ep, n4_cast, n4_cast]
  simp [Calls.proofMac]
theorem ends_tag_spec (key ctx dp) (i j : Usize) (v : Slice U32) (hi : i.val < 4) (hj : j.val < 4) (hv : Low v.val)
    (hl : v.val.length ≤ 2 ^ 14) : keygen.ends_tag key ctx dp i j v ⦃ r =>
      bytes r.val = C.endsMac (bytes key.val) (bytes ctx.val) (bytes dp.val) i.val j.val (vals v.val) ⦄ := by
  have big := usize_big
  unfold keygen.ends_tag
  step as ⟨c0, e0⟩
  step as ⟨s0, es0⟩
  step with code_fixed_spec c0 s0 (by rw [e0, es0]; simp; omega) as ⟨c1, e1, l1⟩
  have l1 : c1.bytes.val.length = 64 := by rw [l1, e0, es0]; simp
  step as ⟨s1, es1⟩
  step with code_fixed_spec c1 s1 (by rw [l1, es1]; simp; omega) as ⟨c2, e2, l2⟩
  have l2 : c2.bytes.val.length = 128 := by rw [l2, l1, es1]; simp
  step as ⟨a, ea⟩
  step as ⟨c3, e3, l3⟩
  step as ⟨b, eb⟩
  step as ⟨c4, e4, l4⟩
  step as ⟨s, es⟩
  step with values_digest_spec law v hv hl as ⟨d, ed⟩
  step as ⟨s3, es3⟩
  step with code_fixed_spec c4 s3 (by rw [es3]; simp; omega) as ⟨c5, e5, l5⟩
  refine spec_mono (mac_spec law key s c5.bytes.deref (by rw [es]; simp) (by rw [deref_val, l5, es3]; simp; omega))
    fun r h => ?_
  rw [h "ends" (by rw [es]; rfl), deref_val, e5, e4, e3, e2, e1, ea, eb, e0, es0, es1, es3, n4_cast, n4_cast]
  simp [Calls.endsMac, ed]
end

section
variable [Outside] {E : Setting} (law : Laws E.toCalls)
include law
theorem unproved_spec (ids purpose) (me : Usize) (run : keygen.Run)
    (x : Usize × engine.Proof × Std.Array U8 32#usize × Option (alloc.vec.Vec U8))
    (hi : owned ids.val = E.ids) (hπ : bytes purpose.val = E.π) (hme : me.val < 4) (hx : x.1.val < 4) (hg : GoodProof x.2.1) :
    keygen.unproved ids purpose me run x ⦃ r => let y := toShown x
      r = true ↔ y.1 ≠ me.val ∧ (¬ ∃ key ∈ toKeys run.pair y.1, E.proofMac key (bytes run.ctx.val) y.1 me.val y.2.1 = y.2.2.1) ∧
        ¬ ∃ s ∈ y.2.2.2, E.Signed y.1 "proof" (bytes run.ctx.val ++ str8 y.2.1.bytes) s ⦄ := by
  have big := usize_big
  obtain ⟨h, p, t, o⟩ := x
  unfold keygen.unproved
  dsimp only [toShown] at hx hg ⊢
  step as ⟨b, eb, lb⟩
  step with read_array run.pair h hx as ⟨k, _, _, ek⟩
  refine spec_bind (Pₘ := fun c => c = true ↔ ∃ key ∈ toKeys run.pair h.val,
    E.proofMac key (bytes run.ctx.val) h.val me.val (toProof p) = bytes t.val) ?_ fun tag etag => ?_
  · rw [keys_at _ ek]
    rcases k with _ | key
    · exact (spec_ok _).2 (by simp)
    · dsimp only
      step with proof_tag_spec law key run.ctx h me b.deref hx hme (by simp; omega) as ⟨a, ea⟩
      step as ⟨s1, e1⟩
      step as ⟨s2, e2⟩
      step as ⟨r, er⟩
      rw [er, e1, e2, to_slice_val, to_slice_val, ea _ (by rw [deref_val, eb])]; simp
  step as ⟨c0, e0⟩
  step as ⟨s0, es0⟩
  step with code_fixed_spec c0 s0 (by rw [e0, es0]; simp; omega) as ⟨c1, e1, l1⟩
  have l1 : c1.bytes.val.length = 64 := by rw [l1, e0, es0]; simp
  step with code_string_spec c1 b.deref (by simp; omega) as ⟨c2, e2, l2⟩
  refine spec_bind (Pₘ := fun c => c = true ↔ ∃ s ∈ o.map (bytes ·.val),
    E.Signed h.val "proof" (bytes run.ctx.val ++ str8 (toProof p).bytes) s) ?_ fun sig esig => ?_
  · rcases o with _ | g
    · exact (spec_ok _).2 (by simp)
    · dsimp only
      step as ⟨s2, es2⟩
      refine spec_mono (signed_spec law ids purpose h s2 c2.bytes.deref g.deref hi hπ (by rw [es2]; simp)
        (by simp at l2 ⊢; omega)) fun r hr => ?_
      rw [hr "proof" (by rw [es2]; rfl), deref_val, deref_val, e2, e1, e0, es0, deref_val, eb]; simp
  rw [← etag, ← esig]
  split_ifs <;> refine (spec_ok _).2 ?_ <;> simp_all [UScalar.eq_equiv]
theorem add_finals_spec (ids purpose) (body : Slice U8) (held shown : alloc.vec.Vec (Usize × alloc.vec.Vec U8))
    (hi : owned ids.val = E.ids) (hπ : bytes purpose.val = E.π) (hb : body.val.length < 2 ^ 30)
    (hh : (toSigs held).Fits) (hd : (toSigs held).Distinct) (hs : (toSigs shown).Fits) :
    keygen.add_finals ids purpose body held shown ⦃ r =>
      toSigs r = E.addFinals (bytes body.val) (toSigs held) (toSigs shown) ∧ (toSigs r).Fits ∧ (toSigs r).Distinct ⦄ := by
  have big := usize_big
  have known (v : alloc.vec.Vec (Usize × alloc.vec.Vec U8)) (j : Usize) :
      keygen.add_finals_loop0_loop0 ⟨0#usize, v.len⟩ v j false ⦃ b => b = true ↔ j.val ∈ (toSigs v).map (·.1) ⦄ := by
    unfold keygen.add_finals_loop0_loop0
    refine index_loop _ (fun n (b : Bool) => b = true ↔ j.val ∈ (v.val.take n).map (·.1.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro n it it' b hn e h
      have hn : n.val < v.val.length := by simpa using hn
      have a := vec_at v n hn
      rw [take_next _ hn, List.map_append, List.mem_append, ← h]
      generalize v.val[n.val] = y at a ⊢
      obtain ⟨i, g⟩ := y
      simp only [keygen.add_finals_loop0_loop0.body, e, bind_tc_ok]
      rw [alloc.vec.Vec.index_slice_index] at a
      exact Check.choose (fun c => (spec_ok _).2 ⟨_, rfl, by simp [c]⟩) fun c =>
        given a ((spec_ok _).2 ⟨_, rfl, by simp [c, UScalar.eq_equiv, eq_comm]⟩)
    · intro it it' b e h
      simp only [keygen.add_finals_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [toSigs] using h⟩
  unfold keygen.add_finals keygen.add_finals_loop0
  refine index_loop _ (fun n (r : alloc.vec.Vec (Usize × alloc.vec.Vec U8)) => toSigs r = E.addFinals (bytes body.val) (toSigs held)
    ((toSigs shown).take n) ∧ (toSigs r).Fits ∧ (toSigs r).Distinct) _ _ _ _ (by simp) ⟨rfl, hh, hd⟩ ?_ ?_
  · rintro n it it' r hn e ⟨h1, h2, h3⟩
    have hn : n.val < shown.val.length := by simpa using hn
    have a := vec_at shown n hn
    have fit := hs.2 _ (List.mem_map_of_mem (List.getElem_mem hn))
    have next : E.addFinals (bytes body.val) (toSigs held) ((toSigs shown).take (n.val + 1)) =
        E.addFinals (bytes body.val) (toSigs r) [((shown.val[n.val]).1.val, bytes (shown.val[n.val]).2.val)] := by
      rw [take_next _ (by simpa [toSigs] using hn), h1]; simp [Setting.addFinals, toSigs]
    rw [next]
    generalize shown.val[n.val] = y at a fit ⊢
    obtain ⟨j, g⟩ := y
    simp only [keygen.add_finals_loop0.body, e, bind_tc_ok]
    simp only [Setting.addFinals, List.foldl_cons, List.foldl_nil]
    rw [alloc.vec.Vec.index_slice_index] at a
    refine given a (given a ?_)
    step with known r j as ⟨b, eb⟩
    refine Check.choose (fun c => (spec_ok _).2 ⟨_, rfl, by rw [if_neg fun x => x.1 (eb.1 c)], h2, h3⟩) fun c => ?_
    step as ⟨s, es⟩
    step with signed_spec law ids purpose j s body g.deref hi hπ (by rw [es]; simp) (by omega) as ⟨v, ev⟩
    have ev := ev "final" (by rw [es]; rfl)
    rw [deref_val] at ev
    refine Check.choose (fun d => ?_) fun d => (spec_ok _).2 ⟨_, rfl, by rw [if_neg fun x => d (ev.2 x.2)], h2, h3⟩
    have l4 : r.val.length ≤ 4 := by simpa [toSigs] using h2.1
    step as ⟨g', eg⟩
    step as ⟨r', er⟩
    have er : toSigs r' = toSigs r ++ [(j.val, bytes g.val)] := by simp [toSigs, er, eg]
    have dis : (toSigs r').Distinct := by
      rw [er]
      refine ⟨fun x hx => (List.mem_append.1 hx).elim (h3.1 x) fun h => by rw [List.mem_singleton.1 h]; exact fit.1, ?_⟩
      rw [List.map_append, List.nodup_append]
      exact ⟨h3.2, by simp, fun x hx y hy => by rw [List.mem_singleton.1 hy]; exact fun k => c (eb.2 ((show x = j.val from k) ▸ hx))⟩
    refine ⟨_, rfl, by rw [er, if_pos ⟨mt eb.2 c, ev.1 d⟩], ⟨?_, fun x hx => ?_⟩, dis⟩
    · have := (List.subperm_of_subset dis.2 (l₂ := List.range 4) fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact List.mem_range.2 (dis.1 y hy)).length_le
      simpa using this
    · rw [er] at hx
      exact (List.mem_append.1 hx).elim (h2.2 x) fun h => by rw [List.mem_singleton.1 h]; exact fit
  · rintro it it' r e h
    simp only [keygen.add_finals_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [toSigs])] at h⟩
end

end Refine.StatelessKeygen

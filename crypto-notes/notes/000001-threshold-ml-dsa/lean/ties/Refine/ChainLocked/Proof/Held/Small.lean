import Refine.ChainLocked.Proof.Held.Index
noncomputable section
namespace Refine.ChainLocked.Holder
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Common Rust chain_locked Spec Classical
open _root_.Consensus (Suite Committee Digest quorum)
open Refine.Chain (dig toProposal SignedBy encodeList)
open Refine.Freshet hiding Runs
open Refine.Freshet.Spec (Oracles Setting be)
open Refine.RangeKeys (Wide)
open Refine.Maps

variable [X : Ext]

omit X in
theorem sig_clone (a) : chain_scheme.keys.Signature.Insts.CoreCloneClone.clone a = ok a := by
  simp [chain_scheme.keys.Signature.Insts.CoreCloneClone.clone, bytes.bytes.Bytes.Insts.CoreCloneClone.clone]
instance : Copies chain_scheme.keys.Signature.Insts.CoreCloneClone := ⟨sig_clone⟩
omit X in
theorem cert_clone (c) : forms.Certificate.Insts.CoreCloneClone.clone c = ok c := by
  cases c <;> simp [forms.Certificate.Insts.CoreCloneClone.clone, chain_scheme.list.List.Insts.CoreCloneClone.clone,
    bytes.bytes.Bytes.Insts.CoreCloneClone.clone]
omit X in
theorem certOf_inj {a b} : certOf a = certOf b ↔ a = b := by
  refine ⟨fun h => ?_, congrArg _⟩
  cases a <;> cases b <;> simp only [certOf, Cert.list.injEq, Cert.salted.injEq, Cert.signed.injEq, bytes_inj, reduceCtorEq] at h
  · rw [Slice.ext _ _ h]
  · rw [Slice.ext _ _ h.1, Slice.ext _ _ h.2]
  · rw [Slice.ext _ _ h]
omit X in
@[step] theorem is_spec (d c) : held.is d c ⦃ b => b = true ↔ d.map certOf = some (certOf c) ⦄ := by
  rcases d with _ | d
  · simp [held.is]
  · simp only [held.is, Option.map_some, Option.some.injEq]
    cases d <;> cases c <;>
      simp [forms.Certificate.Insts.CoreCmpPartialEqCertificate.eq, read_discriminant, forms.Certificate.read_discriminant, certOf,
        chain_scheme.list.List.Insts.CoreCmpPartialEqList.eq, bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq]
    split <;> simp_all

omit X in
@[step] theorem empty_spec (n : Usize) : held.empty n ⦃ r => r.val = .replicate n.val none ⦄ := by
  unfold held.empty held.empty_loop
  refine index_loop _ (fun i (z : alloc.vec.Vec _) => z.val = .replicate i none) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' z hi e hI
    simp only [held.empty_loop.body, e, bind_tc_ok]
    have : z.val.length < Usize.max := by rw [hI, List.length_replicate]; scalar_tac
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by rw [ho, hI, List.replicate_succ']⟩
  · intro it it' z e hI
    simp [held.empty_loop.body, e, hI]
omit X in
theorem places_empty (n : ℕ) : Places n (.replicate n none) := ⟨by simp, fun σ h => by simp at h⟩
omit X in
theorem _root_.Refine.ChainLocked.Places.set {n l} (h : Places n l) (i : ℕ) {σ} (hσ : σ.val.length = 3309) : Places n (l.set i (some σ)) :=
  ⟨by simpa using h.1, fun τ t => by
    rcases List.mem_or_eq_of_mem_set t with t | t
    · exact h.2 τ t
    · cases t; exact hσ⟩
omit X in
@[step] theorem malformed_spec (r) : held.malformed r ⦃ b => b = true ↔ r = .Err .Malformed ⦄ := by
  rcases r with _ | e
  · simp [held.malformed]
  · cases e <;> simp [held.malformed]

omit X in
theorem slice_ne' (a b : Slice U8) : core.cmp.PartialEq.ne.trait_default
    (chain_locked.Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b = ok (!decide (a.val = b.val)) :=
  ne_of_eq _ (slice_eq a b)
omit X in
@[step] theorem place_spec (l : Slice held.Gather) (M : Slice U8) :
    held.place l M ⦃ r => r.val = l.val.findIdx (·.message.val = M.val) ⦄ := by
  unfold held.place held.place_loop
  refine loop.spec_decr_nat (fun a => l.val.length - a.val)
    (fun a => a.val ≤ l.val.length ∧ ∀ g ∈ l.val.take a.val, g.message.val ≠ M.val) _ _ _ ?_ (by simp)
  rintro a ⟨h1, h2⟩
  have found (h : ∀ g, l.val[a.val]? = some g → g.message.val = M.val) : a.val = l.val.findIdx (·.message.val = M.val) := by
    conv_rhs => rw [← List.take_append_drop a.val l.val]
    rw [List.findIdx_append, List.findIdx_eq_length.2 (by simpa using h2), if_neg (lt_irrefl _), List.length_take, min_eq_left h1]
    rcases e : l.val.drop a.val with _ | ⟨g, t⟩
    · simp
    · have := h g (by rw [← List.head?_drop, e]; rfl)
      simp [List.findIdx_cons, this]
  unfold held.place_loop.body
  dsimp only
  split
  · have hl : a.val < l.val.length := by scalar_tac
    obtain ⟨g, hg'⟩ : ∃ g, l.val[a.val]? = some g := ⟨_, List.getElem?_eq_getElem hl⟩
    rw [at_slice hg', bind_tc_ok]
    rw [show alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) g.message () = ok g.message.slice from rfl,
      bind_tc_ok, slice_ne', bind_tc_ok, show g.message.slice.val = g.message.val from rfl]
    split
    · step as ⟨b, hb⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hb, List.take_add_one, hg']
      intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact h2 y hy
      · cases List.mem_singleton.1 hy; simp_all
    · refine (spec_ok _).2 (found fun y e => ?_)
      rw [hg'] at e; cases e; simp_all
  · exact (spec_ok _).2 (found fun y e => by rw [List.getElem?_eq_none (by scalar_tac)] at e; cases e)

omit X in
@[step] theorem strike_spec (l : Slice U32) (who : Slice Usize) (h : ∀ i ∈ nats who.val, 1 ≤ i ∧ i ≤ l.val.length) :
    held.strike l who ⦃ r => nats r.val = strike (nats l.val) (nats who.val) ∧ r.val.length = l.val.length ⦄ := by
  unfold held.strike held.strike_loop
  refine index_loop _ (fun i (z : Slice U32) => nats z.val = strike (nats l.val) ((nats who.val).take i) ∧
    z.val.length = l.val.length) _ _ _ _ (by simp) (by simp [strike]) ?_ ?_
  · rintro i it it' z hi e ⟨h1, h2⟩
    have hl : i.val < who.val.length := by simpa using hi
    have hw := h who.val[i.val].val (List.mem_map_of_mem (List.getElem_mem hl))
    simp only [held.strike_loop.body, e, bind_tc_ok]
    step as ⟨p, hp⟩
    rw [getElem!_pos who.val _ hl] at hp
    step as ⟨p1, hp1⟩
    step as ⟨v, hv⟩
    simp only [lift, bind_tc_ok]
    step as ⟨p', hp'⟩
    rw [getElem!_pos who.val _ hl] at hp'
    step as ⟨p2, hp2⟩
    step as ⟨z', hz'⟩
    refine ⟨_, rfl, ?_, by simp [hz', h2]⟩
    have e2 : p2.val = who.val[i.val].val - 1 := by rw [hp2, hp']
    have e1 : p1.val = who.val[i.val].val - 1 := by rw [hp1, hp]
    rw [strike] at h1
    rw [List.take_add_one, show (nats who.val)[i.val]? = some who.val[i.val].val by simp [nats, hl], strike, List.foldl_append,
      ← h1, hz']
    simp only [Option.toList_some, List.foldl_cons, List.foldl_nil, Slice.set_val_eq, nats, List.map_set, e2]
    congr 1
    rw [← nats, Refine.RangeKeys.nats_get, ← e1, ← hv]
    show min (UScalar.max .U32) (v.val + 1) % 2 ^ 32 = _
    rw [show UScalar.max .U32 = 2 ^ 32 - 1 by simp [U32.max_eq], min_comm]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  · rintro it it' z e ⟨h1, h2⟩
    simp only [held.strike_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h1, h2⟩

omit X in
theorem held_message (hw : Wide) (d) (p : chain_core.vote.Proposal) (h : Small p.payload.val) : session.message d p ⦃ r =>
    ownedOf r = message (dig d) (toProposal p) ∧ r.val.length < 2 ^ 60 + 73 ⦄ := by
  unfold Wide at hw; unfold Small at h
  unfold session.message session.note
  simp only [lift, bind_tc_ok, bind_assoc]
  step as ⟨a, ha⟩
  refine spec_bind (extend_spec _ _ (by simp [ha]; omega)) fun n hn => ?_
  step as ⟨b, hb⟩
  have ln : n.val.length = 56 := by simp [hn, ha]
  step as ⟨c, hc⟩
  refine spec_bind (extend_spec _ _ (by simp [hc, hb, ln]; omega)) fun e he => ?_
  refine spec_bind (extend_spec _ _ (by simp [he, hc, hb, ln]; omega)) fun f hf => ?_
  refine spec_mono (extend_spec _ _ (by simp [hf, he, hc, hb, ln]; omega)) fun g hg => ?_
  have e56 : byte (UScalar.cast .U8 n.len) = 56 := by
    apply Fin.ext; simp only [byte_val]; rw [UScalar.cast_val_eq]; simp [ln]
  refine ⟨?_, by simp [hg, hf, he, hc, hb, ln]; omega⟩
  generalize UScalar.cast .U8 n.len = t at hc e56
  simp [ownedOf, hg, hf, he, hc, hb, hn, ha, message, note, u64_to_be, toProposal, dig, Refine.Chain.num, e56]

omit X in
theorem quorumList_small {n l r} (h : Places n l) (hn : n ≤ 128) (e : quorumList (sigs l) = some r) : r.length < 2 ^ 60 := by
  simp only [quorumList] at e
  split_ifs at e
  cases e
  have : ∀ c : List (ℕ × Bytes), (∀ x ∈ c, x.2.length = 3309) → (c.flatMap (·.2)).length = 3309 * c.length := by
    intro c hc
    induction c with
    | nil => rfl
    | cons x c ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; rw [hc x (by simp), ih fun y hy => hc y (by simp [hy])]; ring
  have hl : (sigs l).length = n := by simp [sigs, h.1]
  rw [encodeList, List.length_append, List.length_append, this, be_eq, be_length, Refine.Chain.bitmap, List.length_ofFn, hl,
    List.length_take]
  · have : quorum n ≤ n := Nat.sub_le _ _
    omega
  · intro x hx
    obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 (List.mem_of_mem_take hx)
    obtain ⟨σ, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨o, ho, e2⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx hy)
    rw [e1] at e2
    obtain ⟨τ, rfl, rfl⟩ := Option.map_eq_some_iff.1 e2
    simpa using h.2 τ ho

omit X in
theorem handed_spec (hF : Forms) (hw : Wide) (k : Bool) (j : Usize) (hj : j.val = k.toNat) (head : Slice U8) (hh : Small head.val) (d)
    (hd : ∀ c ∈ d, CertGood c) : held.handed j head d ⦃ r =>
      r.map ownedOf = (d.map certOf).map fun c => (if k then 2 else 0) :: (bytesOf head ++ c.bytes) ⦄ := by
  unfold held.handed
  rcases d with _ | c
  · simp [core.option.Option.as_ref]
  · have hc := hd c rfl
    simp only [core.option.Option.as_ref, bind_tc_ok, branch_some]
    refine spec_bind ((hF hw).2.2.2.2.2.1 c hc) fun v hv => ?_
    have lv : v.val.length < 2 ^ 60 + 3310 := by
      rw [← bytes_length, ← ownedOf, hv]
      cases c <;> simp [certOf, Cert.bytes, CertGood, Small, Refine.RangeKeys.Spec.zeros] at hc ⊢ <;> omega
    unfold Wide at hw; unfold Small at hh
    simp only [lift, bind_tc_ok]
    have hk : (UScalar.cast .U8 j).val = k.toNat := by rw [UScalar.cast_val_eq, hj]; cases k <;> rfl
    have : k.toNat ≤ 1 := by cases k <;> simp
    step as ⟨t, ht⟩
    step as ⟨a, ha⟩
    refine spec_bind (extend_spec _ _ (by simp [ha]; omega)) fun b hb => ?_
    refine spec_bind (extend_spec _ _ (by simp [hb, ha]; omega)) fun e he => ?_
    have et : byte t = if k then 2 else 0 := by apply Fin.ext; rw [byte_val, ht, hk]; cases k <;> rfl
    simp [ownedOf, he, hb, ha, ← hv, et]

@[step] theorem put_spec (e : Node) (m) : held.put host e m ⦃ e' => e' = { e with out := e.out ++ (m.map ownedOf).toList } ⦄ := by
  cases m <;> simp [held.put, host]

end Refine.ChainLocked.Holder

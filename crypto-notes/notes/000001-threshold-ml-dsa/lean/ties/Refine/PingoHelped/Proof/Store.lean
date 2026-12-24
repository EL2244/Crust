import Refine.PingoHelped.Proof.Store.Sets
import Refine.PingoHelped.Proof.Store.Turns
import Refine.Pingo.Proof.Steps.Roots
/-! # The key of a signer -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open Refine.Mldsa (Took)
open Refine.Pingo (branch_ok branch_err residual_err)
open Finset
namespace St
open Refine.Pingo.Sto
theorem place_none (order : Slice Usize) (x : Usize) (h : x.val ∉ nats order.val) : names.place order x = ok none := by
  have : names.place order x ⦃ o => o = none ⦄ := by
    unfold names.place names.place_loop
    refine index_loop _ (fun _ (o : Option Usize) => o = none) _ _ _ _ (by simp) rfl ?_ ?_
    · rintro p it it' _ hp e rfl
      simp only [names.place_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      step as ⟨u, hu⟩
      rw [if_neg fun (c : u = x) => h (List.mem_map_of_mem (by rw [← c, hu]; exact List.getElem_mem _))]
      exact (spec_ok _).2 rfl
    · rintro it it' _ e rfl
      simp only [names.place_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  obtain ⟨o, e, rfl⟩ := spec_imp_exists this
  exact e
theorem pairs_loop {n : ℕ} (links : alloc.vec.Vec (Std.Array U8 32#usize)) (F : ℕ → Bytes) (N : ℕ) (hl : links.val.map (bytes ·.val) = (List.range N).map F)
    (order : alloc.vec.Vec Usize) (g : Fin n → ℕ) (ho : nats order.val = List.ofFn g) (hg : ∀ p, g p < N) :
    key.Store.key_loop ⟨0#usize, order.len⟩ links order (alloc.vec.Vec.with_capacity _ order.len) ⦃ v =>
      v.val.map (bytes ·.val) = List.ofFn fun p => F (g p) ⦄ := by
  obtain ⟨lo, go⟩ := Refine.Pingo.get_of_map ho
  have ll : links.val.length = N := by simpa using congrArg List.length hl
  unfold key.Store.key_loop
  refine index_loop _ (fun m (v : alloc.vec.Vec (Std.Array U8 32#usize)) => v.val.map (bytes ·.val) = (List.ofFn fun p => F (g p)).take m) _ _ _ _ (by simp) rfl ?_ ?_
  · intro p it it' v hp e q
    have hp' : p.val < n := lo ▸ hp
    have lv : v.val.length = p.val := by simpa [hp'.le] using congrArg List.length q
    simp only [key.Store.key_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, uncurry_apply_pair]
    step as ⟨i, hi⟩
    have vi : i.val = g ⟨p.val, hp'⟩ := hi ▸ go ⟨p.val, hp'⟩ hp
    have := hg ⟨p.val, hp'⟩
    step as ⟨a, ha⟩
    have ea : bytes a.val = F (g ⟨p.val, hp'⟩) := by
      have := List.getElem_of_eq hl (i := i.val) (by simp; omega)
      rw [ha, ← vi]; simpa using this
    step as ⟨v', ev⟩
    exact ⟨_, rfl, by rw [ev, List.take_succ_eq_append_getElem (by simpa using hp'), List.map_append, q, List.map_singleton, ea, List.getElem_ofFn]⟩
  · intro it it' v e q
    simp only [key.Store.key_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lo])] at q⟩
end St
open St Refine.Pingo.Sto

theorem stores : Stores := by
  intro hw s y k set active st σ α
  have rc := st.group.1
  obtain ⟨r, er, hr⟩ := spec_imp_exists (placing hw s.group.val k.x set active rc.plan.1 rc.plan.2)
  refine ⟨fun no => ?_, fun Γ hπ hrow ho ad mem => ?_⟩
  · unfold key.Store.key
    simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, er]
    split at hr
    · next ad =>
      rcases r with v | e
      swap; · exact hr.elim
      have : s.party.val ∉ nats v.deref.val := fun q => no ⟨ad, by
        rw [deref_val, show nats v.val = _ from hr, st.party.1] at q
        exact (List.mem_append.1 q).elim (ad.2.2.2.2.2.1 ·) fun q => (List.mem_filter.1 q).1⟩
      simp only [branch_ok, bind_tc_ok, place_none _ _ this, core.option.Option.ok_or, branch_err, residual_err]
    · rcases r with v | e
      · exact hr.elim
      cases (show e = .Refused from hr)
      simp only [branch_err, bind_tc_ok, residual_err]
  rw [if_pos ad] at hr
  rcases r with v | e
  swap; · exact hr.elim
  replace hr : nats v.val = placed σ α := hr
  obtain ⟨S, hS, hK⟩ := placed_map rc.plan.2 hrow ad
  obtain ⟨j, hj⟩ : ∃ j, (S j).val = k.i := by
    rw [← List.mem_ofFn (f := fun p => (S p).val), hS, placed, List.mem_append, List.mem_filter]
    by_cases c : k.i ∈ α
    exacts [.inl c, .inr ⟨mem, by simpa using c⟩]
  refine ⟨S, j, hS, hj, ?_⟩
  intro K A
  have hg : IsGroup s.group.val K := rc.isGroup ho hrow hπ K ⟨rfl, by simp [K, signerOf], by simp [K, signerOf], rfl, st.group.2.2.2, rc.key.2.2.2.2.1.symm⟩
  obtain ⟨k1, k2⟩ := hK K rfl rfl
  have hs : nats v.deref.val = List.ofFn K.party := by rw [deref_val, hr, ← hS]; rfl
  unfold key.Store.key
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, er, branch_ok]
  refine Runs.step ?_; step with place_spec v.deref hs (S j) s.party (st.party.1.trans hj.symm) as ⟨o, eo⟩
  obtain ⟨j', ej⟩ := Option.isSome_iff_exists.1 (show ((List.finRange _).find? fun p => decide (K.S p = S j)).isSome from
    List.find?_isSome.2 ⟨j, List.mem_finRange j, decide_eq_true rfl⟩)
  obtain rfl : j' = j := S.injective (by have := List.find?_some ej; exact of_decide_eq_true this)
  rw [ej] at eo
  rcases o with _ | me
  · cases eo
  have hm : me.val = j' := Option.some.inj eo
  simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok]
  rw [← Option.map_id_apply (x := if k.Ends then some () else none)]
  refine Runs.map (turns_of_runs hw st ho K hg hj (can_be rc.plan.2 hrow hg.row.1.bounds ad K rfl k2) v.deref hs me hm) ?_
  rintro (tv | e) - - q
  swap
  · obtain ⟨rfl, q⟩ := q
    simp only [branch_err, residual_err, bind_tc_ok, spec_ok]; exact (if_neg q).mpr trivial
  obtain ⟨gd, lt, ht⟩ := q
  simp only [branch_ok, bind_tc_ok]
  step with set_seeds_spec hw hπ s y k st hg.row.1 v.deref S j' hs hj me hm as ⟨r, sd, er', h1⟩
  subst er'
  simp only [branch_ok, bind_tc_ok]
  have pw (p : Party Γ) : word {S j', p} = 2 ^ k.i ||| 2 ^ p.val := by rw [← hj, ← word_single, ← word_single, word_or]; rfl
  step with pairs_loop s.links _ _ st.links v (fun p => (S p).val) (hr.trans hS.symm) (fun p => by rw [hrow]; exact (S p).2) as ⟨pr, epr⟩
  have cl : alloc.vec.CloneVec.clone (core.clone.CloneArray 32#usize core.clone.CloneU8) s.links = ok s.links :=
    Refine.Pingo.clone_all _ _ fun x _ => Refine.Pingo.Rp.clone_array _ x fun _ => rfl
  simp only [alloc.sync.Arc.Insts.CoreCloneClone.clone, cl, bind_tc_ok]
  step as ⟨sv, esv⟩
  step as ⟨av, eav⟩
  rw [if_pos ⟨gd, fun n hn q => by
    have := ht n hn
    rw [Turned, if_pos (show Γ.Active n K.j from q)] at this
    obtain ⟨κ, _, e, -⟩ := this
    exact (show k.kappa (A n) = _ from e) ▸ rfl⟩]
  refine ⟨_, rfl, rfl, ⟨hg, ⟨by subst esv; exact k1.symm, by subst eav; exact k2.symm, by rwa [deref_val] at hs, hm⟩, h1,
    ⟨epr.trans (congrArg _ (funext fun p => by rw [← pw]; rfl)), ?_⟩, lt, fun n hn => ?_⟩, fun n t q => ?_⟩
  · refine st.links.trans (List.ext_getElem (by simp [hrow]) fun p _ hp => ?_)
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact congrArg k.sigma (pw ⟨p, by simpa using hp⟩).symm
  · have := ht n hn
    simp only [Turned, K, signerOf] at this ⊢
    split_ifs at this ⊢
    · obtain ⟨κ, t, e, e', q⟩ := this
      rw [e', Keyed.part, e]; exact ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1⟩
    · rw [this]; trivial
  · obtain ⟨hn, q⟩ := List.getElem?_eq_some_iff.1 q
    have := ht n (lt ▸ hn)
    rw [getElem!_pos tv.val n hn, q, Turned] at this
    split_ifs at this
    obtain ⟨κ, t', e, e', q⟩ := this
    cases e'; exact ⟨κ, e, hrow ▸ q.2.2.2.2.2⟩

end Refine.PingoHelped

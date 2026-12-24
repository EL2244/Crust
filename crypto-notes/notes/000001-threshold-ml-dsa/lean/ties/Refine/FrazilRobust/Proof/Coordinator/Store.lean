import Refine.FrazilRobust.Proof.Coordinator.Summon
/-! # A batch joins the stock -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

omit X in
/-- The names of the items of a batch, by kind. -/
def namesIn (x : Stored) : List (List Ident) :=
  [(List.range x.source.order.attempts.val).filter fun y => x.attempts.val[y]?.join.isSome, List.range x.source.order.kits.val,
    List.range x.source.order.coins.val].map (·.map (bytes x.digest.val, ·))
omit X in
def stocked (O : Office) (x : Stored) : Office :=
  { O with free := List.zipWith (· ++ ·) O.free (namesIn x), batches := O.batches ++ [(x, (namesIn x).flatten.length, crew x.source)] }
omit X in
theorem Inv.stocked (h : Inv g t B a none O []) (few : O.batches.length + O.free.flatten.length < 2 ^ 40) {x} (fit : FitStored g x)
    (new : ∀ b ∈ O.batches, b.1.digest ≠ x.digest) (rid : ∀ b ∈ O.batches, b.1.source.rid = x.source.rid → b.1.source = x.source) :
    Inv g t B a none (stocked O x) [] := by
  obtain ⟨f0, f1, f2, ef⟩ := List.length_eq_three.1 h.free
  set N : Tagged := (namesIn x)[0]!.map (0, ·) ++ (namesIn x)[1]!.map (1, ·) ++ (namesIn x)[2]!.map (2, ·) with hN
  have p : (loose O ++ N).Perm (loose (Bureau.stocked O x) ++ (aside none ++ [])) := by
    rw [← Multiset.coe_eq_coe, hN]
    simp only [loose, Bureau.stocked, ef, namesIn, List.map_cons, List.map_nil, List.zipWith_cons_cons, List.getElem!_cons_zero, List.getElem!_cons_succ,
      List.map_append, ← Multiset.coe_add, aside, Option.elim_none, Multiset.coe_nil]
    abel
  have has : ∀ y ∈ N, Has x y := fun y m => by
    simp only [hN, namesIn, List.map_cons, List.getElem!_cons_zero, List.getElem!_cons_succ, List.mem_append, List.mem_map, List.mem_filter,
      List.mem_range] at m
    rcases m with (⟨_, ⟨i, m, rfl⟩, rfl⟩ | ⟨_, ⟨i, m, rfl⟩, rfl⟩) | ⟨_, ⟨i, m, rfl⟩, rfl⟩ <;> exact ⟨rfl, by simp [m]⟩
  have once : N.Nodup := by
    have inj : ∀ (k : ℕ) (l : List ℕ), l.Nodup → ((l.map (bytes x.digest.val, ·)).map ((k, ·) : Ident → _)).Nodup := fun k l n =>
      (n.map fun _ _ e => by simpa using e).map fun _ _ e => by simpa using e
    simp only [hN, namesIn, List.map_cons, List.getElem!_cons_zero, List.getElem!_cons_succ, List.nodup_append]
    refine ⟨⟨inj _ _ (List.nodup_range.filter _), inj _ _ List.nodup_range, ?_⟩, inj _ _ List.nodup_range, ?_⟩ <;> simp <;> grind
  have s := h.stock
  simp only [aside, Option.elim_none, List.append_nil] at s
  have old : ∀ y ∈ loose O, y.2.1 ≠ bytes x.digest.val := fun y m c => by
    obtain ⟨b, mb, k⟩ := s.known y m
    exact new b mb (Std.Array.ext _ _ (bytes_inj.1 (k.1.trans c)))
  have lN : N.length = (namesIn x).flatten.length := by simp [hN, namesIn]
  have le : N.length ≤ 768 := by
    have := fit.1.body.1
    have := List.length_filter_le (fun y => x.attempts.val[y]?.join.isSome) (List.range x.source.order.attempts.val)
    simp only [InBounds, hN, namesIn, List.map_cons, List.getElem!_cons_zero, List.getElem!_cons_succ, List.length_append, List.length_map,
      List.length_range] at *
    omega
  refine { h with free := by simp [Bureau.stocked, ef, namesIn], stock := Stock.perm ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ p, few := ?_ }
  · exact List.nodup_append.2 ⟨s.once, once, fun y m z m' e => old y m (e ▸ (has z m').1.symm)⟩
  · rw [Bureau.stocked, List.map_append]
    refine List.nodup_append.2 ⟨s.names, List.nodup_singleton _, fun d m d' m' e => ?_⟩
    obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
    exact new b mb (e.trans (List.mem_singleton.1 m'))
  · intro b m b' m'
    rcases List.mem_append.1 m with m | m <;> rcases List.mem_append.1 m' with m' | m'
    · exact s.rids b m b' m'
    · rw [List.mem_singleton.1 m']; exact rid b m
    · rw [List.mem_singleton.1 m]; exact fun e => (rid b' m' e.symm).symm
    · rw [List.mem_singleton.1 m, List.mem_singleton.1 m']; exact fun _ => rfl
  · intro b m
    refine (List.mem_append.1 m).elim (s.fit b) fun m => ?_
    rw [List.mem_singleton.1 m]; exact ⟨fit, Nat.and_self _⟩
  · intro b m
    rw [List.countP_append]
    rcases List.mem_append.1 m with m | m
    · rw [(List.countP_eq_zero (l := N)).2 fun y my c => new b m (Std.Array.ext _ _ (bytes_inj.1 (((has y my).1.trans (of_decide_eq_true c)).symm)))]
      exact s.count b m
    · rw [List.mem_singleton.1 m, List.countP_eq_zero.2 fun y my c => old y my (of_decide_eq_true c),
        List.countP_eq_length.2 fun y my => decide_eq_true (has y my).1.symm, lN]
      simp
  · intro y m
    rcases List.mem_append.1 m with m | m
    · obtain ⟨b, mb, k⟩ := s.known y m
      exact ⟨b, List.mem_append_left _ mb, k⟩
    · exact ⟨_, List.mem_append_right _ List.mem_cons_self, has y m⟩
  · rw [← p.length_eq]
    simp only [Bureau.stocked, loose, ef, List.length_append, List.length_map, List.flatten_cons, List.flatten_nil, List.length_singleton, List.length_nil,
      List.getElem!_cons_zero, List.getElem!_cons_succ] at few ⊢
    omega

omit X in
theorem name_all_spec (W : Words64) (v : alloc.vec.Vec Name) (d : Digest) (n : Usize) (h : v.val.length + n.val < 2 ^ 60) :
    coordinator.name_all v d n ⦃ w => w.val.map ident = v.val.map ident ++ (List.range n.val).map (bytes d.val, ·) ⦄ := by
  unfold coordinator.name_all coordinator.name_all_loop
  have M := usize_max W
  refine index_loop _ (fun k (w : alloc.vec.Vec Name) => w.val.map ident = v.val.map ident ++ (List.range k).map (bytes d.val, ·)) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro i it it' w hi e k
    simp only [coordinator.name_all_loop.body, e, bind_tc_ok]
    have := congrArg List.length k
    simp only [List.length_map, List.length_append, List.length_range] at this
    step with alloc.vec.Vec.push_spec w _ (by omega) as ⟨w', hw⟩
    exact ⟨_, rfl, by simp [hw, k, List.range_succ, ident]⟩
  · intro it it' w e k
    simp only [coordinator.name_all_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, k⟩
omit X in
theorem name_kept_spec (W : Words64) (v : alloc.vec.Vec Name) (x : Stored) (hx : x.attempts.val.length = x.source.order.attempts.val)
    (h : v.val.length + x.source.order.attempts.val < 2 ^ 60) : coordinator.name_kept v x ⦃ n w =>
      w.val.map ident = v.val.map ident ++ (namesIn x)[0]! ∧ n.val = (namesIn x)[0]!.length ⦄ := by
  unfold coordinator.name_kept coordinator.name_kept_loop
  have M := usize_max W
  refine index_loop _ (fun k (y : alloc.vec.Vec Name × Usize) => let l := (List.range k).filter fun i => x.attempts.val[i]?.join.isSome
    y.1.val.map ident = v.val.map ident ++ l.map (bytes x.digest.val, ·) ∧ y.2.val = l.length) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨w, n⟩ hi e ⟨k1, k2⟩
    simp only [coordinator.name_kept_loop.body, e, bind_tc_ok]
    have := congrArg List.length k1
    have := List.length_filter_le (fun i => x.attempts.val[i]?.join.isSome) (List.range i.val)
    simp only [List.length_map, List.length_append, List.length_range] at *
    step as ⟨o, ho⟩
    have c : x.attempts.val[i.val]?.join.isSome = core.option.Option.is_some o := by rw [List.getElem?_eq_getElem (by omega), ← ho]; rfl
    rw [List.range_succ, List.filter_append, List.filter_singleton, c]
    by_cases k : o.isSome = true
    · erw [if_pos k]
      step with alloc.vec.Vec.push_spec w _ (by omega) as ⟨w', hw⟩
      step as ⟨m, hm⟩
      exact ⟨_, rfl, by simp [hw, k1, ident, k], by simp [hm, k2, k]⟩
    · erw [if_neg k]; exact (spec_ok _).2 ⟨_, rfl, by simp_all, by simp_all⟩
  · rintro it it' ⟨w, n⟩ e k
    simp only [coordinator.name_kept_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa [namesIn] using k⟩
theorem store_spec (h : St g t B R a none C O []) (few : O.batches.length + O.free.flatten.length < 2 ^ 40) (x) (fit : FitStored g x)
    (new : ∀ b ∈ O.batches, b.1.digest ≠ x.digest) (rid : ∀ b ∈ O.batches, b.1.source.rid = x.source.rid → b.1.source = x.source) (U : U32)
    (hU : U.val = crew x.source) : Coordinator.store C x U ⦃ C' => St g t B R a none C' (stocked O x) [] ⦄ := by
  unfold Coordinator.store
  have W := h.ground.words; have M := h.ground.max
  obtain ⟨f0, f1, f2, ef⟩ := List.length_eq_three.1 C.free.property
  have b := fit.1.body.1
  have e := h.fields.free
  have lb : C.batches.val.length = O.batches.length := by simp [← h.fields.batches]
  simp only [freeOf, ef, List.map_cons, List.map_nil] at e
  simp only [← e, List.flatten_cons, List.length_append, List.length_map, InBounds] at few b
  step as ⟨v0, b0, e0, t0⟩
  obtain rfl : v0 = f0 := by simp [e0, ef]
  step with name_kept_spec W v0 x fit.2.1 (by omega) as ⟨n, w0, q0, hn⟩
  step as ⟨v1, b1, e1, t1⟩
  obtain rfl : v1 = f1 := by simp [e1, t0, ef]
  step with name_all_spec W v1 x.digest x.source.order.kits (by omega) as ⟨w1, q1⟩
  step as ⟨v2, b2, e2, t2⟩
  obtain rfl : v2 = f2 := by simp [e2, t1, t0, ef]
  step with name_all_spec W v2 x.digest x.source.order.coins (by omega) as ⟨w2, q2⟩
  have : n.val ≤ 128 := by
    have := List.length_filter_le (fun y => x.attempts.val[y]?.join.isSome) (List.range x.source.order.attempts.val)
    simp [hn, namesIn] at this ⊢; omega
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step with alloc.vec.Vec.push_spec C.batches _ (by omega) as ⟨w, hw⟩
  refine h.move { h.fields with free := ?_, batches := ?_ } (h.inv.stocked (by simpa [← e] using few) fit new rid)
  · simp [stocked, batchesOf, hw, ← h.fields.batches, hU, hi1, hi, hn, namesIn, Nat.add_assoc]
  · simp [stocked, freeOf, t2, t1, t0, ef, ← e, q0, q1, q2, namesIn]
theorem repeats_spec (h : St g t B R a β C O E) (d : Digest) : Coordinator.repeats C d ⦃ b =>
    (b = true ↔ bytes d.val ≠ zeros 64 ∧ ∃ b ∈ O.batches, (bytes d.val).take 8 <+: bytes b.1.digest.val) ⦄ := by
  unfold Coordinator.repeats Coordinator.repeats_loop
  have z : d = Array.repeat 64#usize 0#u8 ↔ bytes d.val = zeros 64 := by
    rw [show zeros 64 = bytes (Array.repeat 64#usize 0#u8).val by simp [zeros, bytes]; rfl, bytes_inj]
    exact ⟨fun e => e ▸ rfl, Std.Array.ext _ _⟩
  simp only [array_eq, bind_tc_ok, decide_eq_true_eq, z]
  split
  · simp only [bind_tc_ok, uncurry_apply_pair]
    refine index_loop _ (fun _ (b : Bool) => b = false) _ _ _ _ (by simp) rfl (fun i _ _ _ hi => by simp at hi) ?_
    rintro it it' _ e rfl
    simp only [Coordinator.repeats_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simp_all⟩
  simp only [bind_tc_ok, uncurry_apply_pair]
  rw [← h.fields.batches]
  refine over_loop C.batches.val _ (fun k (b : Bool) => b = true ↔ ∃ y ∈ k, (bytes d.val).take 8 <+: bytes y.1.digest.val) _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' b hi e k
    simp only [Coordinator.repeats_loop.body, e, bind_tc_ok]
    step as ⟨s, _, _, hs⟩
    step as ⟨u, hu, lu⟩
    step with stocks_holds.2.2.2.2.1 s.digest u (by simp at lu; omega) as ⟨c, hc⟩
    rw [SeedEngineFirm.Proof.slice_bytes hu] at hc
    exact ⟨_, rfl, by simp [k, hc, ← hs, or_and_right, exists_or]⟩
  · intro it it' b e k
    simp only [Coordinator.repeats_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simp_all⟩

end Refine.FrazilRobust.Proof.Bureau

import Refine.SeedEngine.Statement.PartsRead
import Refine.SeedEngine.Proof.Run.Places
import Refine.SeedEngine.Proof.Run.PartsCode
/-! # All places of a reply, with parts -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.OnSlots
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.OnSlots
variable {r : run.Run} {x : Party}

theorem refused (reply : Bytes) (a : Read) (h : a.ok ≠ .ok ()) (l : List ℕ) : l.foldl (OnSlots.readAt x reply) a = a := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons, OnSlots.readAt, if_pos h, ih]
theorem sponges (n d : Usize) (g : Array U8 64#usize) (i : Usize) (hn : n.val ≤ 32) (hi : i.val = d.val + 1) :
    run.Run.take_places_loop0 ⟨0#usize, n⟩ g d (.new _) ⦃ v => v.val.length = n.val ∧ Hashing v.val i.val (bytes g.val) fun _ => [] ⦄ := by
  have := @usize_big
  unfold run.Run.take_places_loop0
  refine index_loop _ (fun k (v : alloc.vec.Vec mldsa.keccak.Xof) => v.val.length = k ∧ Hashing v.val i.val (bytes g.val) fun _ => [])
    _ _ _ _ (by simp) ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro j it it' v hj e ⟨l, H⟩
    simp only [run.Run.take_places_loop0.body, e, bind_tc_ok]
    step as ⟨i2, h2⟩
    step with partStarts_spec as ⟨y, hy⟩
    step as ⟨v', hv⟩
    refine ⟨_, rfl, by simp [hv, l], fun k hk => ?_⟩
    simp only [hv, List.length_append, List.length_singleton] at hk ⊢
    by_cases c : k < v.val.length
    · rw [List.getElem_append_left c]; exact H k c
    · obtain rfl : k = j.val := by omega
      rw [List.getElem_append_right (by omega), List.getElem_singleton, hi, ← h2]; exact hy
  · rintro it it' v e I
    simp only [run.Run.take_places_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem takesPlaces_holds : TakesPlaces := by
  intro W r x reply c P h hq hz ep em hme small eg ed el St hd ll hl hc
  simp only [P] at *
  clear P
  have me : x.me < x.plan.terms.n.val := h.target_lt hme
  have hm : r.me.val < 32 := by have := h.n_le; omega
  have mem := fun p => (h.mem_places (r := x.done + 1) (p := p) (by omega) hd).1
  have row : cell r.plan.rounds r.done ⦃ v => nats v.val = places x.plan (x.done + 1) ⦄ := by
    rw [ep]; exact places_at _ (by omega) (by omega) hd
  rw [seenBy] at hl
  rw [← el, bytes_length] at ll
  have big := umax W
  have := h.lengths.2.2.2.2.2.1
  have := cap_eq
  unfold run.Run.take_places
  step as ⟨d, hd'⟩
  have np : program.parts.Plan.parts_in r.plan d ⦃ z => nats z.val = unseenSets x.plan d.val ∧ z.val.length ≤ 32 ⦄ := by
    rw [ep]; exact parts_in_spec W x.plan d h (fun p hp c => (hq p hp c).2.2.1) (by omega) (by omega)
  step with np as ⟨Z, hZ, lZ⟩
  rw [hd', ed] at hZ
  step with sponges Z.len r.done r.g d (by simpa using lZ) hd' as ⟨parts, lp, H⟩
  rw [hd', ed, eg] at H
  have lp : parts.val.length = (unseenSets x.plan (x.done + 1)).length := by rw [← hZ, nats_length]; simpa using lp
  step with row as ⟨v, hv⟩
  have lv : v.val.length = (places x.plan (x.done + 1)).length := by rw [← hv, nats_length]
  let upto (k : ℕ) : Read := (List.range k).foldl (OnSlots.readAt x (bytes reply.val)) ⟨.ok (), x.mem, [], fun _ => []⟩
  have stop (k : ℕ) (hk : k ≤ (places x.plan (x.done + 1)).length) (e : (upto k).ok ≠ .ok ()) : readAll x (bytes reply.val) = upto k := by
    obtain ⟨j, ej⟩ := Nat.exists_eq_add_of_le hk
    rw [readAll, ej, List.range_add, List.foldl_append]
    exact refused _ _ e _
  unfold run.Run.take_places_loop1
  refine span_loop stepsSize _ (fun k (z : run.Run × mldsa.keccak.Xof × Array Usize 2#usize × alloc.vec.Vec mldsa.keccak.Xof) =>
    z.1 = { r with store := z.1.store } ∧ (upto k).ok = .ok () ∧ Stands x.plan z.1.store (upto k).mem ∧
    nats z.2.2.1.val = [(((places x.plan (x.done + 1)).take k).map fun p => seenBytes (step x.plan p) x.me).sum,
      (((places x.plan (x.done + 1)).take k).map fun p => ownBytes (step x.plan p) x.me).sum] ∧
    Chains z.2.1 (x.done + 1) x.g (upto k).chain ∧ z.2.2.2.val.length = parts.val.length ∧ Hashing z.2.2.2.val (x.done + 1) x.g (upto k).parts) _ _ _ _
    ⟨rfl, rfl, St, by simp [nats], hc, rfl, H⟩ ?_ ?_
  · rintro i it it' ⟨r1, c1, pos, ps⟩ - hi e ⟨e1, ok, S, hpos, hch, lps, HP⟩
    dsimp only at e1 S hpos hch lps HP
    have hi : i.val < (places x.plan (x.done + 1)).length := by simpa [lv] using hi
    have next : upto (i.val + 1) = OnSlots.readAt x (bytes reply.val) (upto i.val) i.val := by
      simp only [upto, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [OnSlots.readAt, if_neg (not_not.2 ok), getElem!_pos (places x.plan (x.done + 1)) _ hi] at next
    have stop := stop (i.val + 1) hi
    generalize upto (i.val + 1) = b at next stop ⊢
    generalize upto i.val = a at ok S hch HP next
    have round := (mem _ (List.getElem_mem hi)).2
    have lt := (mem _ (List.getElem_mem hi)).1
    generalize places x.plan (x.done + 1) = L at *
    have cut : L.take (i.val + 1) = L.take i.val ++ [L[i.val]] := List.take_succ_eq_append_getElem hi
    have room : ∀ w : ℕ → ℕ, ((L.take i.val).map w).sum + w L[i.val] ≤ (L.map w).sum := fun w => by
      have := ((List.take_sublist (i.val + 1) L).map w).sum_le_sum fun _ _ => Nat.zero_le _
      rwa [cut, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at this
    have f1 : r1.plan = r.plan := by rw [e1]
    have f2 : r1.done = r.done := by rw [e1]
    have f3 : r1.me = r.me := by rw [e1]
    have f4 : r1.lists = r.lists := by rw [e1]
    have f5 : r1.small = r.small := by rw [e1]
    simp only [run.Run.take_places_loop1.body, e, bind_tc_ok, f1, f2]
    step with row as ⟨v', hv'⟩
    step with nats_at hv' i hi as ⟨p, hp⟩
    rw [← hp] at next lt round cut
    have r1' := room fun p => seenBytes (step x.plan p) x.me
    have r2' := room fun p => ownBytes (step x.plan p) x.me
    rw [← hp] at r1' r2'
    have at' : cell r.plan.steps p ⦃ s => s = step x.plan p.val ⦄ := by rw [ep]; exact step_at p lt
    step with at' as ⟨s, hs⟩
    subst hs
    split <;> rename_i u
    · have u : (step x.plan p.val).unseen.val = 0 := by rw [u]; rfl
      rw [if_neg (not_not.2 u)] at next
      rw [seenBytes_of u] at r1'
      step with Places.place_spec W h r1 (f1.trans ep) (f3 ▸ hm) S p lt u reply pos c1 hpos (by rw [f3, em]; omega) (by rw [f3, em, f4]; omega) hch
        as ⟨o, r2, pos2, c2, e2, G⟩
      rw [Proof.Read.entry, f3, f4, em, el] at G
      have e3 : r2 = { r with store := r2.store } := by rw [e2, e1]
      revert next G
      generalize Party.opened _ _ _ = y
      rintro next G
      cases y with
      | none =>
        obtain ⟨rfl, rfl⟩ := G
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
        subst next
        refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
        rw [stop nofun]
        exact ⟨e1, S, rfl⟩
      | some y =>
        obtain ⟨rfl, S2, g4, g5⟩ := G
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        subst next
        refine (spec_ok _).2 (.inl ⟨_, rfl, e3, ok, S2, ?_, g5, lps, HP⟩)
        simp only [g4, cut, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, seenBytes_of u]
    · have u : (step x.plan p.val).unseen.val ≠ 0 := fun c => u (UScalar.eq_of_val_eq c)
      rw [if_pos u] at next
      have fit := (Parts.partsFit_holds _ h hq _ lt u (hz _ lt)).1
      rw [round, ← lp, ← lps] at fit
      have l2 := pos.property
      step as ⟨a0, back, ha0, eb⟩
      have ea : a0.val = ((L.take i.val).map fun p => seenBytes (step x.plan p) x.me).sum := by
        have := congrArg (·[0]!) hpos
        simp only [nats, List.getElem!_cons_zero] at this
        rw [← this, getElem!_pos _ 0 (by simp), List.getElem_map, ha0]
      have e0 : ownBytes (step x.plan p.val) x.me = 0 := by simp [ownBytes, fit.gate.1]
      simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
      have law := Parts.takesPart_holds W r1 p a0 reply ps.slice a.mem (x.done + 1) x.g a.parts
      simp only [f1, f3, f5, ep, em] at law
      step with law fit (ep ▸ small) me S (by omega) HP as ⟨o, r2, a2, ps2, e2, S2, G⟩
      rw [piece, ea] at S2 G
      have e3 : r2 = { r with store := r2.store } := by rw [e2, e1]; simp only [ep, em]
      revert next S2 G
      generalize partTaken _ _ _ _ _ = y
      obtain ⟨y1 | y1, y2⟩ := y
      · rintro rfl S2 rfl
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
        refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
        rw [stop nofun]
        exact ⟨e3, S2, rfl⟩
      · rintro rfl S2 ⟨rfl, g1, g2, g3⟩
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        refine (spec_ok _).2 (.inl ⟨_, rfl, e3, ok, S2, ?_, hch, g2.trans lps, g3⟩)
        simp only [cut, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, e0, Nat.add_zero, ← g1, eb]
        have := hpos
        simp only [nats] at this ⊢
        rw [Array.set_val_eq, List.map_set, this]
        rfl
  · rintro it it' ⟨r1, c1, pos, ps⟩ e ⟨e1, ok, S, hpos, hch, lps, HP⟩
    have ek : max (0#usize).val (alloc.vec.Vec.len v).val = (places x.plan (x.done + 1)).length := by simp [lv]
    rw [ek] at ok S hch hpos HP
    dsimp only at e1 S hpos hch lps HP
    rw [List.take_length] at hpos
    have f3 : r1.me = r.me := by rw [e1]
    simp only [run.Run.take_places_loop1.body, e, bind_tc_ok]
    have l2 := pos.property
    step as ⟨a0, ha0⟩
    have ea : a0.val = ((places x.plan (x.done + 1)).map fun p => seenBytes (step x.plan p) x.me).sum := by
      have := congrArg (·[0]!) hpos
      simp only [nats, List.getElem!_cons_zero] at this
      rw [← this, getElem!_pos _ 0 (by simp), List.getElem_map, ha0]
    step as ⟨rest, hrest, lrest⟩
    step with Parts.closesParts_holds r1 Z.deref ps rest c1 _ _ _ _ (f3 ▸ hm) (by rw [deref_val, lps, lp, ← hZ, nats_length]) HP hch
      (fun ⟨U, hU, bt⟩ => by
        have : 0 < (unseenSets x.plan (x.done + 1)).countP (·.testBit x.me) :=
          List.countP_pos_iff.2 ⟨U.val, hZ ▸ List.mem_map_of_mem (deref_val Z ▸ hU), em ▸ f3 ▸ bt⟩
        rw [hrest, List.length_drop]
        omega) as ⟨c2, hc2⟩
    refine ⟨_, rfl, ?_⟩
    have ea' : readAll x (bytes reply.val) = upto (places x.plan (x.done + 1)).length := rfl
    rw [chainBytes, ea', ok]
    refine ⟨e1, S, rfl, ?_⟩
    rw [deref_val, hZ, f3, em, hrest, ea] at hc2
    rwa [show ∀ k, bytes (reply.val.drop k) = (bytes reply.val).drop k from fun k => List.map_drop ..] at hc2

/-- The same on the part of Runs that a round needs. -/
theorem take_places_spec (W : Words64) (h : Regular x.plan) (hq : PartsOk x.plan)
    (hz : ∀ p < x.plan.steps.val.length, (step x.plan p).unseen.val < 2 ^ x.plan.terms.n.val) (R : Core r x) (hd : x.done < rounds x.plan)
    (ll : x.lists.length = ((places x.plan (x.done + 1)).map fun p => ownBytes (step x.plan p) x.me).sum) (reply : Slice U8)
    (hl : seenBy x.plan (x.done + 1) x.me ≤ reply.val.length) (c : mldsa.keccak.Xof) (hc : Chains c (x.done + 1) x.g []) :
    run.Run.take_places r reply c ⦃ o r' c' => r' = { r with store := r'.store } ∧ Stands x.plan r'.store (readAll x (bytes reply.val)).mem ∧
      match (readAll x (bytes reply.val)).ok with
      | .ok _ => o = .Ok () ∧ Chains c' (x.done + 1) x.g (chainBytes x (bytes reply.val))
      | .error e => o = .Err e ⦄ :=
  takesPlaces_holds W r x reply c h hq hz R.fixed.1 R.fixed.2.1 R.me R.fixed.2.2.2.2 R.view.1 R.view.2.1 R.view.2.2 R.store hd ll hl hc

end Refine.SeedEngine.Batch.Proof.OnSlots

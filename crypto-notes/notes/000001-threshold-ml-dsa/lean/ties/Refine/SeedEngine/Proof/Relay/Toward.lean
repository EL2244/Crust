import Refine.SeedEngine.Proof.Relay.Sum
/-! # The coordinator: Join and Verdict -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Relay
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Codes
open Common (Bytes)
variable (W : Words64)

/-- All senders are ranks under t, and their messages have n bytes for each other target. -/
def Full (m : Messages) (senders : List ℕ) (n t : ℕ) : Prop :=
  ∀ j ∈ senders, j < t ∧ j < m.val.length ∧ (owned m.val)[j]!.length = n * (t - 1)
/-- The elements of len bytes from byte i on toward rank v. -/
def elementsTo (m : List Bytes) (senders : List ℕ) (n v i len : ℕ) : List Bytes :=
  (senders.filter (· ≠ v)).map fun j => piece m[j]! (n * (if j < v then v - 1 else v) + i) len
theorem flag_val (b : Bool) : (UScalar.cast_fromBool .Usize b).val = if b then 1 else 0 := by
  rw [UScalar.cast_fromBool_val_eq]; cases b <;> rfl
theorem take_nats {ty} (l : List (UScalar ty)) {k : ℕ} (hk : k < l.length) : (nats l).take (k + 1) = (nats l).take k ++ [l[k].val] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hk)]; simp [nats]

include W
theorem toward_ring_spec (m : Messages) (senders : Slice Usize) (ring : Ring) (v each «from» : Usize) {n t i : ℕ} (pr : RingOk ring)
    (he : each.val = n) (hf : «from».val = i) (hi : i + ringBytes ring 1 ≤ n) (hn : n ≤ 7872) (hv : v.val < t) (ht : t ≤ 32)
    (hs : Full m (nats senders.val) n t) :
    relay.toward_ring m senders ring v each «from» ⦃ r => Matches (fun a x => decode ring 1 (bytes a.val) = some x) r
      (orElse .Malformed (sumOf ring 1 (elementsTo (owned m.val) (nats senders.val) n v.val i (ringBytes ring 1)))) ⦄ := by
  have M := umax W
  have c1 : (1#usize).val < cap := by rw [cap_eq]; decide
  unfold relay.toward_ring relay.toward_ring_loop
  step with news_spec W pr 1#usize c1 as ⟨sum, h0⟩
  step with ringBytes_spec W ring 1#usize pr (by decide) as ⟨len, hl⟩
  have hl : len.val = ringBytes ring 1 := hl
  generalize rb : ringBytes ring 1 = B at *
  refine span_loop stepsSize _ (fun k s => ∃ l, (elementsTo (owned m.val) ((nats senders.val).take k) n v.val i B).mapM (decode ring 1) = some l ∧
    Adds ring 1 s (l.foldl Vec.add (.zero ring 1))) _ _ _ _ ⟨[], rfl, h0⟩ ?_ ?_
  · rintro k it it' s - hk e ⟨l, h1, h2⟩
    have hk : k.val < senders.val.length := by simpa using hk
    simp only [relay.toward_ring_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    have mem : j.val ∈ nats senders.val := hj ▸ List.mem_map_of_mem (List.getElem_mem hk)
    obtain ⟨j1, j2, j3⟩ := hs _ mem
    have nx := take_nats senders.val hk
    rw [← hj] at nx
    split
    · rename_i c
      have c : j.val ≠ v.val := by simpa [nums] using c
      simp only [lift, bind_tc_ok]
      have fl : (UScalar.cast_fromBool .Usize (decide (j < v))).val = if j.val < v.val then 1 else 0 := by
        rw [flag_val]; simp [nums]
      generalize UScalar.cast_fromBool .Usize (decide (j < v)) = b at fl
      have : b.val ≤ v.val := by rw [fl]; split <;> omega
      step as ⟨i1, e1⟩
      have e1 : i1.val = if j.val < v.val then v.val - 1 else v.val := by rw [e1, fl]; split <;> rfl
      have top : i1.val + 1 ≤ t - 1 := by rw [e1]; split <;> omega
      have b1 : n * (i1.val + 1) ≤ n * (t - 1) := Nat.mul_le_mul_left _ top
      have b2 : n * (t - 1) ≤ 7872 * 32 := Nat.mul_le_mul hn (by omega)
      have b3 : each.val * i1.val = n * i1.val := by rw [he]
      rw [Nat.mul_succ] at b1
      step as ⟨i2, e2⟩
      step as ⟨a, ea⟩
      step as ⟨x, ex⟩
      step as ⟨i3, e3⟩
      have ox : (owned m.val)[j.val]! = bytes x.val := ex ▸ owned_at j2
      have lx : x.val.length = n * (t - 1) := by rw [← j3, ox, bytes_length]
      step with range_spec x a i3 (len := B) (by omega) (by omega) as ⟨s1, s2, s3⟩
      have part : bytes s1.val = piece (owned m.val)[j.val]! (n * (if j.val < v.val then v.val - 1 else v.val) + i) B := by
        rw [s2, ox, ← e1]; congr 1; omega
      step with adds_spec W pr s 1#usize s1 c1 h2 (s3.trans rb.symm) as ⟨r, s', hr'⟩
      rcases hr' with ⟨rfl, d⟩ | ⟨y, rfl, d, h3⟩
      · simp only [branch_err, bind_tc_ok, passed_on]
        refine (spec_ok _).2 (.inr ⟨_, rfl, Take.refuse ?_⟩)
        rw [sumOf, Take.mapM_none _ _ (x := bytes s1.val) _ d]; · rfl
        exact List.mem_map.2 ⟨j.val, List.mem_filter.2 ⟨mem, by simpa using c⟩, part.symm⟩
      · simp only [branch_ok, bind_tc_ok]
        refine (spec_ok _).2 (.inl ⟨_, rfl, l ++ [y], ?_, by simpa using h3⟩)
        have d : decode ring 1 (bytes s1.val) = some y := d
        rw [mapM_some] at h1 ⊢
        rw [nx, elementsTo, List.filter_append, List.map_append, List.map_append, ← elementsTo, h1]
        rw [List.filter_cons_of_pos (by simpa using c)]
        simp only [List.filter_nil, List.map_cons, List.map_nil, List.map_append, ← part, d]
    · rename_i c
      have c : j.val = v.val := by simpa [nums] using c
      refine (spec_ok _).2 (.inl ⟨_, rfl, l, ?_, h2⟩)
      rw [nx, elementsTo, List.filter_append]
      simpa [c, elementsTo] using h1
  · rintro it it' s e ⟨l, h1, h2⟩
    simp only [relay.toward_ring_loop.body, e, bind_tc_ok]
    step with encodes_spec W pr s (count := 1) c1 h2 as ⟨b, hb⟩
    refine ⟨_, rfl, Take.accept ?_ hb⟩
    rw [List.take_of_length_le (by simp)] at h1
    rw [sumOf, h1]; rfl

theorem toward_one_spec {P : Plan} (hd : Degree (deg P)) (m : Messages) (senders : Slice Usize) (rings : Slice Ring) (v : Usize) {t : ℕ}
    (hr : ∀ x ∈ rings.val, CheckRing x) (hn : rings.val.length ≤ 6) (hv : v.val < t) (ht : t ≤ 32)
    (hs : Full m (nats senders.val) (eachBytes rings.val) t) :
    relay.toward_one m senders rings v ⦃ r => Matches (fun a b => bytes a.val = b ∧ a.val.length ≤ 7872) r
      (orElse .Malformed (toward P rings.val (nats senders.val) (owned m.val) v.val)) ⦄ := by
  have M := umax W
  unfold relay.toward_one relay.toward_one_loop
  step with elements_spec W rings hr (by omega) as ⟨each, he⟩
  have top : eachBytes rings.val ≤ 7872 := (eachBytes_le fun x hx => (hr x hx).ok).trans (by omega)
  let G : ℕ → Option Bytes := fun i => (sumOf rings.val[i]! 1 (elementsTo (owned m.val) (nats senders.val) (eachBytes rings.val) v.val
    (eachBytes (rings.val.take i)) (ringBytes rings.val[i]! 1))).map (encode (deg P) rings.val[i]!)
  have eG : toward P rings.val (nats senders.val) (owned m.val) v.val = ((List.range rings.val.length).mapM G).map List.flatten := rfl
  rw [eG]
  refine span_loop stepsSize _ (fun k out => out.val.length = eachBytes (rings.val.take k) ∧ ∃ L, (List.range k).mapM G = some L ∧ bytes out.val = L.flatten)
    _ _ _ _ ⟨rfl, [], rfl, rfl⟩ ?_ ?_
  · rintro k it it' out - hk e ⟨h1, L, h2, h3⟩
    have hk : k.val < rings.val.length := by simpa using hk
    simp only [relay.toward_one_loop.body, e, bind_tc_ok]
    step as ⟨ring, er⟩
    have er' : rings.val[k.val]! = ring := by rw [er, getElem!_pos rings.val _ hk]
    have pr := (hr ring (er ▸ List.getElem_mem hk)).ok
    have nx : eachBytes (rings.val.take (k.val + 1)) = eachBytes (rings.val.take k.val) + ringBytes ring 1 := by
      rw [eachBytes, List.take_add_one, List.getElem?_eq_getElem hk, ← er]; simp [eachBytes]
    have le := eachBytes_mono rings.val (k.val + 1)
    step with toward_ring_spec W m senders ring v each out.len pr he (i := eachBytes (rings.val.take k.val)) (by simpa using h1)
      (by omega) top hv ht hs as ⟨r, hr'⟩
    rcases Take.cases hr' with ⟨rfl, d⟩ | ⟨a, x, rfl, d, ha⟩
    · simp only [branch_err, bind_tc_ok, passed_on]
      refine (spec_ok _).2 (.inr ⟨_, rfl, Take.refuse ?_⟩)
      rw [Take.mapM_none _ _ (List.mem_range.2 hk) (by simp only [G, er', d]; rfl)]; rfl
    · simp only [branch_ok, bind_tc_ok]
      have la : a.val.length = ringBytes ring 1 := by rw [← bytes_length, length_of_decode' pr ha]
      step with extend_spec out (alloc.vec.Vec.deref a) (by rw [deref_val]; omega) as ⟨o, ho⟩
      refine .inl ⟨_, rfl, by rw [ho, List.length_append, deref_val]; omega, L ++ [bytes a.val], ?_, ?_⟩
      · rw [List.range_succ, List.mapM_append, h2]
        simp only [List.mapM_cons, G, er', d, Option.map_some, (encode_decode' hd pr ha).1]
        rfl
      · rw [ho, bytes_append, deref_val, h3]; simp
  · rintro it it' out e ⟨h1, L, h2, h3⟩
    simp only [relay.toward_one_loop.body, e, bind_tc_ok]
    rw [show max (0#usize).val rings.len.val = rings.val.length by simp] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, Take.accept (b := L.flatten) (by rw [h2]; rfl) ⟨h3, by rw [h1, List.take_length]; exact top⟩⟩

theorem toward_all_spec {P : Plan} (hd : Degree (deg P)) (m : Messages) (senders : Slice Usize) (rings : Slice Ring) (out : Messages) {t : ℕ}
    (hr : ∀ x ∈ rings.val, CheckRing x) (hn : rings.val.length ≤ 6) (ht : t ≤ 32) (hs : Full m (nats senders.val) (eachBytes rings.val) t)
    {R : ℕ → Bytes} (ho : owned out.val = (List.range t).map R) (hR : ∀ v < t, (R v).length < 2 ^ 62) :
    let T := toward P rings.val (nats senders.val) (owned m.val)
    relay.toward_all m senders rings out ⦃ r out' => (r = .Err .Malformed ∧ ∃ v < t, T v = none) ∨
      r = .Ok () ∧ (∀ v < t, (T v).isSome) ∧ owned out'.val = (List.range t).map fun v => R v ++ (T v).getD [] ⦄ := by
  have lo : out.val.length = t := by simpa using congrArg List.length ho
  unfold relay.toward_all relay.toward_all_loop
  generalize eT : toward P rings.val (nats senders.val) (owned m.val) = T
  refine span_loop stepsSize _ (fun k (x : Messages) => (∀ v < k, (T v).isSome) ∧
    owned x.val = (List.range t).map fun v => R v ++ if v < k then (T v).getD [] else []) _ _ _ _ ⟨nofun, by simpa using ho⟩ ?_ ?_
  · rintro v it it' x - hv e ⟨h1, h2⟩
    have hv : v.val < t := by simpa [lo] using hv
    simp only [relay.toward_all_loop.body, e, bind_tc_ok]
    step with toward_one_spec W hd m senders rings v hr hn hv ht hs as ⟨r, hr'⟩
    rw [eT] at hr'
    rcases Take.cases hr' with ⟨rfl, d⟩ | ⟨a, b, rfl, d, ha, la⟩
    · simp only [branch_err, bind_tc_ok, passed_on]
      exact (spec_ok _).2 (.inr ⟨_, rfl, .inl ⟨rfl, _, hv, d⟩⟩)
    · simp only [branch_ok, bind_tc_ok]
      refine append_spec W x v (alloc.vec.Vec.deref a) h2 hv (by simpa using hR _ hv) (by rw [deref_val]; omega)
        (f := fun s => ok (ControlFlow.cont (it', s))) fun y hy => (spec_ok _).2 (.inl ⟨_, rfl, fun u hu => ?_, ?_⟩)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hu with c | rfl
        · exact h1 u c
        · rw [d]; rfl
      · refine hy.trans (List.map_congr_left fun u _ => ?_)
        by_cases c : u = v.val
        · subst c; simp [d, ha]
        · simp [Function.update_of_ne c, show u < v.val + 1 ↔ u < v.val by omega]
  · rintro it it' x e ⟨h1, h2⟩
    simp only [relay.toward_all_loop.body, e, bind_tc_ok]
    rw [show max (0#usize).val out.len.val = t by simp [lo]] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, .inr ⟨rfl, h1, h2.trans (List.map_congr_left fun v hv => by rw [if_pos (List.mem_range.1 hv)])⟩⟩

theorem senders_spec {P : Plan} (c : relay.Relay) (m : Messages) (each : Usize) (join : Bool) (hp : c.plan = P)
    (ht : nats c.targets.val = allTargets P) (hm : m.val.length = (ranks P).length) (he : each.val ≤ 7872) :
    relay.Relay.senders c m each join ⦃ e =>
      let S := (ranks P).filter fun j => join || (preparers P).testBit (holder P j)
      Matches (fun a b => nats a.val = b) e (orElse .Malformed
        (if ∀ j ∈ ranks P, (owned m.val)[j]!.length = if j ∈ S then each.val * ((ranks P).length - 1) else 0 then some S else none)) ⦄ := by
  have M := umax W
  have lr : (ranks P).length = (allTargets P).length := List.length_range
  have lt : c.targets.val.length = (allTargets P).length := by rw [← ht, nats_length]
  have l32 : (allTargets P).length ≤ 32 := listed_le _
  let s : ℕ → Bool := fun j => join || (preparers P).testBit (holder P j)
  unfold relay.Relay.senders relay.Relay.senders_loop
  refine spec_bind (Pₘ := fun r => (r.1 = true ↔ ∀ j < (allTargets P).length,
    (owned m.val)[j]!.length = if s j then each.val * ((allTargets P).length - 1) else 0) ∧ nats r.2.val = (ranks P).filter s) ?_ ?_
  · refine index_loop _ (fun k (x : Plan × Bool × alloc.vec.Vec Usize) => x.1 = P ∧ (x.2.1 = true ↔ ∀ j < k,
      (owned m.val)[j]!.length = if s j then each.val * ((allTargets P).length - 1) else 0) ∧ nats x.2.2.val = (List.range k).filter s)
      _ _ _ _ (by simp) ⟨hp, by simp, rfl⟩ ?_ ?_
    · rintro j it it' ⟨p, good, l⟩ hj e ⟨rfl, h1, h2⟩
      dsimp only at h1 h2
      have hj' : j.val < c.targets.val.length := by simpa using hj
      have hj : j.val < (allTargets p).length := lt ▸ hj'
      simp only [relay.Relay.senders_loop.body, e, bind_tc_ok]
      refine spec_bind (Pₘ := fun r => r = (p, s j.val)) ?_ ?_
      · cases join
        · simp only [Bool.false_eq_true, if_false]
          step with cell_spec c.targets j hj' as ⟨i, hi⟩
          have ei : i.val = holder p j.val := by rw [hi, holder, ← ht, Residue.nats_get]
          have : i.val < 32 := ei ▸ (mem_listed.1 (by rw [holder, getElem!_pos (allTargets p) _ hj]; exact List.getElem_mem hj)).1
          step as ⟨i1, e1⟩
          simp only [lift, bind_tc_ok, spec_ok, Prod.mk.injEq, true_and, s, Bool.false_or, ← ei]
          have := bit_one (U := p.parties.preparers) (b := i1 &&& 1#u32) e1 rfl
          rw [Bool.eq_iff_iff, decide_eq_true_eq, UScalar.eq_equiv, this, preparers]
          cases p.parties.preparers.val.testBit i.val <;> simp
        · simp [s]
      rintro _ rfl
      step as ⟨x, ex⟩
      have ox : (owned m.val)[j.val]!.length = x.val.length := by rw [ex, owned_at (by omega), bytes_length]
      simp only [lift, bind_tc_ok]
      have fl := flag_val (s j.val)
      generalize UScalar.cast_fromBool .Usize (s j.val) = b at fl
      have b1 : b.val * each.val = if s j.val then each.val else 0 := by rw [fl]; split <;> simp
      have b2 : b.val * each.val ≤ 7872 := by rw [b1]; split <;> omega
      step as ⟨i2, e2⟩
      have lv : c.targets.len.val = (allTargets p).length := by simpa using lt
      step as ⟨i3, e3⟩
      have e3 : i3.val = (allTargets p).length - 1 := by rw [← lv]; exact e3
      have b3 : i2.val * i3.val ≤ 7872 * 32 := Nat.mul_le_mul (by omega) (by rw [e3]; exact (Nat.sub_le _ _).trans l32)
      step as ⟨i4, e4⟩
      have e4 : i4.val = if s j.val then each.val * ((allTargets p).length - 1) else 0 := by
        rw [e4, e2, b1, e3]; split <;> simp
      have g : (good && decide (x.len = i4)) = true ↔ ∀ u < j.val + 1,
          (owned m.val)[u]!.length = if s u then each.val * ((allTargets p).length - 1) else 0 := by
        rw [Bool.and_eq_true, h1, Nat.forall_lt_succ_right, ox, ← e4, decide_eq_true_eq, UScalar.eq_equiv, vec_len_val]
      have ll : l.val.length ≤ j.val := by
        rw [← nats_length, h2]; exact (List.length_filter_le ..).trans (by simp)
      split
      · rename_i d
        step as ⟨l', hl'⟩
        refine ⟨_, rfl, rfl, g, ?_⟩
        rw [List.range_succ, List.filter_append, ← h2]
        simp [hl', d, nats]
      · rename_i d
        refine (spec_ok _).2 ⟨_, rfl, rfl, g, ?_⟩
        rw [List.range_succ, List.filter_append, ← h2]
        simp [d]
    · rintro it it' ⟨p, good, l⟩ e ⟨-, h1, h2⟩
      simp only [relay.Relay.senders_loop.body, e, bind_tc_ok]
      rw [show c.targets.len.val = (allTargets P).length by simpa using lt] at h1 h2
      exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
  · rintro ⟨good, l⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    have iff : (∀ j ∈ ranks P, (owned m.val)[j]!.length = if j ∈ (ranks P).filter s then each.val * ((ranks P).length - 1) else 0) ↔
        good = true := by
      rw [h1, lr]
      refine forall_congr' fun j => ⟨fun g hj => ?_, fun g hj => ?_⟩
      · have hj' : j ∈ ranks P := List.mem_range.2 hj
        simpa only [List.mem_filter, hj', true_and] using g hj'
      · simpa only [List.mem_filter, hj, true_and] using g (List.mem_range.1 hj)
    cases good
    · exact (spec_ok _).2 (Take.refuse (if_neg (iff.not.2 nofun)))
    · exact (spec_ok _).2 (Take.accept (if_pos (iff.2 rfl)) h2)

theorem toward_spec {P : Plan} (h : Framed P) (c : relay.Relay) (m : Messages) (rings : Slice Ring) (join : Bool)
    (hp : c.plan = P) (ht : nats c.targets.val = allTargets P) (hm : m.val.length = (ranks P).length)
    (hr : ∀ x ∈ rings.val, CheckRing x) (hl : rings.val.length ≤ 6) :
    relay.Relay.toward c m rings join ⦃ e => Matches (fun a b => owned a.val = b) e (orElse .Malformed (exchange P rings.val
      ((ranks P).filter fun j => join || (preparers P).testBit (holder P j)) (owned m.val))) ⦄ := by
  have lt : c.targets.len.val = (allTargets P).length := by rw [← ht, nats_length, vec_len_val]
  have lr : (ranks P).length = (allTargets P).length := List.length_range
  unfold relay.Relay.toward exchange
  step with elements_spec W rings hr (by omega) as ⟨each, he⟩
  have top : eachBytes rings.val ≤ 7872 := (eachBytes_le fun x hx => (hr x hx).ok).trans (by omega)
  step with senders_spec W c m each join hp ht hm (by omega) as ⟨r, hs⟩
  rw [he] at hs
  rcases Take.cases hs with ⟨rfl, d⟩ | ⟨a, S, rfl, d, ha⟩
  · simp only [branch_err, bind_tc_ok, passed_on]
    refine (spec_ok _).2 (Take.refuse (if_neg fun g => ?_))
    rw [if_pos g] at d
    cases d
  · simp only [branch_ok, bind_tc_ok]
    split at d
    swap
    · cases d
    rename_i g
    cases d
    rw [if_pos g]
    step with fromElem_spec (core.clone.CloneallocvecVec core.clone.CloneU8) (alloc.vec.Vec.new U8) (vec_clone _) as ⟨out, ho⟩
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
    have full : Full m (nats (alloc.vec.Vec.deref a).val) (eachBytes rings.val) (allTargets P).length := by
      rw [deref_val, ha]
      intro j hj
      have hj' := List.mem_of_mem_filter hj
      have := List.mem_range.1 hj'
      exact ⟨this, by omega, by rw [g j hj', if_pos hj, lr]⟩
    have ho' : owned out.slice.val = (List.range (allTargets P).length).map fun _ => [] := by
      show owned out.val = _
      simp [owned, ho, lt, List.map_const']
    step with toward_all_spec W h.degree m (alloc.vec.Vec.deref a) rings out.slice hr hl (listed_le _) full ho' (by simp) as ⟨r, out', hr'⟩
    rw [deref_val, ha] at hr'
    rcases hr' with ⟨rfl, v, hv, d⟩ | ⟨rfl, d, hb⟩
    · simp only [branch_err, bind_tc_ok, passed_on]
      exact (spec_ok _).2 (Take.refuse (Take.mapM_none _ _ (List.mem_range.2 hv) d))
    · simp only [branch_ok, bind_tc_ok]
      refine (spec_ok _).2 (Take.accept (mapM_some.2 ?_) (by simpa using hb))
      rw [List.map_map]
      refine List.map_congr_left fun v hv => ?_
      obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 (d v (List.mem_range.1 hv))
      simp [e]

end Refine.SeedEngine.Batch.Proof.Relay

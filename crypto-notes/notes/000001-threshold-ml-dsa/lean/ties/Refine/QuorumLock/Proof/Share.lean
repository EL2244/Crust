import Refine.QuorumLock.Proof.Open
/-! # The module share -/
namespace Refine.QuorumLock
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Polynomial Finset Rust quorum_lock
variable {F : Type} [Field F] {U : F}
attribute [-step] Array.index_usize_spec Slice.index_usize_spec alloc.vec.Vec.index_usize_spec
open quorum_lock.vote (Vote)
open quorum_lock.share (Share)
open _root_.QuorumLock (mult)
variable {p : Params} {K T f : ℕ}

theorem place_lt {a b m n : ℕ} (ha : a < m) (hb : b < n) : a * n + b < m * n := by nlinarith

theorem Sized.bounds (h : Sized p K T f) : K ≤ 5 ∧ T ≤ 200 ∧ f < T ∧ (K + 1) * T ≤ 1200 ∧ (K + 1) * (f + 1) ≤ 1200 ∧
    (K + 1) * T * (f + 1) ≤ 240000 := by
  obtain ⟨v, rfl, rfl, rfl⟩ := h
  have := v.f_lt; have := v.most; have := v.terms
  have a : (p.terms.val + 1) * (p.n.val - p.f.val) ≤ 6 * 200 := Nat.mul_le_mul (by omega) (by omega)
  have b : (p.terms.val + 1) * (p.f.val + 1) ≤ 6 * 200 := Nat.mul_le_mul (by omega) (by omega)
  have c : (p.terms.val + 1) * (p.n.val - p.f.val) * (p.f.val + 1) ≤ 1200 * 200 := Nat.mul_le_mul a (by omega)
  omega

theorem reduced_of_pushed {l : List Elem} {P : ℕ → Elem → Prop} (h : ∀ j v, l[j]? = some v → Reduced v ∧ P j v) :
    ∀ a ∈ l, Reduced a := fun a ha => by
  obtain ⟨j, e⟩ := List.getElem?_of_mem ha
  exact (h j a e).1

theorem rows_at_spec (hU : Root U) (hp : Sized p K T f) (c : Slice Elem) (x : U32) (hx : x.val < 8380417)
    (hc : AllReduced c.val ((K + 1) * T * (f + 1))) : share.rows_at p c x ⦃ r => AllReduced r.val ((K + 1) * (f + 1)) ∧
      ∀ k ≤ K, ∀ e ≤ f, elem U r.val[k * (f + 1) + e]! =
        ∑ l ∈ range T, elem U c.val[(k * T + l) * (f + 1) + e]! * (x.val : F) ^ l ⦄ := by
  unfold share.rows_at share.rows_at_loop
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hp.bounds
  obtain ⟨v, h1, h2, h3⟩ := hp
  step as ⟨w, hw⟩
  step as ⟨i, hi⟩
  rw [h2] at hw; rw [h1] at hi
  step as ⟨_, _⟩
  step as ⟨j, hj⟩
  rw [h1] at hj
  step as ⟨n, hn⟩
  rw [hj, hw] at hn
  refine spec_mono (push_loop _ (fun m (a : Elem) => Reduced a ∧ elem U a =
    ∑ l ∈ range T, elem U c.val[(m / (f + 1) * T + l) * (f + 1) + m % (f + 1)]! * (x.val : F) ^ l) _ _ rfl
    (fun m it it' y hm e hy => ?_) fun it it' y e => ?_) fun r ⟨r1, r2⟩ => ?_
  · simp only [share.rows_at_loop.body, e, bind_tc_ok]
    have d1 : m.val / (f + 1) < K + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have d2 : m.val % (f + 1) < f + 1 := Nat.mod_lt _ (by omega)
    have d3 : ∀ l < T, (m.val / (f + 1) * T + l) * (f + 1) + m.val % (f + 1) < (K + 1) * T * (f + 1) :=
      fun l hl => place_lt (place_lt d1 hl) d2
    have d4 := d3 0 (by omega)
    have d5 : m.val / (f + 1) * T ≤ m.val / (f + 1) * T * (f + 1) := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.add_zero] at d4
    step as ⟨a, ha⟩
    refine spec_bind (t_spec p v) fun t ht => ?_
    rw [hw] at ha; rw [h2, h3] at ht
    have : a.val * t.val ≤ 240000 := by rw [ha, ht]; omega
    step as ⟨b, hb⟩
    rw [ha, ht] at hb
    have : b.val * w.val ≤ 240000 := by rw [hb, hw]; omega
    step as ⟨d, hd⟩
    step as ⟨g, hg⟩
    rw [hb, hw] at hd; rw [hw] at hg
    step as ⟨s, hs⟩
    refine spec_bind (t_spec p v) fun t' ht' => ?_
    rw [h2, h3] at ht'
    have d6 : ∀ l, s.val + l * w.val = (m.val / (f + 1) * T + l) * (f + 1) + m.val % (f + 1) := fun l => by
      rw [hs, hd, hg, hw]; ring
    refine spec_bind (eval_spec hU c s w t' x hx hc.2 fun l hl => by rw [d6, hc.1]; exact d3 l (ht' ▸ hl)) fun z ⟨z1, z2⟩ => ?_
    step as ⟨y', hy'⟩
    exact ⟨z, y', z1, by simpa only [d6, ht'] using z2, hy', rfl⟩
  · simp [share.rows_at_loop.body, e]
  · refine ⟨⟨r1.trans hn, reduced_of_pushed r2⟩, fun k hk e he => ?_⟩
    have := (pushed r2 (j := k * (f + 1) + e) (by rw [r1, hn]; exact place_lt (by omega) (by omega))).2
    rwa [Nat.mul_comm k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : e < f + 1), Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega : e < f + 1), Nat.add_zero, Nat.mul_comm (f + 1) k] at this

theorem columns_at_spec (hU : Root U) (hp : Sized p K T f) (c : Slice Elem) (x : U32) (hx : x.val < 8380417)
    (hc : AllReduced c.val ((K + 1) * T * (f + 1))) : share.columns_at p c x ⦃ r => AllReduced r.val ((K + 1) * T) ∧
      ∀ m < (K + 1) * T, elem U r.val[m]! = ∑ e ∈ range (f + 1), elem U c.val[m * (f + 1) + e]! * (x.val : F) ^ e ⦄ := by
  unfold share.columns_at share.columns_at_loop
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hp.bounds
  obtain ⟨v, h1, h2, h3⟩ := hp
  step as ⟨w, hw⟩
  step as ⟨i, hi⟩
  step as ⟨t, ht⟩
  rw [h2] at hw; rw [h1] at hi; rw [h2, h3] at ht
  step as ⟨_, _⟩
  step as ⟨j, hj⟩
  step as ⟨t', ht'⟩
  rw [h1] at hj; rw [h2, h3] at ht'
  step as ⟨n, hn⟩
  rw [hj, ht'] at hn
  refine spec_mono (push_loop _ (fun m (a : Elem) => Reduced a ∧ elem U a =
    ∑ e ∈ range (f + 1), elem U c.val[m * (f + 1) + e]! * (x.val : F) ^ e) _ _ rfl
    (fun m it it' y hm e hy => ?_) fun it it' y e => ?_) fun r ⟨r1, r2⟩ => ?_
  · simp only [share.columns_at_loop.body, e, bind_tc_ok]
    have d3 : ∀ l < f + 1, m.val * (f + 1) + l < (K + 1) * T * (f + 1) := fun l hl => place_lt (hn ▸ hm) hl
    have d4 := d3 0 (by omega)
    step as ⟨s, hs⟩
    rw [hw] at hs
    refine spec_bind (eval_spec hU c s _ w x hx hc.2 fun l hl => by simpa [hs, hc.1] using d3 l (hw ▸ hl)) fun z ⟨z1, z2⟩ => ?_
    step as ⟨y', hy'⟩
    exact ⟨z, y', z1, by simpa [hs, hw] using z2, hy', rfl⟩
  · simp [share.columns_at_loop.body, e]
  · exact ⟨⟨r1.trans hn, reduced_of_pushed r2⟩, fun m hm => (pushed r2 (by rw [r1, hn]; exact hm)).2⟩

theorem deal_refines' : DealRefines := by
  intro F _ U X K T f p inst seed c hU hp hX hc
  unfold share.deal share.deal_loop
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hp.bounds
  obtain ⟨v, h1, h2, h3⟩ := id hp
  have := v.most
  step as ⟨i, hi⟩
  step as ⟨t, ht⟩
  rw [h1] at hi; rw [h2, h3] at ht
  step as ⟨j, hj⟩
  step as ⟨w, hw⟩
  rw [hi, ht] at hj; rw [h2] at hw
  have : j.val * w.val ≤ 240000 := by rw [hj, hw]; exact b6
  step as ⟨n, hn⟩
  rw [hj, hw] at hn
  simp only [hash.coefficients, hX n hn, bind_tc_ok]
  refine spec_bind (push_loop _ (fun i (s : Share) => s.params = p ∧ s.instance = inst ∧ s.index.val = i ∧
    Holds U s fun (k : Fin (K + 1)) (l : Fin T) (e : Fin (f + 1)) => elem U c.val[(k.val * T + l.val) * (f + 1) + e.val]!) _ _ rfl
    (fun m it it' y hm e hy => ?_) fun it it' y e => ?_) fun r hr => ?_
  · simp only [share.deal_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    refine spec_bind (rows_at_spec hU hp _ x (by omega) (by simpa using hc)) fun rows ⟨r1, r2⟩ => ?_
    step as ⟨x', hx'⟩
    refine spec_bind (columns_at_spec hU hp _ x' (by omega) (by simpa using hc)) fun cols ⟨c1, c2⟩ => ?_
    step as ⟨y', hy'⟩
    refine ⟨⟨p, inst, m, rows, cols⟩, y', rfl, rfl, rfl, ⟨hp, ⟨v, hm, by rwa [h1, h2], by rwa [h1, h2, h3]⟩, fun k e => ?_,
      fun k l => ?_⟩, hy', rfl⟩
    · rw [r2 k (by omega) e (by omega), ← Fin.sum_univ_eq_sum_range, hx, deref_val]; rfl
    · rw [c2 _ (place_lt k.isLt l.isLt), ← Fin.sum_univ_eq_sum_range, hx', deref_val]; rfl
  · simp [share.deal_loop.body, e]
  · step
    exact hr

theorem store_refines' : StoreRefines := by
  refine ⟨fun s ⟨v, _, h1, h2⟩ => ?_, fun p inst i b v => ?_⟩
  · obtain ⟨-, -, -, b4, b5, -⟩ := Sized.bounds ⟨v, rfl, rfl, rfl⟩
    unfold share.Share.store
    step as ⟨n, hn⟩
    have := h1.1; have := h2.1
    refine spec_bind (encode_loop_spec s.rows _ h1.2 (by simp [alloc.vec.Vec.with_capacity]; scalar_tac)) fun o ho => ?_
    have := congrArg List.length ho
    simp [alloc.vec.Vec.with_capacity, elemBytes_length] at this ho
    refine spec_mono (encode_loop_spec s.columns _ h2.2 (by scalar_tac)) fun r hr => ?_
    rw [hr, ho, elemBytes_append]
  · obtain ⟨-, -, -, b4, b5, -⟩ := Sized.bounds ⟨v, rfl, rfl, rfl⟩
    have := v.f_lt; have := v.terms; have := v.most
    have sum : 26 * (p.terms.val + 1) * (p.n.val + 1) =
        26 * ((p.terms.val + 1) * (p.f.val + 1)) + 26 * ((p.terms.val + 1) * (p.n.val - p.f.val)) := by
      rw [← Nat.mul_add, ← Nat.mul_add, Nat.mul_assoc]; congr 2; omega
    have bad : ∀ {P : Prop}, (∀ s : Share, s.params = p → s.index = i → Formed s →
        bytes b.val ≠ elemBytes s.rows.val ++ elemBytes s.columns.val) →
        (ok (.Err .Malformed) : Result (core.result.Result Share Abort)) ⦃ r => (∀ e, r = .Err e → e = .Malformed) ∧ ∀ s, r = .Ok s ↔
          s.params = p ∧ s.instance = inst ∧ s.index = i ∧ Formed s ∧ bytes b.val = elemBytes (s.rows.val ++ s.columns.val) ⦄ :=
      fun h => (spec_ok _).2 ⟨by simp, fun s => ⟨by simp, fun ⟨a, _, c, d, e⟩ => absurd (elemBytes_append _ _ ▸ e) (h s a c d)⟩⟩
    unfold share.Share.load field.BYTES
    split
    · exact bad (P := True) fun s a c d => absurd d.2.1 (by rw [a, c]; scalar_tac)
    step as ⟨n, hn⟩
    split
    · refine bad (P := True) fun s a c d e => ?_
      have := congrArg List.length e
      simp [elemBytes_length, d.2.2.1.1, d.2.2.2.1, a] at this
      scalar_tac
    have hl : b.val.length = n.val := by scalar_tac
    step as ⟨k, hk⟩
    step as ⟨w, hw⟩
    step as ⟨m, hm⟩
    rw [hk, hw] at hm
    have cut : ∀ s : Share, s.params = p → Formed s → bytes b.val = elemBytes s.rows.val ++ elemBytes s.columns.val →
        elemBytes s.rows.val = bytes (b.val.take (26 * m.val)) ∧ elemBytes s.columns.val = bytes (b.val.drop (26 * m.val)) :=
      fun s a d e => by
        rw [← List.take_append_drop (26 * m.val) b.val, bytes_append] at e
        exact List.append_inj e.symm (by simp [elemBytes_length, d.2.2.1.1, a]; omega)
    step as ⟨o, ho⟩
    simp only [UScalar.ofNatCore_val_eq, List.drop_zero] at ho
    cases o with
    | none => exact bad (P := True) fun s a c d e => by simpa using (ho _).2 ⟨by simpa [a, hm] using d.2.2.1, (cut s a d e).1⟩
    | some rows =>
      step as ⟨z, hz⟩
      step as ⟨k', hk'⟩
      step as ⟨t, ht⟩
      step as ⟨m', hm'⟩
      rw [hk', ht] at hm'
      step as ⟨o', ho'⟩
      rw [hz, List.take_of_length_le (by simp; omega)] at ho'
      cases o' with
      | none =>
        exact spec_bind (wipe_spec rows) fun _ _ => bad (P := True) fun s a c d e => by
          simpa using (ho' _).2 ⟨by simpa [a, hm'] using d.2.2.2, (cut s a d e).2⟩
      | some cols =>
        obtain ⟨r1, r2⟩ := (ho _).1 rfl
        obtain ⟨c1, c2⟩ := (ho' _).1 rfl
        simp only [spec_ok]
        refine ⟨by simp, fun s => ⟨?_, fun ⟨a, a', c, d, e⟩ => ?_⟩⟩
        · rintro ⟨⟩
          exact ⟨rfl, rfl, rfl, ⟨v, by scalar_tac, hm ▸ r1, hm' ▸ c1⟩, by
            rw [elemBytes_append, r2, c2, ← bytes_append, List.take_append_drop]⟩
        · obtain ⟨e1, e2⟩ := cut s a d (elemBytes_append _ _ ▸ e)
          have e3 := (ho _).2 ⟨by simpa [a, hm] using d.2.2.1, e1⟩
          have e4 := (ho' _).2 ⟨by simpa [a, hm'] using d.2.2.2, e2⟩
          cases s
          simp only [Option.map_some, Option.some_inj] at *
          rw [a, a', c, alloc.vec.Vec.ext _ _ e3, alloc.vec.Vec.ext _ _ e4]

theorem mix_spec (hU : Root U) (c : Slice Elem) (n : Usize) (a : Std.Array Elem 5#usize) (k : Usize) (α : Fin K → F)
    (hk : k.val = K) (hK : K ≤ 5) (hc : AllReduced c.val ((K + 1) * n.val))
    (ha : ∀ j : Fin K, Reduced a.val[j.val]! ∧ elem U a.val[j.val]! = α j) : share.mix c n a k ⦃ r => AllReduced r.val n.val ∧
      ∀ m < n.val, elem U r.val[m]! = ∑ j : Fin (K + 1), mult α j * elem U c.val[j.val * n.val + m]! ⦄ := by
  unfold share.mix share.mix_loop
  refine spec_mono (push_loop _ (fun m (x : Elem) => Reduced x ∧
    elem U x = ∑ j : Fin (K + 1), mult α j * elem U c.val[j.val * n.val + m]!) _ _ rfl
    (fun m it it' y hm e hy => ?_) fun it it' y e => ?_) fun r ⟨r1, r2⟩ =>
      ⟨⟨r1, reduced_of_pushed r2⟩, fun m hm => (pushed r2 (r1 ▸ hm)).2⟩
  · simp only [share.mix_loop.body, e, bind_tc_ok, share.mix_one, share.mix_one_loop, bind_assoc_eq]
    have d : ∀ j < K + 1, j * n.val + m.val < c.val.length := fun j hj => hc.1 ▸ place_lt hj hm
    have d0 := d 0 (by omega)
    rw [Nat.zero_mul, Nat.zero_add] at d0
    step as ⟨s, hs⟩
    refine spec_bind (index_loop _ (fun j (x : Elem) => Reduced x ∧ elem U x = elem U c.val[m.val]! +
      ∑ i ∈ range j, elem U a.val[i]! * elem U c.val[(i + 1) * n.val + m.val]!)
      (fun x : Elem => Reduced x ∧ elem U x = ∑ j : Fin (K + 1), mult α j * elem U c.val[j.val * n.val + m.val]!) _ _ _ (by simp)
      ⟨hs ▸ hc.2 _ (get_mem d0), by simp [hs]⟩ ?_ ?_) fun x hx => ?_
    · rintro j it it' x hj e ⟨h1, h2⟩
      simp only [share.mix_one_loop.body, e, bind_tc_ok]
      have d1 := d (j.val + 1) (by omega)
      step as ⟨i, hi⟩
      rw [← hi] at d1
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      rw [← hi1, ← hi2] at d1
      step as ⟨u, hu⟩
      step as ⟨w, hw⟩
      have := hu ▸ hc.2 _ (get_mem d1)
      have := hw ▸ (ha ⟨j.val, hk ▸ hj⟩).1
      step as ⟨z, hz, hz'⟩
      exact ⟨_, rfl, hz, by rw [hz', h2, sum_range_succ, hu, hw, hi2, hi1, hi]; ring⟩
    · rintro it it' x e ⟨h1, h2⟩
      simp only [share.mix_one_loop.body, e, bind_tc_ok, spec_ok]
      refine ⟨_, rfl, h1, ?_⟩
      rw [h2, Fin.sum_univ_succ, hk, ← Fin.sum_univ_eq_sum_range]
      simp [mult, ← fun j => (ha j).2]
    · step as ⟨y', hy'⟩
      exact ⟨x, y', hx.1, hx.2, hy', rfl⟩
  · simp [share.mix_loop.body, e]

theorem erased_spec (seed : Seed) : share.erased seed ⦃ r => (r ↔ ∀ x ∈ seed.val, x = 0#u8) ⦄ := by
  unfold share.erased share.erased_loop
  refine spec_bind (index_loop _ (fun k (w : U8) => w.val = 0 ↔ ∀ j < k, seed.val[j]! = 0#u8)
    (fun w : U8 => w.val = 0 ↔ ∀ j < 32, seed.val[j]! = 0#u8) _ _ _ (by simp) (by simp) ?_ ?_) fun w hw => (spec_ok _).2 ?_
  · intro k it it' w hk e h
    simp only [share.erased_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    simp only [lift, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, Nat.or_eq_zero_iff, h, hx, Nat.forall_lt_succ_right]
    exact and_congr_right fun _ => ⟨fun q => UScalar.eq_of_val_eq q, congrArg _⟩
  · intro it it' w e h
    simp only [share.erased_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  rw [decide_eq_true_eq, show w = 0#u8 ↔ w.val = 0 from ⟨congrArg _, fun q => UScalar.eq_of_val_eq q⟩, hw]
  have l : seed.val.length = 32 := by simp
  refine ⟨fun h x m => ?_, fun h j hj => h _ (get_mem (by omega))⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
  rw [← getElem!_pos seed.val j hj]; exact h j (l ▸ hj)

theorem vote_spec [X : Ext] {H : Hashes F} {α : Fin K → F} {s : Share} (m x : Slice U8) (seed : Seed) (hU : Root U)
    (hX : Plays U X s.params H) (hs : Formed s) (h1 : s.params.terms.val = K) (hα : Mults U X (H.digest s.instance m.val) α) :
    s.vote m x seed ⦃ r => match r with
      | .Ok v => x.val.length = s.params.payload.val ∧ (∃ y ∈ seed.val, y ≠ 0#u8) ∧ (AllReduced v.row.val (s.params.f.val + 1) ∧
          v.tags.val.length = s.params.tag.val * s.params.n.val ∧ v.ciphertext.val.length = s.params.payload.val) ∧
          Locks U H s α (H.digest s.instance m.val) x.val seed v
      | .Err e => e = .Malformed ∧ (x.val.length ≠ s.params.payload.val ∨ ∀ y ∈ seed.val, y = 0#u8) ⦄ := by
  obtain ⟨v, hi, hr, hc⟩ := hs
  obtain ⟨b1, b2, b3, -⟩ := Sized.bounds ⟨v, h1, rfl, rfl⟩
  have := v.most
  rw [h1] at hr hc
  unfold Locks
  generalize h2 : s.params.f.val = f at *
  generalize h3 : s.params.n.val - f = T at *
  generalize hd : H.digest s.instance m.val = d at *
  unfold share.Share.vote share.Share.vote_loop
  dsimp only
  split
  · simp only [spec_ok, true_and]
    exact .inl (by scalar_tac)
  have hx : x.val.length = s.params.payload.val := by scalar_tac
  refine spec_bind (erased_spec seed) fun z hz => ?_
  split
  · exact (spec_ok _).2 ⟨rfl, .inr (hz.1 ‹_›)⟩
  have nz : ∃ y ∈ seed.val, y ≠ 0#u8 := by
    by_contra c
    exact ‹¬ z = true› (hz.2 fun y m => by_contra fun ne => c ⟨y, m, ne⟩)
  refine number_spec s.index (by omega) _ _ fun i hi' => ?_
  simp only [hash.digest, hX.digest, hd, hash.salt, hX.salt, bind_tc_ok]
  refine spec_bind hα fun a ha => ?_
  step as ⟨w, hw⟩
  rw [h2] at hw
  refine spec_bind (mix_spec hU _ w a _ α h1 b1 (by simpa [hw] using hr) ha) fun row ⟨r1, r2⟩ => ?_
  step as ⟨t, ht⟩
  rw [h2, h3] at ht
  refine spec_bind (mix_spec hU _ t a _ α h1 b1 (by simpa [ht] using hc) ha) fun col ⟨c1, c2⟩ => ?_
  rw [hw, deref_val] at r2; rw [ht, deref_val] at c2; rw [hw] at r1; rw [ht] at c1
  have mixes : ∀ {n} {l o : List Elem}, o.length = n →
      (∀ m < n, elem U o[m]! = ∑ j : Fin (K + 1), mult α j * elem U l[j.val * n + m]!) →
      ∀ b, (poly U o).eval b = mixedAt U l n α b := fun {n l o} h1 h2 b => by
    rw [eval_poly, h1, ← Fin.sum_univ_eq_sum_range fun e => elem U o[e]! * b ^ e, mixedAt]
    simp only [h2 _ (Fin.isLt _), sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun e _ => by ring
  have hrow := mixes r1.1 r2
  have hcol := mixes c1.1 c2
  generalize mixedAt U s.columns.val T α = G at *
  have hkey : elem U col.val[0]! = G 0 := by
    obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
    rw [← hcol, eval_poly, c1.1, sum_range_succ']; simp
  have hb : s.params.tag.val * s.params.n.val ≤ 32 * 200 := Nat.mul_le_mul v.tag v.most
  step as ⟨_, _⟩
  let I (k : ℕ) (r : alloc.vec.Vec U8) : Prop := r.val.length = k * s.params.tag.val ∧ ∀ j < k,
    (r.val.drop (j * s.params.tag.val)).take s.params.tag.val = H.tag d (H.salt seed i.val d x.val) i.val (j + 1) (G (pt j))
  refine spec_bind (index_loop _ I (I s.params.n.val) _ _ _ (by simp)
    ⟨by simp [alloc.vec.Vec.with_capacity], by simp⟩ ?_ fun it it' r e h => ?_) fun tags ⟨t1, t2⟩ => ?_
  · rintro j it it' r hj e ⟨t1, t2⟩
    simp only [share.Share.vote_loop.body, e, bind_tc_ok]
    refine spec_bind (t_spec _ v) fun t' ht' => ?_
    step as ⟨y, hy⟩
    refine spec_bind (eval_at hU _ t' y j.val (by simp [c1.1, ht', h2, h3]) (by omega) hy (by simpa using c1.2))
      fun z ⟨z1, z2⟩ => number_spec j (by omega) _ _ fun j' hj' => spec_bind (hX.tag _ _ i j' z z1) fun g ⟨g1, g2⟩ => ?_
    have : j.val * s.params.tag.val ≤ 200 * 32 := Nat.mul_le_mul (by omega) v.tag
    have := v.tag
    step as ⟨r', hr'⟩
    · simp; scalar_tac
    rw [deref_val] at hr' z2
    refine ⟨_, rfl, by simp [hr', t1, g2, Nat.succ_mul], fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | rfl
    · have : (k + 1) * s.params.tag.val ≤ j.val * s.params.tag.val := Nat.mul_le_mul_right _ c
      rw [Nat.succ_mul] at this
      rw [hr', List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega), t2 k c]
    · rw [hr', ← t1, List.drop_left, ← g2, List.take_length, g1, hj', z2, hcol]
  · simp only [share.Share.vote_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨r, rfl, h⟩
  have := c1.1
  step as ⟨key, hk⟩
  have kr : Reduced key := hk ▸ c1.2 _ (get_mem (show 0 < col.val.length by omega))
  simp only [hash.check, hX.check _ _ _ _ kr, bind_tc_ok]
  step as ⟨key', hk'⟩
  rw [hk', ← hk]
  refine spec_bind (hX.pad _ _ i key kr) fun g ⟨g1, g2⟩ => ?_
  step as ⟨ct, hct⟩
  refine spec_bind (wipe_spec _) fun _ _ => (spec_ok _).2 ?_
  replace hk : elem U key = G 0 := by rw [hk]; exact hkey
  exact ⟨hx, nz, r1, by rw [t1, Nat.mul_comm], by simp [hct, xor, g2, hx], by rw [hi'], hrow, fun j hj => hi' ▸ t2 j hj,
    by rw [← hi', ← hk], by rw [← hi', ← hk, ← g1]; exact hct⟩

theorem lock_refines' : LockRefines := by
  intro F _ U X H K α s m x seed hU hX hs hK d hα
  have hv := vote_spec m x seed hU hX hs hK hα
  refine ⟨spec_mono hv fun r hr => ?_, ?_⟩
  · cases r with
    | Err e => exact hr
    | Ok v =>
      obtain ⟨b, -, hb⟩ := spec_imp_exists (vote_encode_spec hs.1 v hr.2.2.1.1 hr.2.2.1.2.1 hr.2.2.1.2.2)
      exact ⟨hr.1, hr.2.1, ⟨_, hb⟩, hr.2.2.2⟩
  · unfold share.Share.lock
    refine spec_bind hv fun r hr => ?_
    cases r with
    | Err e =>
      simpa [core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using hr
    | Ok v =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      exact spec_bind (vote_encode_spec hs.1 v hr.2.2.1.1 hr.2.2.1.2.1 hr.2.2.1.2.2) fun b hb =>
        (spec_ok _).2 ⟨hr.1, hr.2.1, v, hb, hr.2.2.2⟩

theorem share_mixes' : ShareMixes := fun F _ U K T f Φ α s hs b => by
  simp only [mixedAt, mixed, hs.rows, hs.columns, sum_mul]
  exact ⟨sum_congr rfl fun k _ => congrArg _ sum_comm,
    sum_congr rfl fun k _ => congrArg _ (sum_congr rfl fun l _ => sum_congr rfl fun e _ => by ring)⟩

/-- The lock on a dealt share. -/
theorem lock_dealt [X : Ext] {H : Hashes F} {Φ : Coeffs F K T f} {α : Fin K → F} {s : Share} (m x : Slice U8) (seed : Seed)
    (hU : Root U) (hX : Plays U X s.params H) (hs : Holds U s Φ) (hα : Mults U X (H.digest s.instance m.val) α) :
    s.lock m x seed ⦃ r => match r with
      | .Ok b => x.val.length = s.params.payload.val ∧ (∃ y ∈ seed.val, y ≠ 0#u8) ∧ ∃ v, Sent s.params b.val v ∧
          v.salt = H.salt seed (s.index.val + 1) (H.digest s.instance m.val) x.val ∧
          Casts U H s.params (mixed Φ α (pt s.index.val)) (mixed Φ α · (pt s.index.val)) (H.digest s.instance m.val)
            s.index.val x.val v
      | .Err e => e = .Malformed ∧ (x.val.length ≠ s.params.payload.val ∨ ∀ y ∈ seed.val, y = 0#u8) ⦄ := by
  have := (lock_refines' F U H K α s m x seed hU hX hs.formed hs.sized.2.1 hα).2
  obtain ⟨-, -, h2, h3⟩ := hs.sized
  simp only [Locks, h2, h3] at this
  rwa [show mixedAt U s.rows.val (f + 1) α = _ from funext fun b => (share_mixes' F U K T f Φ α s hs b).1,
    show mixedAt U s.columns.val T α = _ from funext fun b => (share_mixes' F U K T f Φ α s hs b).2] at this

theorem parts_refine' : PartsRefine := by
  refine ⟨fun p v => ⟨rfl, rfl, t_spec p v, vote_len_spec p v, share_len_spec p v⟩, fun p b v hp h => ?_,
    fun F _ U X H p b v d i j l hU hp hX h hl => ⟨?_, ?_⟩⟩
  · exact spec_mono (vote_encode_spec hp v h.1 h.2.1 h.2.2.1) fun r hr => bytes_injective (hr.2.2.2.trans h.2.2.2.symm)
  · by_cases hi : i.val < 200
    · simpa only [hi, true_and] using passes_spec hU hX v d i l hi hl
    · unfold vote.Vote.passes MAX_N
      rw [if_pos (by scalar_tac)]
      simp [hi]
  · by_cases hi : i.val < p.n.val ∧ j.val < p.n.val
    · refine spec_mono (rejects_spec hU hp hX v d i j l hi.1 hi.2 hl h.2.1) fun r hr => ?_
      rw [← Bool.not_eq_true, hr]
      simp [hi]
    · unfold vote.Vote.rejects
      split
      · simp; scalar_tac
      · rw [if_pos (by scalar_tac)]
        simp; scalar_tac

open _root_.QuorumLock hiding Params Vote in
theorem lock_is_step' : LockIsStep := by
  intro P U X H R w st Φ s i g x share m payload hU hX hs hinst hi hn hp hφ hψ hv nz d hd hT
  have mix : ∀ a b, P.combined (asFunctions Φ) (w.φ s) (w.H (s, g)) a b = mixed Φ (w.H (s, g)) a b := fun a b => by
    simp [_root_.QuorumLock.Params.combined, _root_.QuorumLock.Params.Phi, asFunctions, mixed, hφ]
  have hα := hT.mults
  have e1 := hT.salt; have e2 := hT.tag; have e3 := hT.check; have e4 := hT.pad
  simp only [Reading.entry, hd] at hα e1 e2 e3 e4
  refine spec_mono (lock_dealt (α := w.H (s, g)) m payload _ hU hX hs (hinst ▸ hα)) fun r hr => ?_
  cases r with
  | Err e => exact (hr.2.elim (· hp.1) fun z => let ⟨y, m, ne⟩ := nz; ne (z y m)).elim
  | Ok b =>
    obtain ⟨-, -, v, h1, h2, h3⟩ := hr
    rw [hi, hinst] at h2 h3
    rw [e1 _ _ _ _ hp] at h2
    refine ⟨b, _, rfl, by simp only [World.step, hψ, hv]; rfl, v, h1, h2, fun y => ?_, ?_, ?_, fun j => ?_⟩
    · rw [h3.row, ← R.point, ← mix]
    · rw [h3.check, h2, e3, ← R.point, ← mix]; rfl
    · obtain ⟨l, k, e⟩ := hp
      rw [h3.ciphertext, h2, e4, ← R.point, ← mix, R.add, e, xor, xor, List.take_zipWith, List.take_left' l]; rfl
    · rw [h3.tags _ (hn j), h2, e2, ← R.point, ← R.point, ← mix]
      simp only [World.step, hψ, hv, Function.update_self]; rfl

end Refine.QuorumLock

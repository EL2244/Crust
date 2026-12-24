import Refine.Stateless.Proof.Total.AdderLin
import Refine.Stateless.Proof.Total.AdderPlan
/-! # Openings, and the lists that products multiply -/
noncomputable section
namespace Refine.Stateless.Total
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust nunatak_stateless
open Refine.Nunatak (vec_read slice_read vec_write set_at zeros clone32 clone64)

theorem share_spec (a : adder.Adder) {n L : ℕ} (h : Loose a n) (x : adder.Lin) (k : Usize) (hk : k.val < 2) (c : Has a.role k.val)
    (hd : a.role ≠ .Dealer) (hx : LinOk a.role a.words.val a.wires.val.length L x) :
    adder.Adder.share a x k ⦃ r => r.val.length = a.words.val ⦄ := by
  obtain ⟨-, -, x3, x4⟩ := hx
  obtain ⟨x4, x5, x6⟩ := x4 hd
  unfold adder.Adder.share
  refine spec_bind (Pₘ := fun p : adder.Adder × adder.Lin × Words => p.1 = a ∧ p.2.1 = x ∧ p.2.2.val.length = a.words.val) ?_ ?_
  · split
    · rw [clone_w, bind_tc_ok]; exact (spec_ok _).2 ⟨rfl, rfl, x6⟩
    · step with zeros _ clone64 as ⟨o, eo⟩
      simp [eo]
  rintro ⟨a1, x1, o⟩ ⟨e1, e2, lo⟩
  obtain rfl : a1 = a := e1
  obtain rfl : x1 = x := e2
  simp only [Std.uncurry_apply_pair]
  unfold adder.Adder.share_loop0
  refine index_loop _ (fun _ (r : Words) => r.val.length = a1.words.val) _ _ _ _ (by simp) lo ?_ ?_
  · intro t it it' r ht e lr
    have ht : t.val < x1.wires.val.length := by simpa using ht
    simp only [adder.Adder.share_loop0.body, e, bind_tc_ok]
    step with vec_at x1.wires t ht as ⟨i, hi⟩
    refine wire_half _ h i k (x3 i hi) hk c _ fun v lv => ?_
    step with vec_at x1.coefs t (by omega) as ⟨u, hu⟩
    have lu := x5 u hu
    unfold adder.Adder.share_loop0_loop0
    refine spec_bind (index_loop _ (fun _ (r : Words) => r.val.length = a1.words.val) (fun r : Words => r.val.length = a1.words.val)
      _ _ _ (by simp) lr ?_ ?_) fun r' l' => (spec_ok _).2 ⟨_, rfl, l'⟩
    · intro w jt jt' s hw e' ls
      simp only [adder.Adder.share_loop0_loop0.body, e', bind_tc_ok]
      step with vec_read v w (by omega) as ⟨_⟩
      step with vec_read u w (by omega) as ⟨_⟩
      step as ⟨_⟩
      step with vec_write s w (by omega) as ⟨_, back, _, hb⟩
      step as ⟨_⟩
      exact ⟨_, rfl, by simp [hb, ls]⟩
    · intro jt jt' s e' ls
      simp only [adder.Adder.share_loop0_loop0.body, e', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, ls⟩
  · intro it it' r e lr
    simp only [adder.Adder.share_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lr⟩

theorem masked_share_spec (a : adder.Adder) {n L : ℕ} (h : Loose a n) (x : adder.Lin) (m k : Usize) (hk : k.val < 2)
    (c : Has a.role k.val) (hd : a.role ≠ .Dealer) (hx : LinOk a.role a.words.val a.wires.val.length L x)
    (hm : m.val < a.wires.val.length) : adder.Adder.masked_share a x m k ⦃ r => r.val.length = a.words.val ⦄ := by
  unfold adder.Adder.masked_share adder.Adder.masked_share_loop
  refine spec_bind (share_spec a h x k hk c hd hx) fun o lo => ?_
  refine index_loop _ (fun _ (r : Words) => r.val.length = a.words.val) _ _ _ _ (by simp) lo ?_ ?_
  · intro w it it' r hw e lr
    simp only [adder.Adder.masked_share_loop.body, e, bind_tc_ok]
    refine wire_half _ h m k hm hk c _ fun v lv => ?_
    step with vec_read v w (by omega) as ⟨_⟩
    step with vec_write r w (by omega) as ⟨_, back, _, hb⟩
    step as ⟨_⟩
    exact ⟨_, rfl, by simp [hb, lr]⟩
  · intro it it' r e lr
    simp only [adder.Adder.masked_share_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lr⟩

theorem to_vec_w (s : Slice U64) : alloc.slice.Slice.to_vec core.clone.CloneU64 s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (Slice.clone_spec (s := s) (clone := core.clone.CloneU64.clone) fun _ _ => rfl)
  simp [alloc.slice.Slice.to_vec, e, ← h]

theorem say_half_spec (a : adder.Adder) {n L : ℕ} {f : ℕ → ℕ → ℕ} (h : Loose a n) (hr : Rels a.words.val f a.rel) (x : adder.Lin)
    (m k : Usize) (hk : k.val < 2) (c : Has a.role k.val) (hx : LinOk a.role a.words.val a.wires.val.length L x)
    (hm : m.val < a.wires.val.length) (hL : L ≤ 64) (hf : ∀ j, f (1 + k.val) j < 2 ^ 19) :
    adder.Adder.say_half a x m k ⦃ o a' => (∃ t, a' = { a with rel := t } ∧
      Rels a.words.val (fun i j => if i = 1 + k.val then f i j + (L + 1) else f i j) t) ∧
      (if a.role = .Dealer then o.val.length = 0 else o.val.length = a.words.val) ⦄ := by
  have f1 := first_val
  have := usize_big
  have := hf 0
  have := hf 1
  unfold adder.Adder.say_half adder.Adder.say_half_loop
  refine spec_bind (index_loop _ (fun i (v : alloc.vec.Vec Words) => v.val.length = i ∧ All a.words.val v.val)
    (fun p : adder.Adder × alloc.vec.Vec Words => p.1 = a ∧ p.2.val.length ≤ L ∧ All a.words.val p.2.val) _ _ _ (by simp)
    ⟨by simp [alloc.vec.Vec.with_capacity], by simpa [alloc.vec.Vec.with_capacity] using All.nil⟩ ?_ ?_) ?_
  · rintro t it it' v ht e ⟨lv, hv⟩
    have ht : t.val < x.wires.val.length := by simpa using ht
    have := hx.1
    simp only [adder.Adder.say_half_loop.body, e, bind_tc_ok, clone_w]
    step with vec_at x.wires t ht as ⟨i, hi⟩
    refine wire_half _ h i k (hx.2.2.1 i hi) hk c _ fun u lu => ?_
    step with push_to v u (by omega) as ⟨v', ev⟩
    exact ⟨_, rfl, by simp [ev, lv], ev ▸ hv.concat lu⟩
  · rintro it it' v e ⟨lv, hv⟩
    simp only [adder.Adder.say_half_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by have := hx.1; simp at lv; dsimp only; omega, hv⟩
  rintro ⟨a1, fs⟩ ⟨e1, lf, hfs⟩
  obtain rfl : a1 = a := e1
  dsimp only at lf hfs
  simp only [Std.uncurry_apply_pair, clone_w, clone_ws, role_eq, bind_tc_ok]
  refine wire_half _ h m k hm hk c _ fun u lu => ?_
  step as ⟨i, ei⟩
  rw [f1] at ei
  step with pair_put a1.rel i (by simp; omega) as ⟨b, back, eb, hb⟩
  step with pair_put b 0#usize (by simp) as ⟨r, back1, er, hb1⟩
  refine spec_bind (rel_push r fs u (n := f i.val 0) (c := L + 1) (by rw [er, eb]; exact hr _ (by omega) _ (by omega)) hfs lu
    (by omega) (by omega) (by rw [ei]; omega)) fun r1 h1 => ?_
  have t1 := hr.put (by omega) (by omega) h1 (hb (back1 r1)) (eb ▸ hb1 r1)
  split
  · rename_i d
    have d := of_decide_eq_true d
    exact (spec_ok _).2 ⟨⟨_, rfl, t1.mono fun p _ q _ => by split_ifs <;> simp_all⟩, by simp [d]⟩
  · rename_i d
    have d : a1.role ≠ .Dealer := fun k => d (decide_eq_true k)
    refine spec_bind (masked_share_spec { a1 with rel := back (back1 r1) } (h.rel _) x m k hk c d hx hm) fun o lo => ?_
    refine spec_bind (Pₘ := fun v : Words => v.val.length = a1.words.val) ?_ fun li ll => ?_
    · unfold adder.linear_part
      split
      · exact xor_w _ _ lo (hx.2.2.2 d).2.2
      · exact spec_mono (to_vec_w _) fun v e => by simpa [e] using lo
    step as ⟨j, ej⟩
    rw [f1] at ej
    refine table_push (c := L + 1) _ t1 j 1#usize (by omega) (by simp) x.coefs li (hx.2.2.2 d).2.1 ll (hx.2.1.trans (by omega))
      (by omega) (by rw [ej, ei]; simp; omega) (fun t => ok (o, { a1 with rel := t })) fun t ht => ?_
    refine (spec_ok _).2 ⟨⟨_, rfl, ht.mono fun p _ q _ => ?_⟩, by simpa [d] using lo⟩
    have : (1#usize).val = 1 := rfl
    split_ifs <;> simp_all

/-- The fields that an opening leaves alone. -/
def Said (a a' : adder.Adder) : Prop := Core { a with pending := a'.pending } a'
theorem say_spec (a : adder.Adder) {n L c M : ℕ} (h : Fit a n) (hn : n < 2 ^ 18) (x : adder.Lin) (hL : L ≤ M) (hM : M ≤ 64)
    (hx : LinOk a.role a.words.val a.wires.val.length L x) (hp : Pending (still a) a.wires.val.length c M) (hc : c < 2 ^ 10) :
    adder.Adder.say a x ⦃ o a' => o.val.length ≤ 1536 ∧ Fit a' (n + (L + 1)) ∧ Said a a' ∧
      Pending (still a') a'.wires.val.length (c + 1) M ⦄ := by
  have := h.1.words
  unfold adder.Adder.say adder.Adder.say_loop
  refine spec_bind (mask_spec a h.1 (by omega)) ?_
  rintro ⟨m, b⟩ ⟨hm, hb, cb, eb⟩
  simp only [Std.uncurry_apply_pair]
  have r1 := cb.role
  have r2 := cb.words
  refine spec_bind (index_loop _ (fun k (p : adder.Adder × Words) => (∃ t, p.1 = { b with rel := t } ∧
      Rels b.words.val (fun i _ => if i ≤ k then n + (L + 1) else n) t) ∧ p.2.val.length ≤ 1536 ∧
      ∀ j < k, Has b.role j → b.role ≠ .Dealer → p.2.val.length = b.words.val)
    (fun p => (∃ t, p.1 = { b with rel := t } ∧ Rels b.words.val (fun _ _ => n + (L + 1)) t) ∧ p.2.val.length ≤ 1536 ∧
      (b.role ≠ .Dealer → p.2.val.length = b.words.val)) _ _ _ (by simp)
    ⟨⟨_, rfl, by rw [eb, r2]; exact h.2.mono fun _ _ _ _ => by split <;> omega⟩, by simp, by simp⟩ ?_ ?_) ?_
  · rintro k it it' ⟨_, o⟩ hk e ⟨⟨t, rfl, ht⟩, lo, ho⟩
    have hk : k.val < 2 := hk
    simp only [adder.Adder.say_loop.body, e, bind_tc_ok, holds_eq, Std.uncurry_apply_pair]
    split
    · rename_i d
      have d := of_decide_eq_true d
      refine spec_bind (say_half_spec { b with rel := t } (hb.rel t) ht x m k hk d (by rw [r1, r2]; exact hx.mono cb.2 le_rfl) hm
        (by omega) fun _ => by split <;> omega) ?_
      rintro ⟨o', _⟩ ⟨⟨u, rfl, hu⟩, l'⟩
      refine (spec_ok _).2 ⟨_, rfl, ⟨u, rfl, hu.mono fun p _ q _ => by split_ifs <;> omega⟩, ?_, fun j _ _ k' => ?_⟩
      · dsimp only at l' ⊢; split at l' <;> [omega; (rw [l', r2]; omega)]
      · dsimp only at l' k' ⊢; rwa [if_neg k'] at l'
    · rename_i d
      refine (spec_ok _).2 ⟨_, rfl, ⟨t, rfl, ht.mono fun p _ q _ => by split_ifs <;> omega⟩, lo, fun j hj hj' => ?_⟩
      by_cases e : j = k.val
      · exact absurd (decide_eq_true (e ▸ hj')) d
      · exact ho j (by omega) hj'
  · rintro it it' ⟨_, o⟩ e ⟨⟨t, rfl, ht⟩, lo, ho⟩
    simp only [adder.Adder.say_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ⟨t, rfl, ht.mono fun p _ q _ => by split_ifs <;> omega⟩, lo, fun d => ?_⟩
    have two : (2#usize).val = 2 := rfl
    cases r : b.role with
    | Dealer => exact absurd r d
    | First => exact ho 0 (by omega) (r ▸ rfl) d
    | Second => exact ho 1 (by omega) (r ▸ rfl) d
  rintro ⟨_, o⟩ ⟨⟨t, rfl, ht⟩, lo, ho⟩
  have ep : b.pending = a.pending := congrArg Still.pending cb.1
  have lp : b.pending.val.length = c := ep ▸ hp.1
  simp only [Std.uncurry_apply_pair, clone_w, bind_tc_ok]
  step with push_to b.pending _ (by omega) as ⟨v, ev⟩
  have hb' := hb.mono (show n + 1 ≤ n + (L + 1) by omega)
  refine ⟨lo, ⟨⟨hb'.words, hb'.streams, hb'.wires, hb'.products, hb'.out, hb'.inbox⟩, ht⟩, ⟨?_, cb.2⟩, by simp [still, ev, lp], ?_⟩
  · have := cb.1; simp only [still, Still.mk.injEq] at this ⊢; simp [this]
  · intro y hy
    rcases List.mem_append.1 (ev ▸ hy : y ∈ b.pending.val ++ _) with hy | hy
    · exact ((cb.1 ▸ hp : Pending (still b) _ c M).mono cb.2).2 y hy
    · rw [List.mem_singleton.1 hy]
      exact ⟨hm, by show LinOk b.role b.words.val _ _ _; rw [r1, r2]; exact hx.mono cb.2 hL, ho⟩

/-- A loop that collects the entries j of a list of openings that pass a test. -/
theorem pick_loop {T : Type} (list : alloc.vec.Vec (Usize × Bool)) (test : ℕ × Bool → Bool) (P : T → Prop)
    (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (hs : ∀ (j : Usize) it it' o, (h : j.val < list.val.length) → nextOf it = ok (some j, it') → o.val.length ≤ j.val →
      body (it, o) ⦃ r => if test (list.val[j.val].1.val, list.val[j.val].2) then ∃ x o', P x ∧ o'.val = o.val ++ [x] ∧
        r = cont (it', o') else r = cont (it', o) ⦄)
    (hd : ∀ it it' o, nextOf it = ok (none, it') → body (it, o) = ok (done o)) :
    loop body (⟨0#usize, list.len⟩, alloc.vec.Vec.new T) ⦃ o =>
      o.val.length = (pairs list.val).countP test ∧ ∀ x ∈ o.val, P x ⦄ := by
  refine index_loop _ (fun j (o : alloc.vec.Vec T) => o.val.length = (pairs (list.val.take j)).countP test ∧ ∀ x ∈ o.val, P x)
    _ _ _ _ (by simp) ⟨by simp [pairs], by simp⟩ ?_ ?_
  · rintro j it it' o hj e ⟨lo, ho⟩
    have hj : j.val < list.val.length := by simpa using hj
    refine spec_mono (hs j it it' o hj e (lo ▸ List.countP_le_length.trans (by simp [pairs]))) fun r hr => ?_
    rw [List.take_succ_eq_append_getElem hj]
    split at hr
    · rename_i c
      obtain ⟨x, o', hx, eo, rfl⟩ := hr
      refine ⟨_, rfl, by simp only [pairs, List.map_append, List.countP_append] at lo ⊢; rw [← lo, eo]; simp [c], fun y hy => ?_⟩
      rcases List.mem_append.1 (eo ▸ hy) with hy | hy
      exacts [ho y hy, List.mem_singleton.1 hy ▸ hx]
    · rename_i c
      exact ⟨_, hr, by simp only [pairs, List.map_append, List.countP_append] at lo ⊢; rw [← lo]; simp [c], ho⟩
  · rintro it it' o e ⟨lo, ho⟩
    rw [hd it it' o e]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using lo, ho⟩

end Refine.Stateless.Total

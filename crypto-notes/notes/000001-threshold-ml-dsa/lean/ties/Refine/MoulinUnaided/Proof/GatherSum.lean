import Refine.MoulinUnaided.Proof.WireCode
/-! # src/gather.rs: running sums -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust moulin_unaided moulin_mpc Classical

/-- A loop on a..b whose end gives f of its state. -/
theorem run_loop {σ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (I : ℕ → σ → Prop) (f : σ → β)
    {a b : Usize} {s : σ} (hab : a.val ≤ b.val) (h0 : I a.val s)
    (hs : ∀ (i : Usize) it it' s, a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') → I i.val s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I (i.val + 1) s' ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (done (f s))) :
    loop body (⟨a, b⟩, s) ⦃ r => ∃ s', I b.val s' ∧ r = f s' ⦄ := by
  refine index_loop body (fun i s => a.val ≤ i ∧ I i s) _ a b s hab ⟨le_rfl, h0⟩ ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    refine spec_mono (hs i it it' s h1 hi e h2) ?_
    rintro _ ⟨s', rfl, h⟩
    exact ⟨s', rfl, by omega, h⟩
  · rintro it it' s e ⟨-, h⟩
    rw [hd it it' s e]
    exact (spec_ok _).2 ⟨_, rfl, s, h, rfl⟩

/-- The first k words of v hold new, and the others hold old. -/
def Mixed {ty : UScalarTy} (old new : List ℕ) (k : ℕ) (v : List (UScalar ty)) : Prop :=
  nats v = new.take k ++ old.drop k
section Mixed
variable {ty : UScalarTy} {old new : List ℕ} {k : ℕ} {v : List (UScalar ty)}
theorem Mixed.length (h : Mixed old new k v) (e : new.length = old.length) : v.length = old.length := by
  have := congrArg List.length h
  simp [nats] at this; omega
theorem Mixed.get (h : Mixed old new k v) (e : new.length = old.length) (hk : k < v.length) : v[k].val = old.getD k 0 := by
  have hl := h.length e
  have : (nats v)[k]? = old[k]? := by
    rw [h, List.getElem?_append_right (by simp), List.getElem?_drop]; congr 1; simp; omega
  simp only [nats, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some] at this
  simp [List.getD_eq_getElem?_getD, ← this]
theorem Mixed.set (h : Mixed old new k v) (e : new.length = old.length) (hk : k < v.length) {x : UScalar ty}
    (hx : x.val = new.getD k 0) : Mixed old new (k + 1) (v.set k x) := by
  have hl := h.length e
  unfold Mixed nats at *
  have hn : k < new.length := by omega
  rw [List.map_set, h, List.set_append_right _ _ (by simp), List.take_succ_eq_append_getElem hn,
    List.drop_eq_getElem_cons (by omega : k < old.length), List.length_take, min_eq_left hn.le, Nat.sub_self,
    List.set_cons_zero, hx, List.getD_eq_getElem _ _ hn, List.append_assoc, List.singleton_append]
theorem Mixed.done (h : Mixed old new old.length v) (e : new.length = old.length) : nats v = new := by
  simpa [Mixed, ← e] using h
end Mixed
theorem nats_getD {ty : UScalarTy} {v : List (UScalar ty)} {k : ℕ} (hk : k < v.length) : (nats v).getD k 0 = v[k].val := by
  simp [nats, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

/-- A loop over the places of v that writes new at each. -/
theorem rewrite_loop {ty : UScalarTy} (body : Span × alloc.vec.Vec (UScalar ty) → Result (ControlFlow (Span × alloc.vec.Vec (UScalar ty))
      (alloc.vec.Vec (UScalar ty)))) (v : alloc.vec.Vec (UScalar ty)) {new : List ℕ} (e : new.length = v.val.length)
    (hs : ∀ (i : Usize) it it' (s : alloc.vec.Vec (UScalar ty)) (hi : i.val < s.val.length), i.val < v.val.length →
      nextOf it = ok (some i, it') → s.val[i.val].val = (nats v.val).getD i 0 →
      body (it, s) ⦃ r => ∃ x, r = cont (it', s.set i x) ∧ x.val = new.getD i 0 ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (done s)) :
    loop body (⟨0#usize, v.len⟩, v) ⦃ r => nats r.val = new ⦄ := by
  have e' : new.length = (nats v.val).length := by simpa [nats]
  refine spec_mono (run_loop _ (fun k (r : alloc.vec.Vec (UScalar ty)) => Mixed (nats v.val) new k r.val) id (by simp)
    (by simp [Mixed]) (fun i it it' s _ hi e hm => ?_) hd) ?_
  · have hl : s.val.length = v.val.length := by simpa [nats] using hm.length e'
    have hi' : i.val < v.val.length := by simpa using hi
    refine spec_mono (hs i it it' s (hl ▸ hi') hi' e (hm.get e' _)) ?_
    rintro _ ⟨x, rfl, hx⟩
    exact ⟨_, rfl, by simpa using hm.set e' (hl ▸ hi') hx⟩
  · rintro _ ⟨s, h, rfl⟩
    exact Mixed.done (by simpa [nats] using h) e'

/-- The running sum s of a vector of the form v over n senders holds the numbers l. -/
def SumIs (s : gather.Sum) (v : Form) (n : ℕ) (l : List ℕ) : Prop :=
  (nats s.narrow.val, nats s.wide.val) = if (v.summed n).bits < 64 then (l, []) else ([], l)
/-- The sums l once the numbers r are added. -/
def bump (v : Form) (l r : List ℕ) : List ℕ := List.ofFn fun n : Fin v.count =>
  if v.modulus = 0 then l.getD n 0 + r.getD n 0 else (l.getD n 0 + r.getD n 0) % v.modulus
theorem bump_getD (v : Form) (l r : List ℕ) {k} (hk : k < v.count) : (bump v l r).getD k 0 =
    if v.modulus = 0 then l.getD k 0 + r.getD k 0 else (l.getD k 0 + r.getD k 0) % v.modulus := by
  rw [List.getD_eq_getElem _ _ (by simpa [bump])]; simp [bump]
theorem getD_lt {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x < B) (hB : 0 < B) (k : ℕ) : l.getD k 0 < B := by
  by_cases hk : k < l.length
  · rw [List.getD_eq_getElem _ _ hk]; exact h _ (List.getElem_mem hk)
  · rwa [List.getD_eq_default _ _ (by omega)]
theorem summed_bits {v : Form} (hv : v.Sane) {n} (hn : n ≤ 256) : v.bits ≤ (v.summed n).bits ∧ (v.summed n).bits ≤ 128 := by
  have : Nat.clog 2 n ≤ 8 := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by simpa)
  obtain ⟨-, -, h, -⟩ := hv
  simp only [Form.summed]; split <;> omega
theorem sane_fine (w : Wide) {v : Form} (hv : v.Sane) : v.Fine := by
  obtain ⟨h1, -, h3, h4⟩ := hv
  have := Nat.mul_le_mul h1 h3
  exact ⟨by rw [w]; omega, by omega, h4⟩
theorem summed_fine (w : Wide) {v : Form} (hv : v.Sane) {n} (hn : n ≤ 256) : (v.summed n).Fine := by
  have hb := summed_bits hv hn
  obtain ⟨h1, -, h3, h4⟩ := hv
  have := Nat.mul_le_mul h1 hb.2
  refine ⟨by rw [w]; show v.count * _ + 64 ≤ _; omega, hb.2, fun h => ?_⟩
  have h' : v.modulus ≠ 0 := h
  simpa [Form.summed, h'] using h4 h'

variable [X : Ext]
theorem sum_new {v : moulin_core.pack.Vector} {n : Usize} (hv : (formOf v).Sane) (hn : n.val ≤ 256) :
    gather.Sum.new v n ⦃ s => SumIs s (formOf v) n (List.replicate v.count.val 0) ⦄ := by
  unfold gather.Sum.new
  refine spec_bind (summed_spec hv hn) fun u hu => ?_
  have hb : u.bits.val = ((formOf v).summed n).bits := congrArg Form.bits hu
  split
  · rename_i h
    have h' : ((formOf v).summed n).bits < 64 := by rw [← hb]; scalar_tac
    step as ⟨x, hx⟩
    simp [SumIs, h', nats, hx]
  · rename_i h
    have h' : ¬ ((formOf v).summed n).bits < 64 := by rw [← hb]; scalar_tac
    step as ⟨x, hx⟩
    simp [SumIs, h', nats, hx]

theorem sum_add (w : Wide) {s : gather.Sum} {v : moulin_core.pack.Vector} {n l} (hv : (formOf v).Sane) (hn : n ≤ 256)
    (hs : SumIs s (formOf v) n l) (hl : l.length = v.count.val) (hm : ∀ x ∈ l, v.modulus.val = 0 ∨ x < v.modulus.val)
    {y : Slice U8} (hy : (formOf v).Holds (bytes y.val))
    (hb : ∀ x ∈ bump (formOf v) l ((formOf v).read (bytes y.val)), x < 2 ^ ((formOf v).summed n).bits) :
    gather.Sum.add s v y ⦃ s' => SumIs s' (formOf v) n (bump (formOf v) l ((formOf v).read (bytes y.val))) ⦄ := by
  have len : y.val.length = (formOf v).len := by simpa using hy.length
  have bits := summed_bits hv hn
  have new := fun k (hk : k < v.count.val) => bump_getD (formOf v) l ((formOf v).read (bytes y.val)) hk
  have top := getD_lt hb (by positivity)
  have nl : (bump (formOf v) l ((formOf v).read (bytes y.val))).length = v.count.val := by simp [bump, formOf]
  have rl : ((formOf v).read (bytes y.val)).length = v.count.val := by simp [Form.read, formOf]
  generalize bump (formOf v) l _ = N at *
  unfold gather.Sum.add
  by_cases narrow : ((formOf v).summed n).bits < 64
  · simp only [SumIs, narrow, if_true, Prod.mk.injEq] at hs ⊢
    have hw : s.wide.val = [] := by simpa [nats] using hs.2
    rw [if_neg (by have : (formOf v).bits = v.bits.val := rfl; scalar_tac)]
    refine spec_bind (read_words (sane_fine w hv) (by have : (formOf v).bits = v.bits.val := rfl; omega) len) fun r hr => ?_
    have r1 : r.val.length = v.count.val := by rw [← rl, ← hr]; simp [nats]
    have s1 : s.narrow.val.length = v.count.val := by rw [← hl, ← hs.1]; simp [nats]
    unfold gather.Sum.add_loop1 gather.Sum.add_loop2
    refine spec_bind (rewrite_loop _ s.wide (new := []) (by simp [hw]) (fun i _ _ _ _ hi => by simp [hw] at hi)
      fun it it' s e => by simp only [gather.Sum.add_loop1.body, e, bind_tc_ok]; rfl) fun a ha => ?_
    refine spec_bind (rewrite_loop _ s.narrow (new := N) (by omega) (fun i it it' t hi hi' e ht => ?_)
      fun it it' s e => by simp only [gather.Sum.add_loop2.body, e, bind_tc_ok]; rfl) fun b hb => (spec_ok _).2 ⟨hb, ha⟩
    simp only [gather.Sum.add_loop2.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have ea : a.val = l.getD i 0 := by rw [ha, ht, hs.1]
    have eb : b.val = ((formOf v).read (bytes y.val)).getD i 0 := by rw [hb, ← hr, nats_getD]
    have hN := new i (by omega)
    have hT := (top i).trans_le (Nat.pow_le_pow_right (by norm_num) narrow.le)
    rw [← ea, ← eb] at hN
    have em : (formOf v).modulus = v.modulus.val := rfl
    by_cases m : v.modulus.val = 0
    · rw [em, if_pos m] at hN
      step as ⟨c, hc⟩
      rw [if_pos (by scalar_tac)]
      step as ⟨d, hd⟩
      step as ⟨_, back, _, hback⟩
      exact ⟨d, by rw [hback], by omega⟩
    · rw [em, if_neg m] at hN
      have la : a.val < v.modulus.val := ea ▸ getD_lt (fun x hx => (hm x hx).resolve_left m) (by omega) _
      have lb : b.val < v.modulus.val := eb ▸ getD_lt (fun x hx => (hy.2 x hx).resolve_left m) (by omega) _
      have top := hv.2.2.2 m
      have : v.modulus.val ≤ 2 ^ 62 := top.2.trans (Nat.pow_le_pow_right (by norm_num) top.1)
      step as ⟨c, hc⟩
      split
      · step as ⟨d, hd⟩
        step as ⟨_, back, _, hback⟩
        refine ⟨d, by rw [hback], ?_⟩
        rw [hN, Nat.mod_eq_sub_mod (by scalar_tac), Nat.mod_eq_of_lt (by omega)]; omega
      · simp only [bind_tc_ok]
        step as ⟨_, back, _, hback⟩
        refine ⟨c, by rw [hback], ?_⟩
        rw [hN, Nat.mod_eq_of_lt (by scalar_tac)]; omega
  · simp only [SumIs, narrow, if_false, Prod.mk.injEq] at hs ⊢
    have hw : s.narrow.val = [] := by simpa [nats] using hs.1
    have m : (formOf v).modulus = 0 := by
      by_contra m
      have := (hv.2.2.2 m).1
      simp only [Form.summed, m, if_false] at narrow; omega
    simp only [m, if_true] at new
    have s1 : s.wide.val.length = v.count.val := by rw [← hl, ← hs.2]; simp [nats]
    have hT := fun i => (top i).trans_le (Nat.pow_le_pow_right (by norm_num) bits.2)
    split
    · refine spec_bind (read_wide (sane_fine w hv) (by scalar_tac) len) fun r hr => ?_
      have r1 : r.val.length = v.count.val := by rw [← rl, ← hr]; simp [nats]
      unfold gather.Sum.add_loop0
      refine spec_bind (rewrite_loop _ s.wide (new := N) (by omega) (fun i it it' t hi hi' e ht => ?_)
        fun it it' s e => by simp only [gather.Sum.add_loop0.body, e, bind_tc_ok]; rfl) fun b hb => (spec_ok _).2 ⟨hs.1, hb⟩
      simp only [gather.Sum.add_loop0.body, e, bind_tc_ok]
      step as ⟨b, hb⟩
      step as ⟨a, back, ha, hback⟩
      have hN := new i (by omega)
      rw [← hs.2, ← ht, ← ha, ← hr, nats_getD (by omega), ← hb] at hN
      have := hT i
      step as ⟨c, hc⟩
      exact ⟨c, by rw [hback], by omega⟩
    · refine spec_bind (read_words (sane_fine w hv) (by scalar_tac) len) fun r hr => ?_
      have r1 : r.val.length = v.count.val := by rw [← rl, ← hr]; simp [nats]
      unfold gather.Sum.add_loop1 gather.Sum.add_loop2
      refine spec_bind (rewrite_loop _ s.wide (new := N) (by omega) (fun i it it' t hi hi' e ht => ?_)
        fun it it' s e => by simp only [gather.Sum.add_loop1.body, e, bind_tc_ok]; rfl) fun a ha => ?_
      · simp only [gather.Sum.add_loop1.body, e, Std.lift, bind_tc_ok]
        step as ⟨b, hb⟩
        step as ⟨a, back, ha, hback⟩
        have hN := new i (by omega)
        rw [← hs.2, ← ht, ← ha, ← hr, nats_getD (by omega), ← hb] at hN
        have := hT i
        have hc : (UScalar.cast .U128 b).val = b.val := by scalar_tac
        step as ⟨c, hc⟩
        exact ⟨c, by rw [hback], by omega⟩
      · exact spec_bind (rewrite_loop _ s.narrow (new := []) (by simp [hw]) (fun i _ _ _ _ hi => by simp [hw] at hi)
          fun it it' s e => by simp only [gather.Sum.add_loop2.body, e, bind_tc_ok]; rfl) fun b hb => (spec_ok _).2 ⟨hb, ha⟩

omit X in
theorem sum_write {s : gather.Sum} {v : Form} {n l} {u : moulin_core.pack.Vector} (hu : formOf u = v.summed n)
    (hf : (v.summed n).Fine) (hs : SumIs s v n l) (hl : l.length = v.count) (hb : ∀ x ∈ l, x < 2 ^ (v.summed n).bits)
    (out : alloc.vec.Vec U8) (room : out.val.length + (v.summed n).len ≤ Usize.max) :
    gather.Sum.write s u out ⦃ r => bytes r.val = bytes out.val ++ pack (v.summed n).bits l ⦄ := by
  have eb : u.bits.val = (v.summed n).bits := congrArg Form.bits hu
  have ec : u.count.val = v.count := congrArg Form.count hu
  rw [← hu] at hf room
  rw [← eb] at hb ⊢
  unfold gather.Sum.write
  split
  · have narrow : (v.summed n).bits < 64 := by rw [← eb]; scalar_tac
    simp only [SumIs, narrow, if_true, Prod.mk.injEq] at hs
    have := write_words hf (by omega) out (x := s.narrow.deref) (by rw [ec, ← hl, ← hs.1]; simp [nats])
      (by simpa [hs.1] using hb) room
    simpa [hs.1] using this
  · have narrow : ¬ (v.summed n).bits < 64 := by rw [← eb]; scalar_tac
    simp only [SumIs, narrow, if_false, Prod.mk.injEq] at hs
    have s1 : s.wide.val.length = u.count.val := by rw [ec, ← hl, ← hs.2]; simp [nats]
    split
    · have := write_wide hf (by scalar_tac) out (x := s.wide.deref) (by simpa) (by simpa [hs.2] using hb) room
      simpa [hs.2] using this
    · have e64 : u.bits.val = 64 := by scalar_tac
      unfold gather.Sum.write_loop
      refine spec_bind (run_loop _ (fun k (r : alloc.vec.Vec U64) => nats r.val = l.take k) id (by simp) (by simp [nats])
        (fun i it it' t _ hi e ht => ?_) fun it it' s e => by simp only [gather.Sum.write_loop.body, e, bind_tc_ok]; rfl) ?_
      · have hi' : i.val < s.wide.val.length := by simpa using hi
        have tl : t.val.length = i.val := by
          have := congrArg List.length ht
          simp [nats] at this; omega
        simp only [gather.Sum.write_loop.body, e, Std.lift, bind_tc_ok]
        step as ⟨a, ha⟩
        step as ⟨t', ht'⟩
        refine ⟨_, rfl, ?_⟩
        have hil : i.val < l.length := by omega
        have ea : a.val = l[i.val] := by rw [ha, ← nats_getD, hs.2, List.getD_eq_getElem]
        have := hb _ (List.getElem_mem hil)
        rw [e64, ← ea] at this
        have hc : (UScalar.cast .U64 a).val = a.val := by scalar_tac
        rw [List.take_succ_eq_append_getElem hil, ← ht, ht', ← ea, ← hc]; simp [nats]
      · rintro t ⟨_, ht, rfl⟩
        have ht' : nats t.val = l := by rw [ht, List.take_of_length_le (by simp; omega)]
        have := write_words hf (by omega) out (x := t.deref) (by rw [ec, ← hl, ← ht']; simp [nats])
          (by simpa [ht'] using hb) room
        simpa [ht'] using this
end Refine.MoulinUnaided.Wire

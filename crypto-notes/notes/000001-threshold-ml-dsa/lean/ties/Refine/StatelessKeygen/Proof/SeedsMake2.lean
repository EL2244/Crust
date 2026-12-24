import Refine.StatelessKeygen.Proof.SeedsMake1
/-! # Hellos, tables, items and headers -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii Gives)

attribute [local step] view_spec view_at_spec prf_spec
namespace Seeds
/-- A loop over 0..n that appends f i in turn i to the bytes of its state. -/
theorem append_to {σ : Type} (g : σ → List U8) (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (f : ℕ → Bytes)
    (n : Usize) (s : σ) (L : ℕ) (hL : ∀ i < n.val, (f i).length ≤ L)
    (hs : ∀ (i : Usize) it it' x, i.val < n.val → nextOf it = ok (some i, it') → (g x).length ≤ (g s).length + L * i.val →
      body (it, x) ⦃ r => ∃ y, r = .cont (it', y) ∧ bytes (g y) = bytes (g x) ++ f i.val ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => bytes (g r) = bytes (g s) ++ (List.range n.val).flatMap f ∧
      (g r).length ≤ (g s).length + L * n.val ⦄ := by
  refine index_loop _ (fun k x => bytes (g x) = bytes (g s) ++ (List.range k).flatMap f ∧
    (g x).length ≤ (g s).length + L * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi e ⟨h, l⟩
    refine spec_mono (hs i it it' o hi e l) ?_
    rintro _ ⟨o', rfl, e'⟩
    refine ⟨_, rfl, by rw [e', h, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc], ?_⟩
    have := congrArg List.length e'
    have := hL _ hi
    simp only [bytes_length, List.length_append] at *
    rw [Nat.mul_succ]; omega
  · rintro it it' o e h
    exact spec_mono (hd it it' o e) fun _ h' => ⟨o, h', h⟩
theorem others_flatMap {α : Type} (a b : ℕ) (f : ℕ → List α) :
    (others a b).flatMap f = (List.range 4).flatMap fun l => if l ≠ a ∧ l ≠ b then f l else [] := by
  unfold others
  induction List.range 4 with
  | nil => rfl
  | cons x l ih => by_cases c : x ≠ a ∧ x ≠ b <;> simp only [List.filter_cons, List.flatMap_cons, c, decide_true, decide_false,
      if_true, if_false, ih, List.nil_append, Bool.false_eq_true, ne_eq, not_false_eq_true, and_self]
theorem range_flatMap {α β : Type} [Inhabited α] (l : List α) (f : α → List β) :
    (List.range l.length).flatMap (fun i => f l[i]!) = l.flatMap f := by
  have : (List.range l.length).map (l[·]!) = l := List.ext_getElem (by simp) fun i h _ => by simp at h; simp [h]
  conv_rhs => rw [← this]
  rw [List.flatMap_map]
theorem xor_read (x : Bytes) (f : ℕ → Fin 256) (n : ℕ) (h : x.length = n) :
    Stateless.xor x (fun i => (Mldsa.read f 0 n)[i]!) = Stateless.xor x f := by
  refine List.ext_getElem (by simp [Stateless.xor]) fun i h1 _ => ?_
  have : i < n := by simpa [Stateless.xor, h] using h1
  simp [Stateless.xor, Mldsa.read, this]
@[simp] theorem owned_getD (l : List (alloc.vec.Vec U8)) (i : ℕ) :
    (owned l)[i]?.getD default = bytes (l[i]?.getD default).val := by
  simpa only [List.getElem!_eq_getElem?_getD] using owned_getElem! l i
end Seeds
open Seeds
variable [Outside]
@[step] theorem hello_body_spec (draw : U8) (keys : Std.Array (alloc.vec.Vec U8) 4#usize) (j : Usize)
    (h : ∀ i < 4, (keys.val[i]!).val.length ≤ 1568) : keygen.seeds.Hello.body draw keys j ⦃ r =>
      bytes r.val = n1 draw.val ++ apart j.val (owned keys.val) ∧ r.val.length ≤ 6273 ⦄ := by
  unfold keygen.seeds.Hello.body keygen.seeds.Hello.body_loop
  try unfold alloc.vec.Vec.deref
  have := usize_big
  have h4 := parties
  step as ⟨y, ey⟩
  have l0 : (alloc.slice.Slice.into_vec y).val = [draw] := by rw [ey]; rfl
  refine spec_mono (append_to (·.val) _ (fun i => if i ≠ j.val ∧ i ≠ j.val then (owned keys.val)[i]! else [])
    params.PARTIES _ 1568 ?_ ?_ ?_) ?_
  · intro i hi; split
    · rw [owned_getElem!, bytes_length]; exact h i (by omega)
    · simp
  · intro i it it' x hi e l
    simp only [keygen.seeds.Hello.body_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    have := h i (by omega)
    split
    · rw [array_at keys i (by simpa using hi.trans_eq h4), bind_tc_ok]
      have : 1568 * i.val ≤ 1568 * 3 := by omega
      step with extend_spec x (keys.val[i.val]!).deref (by simp only [l0, List.length_singleton, deref_val] at l ⊢; omega)
        as ⟨z, ez⟩
      have : i.val ≠ j.val := by scalar_tac
      exact ⟨_, rfl, by simp [ez, this]⟩
    · have : i.val = j.val := by scalar_tac
      simp [this]
  · intro it it' x e; simp [keygen.seeds.Hello.body_loop.body, e]
  · rintro r ⟨e, l⟩
    rw [l0, h4] at e l
    exact ⟨by rw [e, apart, others_flatMap, n1_byte]; rfl, by simpa using l⟩
omit [Outside] in
theorem fits_keys {h : keygen.seeds.Hello} (hf : (toHello h).Fits) : ∀ i < 4, (h.keys.val[i]!).val.length ≤ 1568 := by
  intro i hi
  have := hf.2.1 i hi
  simp only [toHello, owned_getElem!, bytes_length] at this
  rw [this]
  exact (ite_le_sup ..).trans (by norm_num)
@[step] theorem header_names_spec (h : keygen.seeds.Header) (x) :
    keygen.seeds.Header.names h x ⦃ r => r = true ↔ bytes x.val ∈ (toHeader h).hashes ⦄ := by
  unfold keygen.seeds.Header.names keygen.seeds.Header.names_loop
  try unfold alloc.vec.Vec.deref
  refine index_loop _ (fun k (b : Bool) => b = true ↔ x ∈ h.hashes.val.take k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' b hk e hb
    have hk : k.val < h.hashes.val.length := by simpa using hk
    simp only [keygen.seeds.Header.names_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, vec_at _ k hk, arrays_eq]
    rw [List.take_succ_eq_append_getElem hk]
    simp only [List.mem_append, List.mem_singleton, ← hb]
    split <;> simp [*, eq_comm, em']
  · intro it it' b e hb
    simp only [keygen.seeds.Header.names_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rw [hb, List.take_of_length_le (by simp)]; exact mem_strings.symm⟩
@[step] theorem pad_input_spec (purpose) (i j : Usize) (hk ctx) : keygen.seeds.pad_input purpose i j hk ctx ⦃ r =>
    bytes r.val = bytes purpose.val ++ n4 i.val ++ n4 j.val ++ bytes hk.val ++ bytes ctx.val ∧ r.val.length = 200 ⦄ := by
  unfold keygen.seeds.pad_input
  try unfold alloc.vec.Vec.deref
  have := usize_big
  step*
  simp_all
@[step] theorem mask_spec (body pad : Slice U8) (f : ℕ → Fin 256) (h : bytes pad.val = Mldsa.read f 0 body.val.length) :
    keygen.seeds.mask body pad ⦃ r => bytes r.val = Stateless.xor (bytes body.val) f ∧ r.val.length = body.val.length ⦄ := by
  unfold keygen.seeds.mask keygen.seeds.mask_loop
  try unfold alloc.vec.Vec.deref
  have lp : pad.val.length = body.val.length := by simpa [Mldsa.read] using len_of h
  refine index_loop _ (fun k (x : Slice U8) => x.val.length = body.val.length ∧
    (∀ i < k, i < body.val.length → (x.val[i]!).val = (body.val[i]!).val ^^^ (pad.val[i]!).val) ∧
    ∀ i, k ≤ i → x.val[i]! = body.val[i]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' x hk e ⟨h1, h2, h3⟩
    have hk : k.val < body.val.length := by simpa using hk
    simp only [keygen.seeds.mask_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    step as ⟨c, ec, _⟩
    step as ⟨y, ey⟩
    refine ⟨_, rfl, by simp [ey, h1], fun i hi hb => ?_, fun i hi => ?_⟩
    · by_cases q : i = k.val
      · subst q
        have := h3 _ le_rfl
        simp_all
      · rw [← h2 i (by omega) hb]; simp [ey, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm q)]
    · rw [← h3 i (by omega)]; simp [ey, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (show k.val ≠ i by omega)]
  · rintro it it' x e ⟨h1, h2, -⟩
    simp only [keygen.seeds.mask_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, List.ext_getElem (by simp [Stateless.xor, h1]) fun i i1 i2 => ?_, h1⟩
    have hi : i < body.val.length := by simpa [h1] using i1
    have e1 := h2 i (by simpa using hi) hi
    have e2 : (pad.val[i]!).val = (f i).val := by
      have := congrArg (fun l : Bytes => (l[i]!).val) h
      simpa [Mldsa.read, bytes, hi, lp] using this
    simp only [getElem!_pos x.val i (h1 ▸ hi), getElem!_pos body.val i hi] at e1
    refine Fin.ext ?_
    simp only [bytes, List.getElem_map, byte_val, e1, e2, Stateless.xor, List.getElem_zipIdx, Fin.val_ofNat, Nat.zero_add]
    exact (Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) body.val[i].hBounds (f i).isLt)).symm
@[step] theorem forward_body_spec (l x) :
    keygen.seeds.Forward.body l x ⦃ r => bytes r.val = bytes l.val ++ bytes x.val ∧ r.val.length = 128 ⦄ := by
  unfold keygen.seeds.Forward.body
  try unfold alloc.vec.Vec.deref
  have := usize_big
  step*
  simp_all

section
variable {C : Calls} (law : Laws C)
include law
@[step] theorem hello_digest_spec (h : keygen.seeds.Hello) (hf : (toHello h).Fits) :
    keygen.seeds.Hello.digest h ⦃ r => bytes r.val = C.helloHash (toHello h) ⦄ := by
  unfold keygen.seeds.Hello.digest
  try unfold alloc.vec.Vec.deref
  have hk := fits_keys hf
  step*
  rw [r_post "hello" (by rw [s_post]; rfl)]
  simp_all [Calls.helloHash, Hello.body, toHello]
@[step] theorem pad_spec (k) (kind x : Slice U8) (n : Usize) (hk : kind.val.length < 2 ^ 60) (hx : x.val.length < 2 ^ 60) :
    keygen.seeds.pad k kind x n ⦃ r => r.val.length = n.val ∧ ∀ s, bytes kind.val = ascii s →
      bytes r.val = Mldsa.read (C.F (bytes k.val) s (bytes x.val)) 0 n.val ⦄ := by
  unfold keygen.seeds.pad
  try unfold alloc.vec.Vec.deref
  step as ⟨out, eo, lo⟩
  step with law.prf k kind x hk hx as ⟨s, g⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
  step as ⟨t, y, ly, ey, _⟩
  have : out.slice.val = out.val := rfl
  refine ⟨by simp_all, fun s hs => ?_⟩
  simp_all [Calls.F]
end

section
variable {E : Setting} (law : Laws E.toCalls)
include law
@[step] theorem hello_make_spec (me : Usize) (draw : U8) (sigma) (sk : Slice U8) (ids purpose) (hi : owned ids.val = E.ids)
    (hp : bytes purpose.val = E.π) (hm : me.val < 4) : keygen.seeds.Hello.make me draw sigma sk ids purpose ⦃ r =>
      Gives r (E.hello (bytes sk.val) (bytes sigma.val) me.val draw.val) fun a b => toHello a = b ∧ b.Fits ⦄ := by
  unfold keygen.seeds.Hello.make keygen.seeds.Hello.make_loop
  try unfold alloc.vec.Vec.deref
  have h4 := parties
  have lp : loop (fun (x : Span × Std.Array (alloc.vec.Vec U8) 4#usize) => keygen.seeds.Hello.make_loop.body me draw sigma x.1 x.2)
      (⟨0#usize, params.PARTIES⟩, Array.make 4#usize [.new U8, .new U8, .new U8, .new U8]) ⦃ a => ∀ i < 4,
        bytes (a.val[i]!).val = (if i = me.val then [] else E.kemKey (E.kemSeed (bytes sigma.val) i draw.val)) ∧
        (a.val[i]!).val.length = if i = me.val then 0 else 1568 ⦄ := by
    refine index_loop _ (fun k (a : Std.Array (alloc.vec.Vec U8) 4#usize) => ∀ i < 4,
      bytes (a.val[i]!).val = (if i = me.val ∨ k ≤ i then [] else E.kemKey (E.kemSeed (bytes sigma.val) i draw.val)) ∧
        (a.val[i]!).val.length = if i = me.val ∨ k ≤ i then 0 else 1568) _ _ _ _ (by simp)
      (by intro i hi; interval_cases i <;> simp [Array.make]) ?_ ?_
    · intro k it it' a hk e ha
      simp only [keygen.seeds.Hello.make_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      split
      · have ne : k.val ≠ me.val := by scalar_tac
        step as ⟨seed, es⟩
        step with law.kemKey seed as ⟨v, ev, lv⟩
        step*
        refine ⟨_, rfl, fun i hi => ?_⟩
        by_cases q : i = k.val
        · subst q; simp_all
        · have := ha i hi
          have c : k.val + 1 ≤ i ↔ k.val ≤ i := by omega
          simp_all [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm q)]
      · have eq : k.val = me.val := by scalar_tac
        refine (spec_ok _).2 ⟨_, rfl, fun i hi => ?_⟩
        have c : (i = me.val ∨ k.val + 1 ≤ i) ↔ (i = me.val ∨ k.val ≤ i) := by omega
        simpa only [c] using ha i hi
    · intro it it' a e ha
      simp only [keygen.seeds.Hello.make_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      refine ⟨_, rfl, fun i hi => ?_⟩
      have c : ¬ params.PARTIES.val ≤ i := by omega
      simpa only [c, or_false] using ha i hi
  step with lp as ⟨keys, ek⟩
  have eo : owned keys.val = four fun i => if i = me.val then [] else E.kemKey (E.kemSeed (bytes sigma.val) i draw.val) :=
    four_ext (by simp) fun i hi => by rw [owned_getElem!, (ek i hi).1]
  have lk : ∀ i < 4, (keys.val[i]!).val.length ≤ 1568 := fun i hi => by rw [(ek i hi).2]; split_ifs <;> omega
  step as ⟨s, es⟩
  step as ⟨v, ev, lv⟩
  step as ⟨r, er⟩
  replace er := er "hello" (by rw [es]; rfl)
  simp only [Setting.hello, Hello.body, ← eo, ← ev]
  rw [Seeds.from_val] at er
  revert er
  cases r <;> cases E.sig (bytes sk.val) me.val "hello" (bytes v.val) <;>
    simp [Gives, Stateless.branch_ok, Stateless.branch_err, Stateless.try_err, Except.map, toHello, Hello.Fits]
  intro h1 h2
  refine ⟨h1, hm, fun i hi => ?_, by rw [← h1]; simpa using h2⟩
  simpa using (ek i hi).2
@[step] theorem hello_valid_spec (h ids purpose) (hi : owned ids.val = E.ids) (hp : bytes purpose.val = E.π)
    (hf : (toHello h).Fits) : keygen.seeds.Hello.valid h ids purpose ⦃ r => r = true ↔ E.ValidHello (toHello h) ⦄ := by
  unfold keygen.seeds.Hello.valid keygen.seeds.Hello.valid_loop
  try unfold alloc.vec.Vec.deref
  have h4 := parties
  have hk := fits_keys hf
  have hs : h.from.val < 4 := hf.1
  have lp := all_loop (fun (x : Span × Bool) => keygen.seeds.Hello.valid_loop.body h.from h.keys x.1 x.2)
    (fun i => i = h.from.val ∨ E.kemValid (bytes (h.keys.val[i]!).val) = true) 0#usize params.PARTIES
    (decide (h.from < params.PARTIES)) (by simp) (by
      intro i it it' x _ hi e
      simp only [keygen.seeds.Hello.valid_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      split
      · split
        · simp_all
        · rw [array_at h.keys i (by simpa using hi.trans_eq h4), bind_tc_ok]
          step with law.kemValid _ as ⟨b, eb⟩
          have : i.val ≠ h.from.val := by scalar_tac
          simp_all
      · simp_all) (by intro it it' x e; simp [keygen.seeds.Hello.valid_loop.body, e])
  step with lp as ⟨b, eb⟩
  have kb : b = true ↔ ∀ i ∈ others h.from.val h.from.val, E.kemValid (owned h.keys.val)[i]! = true := by
    rw [eb, h4]
    simp only [mem_others, owned_getElem!]
    exact ⟨fun g i q => (g.2 i (by simp) q.1).resolve_left q.2.1, fun g => ⟨by scalar_tac, fun i _ q => by
      by_cases c : i = h.from.val
      exacts [.inl c, .inr (g i ⟨q, c, c⟩)]⟩⟩
  simp only [Setting.ValidHello, toHello, Hello.body, ← kb, draws]
  split
  · split
    · step*
      rw [r_post "hello" (by rw [s_post]; rfl)]
      simp_all
    · simp_all
  · simp_all
@[step] theorem table_spec (purpose) (me : Usize) (sigma) (hp : bytes purpose.val = E.π) :
    keygen.seeds.table purpose me sigma ⦃ t => strings t.val =
      four fun l => if l = me.val then zeros 64 else E.entry me.val l (E.contribution (bytes sigma.val) l) ⦄ := by
  unfold keygen.seeds.table keygen.seeds.table_loop
  try unfold alloc.vec.Vec.deref
  have h4 := parties
  refine index_loop _ (fun k (a : Std.Array (Std.Array U8 64#usize) 4#usize) => ∀ i < 4, bytes (a.val[i]!).val =
    if i = me.val ∨ k ≤ i then zeros 64 else E.entry me.val i (E.contribution (bytes sigma.val) i)) _ _ _ _ (by simp)
    (by intro i hi; interval_cases i <;> simp [zeros] <;> rfl) ?_ ?_
  · intro k it it' a hk e ha
    simp only [keygen.seeds.table_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · have ne : k.val ≠ me.val := by scalar_tac
      step*
      refine ⟨_, rfl, fun i hi => ?_⟩
      by_cases q : i = k.val
      · subst q; simp_all
      · have := ha i hi
        have c : k.val + 1 ≤ i ↔ k.val ≤ i := by omega
        simp_all [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm q)]
    · have eq : k.val = me.val := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, fun i hi => ?_⟩
      have c : (i = me.val ∨ k.val + 1 ≤ i) ↔ (i = me.val ∨ k.val ≤ i) := by omega
      simpa only [c] using ha i hi
  · intro it it' a e ha
    simp only [keygen.seeds.table_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, four_ext (by simp) fun i hi => ?_⟩
    have c : ¬ params.PARTIES.val ≤ i := by omega
    rw [strings_getElem! (by simpa using hi)]
    simpa only [c, or_false] using ha i hi
@[step] theorem table_digest_spec (purpose) (i : Usize) (t) (hp : bytes purpose.val = E.π) :
    keygen.seeds.table_digest purpose i t ⦃ r => bytes r.val = E.tableHash i.val (strings t.val) ⦄ := by
  unfold keygen.seeds.table_digest keygen.seeds.table_digest_loop
  try unfold alloc.vec.Vec.deref
  have := usize_big
  have h4 := parties
  step as ⟨c, ec⟩
  step as ⟨s, es⟩
  step as ⟨c1, e1, l1⟩
  step as ⟨n, en⟩
  step as ⟨c2, e2, l2⟩
  have l0 : c2.bytes.val.length = 68 := by simp_all
  have lp := append_to (fun c : bytes.Code => c.bytes.val)
    (fun (x : Span × bytes.Code) => keygen.seeds.table_digest_loop.body i t x.1 x.2)
    (fun l => if l ≠ i.val ∧ l ≠ i.val then (strings t.val)[l]! else []) params.PARTIES c2 64 (by
      intro l hl; split
      · rw [strings_getElem! (by simpa using hl.trans_eq h4)]; simp
      · simp) (by
      intro l it it' x hl e lx
      simp only [keygen.seeds.table_digest_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      split
      · have : l.val ≠ i.val := by scalar_tac
        have hl : l.val < 4 := by omega
        step*
        exact ⟨_, rfl, by simp_all⟩
      · have : l.val = i.val := by scalar_tac
        simp [this]) (by intro it it' x e; simp [keygen.seeds.table_digest_loop.body, e])
  step with lp as ⟨c3, e3, l3⟩
  step*
  rw [r_post "table" (by rw [s1_post]; rfl), Seeds.from_val, e3, h4, Setting.tableHash, apart, others_flatMap]
  simp_all
@[step] theorem make_item_spec (sigma) (route : keygen.seeds.Route) (ek kind : Slice U8) (ctx) (body : Slice U8)
    (hp : bytes route.purpose.val = E.π) (he : ek.val.length < 2 ^ 60) (hk : kind.val.length < 2 ^ 60) :
    keygen.seeds.make_item sigma route ek kind ctx body ⦃ r =>
      (∀ x ∈ r, x.to = route.to ∧ x.ct.val.length = 1568 ∧ x.masked.val.length = body.val.length) ∧
      ∀ s, bytes kind.val = ascii s → r.map toItem = E.encrypt (bytes sigma.val) route.from.val route.to.val (bytes ek.val) s
        (bytes ctx.val) (bytes body.val) ⦄ := by
  unfold keygen.seeds.make_item
  step as ⟨hk', eh⟩
  step as ⟨c, ec⟩
  step with law.encaps ek c as ⟨made, em, lm⟩
  step
  simp only [Setting.encrypt, ← hp, ← eh, ← ec, ← em]
  rcases made with _ | ⟨ct, shared⟩
  · simp
  · step as ⟨masked, e1⟩
    step as ⟨input, e2, l2⟩
    have di : input.deref.val.length = input.val.length := by rw [deref_val]
    step as ⟨p1, l3, e3⟩
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
    have e4 : masked.slice.val = body.val := e1
    step with mask_spec masked.slice p1.deref (fun i => (bytes p1.val)[i]!) (by
      refine List.ext_getElem (by simp [Mldsa.read, l3, e4]) fun i h1 h2 => by simp_all [Mldsa.read]) as ⟨s3, e5, l5⟩
    step*
    refine ⟨by simpa [e4, l5] using lm _ rfl, fun s hs => ?_⟩
    rw [e3 s hs, e4, xor_read _ _ _ (by simp)] at e5
    simp only [Option.map_some, toItem, Setting.pad, Option.some.injEq, Item.mk.injEq, true_and]
    rw [← hp, ← e2]; simpa using e5
@[step] theorem open_item_spec (seed) (x : keygen.seeds.Item) (kind : Slice U8) (purpose) (i : Usize) (ctx)
    (hp : bytes purpose.val = E.π) (hk : kind.val.length < 2 ^ 60) :
    keygen.seeds.open_item seed x kind purpose i ctx ⦃ r => (∀ b ∈ r, b.val.length = x.masked.val.length) ∧
      ∀ s, bytes kind.val = ascii s →
        r.map (bytes ·.val) = E.decrypt (bytes seed.val) (toItem x) s i.val (bytes ctx.val) ⦄ := by
  unfold keygen.seeds.open_item
  step with law.decaps seed x.ct.deref as ⟨o, eo⟩
  simp only [Setting.decrypt, toItem, ← hp]
  rw [deref_val] at eo
  rw [← eo]
  rcases o with _ | shared
  · simp
  · simp only [vec_copy, bind_tc_ok]
    step as ⟨input, e2, l2⟩
    have di : input.deref.val.length = input.val.length := by rw [deref_val]
    step as ⟨p1, l3, e3⟩
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
    have e4 : x.masked.slice.val = x.masked.val := rfl
    step with mask_spec x.masked.slice p1.deref (fun i => (bytes p1.val)[i]!) (by
      refine List.ext_getElem (by simp [Mldsa.read, l3, e4]) fun i h1 h2 => by simp_all [Mldsa.read]) as ⟨s3, e5, l5⟩
    step*
    refine ⟨by simp [e4, l5], fun s hs => ?_⟩
    rw [e3 s hs, e4, xor_read _ _ _ (by simp)] at e5
    simp only [Option.map_some, Setting.pad, Option.some.injEq]
    rw [← hp, ← e2]; simpa using e5
@[step] theorem header_body_spec (h : keygen.seeds.Header) (purpose) (hp : bytes purpose.val = E.π)
    (hn : h.hashes.val.length ≤ 4) : keygen.seeds.Header.body h purpose ⦃ r =>
      bytes r.val = E.dealt (toHeader h) ∧ r.val.length ≤ 324 ⦄ := by
  unfold keygen.seeds.Header.body keygen.seeds.Header.body_loop
  try unfold alloc.vec.Vec.deref
  have := usize_big
  step as ⟨c, ec⟩
  step as ⟨n, en⟩
  step as ⟨c1, e1, l1⟩
  step as ⟨a, ea⟩
  step as ⟨s, es⟩
  step as ⟨c2, e2, l2⟩
  have l0 : c2.bytes.val.length = 68 := by simp_all
  have lp := append_to (fun c : bytes.Code => c.bytes.val)
    (fun (x : Span × bytes.Code) => keygen.seeds.Header.body_loop.body h.hashes x.1 x.2)
    (fun l => (strings h.hashes.val)[l]!) h.hashes.len c2 64 (by
      intro l hl; rw [strings_getElem! (by simpa using hl)]; simp) (by
      intro l it it' x hl e lx
      have hl : l.val < h.hashes.val.length := by simpa using hl
      simp only [keygen.seeds.Header.body_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step*
      exact ⟨_, rfl, by simp_all⟩) (by intro it it' x e; simp [keygen.seeds.Header.body_loop.body, e])
  step with lp as ⟨c3, e3, l3⟩
  have := range_flatMap (strings h.hashes.val) id
  simp only [strings_length, id] at this
  refine ⟨?_, by simp_all; omega⟩
  rw [e3, vec_len_val, this]
  simp_all [Setting.dealt, toHeader, List.flatMap_id]
@[step] theorem header_valid_spec (h ids purpose) (hi : owned ids.val = E.ids) (hp : bytes purpose.val = E.π) :
    keygen.seeds.Header.valid h ids purpose ⦃ r => r = true ↔ E.ValidHeader (toHeader h) ⦄ := by
  unfold keygen.seeds.Header.valid
  try unfold alloc.vec.Vec.deref
  have h4 := parties
  simp only [Setting.ValidHeader, draws]
  split
  · have hf : h.from.val < 4 := by scalar_tac
    have tz : (toHeader h).table[(toHeader h).src]! = zeros 64 ↔ h.table.val[h.from.val]! = Array.repeat 64#usize 0#u8 := by
      rw [← bytes_arr_inj, toHeader, strings_getElem! (by simpa using hf)]; rfl
    rw [tz]
    split
    · simp only [array_at h.table h.from hf, bind_tc_ok, arrays_eq, decide_eq_true_eq]
      split
      · split
        · have : h.hashes.val.length < 4 := by scalar_tac
          step*
          rw [r_post "deal" (by rw [s_post]; rfl)]
          simp_all [toHeader]
        · have : ¬ h.hashes.val.length < 4 := by scalar_tac
          simp_all [toHeader]
      · simp_all
    · simp_all [toHeader]
  · have : ¬ h.from.val < 4 := by scalar_tac
    simp [Setting.Signed, toHeader, this]
@[step] theorem forward_valid_spec (w ids purpose) (hi : owned ids.val = E.ids) (hp : bytes purpose.val = E.π)
    (hf : (toItem w.item).Fits) :
    keygen.seeds.Forward.valid w ids purpose ⦃ r => r = true ↔ E.ValidForward (toForward w) ⦄ := by
  unfold keygen.seeds.Forward.valid
  try unfold alloc.vec.Vec.deref
  step*
  rw [r_post "forward" (by rw [s_post]; rfl)]
  simp_all [Setting.ValidForward, toForward]
end

end Refine.StatelessKeygen

import Refine.GlazeLasting.Proof.Store.Load
/-! # Writing a store -/
noncomputable section
namespace Refine.GlazeLasting.Store
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar glaze_lasting Classical
open Trees (IsProver IsVerifier Prover Verifier)

theorem listed_length (T : List Cols) : (listed T).length = 31 * T.length := by
  have (l : List (Fin 31)) : (l.flatMap fun c => T.map (· c)).length = l.length * T.length := by
    induction l with
    | nil => simp
    | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_cons]; ring
  rw [listed, this, List.length_finRange]
theorem flat_get {α} [Inhabited α] {n} : ∀ (G : List (List α)) (c r : ℕ), (∀ x ∈ G, x.length = n) → c < G.length → r < n → G.flatten[c * n + r]! = (G[c]!)[r]!
  | x :: G, 0, r, h, _, hr => by
    have := h x (by simp)
    rw [List.flatten_cons, Nat.zero_mul, Nat.zero_add, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]; rfl
  | x :: G, c + 1, r, h, l, hr => by
    have := h x (by simp)
    rw [List.flatten_cons, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by rw [Nat.succ_mul]; omega), ← List.getElem!_eq_getElem?_getD,
      show (c + 1) * n + r - x.length = c * n + r by rw [Nat.succ_mul]; omega, flat_get G c r (fun y m => h y (by simp [m])) (by simpa using l) hr]; rfl
theorem listed_is {t T} (h : IsTable t T) : AreZ t.data.val (listed T) := by
  refine .of_get (by rw [listed_length, h.2.1]) fun i hi => ?_
  rw [h.2.1] at hi
  have p : 0 < T.length := by omega
  have c : i / T.length < 31 := Nat.div_lt_of_lt_mul (by omega)
  have r := Nat.mod_lt i p
  have := h.2.2 ⟨_, c⟩ _ r
  rw [show i / T.length * T.length + i % T.length = i from Nat.div_add_mod' _ _] at this
  refine this.congr ?_
  conv_rhs => rw [← Nat.div_add_mod' i T.length, listed, List.flatMap_def, flat_get (n := T.length) _ _ _ (by simp) (by simpa using c) r]
  rw [getElem!_pos (List.map _ _) _ (by simpa using c), List.getElem_map, getElem!_pos (List.map _ _) _ (by simpa using r), List.getElem_map, getElem!_pos T _ r]
  simp
/-- The bytes for one partner. -/
def both (x : Prover × Verifier) : Common.Bytes := x.1.roots ++ packZ (listed x.1.tags) ++ x.2.digits.flatMap (le 2) ++ x.2.paths ++ packZ (listed x.2.keys)
theorem digits_spec (out : zeroize.Zeroizing (alloc.vec.Vec U8)) {v V} (h : IsVerifier v V) (l : out.val.val.length ≤ 2 ^ 30) :
    store.Store.write_loop0_loop0 ⟨0#usize, params.COLUMNS⟩ out v ⦃ o w => w = v ∧ bytes o.val.val = bytes out.val.val ++ V.digits.flatMap (le 2) ⦄ := by
  have := usize_big
  obtain ⟨d1, d2, -⟩ := h.digits
  have ld : v.held.digits.val.length = 31 := by rw [← nats_length, d1, d2]
  unfold store.Store.write_loop0_loop0
  refine index_loop _ (fun k (o : zeroize.Zeroizing (alloc.vec.Vec U8)) => o.val.val.length = out.val.val.length + 2 * k ∧
    bytes o.val.val = bytes out.val.val ++ (V.digits.take k).flatMap (le 2)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro c it it' o hc e ⟨lo, I⟩
    rw [columns_val] at hc
    simp only [store.Store.write_loop0_loop0.body, e, bind_tc_ok, lift, zero_deref_mut, sec_deref]
    step as ⟨x, hx⟩
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun a ha => (spec_ok _).2 ⟨_, rfl, by simp [ha]; omega, ?_⟩
    rw [ha, bytes_append, I, Array.val_to_slice, u16_to_le, List.take_succ_eq_append_getElem (by omega), List.flatMap_append, List.append_assoc, hx]
    simp [← d1, nats]
  · intro it it' o e ⟨_, I⟩
    simp only [store.Store.write_loop0_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, by rw [I, columns_val, List.take_of_length_le d2.le]⟩
theorem write_spec [Arith.Laws] {s σ} (h : IsStore s σ) : s.write ⦃ r => bytes r.1.val.val = σ.write ∧ bytes r.2.val = σ.record 0 ⦄ := by
  have := usize_big
  obtain ⟨c1, c2, c3, c4, c5⟩ := h.fine.counts
  obtain ⟨p1, p2⟩ := h.fine.partners
  have lp := h.provers.length_eq; have lv := h.verifiers.length_eq; have lx := h.share.length; have ls := h.fine.share
  obtain ⟨k1, k2, k3, k4⟩ := h.strings
  unfold store.Store.write
  simp only [zero_new, zero_deref_mut, zero_deref, sec_deref, lift, bind_tc_ok, h.form]
  step as ⟨n, hn⟩
  have hn : n.val = σ.n := by simp at hn; omega
  step with size_spec n (by omega) (by omega) as ⟨z, _⟩
  step with owner_spec as ⟨o, ho⟩
  rw [k1, h.numbers.1, h.numbers.2, hn] at ho
  have lo : o.val.length = 70 := by rw [← bytes_length, ho, ← k1]; simp [owner]
  refine spec_bind (extend_spec _ _ (by simp <;> omega)) fun a ha => ?_
  have la : a.val.length = 70 := by simp [ha, lo]
  refine spec_bind (extend_spec _ _ (by simp <;> omega)) fun b hb => ?_
  have lb : b.val.length = 134 := by simp [hb, la]
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun c hc => ?_
  have lc : c.val.length = 198 := by simp [hc, lb]
  refine spec_bind (Arith.pack_spec (v := σ.share) _ _ (by simpa using h.share) (by simp; omega)) fun d hd => ?_
  have ld : d.val.length = 2365638 := by rw [← bytes_length, hd]; simp [lc, ls]
  step as ⟨m, hm⟩
  set Z := σ.provers.zip σ.verifiers with hZ
  have lz : Z.length = m.val := by simp [hZ]; omega
  unfold store.Store.write_loop0
  refine spec_bind (index_loop _ (fun k (o : zeroize.Zeroizing (alloc.vec.Vec U8)) => o.val.val.length = 2365638 + 710676 * k ∧ bytes o.val.val = bytes d.val ++ (Z.take k).flatMap both)
    (fun o => o.val.val.length ≤ 2 ^ 30 ∧ bytes o.val.val = bytes d.val ++ Z.flatMap both) _ _ _ (by simp) ⟨ld, by simp⟩ ?_ ?_) ?_
  · intro k it it' out hk e ⟨lo, I⟩
    simp only [store.Store.write_loop0.body, e, bind_tc_ok, lift, zero_deref_mut, sec_deref]
    step as ⟨p, hp⟩
    step as ⟨v, hv⟩
    have ip : IsProver p σ.provers[k.val] := by rw [hp]; exact h.provers.get (i := k.val) (by omega) (by omega)
    have iv : IsVerifier v σ.verifiers[k.val] := by rw [hv]; exact h.verifiers.get (i := k.val) (by omega) (by omega)
    obtain ⟨-, t1⟩ := h.fine.provers _ (List.getElem_mem (show k.val < _ by omega))
    obtain ⟨t2, t3⟩ := h.fine.verifiers _ (List.getElem_mem (show k.val < _ by omega))
    have r1 : p.roots.val.length = 992 := by rw [← bytes_length, ip.roots.1, ip.roots.2]
    have r2 : v.held.paths.val.length = 10912 := by rw [← bytes_length, iv.paths.1, iv.paths.2, t2]
    have r3 := ip.tags.2.1; have r4 := iv.keys.2.1
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun x1 e1 => ?_
    have l1 : x1.val.length = out.val.val.length + 992 := by simp [e1, r1]
    refine spec_bind (Arith.pack_spec _ _ (by simpa using listed_is ip.tags) (by simp; omega)) fun x2 e2 => ?_
    have l2 : x2.val.length = x1.val.length + 349355 := by rw [← bytes_length, e2]; simp [listed_length, t1]
    refine spec_bind (digits_spec ⟨x2⟩ iv (by dsimp only; omega)) ?_
    rintro ⟨x3, _⟩ ⟨rfl, e3⟩
    have l3 : x3.val.val.length = x2.val.length + 62 := by rw [← bytes_length, e3]; simp [List.length_flatMap, iv.digits.2.1]
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun x4 e4 => ?_
    have l4 : x4.val.length = x3.val.val.length + 10912 := by simp [e4, r2]
    refine spec_bind (Arith.pack_spec _ _ (by simpa using listed_is iv.keys) (by simp; omega)) fun x5 e5 => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · show x5.val.length = _
      rw [← bytes_length, e5]; simp [listed_length, t3]; omega
    · show bytes x5.val = _
      rw [e5, e4, bytes_append, e3, e2, e1, bytes_append, I, List.take_succ_eq_append_getElem (by omega), List.flatMap_append]
      simp [hZ, both, ip.roots.1, iv.paths.1]
  · intro it it' out e ⟨lo, I⟩
    simp only [store.Store.write_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by omega, by rw [I, List.take_of_length_le lz.le]⟩
  intro out ⟨lo, I⟩
  refine spec_bind (tag_spec _ _ _ "glaze-lasting/store" (by simp only [Array.val_to_slice, Array.make_val]; decide) (by simp)) fun t ht => ?_
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun f hf => ?_
  step with record_spec h as ⟨r, hr⟩
  refine ⟨?_, hr⟩
  have body : bytes out.val.val = owner σ.key σ.party σ.T σ.n ++ σ.name ++ σ.sid ++ packZ σ.share ++ Z.flatMap both := by
    rw [I, hd, hc, hb, ha]; simp [ho, k2, k3]
  rw [hf, bytes_append, Array.val_to_slice, ht, deref_val, body, k4]; rfl
theorem loads : Loads := fun {_} _ {_} {_} {_} {_} {_} => ⟨size_spec, fun h => (spec_ok _).2 h.strings.2.1, write_spec, load_spec⟩
end Refine.GlazeLasting.Store

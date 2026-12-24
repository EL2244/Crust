import Refine.MoulinBlock.Proof.Program.PlaceTwins
/-! # src/placement.rs: the sources of signs, and squared ciphertexts -/
noncomputable section
namespace Refine.MoulinBlock.Prog.Pl
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_mpc moulin_block Finset
open Classical _root_.Block.Joined.Layout _root_.Block.Joined.Placing
variable {k : Kind}

theorem twin_below {v side : ℕ} (hv : v < twinCount k) (hs : side < 2) : k.twinAt v side / 16384 < k.plainAt :=
  at_below (s := .twin v side) ⟨hv, hs⟩
/-- The marks of the ciphertexts that hold the sources of the twins from the first of signs up to n, and these sources. -/
def Marked (k : Kind) (n : ℕ) (a : alloc.vec.Vec Bool) (o : placement.Taken) : Prop := a.val.length = k.plainAt ∧
  (∀ j, a.val[j]! = true ↔ ∃ v < n, k.blind ≤ v ∧ k.twinAt v 0 / 16384 = j) ∧ Tk o fun x => ∃ v < n, k.blind ≤ v ∧ k.twinAt v 0 = x
theorem sources_spec (hk : k = .block) {tw : alloc.vec.Vec (Two .U32)} (ht : TwinsAre k (twinCount k) tw.val) {f : Usize}
    (hf : f.val = k.blind) {a o} (h0 : Marked k k.blind a o) :
    placement.Placement.new_loop2 ⟨f, tw.len⟩ tw a o ⦃ r => Marked k (twinCount k) r.1 r.2 ⦄ := by
  have z := sizes hk; have y := twin_sizes hk
  have hl : tw.len.val = twinCount k := by simpa using ht.len
  unfold placement.Placement.new_loop2
  refine index_loop _ (fun v (x : alloc.vec.Vec Bool × placement.Taken) => k.blind ≤ v ∧ Marked k v x.1 x.2) _ _ _ _ (by omega)
    ⟨hf.ge, hf ▸ h0⟩ ?_ ?_
  · rintro v it it' ⟨a, o⟩ lt e ⟨lo, m1, m2, m3⟩
    rw [hl] at lt
    have below := twin_below lt (side := 0) (by decide)
    simp only [placement.Placement.new_loop2.body, e, bind_tc_ok]
    refine spec_bind (vec_at tw (ht.len ▸ lt)) fun x hx => spec_bind (array_at x (by decide)) fun w hw => ?_
    refine spec_bind (to_usize w) fun w' hw' => spec_bind (div_is slots_val (by decide)) fun c hc => ?_
    rw [hw', hw, hx, show (0#usize : Usize).val = 0 from rfl, ht.at lt (by decide)] at hc
    have cl : c.val < a.val.length := by rw [hc, m1]; exact below
    refine spec_bind (vec_put a cl) ?_
    rintro ⟨_, back⟩ hb
    refine spec_bind (vec_at tw (ht.len ▸ lt)) fun x' hx' => spec_bind (array_at x' (by decide)) fun u hu => ?_
    refine spec_bind (to_usize u) fun u' hu' => ?_
    rw [hu, hx', show (0#usize : Usize).val = 0 from rfl, ht.at lt (by decide)] at hu'
    refine spec_bind (take_spec m3 ?_ (by omega)) fun o' ho => (spec_ok _).2
      ⟨_, rfl, by omega, by rw [hb, List.length_set, m1], fun j => ?_, ho.congr fun x => ?_⟩
    · rintro ⟨v', h1, -, h3⟩
      have := at_injective (k := k) (s := .twin v' 0) (s' := .twin v 0) ⟨h1.trans lt, by decide⟩ ⟨lt, by decide⟩ (h3.trans hu')
      cases this; omega
    · rw [hb, bang_set cl, lt_succ_or, ← m2, ← hc]
      split_ifs with q
      exacts [iff_of_true rfl (.inr ⟨lo, q.symm⟩), (or_iff_left fun h => q h.2.symm).symm]
    · rw [lt_succ_or, hu']; simp [lo, eq_comm]
  · rintro it it' ⟨a, o⟩ e ⟨-, h⟩
    simp only [placement.Placement.new_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hl ▸ h⟩
theorem source_iff (hk : k = .block) {P : ℕ → Prop} :
    (∃ v < twinCount k, k.blind ≤ v ∧ P (k.twinAt v 0)) ↔ ∃ v : Coord, P (k.address (.sign (.sg v))) := by
  have z := sizes hk; have y := twin_sizes hk
  refine ⟨fun ⟨v, h1, h2, h⟩ => ⟨⟨v - k.blind, by omega⟩, ?_⟩, fun ⟨v, h⟩ => ⟨k.blind + v, by have := v.2; omega, by omega, h⟩⟩
  show P (k.twinAt (k.blind + (v - k.blind)) 0)
  rwa [Nat.add_sub_cancel' h2]
theorem asks_iff (hk : k = .block) (j : ℕ) : (∃ v < twinCount k, k.blind ≤ v ∧ k.twinAt v 0 / 16384 = j) ↔ k.Signed j := by
  rw [source_iff hk (P := (· / 16384 = j))]
  subst hk
  simp [Kind.Signed]

/-- The slots that are empty once the values with no square and no row have theirs. -/
def Left (k : Kind) (a : ℕ) : Prop := k.Empty a ∧ k.plains ≤ Nat.count k.Empty a
theorem squared_spec (hk : k = .block) {t} (ht : Tk t fun a => ¬ Left k a) {a : Slice Bool} (ha : a.val.length = k.plainAt)
    (asked : ∀ j, a.val[j]! = true ↔ k.Signed j) {need : Usize} (hn : need.val = k.needs) :
    placement.squared t a need ⦃ s => nats s.val = k.squared ⦄ := by
  have z := sizes hk
  have hl : a.len.val = k.plainAt := by simpa using ha
  unfold placement.squared
  refine spec_bind (Pₘ := fun x => (nats x.1.val, x.2.val) = k.scan k.plainAt ∧ x.1.val.length ≤ k.plainAt ∧
    x.2.val ≤ 16384 * k.plainAt) ?_ ?_
  · unfold placement.squared_loop0
    refine index_loop _ (fun i (x : alloc.vec.Vec Usize × Usize) => (nats x.1.val, x.2.val) = k.scan i ∧ x.1.val.length ≤ i ∧
      x.2.val ≤ 16384 * i) _ _ _ _ (by simp) ⟨rfl, by simp, by simp⟩ ?_ ?_
    · rintro i it it' ⟨s, hv⟩ hi e ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3
      simp only [placement.squared_loop0.body, e, bind_tc_ok]
      refine spec_bind (empty_spec ht (by omega)) fun em he => spec_bind (slice_at a (by omega)) fun b hb => ?_
      have le := he ▸ room_le (fun a => ¬ Left k a) (16384 * i) 16384
      have he : em.val = k.left i := he.trans (congrArg card (Finset.ext fun c => by
        simp only [mem_filter, Left, not_not]))
      have e1 : (k.scan i).1 = nats s.val := by rw [← h1]
      have e2 : (k.scan i).2 = hv.val := by rw [← h1]
      have yes (c : k.Signed i ∨ 5461 ≤ k.left i ∧ (k.scan i).2 < k.needs) : (do
          let s' ← alloc.vec.Vec.push s i
          let h' ← hv + em
          ok (cont (it', s', h')) : Result (ControlFlow _ (alloc.vec.Vec Usize × Usize))) ⦃ r => ∃ x : alloc.vec.Vec Usize × Usize,
            r = cont (it', x) ∧ (nats x.1.val, x.2.val) = k.scan (i + 1) ∧ x.1.val.length ≤ i + 1 ∧ x.2.val ≤ 16384 * (i + 1) ⦄ := by
        refine spec_bind (push_is s i (by omega)) fun s' hs => spec_bind (add_is rfl (by omega)) fun h' hh => (spec_ok _).2
          ⟨_, rfl, ?_, by simp [hs]; omega, by dsimp only; omega⟩
        rw [Kind.scan, if_pos c, e1, e2, hs, hh, he]; simp [nats]
      have no (c : ¬ (k.Signed i ∨ 5461 ≤ k.left i ∧ (k.scan i).2 < k.needs)) : ∃ x : alloc.vec.Vec Usize × Usize,
          (cont (it', s, hv) : ControlFlow _ (alloc.vec.Vec Usize × Usize)) = cont (it', x) ∧
            (nats x.1.val, x.2.val) = k.scan (i + 1) ∧ x.1.val.length ≤ i + 1 ∧ x.2.val ≤ 16384 * (i + 1) :=
        ⟨_, rfl, by rw [Kind.scan, if_neg c]; exact h1, by dsimp only; omega, by dsimp only; omega⟩
      have sq : placement.SQUARED_EMPTY.val = 5461 := by unfold placement.SQUARED_EMPTY; rfl
      refine ite_spec (fun c => yes (.inl ((asked i).1 (hb ▸ c)))) fun c => ?_
      have c := mt (asked i).2 (hb ▸ c)
      refine ite_spec (fun c1 => ite_spec (fun c2 => yes (.inr ⟨by scalar_tac, by scalar_tac⟩)) fun c2 => ?_) fun c1 => ?_ <;>
        exact (spec_ok _).2 (no fun q => q.elim c fun q => by scalar_tac)
    · rintro it it' ⟨s, hv⟩ e hx
      simp only [placement.squared_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hl ▸ hx⟩
  rintro ⟨s, hv⟩ ⟨h1, h2, h3⟩
  have rule := ruled k
  rw [← h1] at rule
  dsimp only at rule h2 h3
  unfold placement.squared_loop1
  refine loop.spec_decr_nat (fun x : alloc.vec.Vec Usize × Usize × Usize => need.val - x.2.1.val) (fun x => ∃ m,
    nats x.1.val = nats s.val ++ List.range' k.plainAt m ∧ x.2.1.val = hv + 16384 * m ∧ x.2.2.val = k.plainAt + m ∧
      (m = 0 ∨ hv + 16384 * m < need + 16384)) _ _ _ ?_ ⟨0, by simp, rfl, hl, .inl rfl⟩
  rintro ⟨s', h', n⟩ ⟨m, a1, a2, a3, a4⟩
  dsimp only at a1 a2 a3
  have len : s'.val.length = s.val.length + m := by simpa [nats] using congrArg List.length a1
  unfold placement.squared_loop1.body
  refine ite_spec (fun c => ?_) fun c => (spec_ok _).2 ?_
  · have c : h'.val < need.val := by scalar_tac
    refine spec_bind (push_is s' n (by omega)) fun s'' hs => spec_bind (add_is (n := n + 1) rfl (by omega)) fun n' hn' => ?_
    refine spec_bind (add_is (n := h' + 16384) (by rw [slots_val]) (by omega)) fun h'' hh => (spec_ok _).2
      ⟨⟨m + 1, ?_, hh.trans (by rw [a2, Nat.mul_succ, add_assoc]), by dsimp only; omega, .inr (by omega)⟩, by dsimp only; omega⟩
    rw [hs, List.range'_concat, ← List.append_assoc, ← a1]; simp [nats, a3]
  · have c : ¬ h'.val < need.val := by scalar_tac
    show nats s'.val = _
    have : m = (k.needs - hv.val + 16383) / 16384 := by omega
    rw [a1, Kind.squared, rule, this]

end Refine.MoulinBlock.Prog.Pl

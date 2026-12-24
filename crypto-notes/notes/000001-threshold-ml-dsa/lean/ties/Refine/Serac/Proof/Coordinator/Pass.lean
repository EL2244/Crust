import Refine.Serac.Proof.Coordinator.Hold
import Refine.Serac.Proof.Deposits
/-! # Deposits, and the pass of a batch -/
noncomputable section
namespace Refine.Serac.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open serac.coordinator (Coordinator Want)
open serac.profile (Profile)
open Refine.NunatakCores (Ident Stand out Due head Sizes tagSums Serves byPlace)
open Refine.NunatakCores.Proof.Coord (cout_length cout_mem cout_map cswap_spec Shorter head_length le_cast le_mod2 array_iff empties_spec)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
namespace Hosting

abbrev Sums := alloc.vec.Vec deposits.Both
/-- The code holds the first n of these sums, or none at all. -/
def Left (v : Sums) (l : List Both) (n : ℕ) : Prop :=
  (∀ x ∈ v.val, RedSix x.p.val) ∧ (v.val = [] ∧ l = [] ∨ n ≤ l.length ∧ v.val.map both = l.take n)

theorem last_spec (v : Sums) (l : List Both) (n : ℕ) (h : Left v l (n + 1)) :
    coordinator.last v ⦃ x v' => both x = l.getD n none' ∧ RedSix x.p.val ∧ Left v' l n ⦄ := by
  unfold coordinator.last
  step as ⟨o, v', ho, hv⟩
  obtain ⟨r, ⟨e, rfl⟩ | ⟨hn, e⟩⟩ := h
  · have : o = none := by simp [ho, e]
    subst this
    step as ⟨x, h1, h2⟩
    exact ⟨by simpa using h1, h2, by simp [hv, e], .inl ⟨by simp [hv, e], rfl⟩⟩
  · have len := congrArg List.length e
    simp only [List.length_map, List.length_take] at len
    rcases List.eq_nil_or_concat v.val with e0 | ⟨L, x, e0⟩
    · rw [e0, List.length_nil] at len; omega
    have : o = some x := by simp [ho, e0]
    subst this
    have lL : L.length = n := by simp [e0] at len; omega
    rw [e0, List.take_add_one, List.getElem?_eq_getElem (by omega)] at e
    simp only [List.concat_eq_append, List.map_append, List.map_cons, List.map_nil, Option.toList_some] at e
    obtain ⟨e1, e2⟩ := List.append_inj' e rfl
    refine (spec_ok _).2 ⟨?_, r x (by simp [e0]), fun y m => r y (List.mem_of_mem_dropLast (hv ▸ m)), .inr ⟨by omega, by simpa [hv, e0] using e1⟩⟩
    rw [List.getD_eq_getElem _ _ (by omega)]; simpa using e2

theorem back_range {α : Type} (F : ℕ → α) (n : ℕ) : (List.range n).map (fun i => F (n - 1 - i)) = (List.range n).reverse.map F := by
  apply List.ext_getElem <;> simp

theorem hold_nonces_spec (l : Items) (g : Array U8 64#usize) (n : Usize) (p : Option (Array U8 64#usize)) (v : Sums) (s : List Both)
    (h : Left v s n.val) (hl : l.val.length + n.val < Usize.max) (hr : ∀ x ∈ l.val, RedSix x.sums.p.val) :
    coordinator.hold_nonces l g n p v ⦃ l' _ => (∀ x ∈ l'.val, RedSix x.sums.p.val) ∧ l'.val.map known = l.val.map known ++
      (List.range n.val).reverse.map fun i => ⟨(bytes g.val, i), 0, .free, p.map (bytes ·.val), s.getD i none'⟩ ⦄ := by
  unfold coordinator.hold_nonces coordinator.hold_nonces_loop
  rw [← back_range]
  refine index_loop _ (fun k (x : Items × Sums) => Left x.2 s (n.val - k) ∧ (∀ y ∈ x.1.val, RedSix y.sums.p.val) ∧ x.1.val.map known =
    l.val.map known ++ (List.range k).map fun i => ⟨(bytes g.val, n.val - 1 - i), 0, .free, p.map (bytes ·.val), s.getD (n.val - 1 - i) none'⟩)
    _ _ _ _ (by simp) ⟨h, hr, by simp⟩ ?_ ?_
  · rintro i it it' ⟨a, w⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have len := congrArg List.length h3
    simp only [List.length_map, List.length_append, List.length_range] at len
    simp only [coordinator.hold_nonces_loop.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step with last_spec w s (n.val - 1 - i.val) (by rwa [show n.val - 1 - i.val + 1 = n.val - i.val by omega]) as ⟨x, w', b1, b2, b3⟩
    step as ⟨a', ea⟩
    refine ⟨_, rfl, by rwa [show n.val - (i.val + 1) = n.val - 1 - i.val by omega], fun y m => ?_, ?_⟩
    · rcases List.mem_append.1 (ea ▸ m) with m | m
      · exact h2 y m
      · rw [List.mem_singleton.1 m]; exact b2
    · simp [ea, h3, List.range_succ, known, nameId, stand, b1, e2, e1]
  · rintro it it' ⟨a, w⟩ e ⟨-, h2, h3⟩
    simp only [coordinator.hold_nonces_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h2, h3⟩

theorem new_pool_spec (g : Array U8 64#usize) (n : Usize) (v : Sums) (s : List Both) (h : Left v s (n.val + 1)) :
    coordinator.new_pool g n v ⦃ k _ => RedSix k.sums.p.val ∧ k.free.val.length = n.val ∧ (∀ κ ∈ k.free.val, RedSix κ.2.p.val) ∧
      stock k = ⟨bytes g.val, s.getD 0 none', (List.range n.val).reverse.map fun i => (i, s.getD (i + 1) none')⟩ ⦄ := by
  unfold coordinator.new_pool coordinator.new_pool_loop
  rw [← back_range]
  refine spec_bind (index_loop _ (fun k (x : Sums × alloc.vec.Vec (Usize × deposits.Both)) => Left x.1 s (n.val - k + 1) ∧
    (∀ y ∈ x.2.val, RedSix y.2.p.val) ∧ x.2.val.map (fun y => (y.1.val, both y.2)) =
      (List.range k).map fun i => (n.val - 1 - i, s.getD (n.val - 1 - i + 1) none'))
    (fun x : Sums × alloc.vec.Vec (Usize × deposits.Both) => Left x.1 s 1 ∧ (∀ y ∈ x.2.val, RedSix y.2.p.val) ∧
      x.2.val.map (fun y => (y.1.val, both y.2)) = (List.range n.val).map fun i => (n.val - 1 - i, s.getD (n.val - 1 - i + 1) none'))
    _ _ _ (by simp) ⟨h, by simp, by simp⟩ ?_ ?_) ?_
  · rintro i it it' ⟨w, a⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have len := congrArg List.length h3
    have := n.hBounds
    simp only [List.length_map, List.length_range] at len
    simp only [coordinator.new_pool_loop.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step with last_spec w s (n.val - i.val) h1 as ⟨x, w', b1, b2, b3⟩
    step as ⟨a', ea⟩
    refine ⟨_, rfl, by rwa [show n.val - (i.val + 1) + 1 = n.val - i.val by omega], fun y m => ?_, ?_⟩
    · rcases List.mem_append.1 (ea ▸ m) with m | m
      · exact h2 y m
      · rw [List.mem_singleton.1 m]; exact b2
    · simp [ea, h3, List.range_succ, b1, e2, e1, show n.val - 1 - i.val + 1 = n.val - i.val by omega]
  · rintro it it' ⟨w, a⟩ e ⟨h1, h2, h3⟩
    simp only [coordinator.new_pool_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h1, h2, h3⟩
  · rintro ⟨w, a⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    step with last_spec w s 0 h1 as ⟨x, w', b1, b2, _⟩
    exact ⟨b2, by simpa using congrArg List.length h3, h2, by simp only [stock, b1, h3]⟩

theorem answers_of_spec (answers : Messages) (holders : Slice Usize) (n : Usize) (hn : n.val ≤ holders.val.length)
    (h : ∀ j ∈ holders.val.take n.val, j.val < answers.val.length) : coordinator.answers_of answers holders n
      ⦃ r => strings r.val = ((nats holders.val).take n.val).map ((strings answers.val)[·]!) ⦄ := by
  unfold coordinator.answers_of coordinator.answers_of_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec (alloc.vec.Vec U8)) => strings v.val = ((nats holders.val).take k).map ((strings answers.val)[·]!))
    _ _ _ _ (by simp) (by simp [strings]) ?_ ?_
  · intro i it it' v hi e h1
    have len := congrArg List.length h1
    have := holders.property
    simp only [strings_length, List.length_map, List.length_take, nats_length] at len
    simp only [coordinator.answers_of_loop.body, e, bind_tc_ok]
    step as ⟨j, ej⟩
    have hj : j.val < answers.val.length := h j (by rw [ej]; exact List.mem_take_iff_getElem.2 ⟨i.val, by omega, rfl⟩)
    step as ⟨x, ex⟩
    simp only [vec_clone, bind_tc_ok]
    step as ⟨w, ew⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_add_one, List.map_append, ← h1, List.getElem?_eq_getElem (by simp; omega)]
    simp [strings, ew, ex, nats, ← ej, hj]
  · intro it it' v e h1
    simp only [coordinator.answers_of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩

/-- The first holders outside the signers are the helpers. -/
theorem helpers_eq {p : Profile} (hp : Row p) (S U : U32) (hS : Chosen p S.val) (hU : U = ~~~S) :
    (listed U.val).take (N p - T p) = helpers p S.val ∧ (helpers p S.val).length = N p - T p := by
  have sz := hp.sizes
  have bit (j) (hj : j < 32) : U.val.testBit j = !S.val.testBit j := hU ▸ NunatakCores.Proof.not_bit S hj
  have split (q : ℕ → Bool) : (List.range 32).filter q = (List.range (N p)).filter q ++ (List.range' (N p) (32 - N p)).filter q := by
    rw [← List.filter_append, List.range_eq_range', List.range_eq_range']
    conv_lhs => rw [show 32 = N p + (32 - N p) by omega, ← List.range'_append_1]
    simp
  have e1 : (List.range (N p)).filter U.val.testBit = helpers p S.val :=
    List.filter_congr fun j m => bit j (by have := List.mem_range.1 m; omega)
  have e2 : listed S.val = (List.range (N p)).filter S.val.testBit := by
    rw [listed, split, List.append_right_eq_self, List.filter_eq_nil_iff]
    intro j m
    have := (List.mem_range'_1.1 m).1
    simp [Nat.testBit_lt_two_pow (hS.2.trans_le (Nat.pow_le_pow_right (by norm_num) this))]
  have len : (helpers p S.val).length = N p - T p := by
    have := List.length_eq_length_filter_add (l := List.range (N p)) S.val.testBit
    rw [← e2, listed_length hS, List.length_range] at this
    unfold helpers; omega
  exact ⟨by rw [listed, split, e1, ← len, List.take_left], len⟩

theorem mapM_length {α β : Type} {g : α → Option β} : ∀ {l : List α} {u}, l.mapM g = some u → u.length = l.length
  | [], _, h => by cases h; rfl
  | a :: l, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, -, _, hu, rfl⟩ := h
    rw [List.length_cons, mapM_length hu, List.length_cons]
theorem summed_length {sizes all l} (h : summed sizes all = some l) : l.length = sizes.length := by
  unfold summed at h
  split at h
  · simpa using mapM_length h
  · cases h
theorem left_of {v : Sums} {l n} (h : List.Forall₂ IsBoth v.val l) (hn : l.length = n) : Left v l n := by
  refine ⟨fun x m => ?_, .inr ⟨hn.ge, ?_⟩⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    exact (List.forall₂_iff_get.1 h |>.2 i hi (h.length_eq ▸ hi)).1
  · rw [List.take_of_length_le hn.le]
    generalize v.val = a at h
    clear hn
    induction h with
    | nil => rfl
    | cons e _ ih => simp [e.2, ih]
/-- The sums that the pass of a task takes. -/
def need : order.Task → ℕ | .Attempts .. => 0 | .Nonces n _ => n.val | .Kits n => n.val + 1

variable [X : serac.Ext]

theorem deposits_spec (W : Words64) (c : Coordinator) (ended : Bool) (answers : Messages) (hc : FitCoordinator c) (he : Ended (board c) ended) :
    Coordinator.deposits c answers ⦃ r => Matches (fun v l => ∀ w ∈ c.work, Left v l (need w.order.task)) r
      ((board c).deposits c ended (strings answers.val)) ⦄ := by
  have sz := hc.group.row.sizes
  have tn : c.terms.n = c.group.profile.cores.n := hc.terms.1
  unfold Coordinator.deposits Board.deposits
  rcases ew : c.work with _ | w
  · simp [board, ew, Matches]
  have e1 : seed_engine.relay.Relay.ended w.relay = ok ended := he w ew
  have fw := hc.work w ew
  simp only [e1, bind_tc_ok, board, ew, strings_length]
  rcases ended with _ | _
  · simp [Matches]
  by_cases ln : answers.val.length = N c.group.profile
  swap
  · have : (Slice.len answers != c.terms.n) = true := by simpa [tn, UScalar.eq_equiv] using ln
    simp [this, ln, Matches]
  have : ¬ (Slice.len answers != c.terms.n) = true := by simpa [tn, UScalar.eq_equiv] using ln
  simp only [if_true, if_neg this, lift, bind_tc_ok, ln, Option.filter, and_self, decide_true, Option.map_some]
  obtain ⟨h1, h2⟩ := helpers_eq hc.group.row c.signers _ hc.signers rfl
  step as ⟨v, hv, _⟩
  step as ⟨n, hn⟩
  have hn : n.val = N c.group.profile - T c.group.profile := by rw [hn, tn]
  have tk : (nats v.val).take n.val = helpers c.group.profile c.signers.val := by rw [hv, hn, h1]
  step with answers_of_spec answers v.deref n (by
      have := congrArg List.length tk
      simp only [List.length_take, nats_length, h2] at this
      rw [deref_val]; omega) (fun j m => by
      have : j.val ∈ helpers c.group.profile c.signers.val := by
        rw [← tk, nats, ← List.map_take]; exact List.mem_map_of_mem (deref_val v ▸ m)
      rw [ln]; exact List.mem_range.1 (List.mem_of_mem_filter this)) as ⟨sent, hs⟩
  rw [deref_val, tk] at hs
  rw [← hs]
  have empty (k) : Left (alloc.vec.Vec.new deposits.Both) [] k := ⟨by simp, .inl ⟨rfl, rfl⟩⟩
  have count := fw.count
  rcases et : w.order.task with ⟨τ, names⟩ | ⟨k, _ | g⟩ | k <;> simp only [et, countOf] at count ⊢
  · exact (spec_ok _).2 fun _ _ => empty _
  · exact (spec_ok _).2 fun _ _ => empty _
  · refine spec_mono ((deposits_holds W).2 0#usize k sent.deref (by simp) count).2 fun r h => ?_
    rw [deref_val] at h
    rcases r with v | e <;> rcases es : summed (.replicate k.val (256, 0)) (strings sent.val) with _ | l <;> simp only [es, orElse, Matches] at h ⊢
    · rintro _ ⟨⟩; exact left_of h (by simp [summed_length es, et, need])
    · exact h
  · step as ⟨b, hb⟩
    by_cases k1 : c.group.profile.kind = .First
    · rw [if_pos (hb.2 k1), if_pos k1]
      refine spec_mono ((deposits_holds W).2 c.group.profile.t k sent.deref (sz.2.2.2.1.trans (by norm_num)) count).1 fun r h => ?_
      rw [deref_val] at h
      rcases r with v | e <;> rcases es : summed ((129, 1) :: .replicate k.val (1 + T c.group.profile, 63 + T c.group.profile)) (strings sent.val)
        with _ | l <;> simp only [es, orElse, Matches] at h ⊢
      · rintro _ ⟨⟩; exact left_of h (by simp [summed_length es, et, need])
      · exact h
    · rw [if_neg (mt hb.1 k1), if_neg k1]
      exact (spec_ok _).2 fun _ _ => empty _

theorem pass_spec (c : Coordinator) (w) (v : Sums) (l seen) (hc : FitCoordinator c) (hr : Room (board c)) (ew : c.work = some w)
    (hl : Left v l (need w.order.task)) (hs : Sees c w seen) :
    Coordinator.pass c v ⦃ r c' => r = .Ok () ∧ Becomes c c' ((board c).pass w l seen) ⦄ := by
  have := @usize_big
  have fw := hc.work w ew
  have fd : FitCoordinator { c with work := none } := { hc with work := by simp }
  have room := hr.1
  simp only [board, List.length_map] at room
  obtain ⟨s1, s2, s3⟩ := hs
  obtain ⟨count, ⟨p1, p2⟩, lay⟩ := fw
  unfold Coordinator.pass Board.pass
  simp only [core.option.Option.take, ew, uncurry_apply_pair, seed_engine.relay.Relay.digest, bind_tc_ok]
  rcases et : w.order.task with ⟨τ, names⟩ | ⟨k, p⟩ | k <;> simp only [et, countOf, need, kindOf, named] at count hl s1 s3 p1 p2 lay ⊢
  · obtain ⟨layout, el⟩ := Option.isSome_iff_exists.1 (lay trivial)
    obtain ⟨s, es, rfl⟩ := s3 trivial layout el
    simp only [el, es, bind_tc_ok]
    simp only [partsOf, List.length_map, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at s1 s2 p1 p2
    step with bind_spec { c with work := none } w.relay.g names.deref s fd hr (by simpa using s1) (by simpa using p1) (by simpa using p2)
      (by simpa using s2) as ⟨d, hd⟩
    rw [deref_val] at hd
    refine ⟨hd.1, hd.2.1, hd.2.2.trans ?_⟩
    rw [foldl_all]
    rfl
  · step with hold_nonces_spec c.items w.relay.g k p v l hl (by omega) hc.items as ⟨l', _, a1, a2⟩
    exact ⟨same_refl c, { fd with items := a1 }, by simp only [board, a2]⟩
  · step with new_pool_spec w.relay.g k v l hl as ⟨s, _, a0, a1, a4, a2⟩
    step as ⟨ps, a3⟩
    refine ⟨same_refl c, { fd with pools := fun x m => ?_ }, by simp [board, a3, a2]⟩
    rcases List.mem_append.1 (a3 ▸ m) with m | m
    · exact hc.pools x m
    · rw [List.mem_singleton.1 m]; exact ⟨a0, by omega, a4⟩

end Hosting
end Refine.Serac.Proof.Coord

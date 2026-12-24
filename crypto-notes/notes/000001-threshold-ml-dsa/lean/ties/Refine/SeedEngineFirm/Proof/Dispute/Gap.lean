import Refine.SeedEngineFirm.Proof.Dispute.Expand
/-! # The gap of the ties as a sum -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

/-- A loop that adds the terms g a of each item a, and moves the constant by c. -/
theorem sum_loop {α σ β : Type} (l : List α) (g : α → List (At × R)) (c : R → α → R) (Q : ℕ → σ → Sum R → Prop) (post : β → Prop)
    (body : Span × σ → Result (ControlFlow (Span × σ) β)) (n : Usize) (s : σ) (y : Sum R) (hn : n.val = l.length) (h0 : Q 0 s y)
    (hl : y.terms.length + (l.flatMap g).length < 2 ^ 56)
    (hs : ∀ (i : Usize) it it' s y (hi : i.val < l.length), nextOf it = ok (some i, it') → Q i.val s y → y.terms.length + (g l[i.val]).length < 2 ^ 56 →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ Q (i.val + 1) s' ⟨y.terms ++ g l[i.val], c y.constant l[i.val]⟩ ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → Q l.length s ⟨y.terms ++ l.flatMap g, l.foldl c y.constant⟩ →
      body (it, s) ⦃ r => ∃ z, r = done z ∧ post z ⦄) : loop body (⟨0#usize, n⟩, s) ⦃ post ⦄ := by
  refine list_loop l body (fun m x => Q m.length x ⟨y.terms ++ m.flatMap g, m.foldl c y.constant⟩) post n s hn (by simpa using h0) ?_ hd
  intro i it it' x hi e hx sub
  have := (sub.flatMap g).length_le
  rw [List.length_take, min_eq_left hi.le] at hx
  refine spec_mono (hs i it it' x _ hi e hx (by simp only [List.flatMap_append, List.flatMap_singleton, List.length_append] at this ⊢; omega)) ?_
  rintro _ ⟨x', rfl, h⟩
  refine ⟨x', rfl, ?_⟩
  rw [List.length_append, List.length_take, min_eq_left hi.le, List.flatMap_append, List.flatMap_singleton, List.foldl_append, ← List.append_assoc]
  exact h
theorem foldl_same {α β : Type} (l : List α) (x : β) : l.foldl (fun x _ => x) x = x := by induction l <;> simp [*]
theorem flatMap_le {α β : Type} {l : List α} {g : α → List β} {n : ℕ} (h : ∀ a ∈ l, (g a).length ≤ n) : (l.flatMap g).length ≤ l.length * n := by
  rw [List.length_flatMap]
  have := List.sum_le_card_nsmul (l.map fun a => (g a).length) n fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact h a ha
  rwa [List.length_map] at this
theorem flat_if {α β : Type} (l : List α) (p : α → Prop) [DecidablePred p] (g : α → List β) :
    (l.filter p).flatMap g = l.flatMap fun a => if p a then g a else [] := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases c : p a <;> simp [c, ih]
/-- A sum whose table grows with its terms. -/
def Wired (C : Dead R T) (s : sums.Sum T) (y : Sum R) : Prop := Growing C s y [] ∧ s.table.val.length ≤ y.terms.length
theorem Wired.wire {P} (W : Words64) (L : Laws C P I) {s y} (h : Wired C s y) (w : Wire) {a : Slice T} {n : ℕ} {f : ℕ → R}
    (ha : C.Are a.val ((List.range n).map f)) (h0 : 0 < n) (hl : y.terms.length + n < 2 ^ 56) :
    sums.Sum.wire I s w a ⦃ r => Wired C r ⟨y.terms ++ (List.range n).map fun i => (.lane w.val i, f i), y.constant⟩ ⦄ := by
  have := h.2
  refine spec_mono (sum_wire W L h.1 w ha (List.ne_nil_of_length_pos (by simpa)) (by simpa) (by simp; omega)) fun r ⟨r1, r2⟩ => ⟨?_, by simp at r2 ⊢; omega⟩
  rwa [show ((List.range n).map f).mapIdx (fun i c => (At.lane w.val i, c)) = (List.range n).map fun i => (.lane w.val i, f i) from
    List.ext_getElem (by simp) (by simp)] at r1

theorem shl_bit (j : Usize) (h : j.val < 32) : (1#u32 <<< j : Result U32) ⦃ r => r.val = 2 ^ j.val ⦄ := by
  refine spec_mono (U32.ShiftLeft_spec _ _ h) fun r e => ?_
  rw [e.1, show (1#u32).val = 1 from rfl, Nat.one_shiftLeft, Nat.mod_eq_of_lt]
  simpa [U32.size, U32.numBits] using Nat.pow_lt_pow_right (a := 2) (by norm_num) h
theorem moduli_check (i : Usize) (h : i.val ≤ 1) : Array.index_usize MODULI i ⦃ m => m.check = gapRing i.val ⦄ := by
  refine spec_mono (Array.index_usize_spec _ i (by simp; omega)) fun m e => ?_
  rcases Link.two_cases h with k | k <;> simp [e, k, MODULI, gapRing]
theorem modOf_le (P : Plan) (i : ℕ) : modOf P i ≤ 1 := by unfold modOf; split <;> omega
theorem gap_sizes {P} (L : Laws C P I) {m : ℕ} (h : gapRing m = C.whole) :
    sumCount m ≤ C.pack ∧ modValue m = C.top ∧ classOf (tieRing m) = C.cls := by
  rw [L.sizes.1, L.sizes.2.1, Dead.cls, ← h]
  by_cases c : m = 0 <;> simp [c, gapRing, tieRing, sumCount, modValue, classOf]
theorem Facts.linked {len} (h : Facts b len) (k : b.P.link.isSome ∨ b.P.ties.val ≠ []) : Trace.Reads b.P b.x := by
  have := h.link
  split at this
  · next e => simp [e, this.2.1] at k
  · exact this.1
theorem direct_spec (_ : Words64) {len} (h : Facts b len) (i : Usize) (ring : Ring) (hi : i.val < b.P.ties.val.length) :
    folds.direct b.P i ring ⦃ r => (r = true ↔ Direct b.P i.val ring) ⦄ := by
  unfold folds.direct Direct
  refine spec_bind (modulus_spec _ i (h.linked (.inr (List.ne_nil_of_length_pos (by omega)))).link.2.1.ties hi) fun m em => ?_
  refine spec_bind (moduli_check m (em ▸ modOf_le ..)) fun x ex => ?_
  simp only [ringEq_eq, bind_tc_ok, decide_eq_true_eq, ex, em]
  split
  swap
  · next c => simp [c]
  next c =>
  unfold folds.summed folds.summed_loop
  simp only [bind_assoc]
  refine spec_bind (summed_list _) fun l el => spec_bind (list_loop l.val _ (fun m x => x = true ↔ ∃ a ∈ m, a.tie.val = i.val)
    (fun x => x = true ↔ ∃ a ∈ l.val, a.tie.val = i.val) _ _ (by simp) (by simp) ?_ ?_) fun x hx => by simp [c, hx, el]
  · intro k it it' x hk e hx _
    simp only [folds.summed_loop.body, e, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec l k hk) fun a ea => (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [Bool.or_eq_true, hx, decide_eq_true_eq, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, ← ea,
      UScalar.eq_equiv]
  · intro it it' x e hx
    simp only [folds.summed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
theorem owners_spec {len} (h : Facts b len) (i : Usize) : folds.owners b.P i ⦃ r => r.val = owners b.P i.val ⦄ := by
  have := h.plan.1.toFramed.n_le
  unfold folds.owners folds.owners_loop owners
  refine list_loop b.P.numbers.val _ (fun m x => x.val = (m.filter fun n => ∃ j a, n.factors = .Direct j a ∧ j.val = i.val).foldl
    (fun U n => U ||| 2 ^ n.owner.val) 0) _ _ _ (by simp) rfl ?_ ?_
  · intro k it it' x hk e hx _
    obtain ⟨_, ek, rfl⟩ := spec_imp_exists (vec_get _ k hk)
    have := h.numbers _ (List.getElem_mem hk)
    simp only [folds.owners_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, ek, List.filter_append, List.foldl_append, ← hx]
    generalize b.P.numbers.val[k.val] = n at this ⊢
    cases f : n.factors with
    | Given => exact (spec_ok _).2 ⟨_, rfl, by simp [f]⟩
    | Direct t a =>
      dsimp only
      split
      · next c =>
        refine spec_bind (shl_bit _ (by omega)) fun j ej => ?_
        simp only [lift, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by simp [f, c, ej]⟩
      · next c => exact (spec_ok _).2 ⟨_, rfl, by simp [f, show ¬ t.val = i.val from fun k => c (UScalar.eq_of_val_eq k)]⟩
  · intro it it' x e hx
    simp only [folds.owners_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩

/-- t holds the weights of the link of the view. -/
def Traced (b : Seen) (t : link.trace.Trace) : Prop := ∃ y ∈ b.link, ∃ L ∈ b.P.link, Trace.IsTrace b.P y.1 (b.views (L.after.val + 3)) y.2 t
theorem tie_weights_spec [X : Ext] {aes} (A : Aes X aes) (h : On C I u v.toSeen) {t} (ht : Traced v.toSeen t) (i a n : Usize)
    (hi : i.val < v.P.ties.val.length) (hr : gapRing (modOf v.P i.val) = C.whole) (hn : a.val + n.val ≤ tied v.P i.val) :
    folds.tie_weights I t i a n ⦃ r => C.Are r.val ((List.range n.val).map fun k => tieWeight C v i.val (a.val + k)) ⦄ := by
  obtain ⟨y, ey, L, eL, ht⟩ := ht
  have rd := h.facts.linked (.inl (Option.isSome_of_mem eL))
  obtain ⟨s1, s2, -⟩ := gap_sizes h.laws hr
  have pk := h.laws.pack.2.2
  have := (rd.link.2.1.ties _ hi).1
  have := cap_eq
  have um := umax h.words
  obtain ⟨w1, w2⟩ := ht.1.2.2.1.2 i.val (ht.2.2.1 ▸ hi)
  unfold folds.tie_weights folds.tie_weights_loop0
  refine spec_bind (((traces X aes A h.words _ u.store _ rd h.sees.2.2.2).2 t _ _ _ ht).1 i hi) fun w ew => ?_
  rw [← ew] at w1 w2
  rw [List.length_map] at w1
  refine spec_bind (add_ok h.words a n (by omega)) fun z ez => ?_
  refine index_loop _ (fun k x => a.val ≤ k ∧ C.Are x.1.val ((List.range (k - a.val)).map fun k => tieWeight C v i.val (a.val + k))) _ a z _ (by omega)
    ⟨le_rfl, by rw [Nat.sub_self]; exact are_nil⟩ ?_ ?_
  · rintro l it it' ⟨out, col⟩ hl e ⟨h1, h2⟩
    simp only [folds.tie_weights_loop0.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.clear, folds.tie_weights_loop0_loop0]
    refine spec_bind (Proof.list_loop _ (fun x : U32 => x.val) (fun k => ((w.val.map (nats ·.val))[k]!)[l.val]!) (·.val < C.top) _ _ rfl ?_ ?_) fun c ⟨c1, c2⟩ => ?_
    · intro k it it' x hk e lx
      have hk : k.val < w.val.length := by simpa using hk
      obtain ⟨q1, q2⟩ := w2 _ (List.mem_map_of_mem (List.getElem_mem hk))
      rw [nats_length] at q1
      simp only [folds.tie_weights_loop0_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
      refine spec_bind (Slice.index_usize_spec w k hk) fun r er => spec_bind (vec_get r l (by rw [er]; omega)) fun j ej => ?_
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun x' ex => (spec_ok _).2 ⟨_, j, rfl, ex, ?_, ?_⟩
      · subst er; simp [ej, hk, nats, show l.val < w.val[k.val].val.length by omega]
      · subst er; exact s2 ▸ q2 _ (List.mem_map.2 ⟨j, ej ▸ List.getElem_mem _, rfl⟩)
    · intro it it' x e
      simp [folds.tie_weights_loop0_loop0.body, e]
    have lc : c.val.length = w.val.length := by simpa using congrArg List.length c1
    refine spec_bind (h.laws.along c.deref (by simp; omega) fun _ => by simpa using c2) fun x hx => ?_
    have lo : out.val.length = l.val - a.val := by simpa using Are.length h2
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun o' e' => (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
    rw [e', show l.val + 1 - a.val = l.val - a.val + 1 by omega, List.range_succ, List.map_append]
    refine Are.push h2 ⟨hx.1, hx.2.trans ?_⟩
    beta_reduce
    rw [tieWeight, show v.link = some y from ey, Option.elim, ← ew, show a.val + (l.val - a.val) = l.val by omega, deref_val, nats, c1]
    exact congrArg _ (Proof.map_of_get (f := fun m : List ℕ => m[l.val]!) (by simp) fun _ _ => rfl).symm
  · rintro it it' ⟨out, col⟩ e ⟨-, h2⟩
    simp only [folds.tie_weights_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [ez] using h2⟩
theorem negate_spec {P} (L : Laws C P I) {x : Slice T} {y} (h : C.Are x.val y) : folds.negate I x ⦃ r => C.Are r.val (y.map (- ·)) ⦄ := by
  obtain ⟨z, hz, zero⟩ := L.whole.zero
  have ly : x.val.length = y.length := Are.length h
  have : Inhabited T := ⟨z⟩
  unfold folds.negate folds.negate_loop
  refine spec_mono (Proof.set_loop (·.val) _ (fun j c => C.Is c (- y.getD j 0)) (fun _ => True) _ _ x (by simp) (by simp) trivial ?_ ?_) ?_
  · intro i it it' s _ hi e ls _ es
    have hi : i.val < x.val.length := by simpa using hi
    simp only [folds.negate_loop.body, e, bind_tc_ok, hz]
    refine spec_bind (Slice.index_usize_spec s i (show _ < s.val.length by omega)) fun c ec => ?_
    have : C.Is c (y.getD i.val 0) := by
      rw [getElem!_pos s.val _ (by omega), getElem!_pos x.val _ hi] at es
      rw [ec, es]; exact Are.get h hi
    refine spec_bind (L.whole.minus' zero this) fun d hd => spec_bind (Slice.update_spec s i d (show _ < s.val.length by omega)) fun s' e' => ?_
    exact (spec_ok _).2 ⟨_, d, rfl, by simp [e'], by rwa [zero_sub] at hd, trivial⟩
  · intro it it' s e
    simp [folds.negate_loop.body, e]
  · rintro r ⟨r1, -, r2, -⟩
    have r2 : ∀ j (k : j < r.val.length), C.Is r.val[j] (- y.getD j 0) := fun j k => by
      have := r2 j (by simp) (by simp; omega); rwa [getElem!_pos r.val j k] at this
    refine ⟨fun c hc => by obtain ⟨j, k, rfl⟩ := List.getElem_of_mem hc; exact (r2 j k).1, List.ext_getElem (by simp; omega) fun j k k' => ?_⟩
    simp only [List.length_map] at k k'
    simp [(r2 j k).2, k']
/-- The terms of a vector of ties in a slot. -/
def tieTerms (C : Dead R T) (v : View R) (s i : ℕ) : List (At × R) := (sides v.P i).zipIdx.flatMap fun u =>
  if (node v.P u.1).slot.val = s then (List.range (node v.P u.1).count.val).map fun k => (.lane u.1 k, -tieWeight C v i (tiedBefore v.P i u.2 + k)) else []
theorem add_tie_spec [X : Ext] {aes} (A : Aes X aes) (h : On C I u v.toSeen) {t} (ht : Traced v.toSeen t) (i s : Usize) (l : Slice Wire)
    (hi : i.val < v.P.ties.val.length) (hr : gapRing (modOf v.P i.val) = C.whole) (el : nats l.val = sides v.P i.val) {out y} (ho : Wired C out y)
    (hl : y.terms.length + (tieTerms C v s.val i.val).length < 2 ^ 56) :
    folds.add_tie I out v.P t (i, l) s ⦃ r => Wired C r ⟨y.terms ++ tieTerms C v s.val i.val, y.constant⟩ ⦄ := by
  obtain ⟨t1, t2⟩ := (h.facts.linked (.inr (List.ne_nil_of_length_pos (by omega)))).link.2.1.ties _ hi
  have := cap_eq
  have ll : (sides v.P i.val).length = l.val.length := by rw [← el, nats_length]
  unfold folds.add_tie folds.add_tie_loop
  refine sum_loop (sides v.P i.val).zipIdx _ (fun c _ => c) (fun k x y => Wired C x.1 y ∧ x.2.val = tiedBefore v.P i.val k) _ _ _ _ y
    (by simp [ll]) ⟨ho, rfl⟩ hl ?_ ?_
  · rintro k it it' ⟨x, a⟩ y hk e ⟨h1, h2⟩ hb
    have hk' : k.val < (sides v.P i.val).length := by simpa using hk
    obtain ⟨w, ek, ew⟩ := spec_imp_exists (Slice.index_usize_spec l k (show _ < l.val.length by omega))
    have ew : (sides v.P i.val)[k.val] = w.val := by simp only [← el, ew, nats, List.getElem_map]
    have hw := (t2 _ (ew ▸ List.getElem_mem hk')).1
    obtain ⟨_, en, rfl⟩ := spec_imp_exists (count_spec v.P w hw)
    have next : tiedBefore v.P i.val (k.val + 1) = tiedBefore v.P i.val k.val + (node v.P w.val).count.val := ew ▸ before_succ _ _ hk'
    have le : tiedBefore v.P i.val (k.val + 1) ≤ tied v.P i.val := before_le_sum ..
    simp only [folds.add_tie_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, ek, en, List.getElem_zipIdx, ew, zero_add] at h2 hb ⊢
    refine spec_bind (node_at _ hw) fun n en' => ?_
    subst en'
    refine spec_bind (Pₘ := fun r => Wired C r _) ?_ fun r hr => spec_bind (add_ok h.words _ _ (by omega)) fun a' e' => (spec_ok _).2 ⟨_, rfl, hr, by dsimp only; omega⟩
    by_cases c : (node v.P w.val).slot.val = s.val
    · rw [if_pos (UScalar.eq_of_val_eq c), if_pos c]
      rw [if_pos c] at hb
      refine spec_bind (tie_weights_spec A h ht i a _ hi hr (by omega)) fun f hf => ?_
      simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (negate_spec h.laws (x := f.slice) hf) fun g hg => ?_
      rw [List.map_map, h2] at hg
      exact h1.wire h.words h.laws w (by simpa [Function.comp_def] using hg) (h.framed.nodes _ hw).2.1 (by simpa using hb)
    · rw [if_neg fun k => c (congrArg _ k), if_neg c]
      exact (spec_ok _).2 (by simpa using h1)
  · rintro it it' ⟨x, a⟩ e ⟨h1, _⟩
    simp only [folds.add_tie_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [foldl_same] at h1⟩
/-- The terms and the constant of the sums of a dealer. -/
def nuTerms (C : Dead R T) (v : View R) (u : Sums) : List (At × R) := (List.range (node v.P u.nu.val).count.val).map fun k => (.lane u.nu.val k, C.basis ^ k)
def noted (C : Dead R T) (v : View R) (u : Sums) : R := C.join (residues u.modulus.val (replyAt v.P v.x u.gaps.val))
theorem powers_spec {P} (W : Words64) (L : Laws C P I) (n : Usize) (hn : n.val ≤ C.pack) :
    folds.add_sums_loop I ⟨0#usize, n⟩ (alloc.vec.Vec.new T) ⦃ r => C.Are r.val ((List.range n.val).map (C.basis ^ ·)) ⦄ := by
  have := L.pack.2.2
  refine spec_mono (Proof.list_loop _ C.el (C.basis ^ ·) C.good _ _ rfl ?_ ?_) fun r e => ⟨e.2, e.1⟩
  · intro k it it' x hk e lx
    simp only [folds.add_sums_loop.body, e, bind_tc_ok]
    exact spec_bind (L.power k (by omega)) fun c hc => spec_bind (alloc.vec.Vec.push_spec _ _ (by have := umax W; omega)) fun x' ex =>
      (spec_ok _).2 ⟨_, c, rfl, ex, hc.2, hc.1⟩
  · intro it it' x e
    simp [folds.add_sums_loop.body, e]
theorem add_sums_spec (h : On C I u v.toSeen) {d a} (ha : SumsOk v.P d a) (hr : gapRing a.modulus.val = C.whole) {out y} (ho : Wired C out y)
    (hl : y.terms.length + (nuTerms C v a).length < 2 ^ 56) : folds.add_sums I out u a ⦃ r => Wired C r ⟨y.terms ++ nuTerms C v a, noted C v a⟩ ⦄ := by
  obtain ⟨s1, s2, -⟩ := gap_sizes h.laws hr
  obtain ⟨a1, ⟨p1, p2, p3, p4⟩, -⟩ := ha
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, k, -, -, -, m⟩ := h.framed.steps _ p1
  simp only [p2] at m
  obtain ⟨p, ep⟩ := Option.isSome_iff_exists.1 m.2.2.2.2.2.2
  have sh := (k p ep).1
  rw [p3, p4] at sh
  unfold folds.add_sums
  simp only [h.sees.1, alloc.vec.Vec.index_slice_index]
  refine spec_bind (count_spec _ _ a1.1) fun n en => spec_bind (powers_spec h.words h.laws n (by rw [en, a1.2.2]; exact s1)) fun f hf => ?_
  subst en
  refine spec_bind (ho.wire h.words h.laws a.nu (a := f.deref) (by simpa using hf) (h.framed.nodes _ a1.1).2.1 (by simpa [nuTerms] using hl)) fun o1 h1 => ?_
  refine spec_bind (step_at _ p1) fun s es => ?_
  simp only [es, ep]
  refine spec_bind (shown_is h.sees p sh) fun d hd => spec_bind (residues_spec d) fun l el => ?_
  have t := h.facts.shown _ sh.1
  have : nats l.val = residues a.modulus.val (v.x.publics p.val) ∧ l.val.length = sumCount a.modulus.val ∧ ∀ x ∈ l.val, x.val < modValue a.modulus.val := by
    rw [el]
    generalize v.x.publics p.val = x at hd t ⊢
    unfold Batch.residues modValue
    unfold tieRing at hd
    split_ifs at hd ⊢ <;> cases d <;> cases x <;> simp only [IsVec, Vec.There, ne_eq, not_true, reduceCtorEq, false_and, true_and, exists_false] at hd t
    · obtain ⟨h1, h2, rfl⟩ := hd
      exact ⟨by rw [Vec.qs, List.map_map]; exact List.map_congr_left fun x hx => (ZMod.val_natCast_of_lt (h2 x hx)).symm, h1, h2⟩
    · obtain ⟨h1, h2, rfl⟩ := hd
      exact ⟨by rw [Vec.ss, List.map_map]; exact List.map_congr_left fun x hx => (ZMod.val_natCast_of_lt (h2 x hx)).symm, h1, h2⟩
  refine spec_bind (h.laws.along l (by omega) fun _ => s2 ▸ this.2.2) fun t ht => (spec_ok _).2 ⟨h1.1.constant ?_, h1.2⟩
  rwa [noted, replyAt, ep, Option.elim, ← this.1]
theorem add_dealer_spec (h : On C I u v.toSeen) {d} (hd : DealerOk v.P d) {out y} (ho : Wired C out y) (hl : y.terms.length +
    ((d.sums.val.filter fun a => gapRing a.modulus.val = C.whole).flatMap (nuTerms C v)).length < 2 ^ 56) : folds.add_dealer I out u d ⦃ r =>
      let l := d.sums.val.filter fun a => gapRing a.modulus.val = C.whole
      Wired C r ⟨y.terms ++ l.flatMap (nuTerms C v), l.foldl (fun _ a => noted C v a) y.constant⟩ ⦄ := by
  unfold folds.add_dealer folds.add_dealer_loop
  rw [flat_if] at hl
  refine sum_loop d.sums.val _ (fun c a => if gapRing a.modulus.val = C.whole then noted C v a else c) (fun _ => Wired C) _ _ _ _ y (by simp) ho hl ?_ ?_
  · intro k it it' x y hk e h1 hb
    obtain ⟨_, ek, rfl⟩ := spec_imp_exists (vec_get _ k hk)
    simp only [folds.add_dealer_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, ek, h.laws.rings.1]
    refine spec_bind (moduli_check _ (Link.sums_modulus hd (List.getElem_mem hk)).1) fun m em => ?_
    simp only [ringEq_eq, bind_tc_ok, decide_eq_true_eq, em]
    split
    · next c => exact spec_bind (add_sums_spec h (hd.sums _ (List.getElem_mem hk)) c h1 (by rwa [if_pos c] at hb)) fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simpa using h1⟩
  · intro it it' x e h1
    simp only [folds.add_dealer_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa only [flat_if, List.foldl_filter, decide_eq_true_eq] using h1⟩
theorem getLast_elim {α : Type} (l : List α) (f : α → R) (x : R) : l.getLast?.elim x f = l.foldl (fun _ a => f a) x := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l, a, rfl⟩ <;> simp
theorem gap_spec [X : Ext] {aes} (A : Aes X aes) (h : On C I u v.toSeen) {t} (ht : Traced v.toSeen t) (a s : Usize) (ha : a.val < v.P.terms.n.val)
    (_ : s.val < v.P.terms.slots.val) : folds.gap I u t a s ⦃ r => IsSum C r (gap C v a.val s.val) ∧ (gap C v a.val s.val).Ok C v.toSeen ⦄ := by
  have lk : LinkOk v.P := by obtain ⟨_, _, L, eL, _⟩ := ht; exact (h.facts.linked (.inl (Option.isSome_of_mem eL))).link.2.1
  have := h.framed.n_le
  have := cap_eq
  let own (d : Dealer) := d.sums.val.filter fun a => gapRing a.modulus.val = C.whole
  let g0 (d : Dealer) := if d.owner.val = a.val ∧ s.val = 0 then (own d).flatMap (nuTerms C v) else []
  let c0 (c : R) (d : Dealer) := if d.owner.val = a.val ∧ s.val = 0 then (own d).foldl (fun _ a => noted C v a) c else c
  let g1 (i : ℕ) := if Direct v.P i C.whole ∧ owners v.P i = 2 ^ a.val then tieTerms C v s.val i else []
  have e : gap C v a.val s.val = ⟨(dealers v.P).flatMap g0 ++ (List.range v.P.ties.val.length).flatMap g1, (dealers v.P).foldl c0 0⟩ := by
    simp only [gap, flat_if, getLast_elim, g0, c0, g1]
    by_cases c : s.val = 0
    · simp only [c, if_true, and_true, List.flatMap_assoc, List.foldl_flatMap]
      congr 2
      · exact List.flatMap_congr fun d _ => by split <;> rfl
      · funext x d; split <;> rfl
    · simp [c, tieTerms]
  have n0 : ∀ d ∈ dealers v.P, (g0 d).length ≤ 40 ∧ ∀ x ∈ g0 d, Named C v.toSeen x.1 := fun d hd => by
    have hd := lk.dealers d hd
    have k : ∀ x ∈ own d, (nuTerms C v x).length ≤ 20 ∧ ∀ z ∈ nuTerms C v x, Named C v.toSeen z.1 := fun x hx => by
      obtain ⟨x1, x2⟩ := List.mem_filter.1 hx
      obtain ⟨⟨w1, w2, w3⟩, -⟩ := hd.sums x x1
      refine ⟨by simp only [nuTerms, List.length_map, List.length_range, w3, sumCount]; split <;> omega, fun z hz => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
      exact ⟨w1, List.mem_range.1 hj, w2 ▸ (gap_sizes h.laws (of_decide_eq_true x2)).2.2⟩
    simp only [g0]
    split
    · have := (List.length_filter_le _ _).trans (Link.sums_length hd) |> Nat.mul_le_mul_right 20 |> (flatMap_le fun x hx => (k x hx).1).trans
      exact ⟨this, fun x hx => by obtain ⟨z, z1, z2⟩ := List.mem_flatMap.1 hx; exact (k z z1).2 x z2⟩
    · simp
  have n1 : ∀ i ∈ List.range v.P.ties.val.length, (g1 i).length ≤ 2 ^ 20 ∧ ∀ x ∈ g1 i, Named C v.toSeen x.1 := fun i hi => by
    simp only [g1]
    split
    swap
    · simp
    next c =>
    refine ⟨le_trans (b := tied v.P i) ?_ ?_, fun x hx => ?_⟩
    · rw [tied, ← List.zipIdx_map_fst 0 (sides v.P i), List.map_map, tieTerms, List.length_flatMap]
      exact List.sum_le_sum fun x _ => by split <;> simp
    · obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil (v.P.numbers.val.filter fun n => ∃ j a, n.factors = .Direct j a ∧ j.val = i) fun k => by
        have := c.2
        rw [owners, k] at this
        exact (Nat.two_pow_pos _).ne this
      obtain ⟨n1, n2⟩ := List.mem_filter.1 hn
      obtain ⟨j, _, n3, rfl⟩ := of_decide_eq_true n2
      obtain ⟨-, k1, -, -, -, k2⟩ := lk.numbers n n1
      simp only [n3] at k2
      exact k2.2.2.1 ▸ k1
    · obtain ⟨z, z1, z2⟩ := List.mem_flatMap.1 hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (List.mem_ite_nil_right.1 z2).2
      obtain ⟨w1, w2⟩ := (lk.ties i (List.mem_range.1 hi)).2 _ (List.fst_mem_of_mem_zipIdx z1)
      exact ⟨w1, List.mem_range.1 hj, w2 ▸ (gap_sizes h.laws c.1.1).2.2⟩
  have b0 := (flatMap_le fun d hd => (n0 d hd).1).trans (Nat.mul_le_mul_right 40 lk.lengths.1.le)
  have b1 := (flatMap_le fun d hd => (n1 d hd).1).trans (Nat.mul_le_mul_right _ ((List.length_range).trans_le lk.lengths.2.2.1.le))
  have ok : (gap C v a.val s.val).Ok C v.toSeen := e ▸ ⟨by simp only [List.length_append]; omega, fun x hx => (List.mem_append.1 hx).elim
    (fun k => by obtain ⟨z, z1, z2⟩ := List.mem_flatMap.1 k; exact (n0 z z1).2 x z2)
    fun k => by obtain ⟨z, z1, z2⟩ := List.mem_flatMap.1 k; exact (n1 z z1).2 x z2⟩
  unfold folds.gap folds.gap_loop0 folds.gap_loop1 folds.ties
  refine spec_bind (Pₘ := fun l => l.val = dealers v.P) ?_ fun l el => spec_bind (sum_new h.words h.laws) fun out ho => ?_
  · rw [h.sees.1]; unfold folds.dealers dealers
    cases v.P.link
    exacts [empty_spec _, by simp]
  refine spec_bind (sum_loop (dealers v.P) g0 c0 (fun _ => Wired C) (fun x => Wired C x ⟨(dealers v.P).flatMap g0, (dealers v.P).foldl c0 0⟩)
    _ _ _ ⟨[], 0⟩ (by simp [el]) ⟨ho.1, by simp [ho.2]⟩ (by simp only [List.length_nil]; omega) ?_ ?_) fun o1 h1 => ?_
  · intro k it it' x y hk e h1 hb
    obtain ⟨d, ek, ed⟩ := spec_imp_exists (Slice.index_usize_spec l k (show _ < l.val.length from el ▸ hk))
    simp only [el] at ed
    simp only [folds.gap_loop0.body, e, bind_tc_ok, uncurry_apply_pair, ek, ← ed, g0, c0, Bool.and_eq_true, decide_eq_true_eq, UScalar.eq_equiv,
      show (0#usize).val = 0 from rfl] at hb ⊢
    split
    · next c => exact spec_bind (add_dealer_spec h (lk.dealers d (ed ▸ List.getElem_mem hk)) h1 (by rwa [if_pos c] at hb)) fun r hr =>
        (spec_ok _).2 ⟨_, rfl, hr⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simpa using h1⟩
  · intro it it' x e h1
    simp only [folds.gap_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩
  simp only [bind_tc_ok, h.sees.1]
  refine sum_loop (List.range v.P.ties.val.length) g1 (fun c _ => c) (fun _ => Wired C) _ _ _ _ _ (by simp) h1 (by dsimp only; omega) ?_ ?_
  · intro k it it' x y hk e h1 hb
    have hk : k.val < v.P.ties.val.length := by simpa using hk
    simp only [folds.gap_loop1.body, e, bind_tc_ok, uncurry_apply_pair, h.laws.rings.1, List.getElem_range, g1, alloc.vec.Vec.index_slice_index] at hb ⊢
    refine spec_bind (direct_spec h.words h.facts k _ hk) fun d ed => ?_
    split
    swap
    · next c => exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg fun k => c (ed.2 k.1)]; simpa using h1⟩
    next c =>
    refine spec_bind (owners_spec h.facts k) fun o eo => spec_bind (shl_bit a (by omega)) fun j ej => ?_
    split
    swap
    · next c' => exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg fun k => c' (UScalar.eq_of_val_eq (by rw [eo, ej, k.2]))]; simpa using h1⟩
    next c' =>
    have k' : Direct v.P k.val C.whole ∧ owners v.P k.val = 2 ^ a.val := ⟨ed.1 c, by rw [← eo, ← ej, c']⟩
    rw [if_pos k'] at hb ⊢
    exact spec_bind (sides_at _ k hk) fun w ew => spec_bind (add_tie_spec A h ht k s _ hk k'.1.1 (by simpa using ew) h1 hb) fun r hr =>
      (spec_ok _).2 ⟨_, rfl, hr⟩
  · intro it it' x e' h1
    simp only [folds.gap_loop1.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [e]; rw [foldl_same] at h1; exact h1.1.1, ok⟩

end Refine.SeedEngineFirm.Dispute

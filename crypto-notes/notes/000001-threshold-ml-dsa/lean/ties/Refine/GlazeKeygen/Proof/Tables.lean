import Refine.GlazeKeygen.Proof.Tables.Level
/-! # Sums over supersets and subsets -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Refine.Pingo.Sto (bang_set sget aget)
open ControlFlow Tb

theorem IsTables.made' {t k} (h : IsTables t k) : Made t k := by
  obtain ⟨x, levels, hx, hl, _, e⟩ := h.made
  simpa [e] using Tb.new_spec hx levels hl
theorem level_sum {M : Type} [AddCommMonoid M] {k : Held} (h : Facts k.c) (g : ℕ → M) :
    (k.levels.map g).sum = ∑ a ∈ Finset.range k.c.m, ∑ A ∈ Finset.range (2 ^ (k.c.N - 1)), if cnt A = a then g A else 0 := by
  have e (a) : ((k.level a).map g).sum = ∑ A ∈ Finset.range (2 ^ (k.c.N - 1)), if cnt A = a then g A else 0 := by
    rw [← List.sum_toFinset _ (show (k.level a).Nodup from Pingo.lex_nodup _ _), ← Finset.sum_filter]
    exact Finset.sum_congr (by ext A; simpa using mem_level h) fun _ _ => rfl
  rw [Held.levels]
  induction k.c.m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih, Finset.sum_range_succ, List.flatMap_singleton, e]
/-- The sums over subsets of all that was added are the sums under W. -/
theorem added_eq {k : Held} (h : Facts k.c) (f : ℕ → ℕ → ℤ) (x I : ℕ) (c : Fin 16) :
    sub (k.c.N - 1) (added k (fun A c => (f c A : Z64)) k.c.m x) I c = (k.under k.c.sizes[x]! I (f c) k.levels : ℤ) := by
  have := h.sizes
  rw [show sub _ (added k _ k.c.m x) I = _ from whole _ _ _ _ I, Held.under, level_sum h]
  simp only [Finset.sum_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun A hA => ?_
  have : A < 2 ^ 32 := (Finset.mem_range.1 hA).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  rw [pop_eq this, pop_eq (Nat.and_le_left.trans_lt this)]
  split
  · subst a; simp
  · simp

variable [pingo.Keys]
theorem rests_spec {t k} (h : Made t k) (e : Usize) (he : e.val < k.c.m) (v : Slice Line) {G} (hv : Is (k.c.N - 1) e.val v.val G) (Y : ℕ → ℕ → ℤ)
    (hY : ∀ I ∈ k.level e.val, ∀ c : Fin 16, sub (k.c.N - 1) G I c = Y c I ∧ |Y c I| < 2 ^ 54) :
    t.rests e v ⦃ r u => u.length = v.length ∧ ∃ z, r = .Ok z ∧
      z.val.val.map (ints ·.val) = (k.level e.val).map fun I => (range 16).map fun c => -((2 ^ 29 - Y c I) / 2 ^ 30) ⦄ := by
  obtain ⟨s, es, hs, -⟩ := spots_at h e he
  obtain ⟨ls, hs⟩ := nats_map hs
  have := side
  unfold rests.Tables.rests rests.Tables.rests_loop0
  step with sum_spec h.counts _ t.n e v true _ h.n le_rfl he hv as ⟨u, hu⟩
  rw [if_pos trivial] at hu
  simp only [es, bind_tc_ok]
  refine spec_bind (room_spec _ _ _ _ (Pingo.Rp.clone_array _ _ fun _ => rfl)) ?_
  rintro _ ⟨z, rfl, hz⟩
  simp only [Pingo.branch_ok, bind_tc_ok]
  refine spec_bind (Pₘ := fun z : Z (Vec (Std.Array I32 16#usize)) => z.val.val.map (ints ·.val) =
    (k.level e.val).map fun I => (range 16).map fun c => -((2 ^ 29 - Y c I) / 2 ^ 30)) ?_ fun z hz => (spec_ok _).2 ⟨hu.length.trans hv.length.symm, z, rfl, hz⟩
  refine index_loop _ (fun j (y : Z (Vec (Std.Array I32 16#usize))) => y.val.val.length = s.val.length ∧ ∀ x < j, ∀ c < 16,
    ((y.val.val[x]!).val[c]!).val = -((2 ^ 29 - Y c (k.level e.val)[x]!) / 2 ^ 30)) _ _ _ _ (by simp) (by simp [hz]) ?_ ?_
  · rintro i it it' y hi q ⟨l, hy⟩
    have hi : i.val < s.val.length := by simpa using hi
    have mem := Pingo.Sto.bang_mem (ls ▸ hi)
    have m := (mem_level h.facts).1 mem
    obtain ⟨lt, rw'⟩ := hu.at m.1 m.2.le
    rw [← hs _ (ls ▸ hi)] at lt rw'
    simp only [rests.Tables.rests_loop0.body, q, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Pₘ := fun y' : Z (Vec (Std.Array I32 16#usize)) => y'.val.val.length = s.val.length ∧ (∀ x, x ≠ i.val → y'.val.val[x]! = y.val.val[x]!) ∧
      ∀ c < 16, ((y'.val.val[i.val]!).val[c]!).val = -((2 ^ 29 - Y c (k.level e.val)[i.val]!) / 2 ^ 30)) ?_ fun y' ⟨a, b, c⟩ =>
        (spec_ok _).2 ⟨_, rfl, a, fun x hx => by
          by_cases d : x = i.val
          · exact d ▸ c
          · rw [b x d]; exact hy x (by omega)⟩
    unfold rests.Tables.rests_loop0_loop0
    refine index_loop _ (fun j (y' : Z (Vec (Std.Array I32 16#usize))) => y'.val.val.length = s.val.length ∧ (∀ x, x ≠ i.val → y'.val.val[x]! = y.val.val[x]!) ∧
      ∀ c < j, ((y'.val.val[i.val]!).val[c]!).val = -((2 ^ 29 - Y c (k.level e.val)[i.val]!) / 2 ^ 30)) _ _ _ _ (by simp) (by simp [l]) ?_ ?_
    · rintro c it it' w hc q ⟨l', e1, e2⟩
      have hc : c.val < 16 := by omega
      obtain ⟨y1, y2⟩ := hY _ mem ⟨c.val, hc⟩
      simp only [rests.Tables.rests_loop0_loop0.body, q, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.index_slice_index, es,
        alloc.vec.Vec.index_mut_slice_index, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
      step with Pingo.Sto.uget s i hi as ⟨p, ep⟩
      have ec : (UScalar.cast .Usize p).val = p.val := Pingo.Sto.cast_small p (by scalar_tac) (.inl rfl)
      step with sget u (UScalar.cast .Usize p) (by rw [ec, ep]; exact lt) as ⟨o, eo⟩
      step with aget o c hc as ⟨x, ex⟩
      have ex : (x.val : Z64) = Y c.val (k.level e.val)[i.val]! := by rw [← y1, ← congrFun rw' ⟨c.val, hc⟩, row, ex, eo, ec, ep]
      step with rounded_spec x _ ((ZMod.intCast_eq_intCast_iff _ _ (2 ^ 64)).1 (by rw [Int.cast_natCast]; exact ex)) (y2.trans (by norm_num)) as ⟨r, er⟩
      step with Pingo.Sto.umut w.val i (by omega) as ⟨g, back, eg, hb⟩
      step as ⟨g', eg'⟩
      refine ⟨_, rfl, by simp [hb, l'], fun x hx => by rw [hb, bang_set _ _ _ _ (by omega), if_neg hx, e1 x hx], fun d hd => ?_⟩
      rw [hb, bang_set _ _ _ _ (by omega), if_pos rfl, eg', Array.set_val_eq, bang_set _ _ _ _ (by simpa using hc)]
      split
      · subst d
        rw [IScalar.cast_val_eq, er]
        simp only at y2
        rw [abs_lt] at y2
        rw [show min IScalarTy.I32.numBits IScalarTy.I64.numBits = 32 from rfl]
        exact Int.bmod_eq_of_le (by omega) (by omega)
      · rw [eg]; exact e2 d (by omega)
    · rintro it it' w q hw
      simp only [rests.Tables.rests_loop0_loop0.body, q, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left']
      rwa [this] at hw
  · rintro it it' y q ⟨l, hy⟩
    simp only [rests.Tables.rests_loop0.body, q, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left']
    refine List.ext_getElem (by simp [l, ls]) fun x p1 p2 => List.ext_getElem (by simp [ints]) fun c p3 p4 => ?_
    have p1 : x < y.val.val.length := by simpa using p1
    have p4 : c < 16 := by simpa using p4
    have := hy x (by simpa [l] using p1) c p4
    rw [getElem!_pos _ x p1, getElem!_pos _ c (by simpa using p4), getElem!_pos _ x (by omega)] at this
    simpa [ints] using this
theorem clear_all {k : Held} (v : Vec Lines) (hv : v.val.map (·.val.length) = k.c.sizes.map fun s => lines (k.c.N - 1) (k.c.N - s)) :
    rests.Tables.pass_loop0 ⟨0#usize, v.len⟩ v ⦃ u => Sums k u.val fun _ => 0 ⦄ := by
  have lv : v.val.length = k.c.sizes.length := by simpa using congrArg List.length hv
  have hv (x) (hx : x < k.c.sizes.length) : (v.val[x]!).val.val.length = lines (k.c.N - 1) (k.c.N - k.c.sizes[x]!) := by
    have := congrArg (·[x]?) hv
    rw [getElem!_pos _ x (by omega), getElem!_pos _ x hx]
    simpa [List.getElem?_eq_getElem (lv ▸ hx), hx] using this
  unfold rests.Tables.pass_loop0
  refine index_loop _ (fun j (u : Vec Lines) => u.val.length = k.c.sizes.length ∧ ∀ x < k.c.sizes.length,
    if x < j then Is (k.c.N - 1) (k.c.N - k.c.sizes[x]!) (u.val[x]!).val.val 0 else u.val[x]! = v.val[x]!) _ _ _ _ (by simp) (by simp [lv]) ?_ ?_
  · rintro i it it' u hi e ⟨l, hu⟩
    have hi : i.val < k.c.sizes.length := by simpa [lv] using hi
    simp only [rests.Tables.pass_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.index_mut_slice_index,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut]
    step with Pingo.Sto.umut u i (by omega) as ⟨z, back, ez, hb⟩
    have := hu _ hi
    rw [if_neg (by omega)] at this
    step with clear_is z.val.slice (by rw [ez, this]; exact hv _ hi) as ⟨y, hy⟩
    refine ⟨_, rfl, by simp [hb, l], fun x hx => ?_⟩
    rw [hb, bang_set _ _ _ _ (by omega)]
    by_cases c : x = i.val
    · rw [if_pos (by omega), if_pos c, c]; exact hy
    · simpa only [c, if_false, show x < i.val + 1 ↔ x < i.val by omega] using hu x hx
  · rintro it it' u e ⟨l, hu⟩
    simp only [rests.Tables.pass_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left']
    exact ⟨l, fun x hx => by have := hu x hx; rwa [if_pos (by simpa [lv] using hx)] at this⟩
omit [pingo.Keys] in
theorem lengths {k : Held} {v : List Lines} (l : v.length = k.c.sizes.length)
    (h : ∀ x < k.c.sizes.length, (v[x]!).val.val.length = lines (k.c.N - 1) (k.c.N - k.c.sizes[x]!)) :
    v.map (·.val.length) = k.c.sizes.map fun s => lines (k.c.N - 1) (k.c.N - s) :=
  List.ext_getElem (by simp [l]) fun x p1 p2 => by
    have hx : x < k.c.sizes.length := by simpa using p2
    have := h x hx
    rw [getElem!_pos _ x (l ▸ hx), getElem!_pos _ x hx] at this
    simpa using this

variable (hw : Words64) {k : Held} (hi : k.i < k.c.N)
include hw hi
set_option linter.unusedSectionVars false
theorem tables_new {x} (h : IsClass x k.c) (levels : Slice (Vec U32)) (hl : levels.val.map (nats ·.val) = (range k.c.m).map k.level) :
    rests.Tables.new x levels ⦃ t => IsTables t k ⦄ := by
  obtain ⟨t, e, m⟩ := spec_imp_exists (Tb.new_spec h levels hl)
  have := m.counts
  rw [Counts, show k.c.N - 1 + 1 = k.c.N by omega] at this
  exact e ▸ (spec_ok _).2 ⟨m.n, this, x, levels, h, hl, ‹_›, e⟩
theorem memory_spec {t} (h : IsTables t k) : t.memory ⦃ r => ∃ y, r = .Ok y ∧ IsMemory y k ⦄ := by
  have h := h.made'
  have F := h.facts
  have := F.sizes; have := F.listed
  have hm : 1 ≤ k.c.m := by unfold Class.m; omega
  obtain ⟨v, ev, hv⟩ := h.counts.get t.n h.n.le
  rw [h.n] at hv
  have la : t.at.len.val = k.c.m := by simpa using (map_at h.spots).1
  have lt := h.terms.1
  unfold rests.Tables.memory rests.Tables.memory_loop
  simp only [alloc.vec.Vec.index_slice_index, ev, bind_tc_ok]
  step as ⟨a, ha⟩
  obtain ⟨c, ec, hc⟩ := hv a (by omega)
  simp only [ec, bind_tc_ok]
  refine spec_bind (room_spec _ _ _ _ (Pingo.Rp.clone_array _ _ fun _ => rfl)) ?_
  rintro _ ⟨z, rfl, hz⟩
  simp only [Pingo.branch_ok, bind_tc_ok]
  refine index_loop _ (fun j (u : Vec Lines) => u.val.length = j ∧ ∀ x < j, (u.val[x]!).val.val.length = lines (k.c.N - 1) (k.c.N - k.c.sizes[x]!))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' u hi e ⟨l, hu⟩
    have hi : i.val < k.c.sizes.length := by scalar_tac
    simp only [rests.Tables.memory_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, ev]
    obtain ⟨⟨d, r⟩, ep, f⟩ := spec_imp_exists (Pingo.Sto.uget t.terms i (by scalar_tac))
    have e1 := (h.terms.2 _ hi).1
    rw [← f] at e1
    obtain ⟨c', ec', hc'⟩ := hv d (e1 ▸ idle_lt F hi)
    simp only [ep, ec', bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (room_spec _ _ _ _ (Pingo.Rp.clone_array _ _ fun _ => rfl)) ?_
    rintro _ ⟨y, rfl, hy⟩
    simp only [Pingo.branch_ok, bind_tc_ok]
    step as ⟨w, ew⟩
    refine ⟨_, rfl, by simp [ew, l], fun x hx => ?_⟩
    rw [ew, snoc_get _ _ _ (by omega)]
    split
    · rw [show x = i.val by omega, hy, List.length_replicate, hc', e1]
    · exact hu x (by omega)
  · rintro it it' u e ⟨l, hu⟩
    simp only [rests.Tables.memory_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left']
    have lt : t.terms.len.val = k.c.sizes.length := by simpa using lt
    rw [lt] at l hu
    exact ⟨_, rfl, by simp only [alloc.vec.Vec.length, hz, List.length_replicate, hc, ha, la]; rfl, lengths l hu⟩
/-- One pass on 16 values f c of each draw, which the workers left in parts. -/
theorem pass_spec {t} (h : IsTables t k) (drawn : Slice (Std.Array I16 16#usize)) (starts : Slice Usize) (hp : 1 ≤ starts.length ∧ starts.length ≤ 2 ^ 20)
    (f : ℕ → ℕ → ℤ) (hd : drawn.val.map (ints ·.val) =
      ((range starts.length).flatMap fun w => k.upTo starts.length w k.c.m).map fun x => (range 16).map (f · x))
    (hs : nats starts.val = (range starts.length).map fun w => ((range w).map fun v => (k.upTo starts.length v k.c.m).length).sum)
    (hf : ∀ s ∈ k.c.sizes, ∀ I ∈ k.level (k.c.N - s), ∀ c < 16, |k.under s I (f c) k.levels| < 2 ^ 54) (y) (hy : IsMemory y k) :
    t.pass drawn starts y ⦃ r y' => IsMemory y' k ∧ ∃ v, r = .Ok v ∧ v.val.map (·.val.val.map (ints ·.val)) = k.c.sizes.map fun s =>
      (k.level (k.c.N - s)).map fun I => (range 16).map fun c => -((2 ^ 29 - k.under s I (f c) k.levels) / 2 ^ 30) ⦄ := by
  have h := h.made'
  have F := h.facts
  have := F.listed
  have la : t.at.len.val = k.c.m := by simpa using (map_at h.spots).1
  have lt := h.terms.1
  have hd : Parts k starts.length drawn.val fun A c => (f c A : Z64) := by
    have := congrArg (List.map fun (l : List ℤ) (c : Fin 16) => (l[c.val]! : Z64)) hd
    simp only [List.map_map, Function.comp_def] at this
    refine (List.map_congr_left fun y _ => funext fun c => ?_).trans (this.trans (List.map_congr_left fun x _ => funext fun c => ?_))
    · rw [short, getElem!_pos y.val c.val (by simp), getElem!_pos (ints y.val) c.val (by simp [ints])]; simp [ints]
    · rw [getElem!_pos _ c.val (by simp)]; simp
  unfold rests.Tables.pass rests.Tables.pass_loop1 rests.Tables.pass_loop2
  step with clear_all y.sums hy.2 as ⟨v, hv⟩
  step as ⟨next, hn⟩
  have hn : next.val = starts.val := (congrArg (·.val) hn).symm
  refine spec_bind (Pₘ := fun y : rests.Memory => y.level.val.length = lines (k.c.N - 1) (k.c.m - 1) ∧
    Sums k y.sums.val (added k (fun A c => (f c A : Z64)) k.c.m)) ?_ fun y ⟨y1, y2⟩ => ?_
  · refine index_loop _ (fun j (s : rests.Memory × Vec Usize) => Next k starts.length s.2.val (fun _ => j) ∧
      s.1.level.val.length = lines (k.c.N - 1) (k.c.m - 1) ∧ Sums k s.1.sums.val (added k (fun A c => (f c A : Z64)) j)) _ _ _ _ (by simp)
      ⟨⟨by rw [hn], fun w hw' => by rw [hn, (map_at hs).2 w hw']; simp [Held.upTo, start]⟩, hy.1, hv.1, fun x hx => (hv.2 x hx).congr fun _ _ => by simp [added]⟩ ?_ ?_
    · rintro a it it' ⟨m, x⟩ ha e ⟨h1, h2, h3⟩
      simp only [rests.Tables.pass_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
      step with level_spec hw h a (by omega) drawn hp hd x.slice h1 m h2 h3 as ⟨x', m', g1, g2, g3⟩
      exact ⟨_, rfl, g1, g2, g3⟩
    · rintro it it' ⟨m, x⟩ e ⟨-, h2, h3⟩
      simp only [rests.Tables.pass_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left']
      exact ⟨h2, la ▸ h3⟩
  let R (s : ℕ) := (k.level (k.c.N - s)).map fun I => (range 16).map fun c => -((2 ^ 29 - k.under s I (f c) k.levels) / 2 ^ 30)
  refine spec_bind (Pₘ := fun r : core.result.Result (Vec (Z (Vec (Std.Array I32 16#usize)))) Abort × Vec Lines =>
    r.2.val.map (·.val.length) = (k.c.sizes.map fun s => lines (k.c.N - 1) (k.c.N - s)) ∧
    ∃ v, r.1 = .Ok v ∧ v.val.map (·.val.val.map (ints ·.val)) = k.c.sizes.map R) ?_ fun ⟨r, u⟩ ⟨a, b⟩ => (spec_ok _).2 ⟨⟨y1, a⟩, b⟩
  refine index_loop _ (fun j (s : Vec Lines × Vec (Z (Vec (Std.Array I32 16#usize)))) => s.1.val.length = k.c.sizes.length ∧
    (∀ x < k.c.sizes.length, (s.1.val[x]!).val.val.length = lines (k.c.N - 1) (k.c.N - k.c.sizes[x]!) ∧ (j ≤ x → s.1.val[x]! = y.sums.val[x]!)) ∧
    s.2.val.map (·.val.val.map (ints ·.val)) = (k.c.sizes.take j).map R) _ _ _ _ (by simp) ⟨y2.1, fun x hx => ⟨(y2.2 x hx).length, fun _ => rfl⟩, by simp⟩ ?_ ?_
  · rintro i it it' ⟨u, out⟩ hi e ⟨l, hu, ho⟩
    have hi : i.val < k.c.sizes.length := by simpa [y2.1] using hi
    simp only at l hu ho
    have lo : out.val.length ≤ i.val := by have := congrArg List.length ho; simp at this; omega
    obtain ⟨⟨d, r⟩, ep, g⟩ := spec_imp_exists (Pingo.Sto.uget t.terms i (by scalar_tac))
    have e1 := (h.terms.2 _ hi).1
    rw [← g] at e1
    simp only [rests.Tables.pass_loop2.body, e, ep, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut]
    step with Pingo.Sto.umut u i (by omega) as ⟨z, back, ez, hb⟩
    step with rests_spec h d (e1 ▸ idle_lt F hi) z.val.slice (by rw [e1, ez, (hu _ hi).2 le_rfl]; exact y2.2 _ hi)
      (fun c I => k.under k.c.sizes[i.val]! I (f c) k.levels)
      (fun I hI c => ⟨added_eq F f _ I c, hf _ (Pingo.Sto.bang_mem hi) I (e1 ▸ hI) c c.2⟩) as ⟨r', s, ls, w, er, hw'⟩
    simp only [er, Pingo.branch_ok, bind_tc_ok]
    step as ⟨o, eo⟩
    refine ⟨_, rfl, by simp [hb, l], fun x hx => ?_, ?_⟩
    · simp only [hb, bang_set _ _ _ _ (show i.val < u.val.length by omega)]
      split
      · subst x; exact ⟨ls.trans (ez ▸ (hu _ hi).1), by omega⟩
      · exact ⟨(hu x hx).1, fun _ => (hu x hx).2 (by omega)⟩
    · rw [eo, List.take_succ_eq_append_getElem hi, List.map_append, List.map_append, ho, List.map_singleton, hw', e1, getElem!_pos k.c.sizes i.val hi]; rfl
  · rintro it it' ⟨u, out⟩ e ⟨l, hu, ho⟩
    simp only [rests.Tables.pass_loop2.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left']
    exact ⟨lengths l fun x hx => (hu x hx).1, _, rfl, by simpa [y2.1] using ho⟩

end Refine.GlazeKeygen

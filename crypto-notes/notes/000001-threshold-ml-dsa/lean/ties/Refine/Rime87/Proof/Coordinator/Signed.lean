import Refine.Rime87.Proof.Coordinator.Answers
import Refine.Mldsa.Proof.Verify
import Refine.Rime87.Proof.CombineModel
/-! # coordinator.rs: the signature from the Sign values -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie.Coord
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Mldsa87.Encoding Sess
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}
variable {K n : ℕ} {all : Slice (alloc.vec.Vec (Option (alloc.vec.Vec Poly)))} {z : ℕ → Fin K → Option (Vec 7 Fq)}

theorem IsTold.isSome {o z} (h : IsTold o z) : o.isSome = z.isSome := by cases h <;> rfl
theorem answered_spec (h : Kept (fun m a => AreTold a.val (z m)) n all.val) (k : Usize) (hk : k.val < K) :
    coordinator.answered all k ⦃ r => r = true ↔ ∀ m < n, (z m ⟨k.val, hk⟩).isSome ⦄ := by
  unfold coordinator.answered coordinator.answered_loop
  refine spec_mono (all_loop _ (fun m => (z m ⟨k.val, hk⟩).isSome) _ _ _ (by simp) ?_ ?_) fun r hr => by simpa [h.1] using hr
  · intro i it it' s _ hi e
    have hi : i.val < n := by simpa [h.1] using hi
    unfold coordinator.answered_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    refine spec_bind (slice_index _ i (h.1 ▸ hi)) fun a ha => spec_bind (vec_index _ k (by rw [ha, (h.2 _ hi).1]; exact hk)) fun o ho =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Bool.and_eq_true, core.option.Option.is_some, ho, ha, ((h.2 _ hi).2 ⟨_, hk⟩).isSome]
  · intro it it' s e
    unfold coordinator.answered_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
theorem count_answered_spec (hK : K ≤ 256) (h : Kept (fun m a => AreTold a.val (z m)) n all.val) (a : Usize) (ha : a.val = K) :
    coordinator.count_answered all a ⦃ r => r.val = (Finset.univ.filter fun k => ∀ m < n, (z m k).isSome).card ⦄ := by
  unfold coordinator.count_answered coordinator.count_answered_loop
  refine count_loop a ha _ _ ?_ ?_
  · intro i it it' c hi e hc
    unfold coordinator.count_answered_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok, Std.lift]
    refine spec_bind (answered_spec h i hi) fun o ho => spec_bind (bump c (by omega) _) fun c' h' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h', if_congr ho rfl rfl]
  · intro it it' c e
    unfold coordinator.count_answered_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
theorem add_short (v acc : Slice Poly) (hv : v.val.length = 7) (h : In (-1) q v.val) {y : Vec 7 Fq} (ha : IsVq 7 acc.val y) :
    arith.add_mod 1#i32 v acc ⦃ r => IsVq 7 r.val (y + vq 7 v.val) ⦄ := by
  refine spec_mono (add_mod_spec _ v acc ha hv fun i hi => ?_) fun r hr => by simpa using hr
  have a := In.coef h (i := i) (by omega)
  have b := In.coef ha.2.1 (i := i) (by rw [ha.1]; omega)
  have : (q : ℤ) = 8380417 := rfl
  rw [show (1#i32).val = 1 from rfl, one_mul, abs_lt, abs_lt]; omega
theorem add_answers_spec (h : Kept (fun m a => AreTold a.val (z m)) n all.val) (k : Usize) (hk : k.val < K) (s : Slice Poly)
    (hs : IsVq 7 s.val 0) : coordinator.add_answers all k s ⦃ r => IsVq 7 r.val (∑ m ∈ Finset.range n, (z m ⟨k.val, hk⟩).getD 0) ⦄ := by
  unfold coordinator.add_answers coordinator.add_answers_loop
  refine index_loop _ (fun i (r : Slice Poly) => IsVq 7 r.val (∑ m ∈ Finset.range i, (z m ⟨k.val, hk⟩).getD 0)) _ _ _ _ (by simp) hs ?_ ?_
  · intro i it it' s hi e hs
    have hi : i.val < n := by simpa [h.1] using hi
    unfold coordinator.add_answers_loop.body coordinator.add_answer
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    refine spec_bind (slice_index _ i (h.1 ▸ hi)) fun a ha => spec_bind (vec_index _ k (by rw [ha, (h.2 _ hi).1]; exact hk)) fun o ho => ?_
    have : IsTold o (z i.val ⟨_, hk⟩) := by rw [ho, ha]; exact (h.2 _ hi).2 ⟨_, hk⟩
    rw [Finset.sum_range_succ]
    generalize z i.val ⟨_, hk⟩ = w at this
    cases this with
    | none => exact spec_bind (Pₘ := (· = s)) ((spec_ok _).2 rfl) fun r hr => (spec_ok _).2 ⟨_, rfl, by simpa [hr] using hs⟩
    | some u =>
      refine spec_bind (add_short _ s (by rw [deref_val, u.1]) (by
        rw [deref_val]; exact fun p hp j hj => And.intro (le_trans (by decide) (u.2.1 p hp j hj).1) (u.2.1 p hp j hj).2) hs) fun r hr =>
        (spec_ok _).2 ⟨_, rfl, ?_⟩
      rwa [deref_val, u.2.2] at hr
  · intro it it' s e hs
    unfold coordinator.add_answers_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [h.1] using hs⟩

theorem unsigned_poly_spec (p : Poly) : coordinator.unsigned_poly p ⦃ r => ∀ j < 256, ((r.val[j]!).val : ℤ) = co1 p j % q ⦄ := by
  unfold coordinator.unsigned_poly coordinator.unsigned_poly_loop
  refine spec_mono (fill_loop _ (fun j (u : U32) => (u.val : ℤ) = co1 p j % q) _ _ _ (by simp) (by simp) ?_ ?_) fun r h j hj =>
    h.1 j (by simp) hj
  · intro i it it' s _ hi e _ _
    unfold coordinator.unsigned_poly_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok, Std.lift]
    refine spec_bind (array_index _ i hi) fun a ha => spec_bind (freeze_spec a) fun b hb =>
      spec_bind (Array.update_spec s i _ (by simpa using hi)) fun s' h' => (spec_ok _).2 ⟨IScalar.hcast .U32 b, ?_, by rw [h']⟩
    have : (q : ℤ) = 8380417 := rfl
    have e : ((IScalar.hcast .U32 b).val : ℤ) = b.val := by scalar_tac
    rw [e, hb, ha, co1]
  · intro it it' s e
    unfold coordinator.unsigned_poly_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
theorem unsigned_spec (N : Usize) (v : Slice Poly) (c : Usize) (h1 : c.val ≤ N.val) (h2 : c.val ≤ v.val.length) :
    coordinator.unsigned N v c ⦃ r => ∀ l < c.val, ∀ j < 256, (((r.val[l]!).val[j]!).val : ℤ) = co1 v.val[l]! j % q ⦄ := by
  have one := unsigned_poly_spec
  unfold coordinator.unsigned coordinator.unsigned_loop
  refine spec_mono (fill_loop _ (fun l (u : Array U32 256#usize) => ∀ j < 256, ((u.val[j]!).val : ℤ) = co1 v.val[l]! j % q) _ _ _
    (by simp) h1 ?_ ?_) fun r h l hl => h.1 l (by simp) hl
  · intro i it it' s _ hi e _ _
    unfold coordinator.unsigned_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    exact spec_bind (slice_index _ i (by omega)) fun a ha => spec_bind (one a) fun b hb =>
      spec_bind (Array.update_spec s i _ (by simp; omega)) fun s' h' => (spec_ok _).2 ⟨_, ha ▸ hb, by rw [h']⟩
  · intro it it' s e
    unfold coordinator.unsigned_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
theorem coef_pair (v : List Poly) {m : ℕ} (l : Fin m) (i : Fin 256) : coef v (finProdFinEquiv (l, i)).val = co1 v[l.val]! i := by
  have := i.isLt
  rw [coef, finProdFinEquiv_apply_val, show (i.val + 256 * l.val) / 256 = l.val by omega, show (i.val + 256 * l.val) % 256 = i.val by omega]

variable {y : group.Group} {g : Group (G φ κ)} {x : coordinator.Session} {t : Desk φ κ}
/-- The signature from a commitment hash, a challenge, a sum of responses and high bits. -/
def signatureOf (O : Oracles φ κ) (g : Group (G φ κ)) (ctx msg ct : Bytes) (c : Challenge) (z : Vec 7 Fq) (w1 : Vec 8 (ZMod 16)) : Option Bytes :=
  ((combine g.A g.key w1 ct c z).map sigBytes).filter fun s =>
    Fips204.verify Fips204.ml87 (xof O) Refine.Mldsa.used g.pk.encode msg s ctx = some (some true)
theorem toMat_hat (A : Mat) : Combine.toMat (hat A) = A := by
  funext r s k
  simp only [Combine.toMat, hat, Fin.getElem_fin, Vector.getElem_ofFn, Fips204.intt_ntt]
variable [rime.Ext] (hX : Computes φ O)
include hX
theorem signature_spec (hy : Serves O y g) (p : rime.steer.Pick) (v : Slice Poly) (ctx msg : Slice U8) {Z : Vec 7 Fq} {w1 : Vec 8 (ZMod 16)}
    (hz : IsVq 7 v.val Z) (hw : p.w1.val.length = 8) (hw' : ∀ i : Fin (8 * 256), coef p.w1.val i = (w1 i).val) (hc : p.ctilde.val.length = 64) :
    coordinator.signature y p v ctx msg ⦃ r => r.map (bytes ·.val) = 
      signatureOf O g (bytes ctx.val) (bytes msg.val) (bytes p.ctilde.val) (pz p.c) Z w1 ⦄ := by
  have l5 := hy.keyed.row.level.l'; have k6 := hy.keyed.row.level.k
  have hq : (q : ℤ) = 8380417 := rfl
  unfold coordinator.signature signatureOf
  refine spec_bind (unsigned_spec _ v _ (by simp [l5]) (by rw [hz.1, l5])) fun zq h1 =>
    spec_bind (unsigned_spec _ _ _ (by simp [k6]) (by rw [deref_val, hw, k6])) fun wq h2 => ?_
  rw [l5] at h1; rw [k6, deref_val] at h2
  have e1 : Refine.Mldsa.vq zq.val 7 = polys Z := Vector.ext fun l hl => Vector.ext fun i hi => by
    simp only [Refine.Mldsa.vq, Refine.Mldsa.rq, polys, Vector.getElem_ofFn]
    rw [← hz.2.2, vq, coef_pair, ← Int.cast_natCast, h1 l hl i hi, ZMod.intCast_mod]
  have e2 : Refine.Mldsa.vi wq.val 8 = polys fun i => ((w1 i).val : ℤ) := Vector.ext fun l hl => Vector.ext fun i hi => by
    simp only [Refine.Mldsa.vi, Refine.Mldsa.ri, polys, Vector.getElem_ofFn]
    have := ZMod.val_lt (w1 (finProdFinEquiv (⟨l, hl⟩, ⟨i, hi⟩)))
    rw [h2 l hl i hi, ← coef_pair _ (⟨l, hl⟩ : Fin 8) ⟨i, hi⟩, hw', hq]; omega
  have red : Refine.Mldsa.AllRed zq.val 7 := ⟨by simp, fun l hl j hj => by
    have := h1 l hl j hj
    rw [hq] at this
    show _ < 8380417
    omega⟩
  rw [hy.set]
  refine spec_bind (Refine.Mldsa.sig_len_spec _) fun n hn => spec_bind (alloc.vec.from_elem_spec _ _ n rfl) fun sig hsig => ?_
  obtain ⟨key, hkey, hs, tr, hk⟩ := hy.expanded
  rw [hkey]
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  obtain ⟨set, ka, kt, ktr⟩ := key
  obtain rfl : set = .MlDsa87 := hs
  have on := Combine.on_combine g.pk g.key rfl (toMat_hat g.A) (Vector.ofFn (pz p.c)) (bytes p.ctilde.val) Z w1
  rw [show g.pk.A = g.A from rfl] at on
  rw [show (Vector.ofFn (pz p.c)).get = pz p.c from funext fun k => Vector.getElem_ofFn .., ← e1, ← e2] at on
  generalize (combine g.A g.key w1 (bytes p.ctilde.val) (pz p.c) Z).map sigBytes = S at on
  refine spec_bind (Pₘ := fun r => S = if r.2 then some (bytes r.1.val) else none) (spec_bind (unsigned_poly_spec p.c) fun cq hcq => ?_) ?_
  · have made := Refine.Mldsa.assemble_for_spec ⟨.MlDsa87, ka, kt, ktr⟩ (hat g.A) cq p.ctilde.deref zq.to_slice wq.to_slice sig.slice hk
      fun j hj => by have := hcq j hj; rw [hq] at this; show _ < 8380417; omega
    have ec : Refine.Mldsa.rq cq = Fips204.toRq (Vector.ofFn (pz p.c)) := Vector.ext fun j hj => by
      simp only [Refine.Mldsa.rq, Fips204.toRq, Vector.getElem_ofFn, Vector.getElem_map]
      rw [← Int.cast_natCast, hcq j hj, ZMod.intCast_mod]; rfl
    dsimp only at made
    erw [Refine.Mldsa.assembleOn_centre1 (P := Fips204.ml87) (hat g.A) ec] at made
    rw [to_slice_val, to_slice_val, deref_val, ← bytes_take,
      List.take_of_length_le (by rw [hc]; decide)] at made
    refine spec_bind made ?_
    rintro ⟨made, s⟩ ⟨a1, -, a3⟩
    cases made
    · exact (spec_ok _).2 (on.symm.trans (Option.not_isSome_iff_eq_none.1 fun c =>
        nomatch a1.2 ⟨by rw [hc]; decide, hsig.2.trans hn, red, by simp; decide, c⟩))
    · exact (spec_ok _).2 (on.symm.trans (a3 rfl))
  rintro ⟨s, made⟩ rfl
  cases made
  · exact (spec_ok none).2 rfl
  refine spec_bind (hX.stock _ _ ctx msg _) fun b hb => ?_
  rw [deref_val, deref_val, hy.pk, show Refine.Mldsa.par .MlDsa87 = Fips204.ml87 from rfl] at hb
  cases b
  · exact (spec_ok none).2 (by simp [Option.filter_some, show ¬ _ from fun c => nomatch hb.2 c])
  · exact (spec_ok (some s)).2 (by simp [Option.filter_some, hb.1 rfl])
omit hX in
/-- What attempt k gives. -/
abbrev tryAt (O : Oracles φ κ) (g : Group (G φ κ)) (t : Desk φ κ) (z : Fin ρ.n → Fin ρ.K → Option (Vec 7 Fq)) (k : Fin ρ.K) : Option Bytes :=
  if t.Every z k then (t.pick O g k).bind fun x => t.signature O g k x (∑ j ∈ t.S.1, (z j k).getD 0) else none
variable {z : Fin ρ.n → Fin ρ.K → Option (Vec 7 Fq)} {d : Fin ρ.n}
omit hX in
theorem every_iff (k : Fin ρ.K) : (∀ m < ρ.t, (z ((listOf t.S.1).getD m d) k).isSome) ↔ t.Every z k := by
  refine ⟨fun h j hj => ?_, fun h m hm => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ((mem_listOf ..).2 hj)
    have := h m (count t.S ▸ hm)
    rwa [List.getD_eq_getElem _ _ hm] at this
  · rw [List.getD_eq_getElem _ _ (count t.S ▸ hm)]; exact h _ (mem_at _)
theorem combine_at_spec (hy : Serves O y g) {p} (hp : ArePicks g x.picks.val (t.mu O g) t.opened p) (same : ∀ k, t.Every z k → p k = t.pick O g k)
    (hc : bytes x.ctx.val = t.ctx) (hm : bytes x.msg.val = t.msg)
    (h : Kept (fun m a => AreTold a.val (z ((listOf t.S.1).getD m d))) ρ.t all.val) (k : Usize) (hk : k.val < ρ.K) :
    coordinator.Session.combine_at x y all k ⦃ r => r.map (bytes ·.val) = tryAt O g t z ⟨k.val, hk⟩ ⦄ := by
  have hl := hy.keyed.row.level
  unfold coordinator.Session.combine_at tryAt
  refine spec_bind (answered_spec h k hk) fun b hb => ?_
  rw [every_iff] at hb
  cases b
  · exact (spec_ok none).2 (if_neg fun c => nomatch hb.2 c).symm
  rw [if_pos rfl, if_pos (hb.1 rfl)]
  refine spec_bind (vec_index _ k (hp.1 ▸ hk)) fun o ho => ?_
  have := hp.2 ⟨_, hk⟩
  rw [← ho, same _ (hb.1 rfl)] at this
  generalize t.pick O g ⟨_, hk⟩ = w at this
  cases this with
  | none => exact (spec_ok none).2 rfl
  | some u =>
    obtain ⟨w6, j, w1, pt⟩ := u.w1
    refine spec_bind (zeros_spec _) fun s ⟨z1, z2⟩ => ?_
    rw [hl.l'] at z1 z2
    simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
    refine spec_bind (add_answers_spec h k hk s.slice ⟨z1, in_of fun i hi => ?_, funext fun i => ?_⟩) fun s1 h1 =>
      spec_bind (offset_spec _ _ hl u.shift) fun v ⟨v1, v2, v3⟩ => spec_bind (add_short _ s1 (by rw [deref_val, v1]) (by
        rw [deref_val]; intro p hp j hj; exact ⟨(v2 p hp j hj).1, (v2 p hp j hj).2.trans (by decide)⟩) h1) fun s4 h4 =>
      spec_mono (signature_spec hX hy _ _ _ _ (by rw [deref_val]; exact h4) w6 w1 u.ctilde.2) fun r hr => ?_
    · rw [show coef s.slice.val i = 0 from z2 i (by rwa [show s.slice.val.length = 7 from z1] at hi)]; decide
    · rw [vq, show coef s.slice.val i = 0 from z2 i i.isLt]; rfl
    · rw [hr, Option.bind_some, Desk.signature, Combine.combined_eq O g t _ pt, signatureOf, deref_val, deref_val, deref_val, hc, hm,
        u.ctilde.1, u.c.1, v3, ← sum_list]
      congr 4
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm : m < (listOf t.S.1).length := count t.S ▸ Finset.mem_range.1 hm
      rw [List.getD_eq_getElem _ _ hm, List.getElem?_eq_getElem hm]; rfl
theorem combine_spec (hy : Serves O y g) {p} (hp : ArePicks g x.picks.val (t.mu O g) t.opened p) (same : ∀ k, t.Every z k → p k = t.pick O g k)
    (hc : bytes x.ctx.val = t.ctx) (hm : bytes x.msg.val = t.msg)
    (h : Kept (fun m a => AreTold a.val (z ((listOf t.S.1).getD m d))) ρ.t all.val) (a : Usize) (ha : a.val = ρ.K) :
    coordinator.Session.combine x y all a ⦃ r => r.map (bytes ·.val) = t.first O g z ⦄ := by
  unfold coordinator.Session.combine coordinator.Session.combine_loop
  refine index_loop _ (fun i (r : Option (alloc.vec.Vec U8)) => r.map (bytes ·.val) = (List.range i).findSome? (onNat (tryAt O g t z)))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' s hi e hs
    unfold coordinator.Session.combine_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    rw [List.range_succ, List.findSome?_append, ← hs]
    cases s
    · refine spec_bind (combine_at_spec hX hy hp same hc hm h i (ha ▸ hi)) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hr]; simp [onNat, show i.val < ρ.K from ha ▸ hi]
    · exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  · intro it it' s e hs
    unfold coordinator.Session.combine_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hs, ha, ← List.map_coe_finRange_eq_range, List.findSome?_map, Desk.first]
    congr 1; funext k; simp [onNat]

omit hX in
/-- The values of all members, read in the form F. -/
theorem chosen {F : Bytes → (Fin ρ.K → Option (Vec 7 Fq)) → Prop} {v : List (alloc.vec.Vec U8)} (hv : v.length = ρ.t)
    {all : alloc.vec.Vec (alloc.vec.Vec (Option (alloc.vec.Vec Poly)))} (d : Fin ρ.n) (hw : ∀ m < ρ.t, ∃ z, F (bytes (v[m]!).val) z)
    (ha : Kept (fun m a => ∀ z, F (bytes (v[m]!).val) z → AreTold a.val z) ρ.t all.val) :
    ∃ z₀ : Fin ρ.n → Fin ρ.K → Option (Vec 7 Fq), (∀ j ∈ t.S.1, F (entry v (listOf t.S.1) j) (z₀ j)) ∧
      Kept (fun m a => AreTold a.val (z₀ ((listOf t.S.1).getD m d))) ρ.t all.deref.val := by
  have ok' : ∀ j : Fin ρ.n, ∃ z : Fin ρ.K → Option (Vec 7 Fq), j ∈ t.S.1 → F (entry v (listOf t.S.1) j) z := fun j => by
    by_cases hj : j ∈ t.S.1
    · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ((mem_listOf ..).2 hj)
      obtain ⟨z, e⟩ := hw m (count t.S ▸ hm)
      exact ⟨z, fun _ => (entry_at hv hm).symm ▸ e⟩
    · exact ⟨fun _ => none, fun c => absurd c hj⟩
  choose z₀ hz₀ using ok'
  refine ⟨z₀, hz₀, ?_⟩
  rw [deref_val]
  refine ⟨ha.1, fun m hm => ha.2 m hm _ ?_⟩
  have hm : m < (listOf t.S.1).length := count t.S ▸ hm
  rw [List.getD_eq_getElem _ _ hm, ← entry_at hv hm]; exact hz₀ _ (mem_at hm)
omit hX in
theorem first_congr {z z' : Fin ρ.n → Fin ρ.K → Option (Vec 7 Fq)} (same : ∀ j ∈ t.S.1, z j = z' j) :
    t.Every z = t.Every z' ∧ t.first O g z = t.first O g z' := by
  have ev : t.Every z = t.Every z' := funext fun k => propext (forall₂_congr fun j hj => by rw [same j hj])
  refine ⟨ev, ?_⟩
  unfold Desk.first
  congr 1; funext k
  rw [ev, Finset.sum_congr rfl fun j hj => by rw [same j hj]]
omit hX in
theorem some_member (h : 1 ≤ ρ.t) (S : SignerSet (G φ κ)) : ∃ j, j ∈ S.1 := Finset.card_pos.1 (by rw [S.2]; exact h)

theorem signed_spec (hy : Serves O y g) (R : Links φ κ) (hR : R.desk = IsDesk O) (h : IsDesk O g x t) (v : Slice (alloc.vec.Vec U8)) :
    coordinator.Session.signed x y v ⦃ r x' => if Form.mode = .flags then Refuses r .refused ∧ R.desk g x' t else
    AtStage R g t 3 v r x' (fun _ b => ∃ z, b = answerBytes z ∧ ∀ k : Fin ρ.K, (z k).isSome → t.want k ∧ (t.pick O g k).isSome)
      (∀ z : Fin ρ.n → Fin ρ.K → Option (Vec 7 Fq), (∀ j ∈ t.S.1, entry v.val (listOf t.S.1) j = answerBytes (z j)) →
        Gives r (fun out => out.map (bytes ·.val) = t.first O g z) ∧
          R.desk g x' { t with stage := 5, passed := (Finset.univ.filter (t.Every z)).card }) ⦄ := by
  have hr := hy.keyed.row
  obtain ⟨t2, tn, -, -, k256, -⟩ := sizes ρ hr.mem
  unfold coordinator.Session.signed AtStage
  rw [hR, form_at hr, bind_tc_ok, masked_ne, bind_tc_ok]
  by_cases md : Form.mode = .flags
  · rw [if_pos (by simp [md])]; exact (spec_ok _).2 ((if_pos md).mpr ⟨⟨_, rfl, rfl⟩, h⟩)
  rw [if_neg (by simp [md])]
  simp only [if_neg md]
  rw [ready_at h hy.keyed.gid, bind_tc_ok]
  by_cases c0 : t.stage ≠ 3 ∨ v.length ≠ ρ.t
  · rw [if_pos (by exact c0)]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok, spec_ok]; exact (if_pos c0).mpr ⟨⟨_, rfl, rfl⟩, h⟩
  rw [if_neg (by exact c0)]
  simp only [if_neg c0]
  obtain ⟨s0, hv⟩ : t.stage = 3 ∧ v.val.length = ρ.t := by simpa using c0
  refine try_ok _ _ (spec_bind (all_answers_spec (answers_spec hr h s0) v hv) ?_)
  rintro r ⟨fine, w, hw, ha⟩
  refine Rime.Tie.Heard.heard_bind ?_
  rw [hw.judging h.members fun m hm => by rw [entry_at hv hm, not_not]; rfl]
  cases fine
  · subst ha
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok]; exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, h⟩
  rw [if_pos rfl] at ha
  rw [Verdict, if_pos rfl] at hw
  obtain ⟨all, rfl, ha⟩ := ha
  have d : Fin ρ.n := ⟨0, by omega⟩
  obtain ⟨z₀, hz₀, kept⟩ := chosen (t := t) hv d hw ha
  obtain ⟨j₀, hj₀⟩ := some_member (by omega) t.S
  obtain ⟨e1, e2, e3, e4⟩ := h.text (by omega)
  have p0 : x.passed.val = 0 := h.passed.1.trans (h.passed.2 (by omega))
  refine try_ok _ _ (spec_bind (count_answered_spec k256 kept _ hr.attempts) fun n hn => spec_bind (U64.add_spec (by scalar_tac)) fun n' hn' =>
    spec_bind (combine_spec (x := { x with stage := 5#u8, passed := n' }) hX hy (h.picks.1 s0)
      (fun k hk => if_pos ((hz₀ j₀ hj₀).2 k (hk j₀ hj₀)).1) e1 e2 kept _ hr.attempts) fun out ho => (spec_ok _).2 fun z hz => ?_)
  obtain ⟨ev, fi⟩ := first_congr (O := O) (g := g) fun j hj => answerBytes_inj ((hz₀ j hj).1.symm.trans (hz j hj))
  refine ⟨⟨_, rfl, ho.trans fi⟩, rfl, by simp, h.bound, h.gid, h.set, h.members, h.handles, ⟨h.made.1, by simp⟩, ⟨?_, by simp⟩,
    fun _ => h.commits (by omega), fun _ => ⟨e1, e2, e3, e4⟩, by simp⟩
  show n'.val = _
  rw [hn', p0, hn, zero_add, ← ev]
  exact congrArg Finset.card (Finset.filter_congr fun k _ => every_iff k)

theorem responded_spec (hy : Serves O y g) (R : Links φ κ) (hR : R.desk = IsDesk O) (h : IsDesk O g x t) (v : Slice (alloc.vec.Vec U8)) :
    coordinator.Session.responded x y v ⦃ r x' =>
    AtStage R g t 4 v r x' (fun _ b => ∃ z, b = responsesBytes z ∧ ∀ k : Fin ρ.K, (z k).isSome = t.want k)
      (∀ z : Fin ρ.n → Fin ρ.K → Option (Vec 7 Fq),
        (∀ j ∈ t.S.1, entry v.val (listOf t.S.1) j = responsesBytes (z j) ∧ ∀ k, (z j k).isSome = t.want k) →
        Gives r (fun out => out.map (bytes ·.val) = t.first O g z) ∧ R.desk g x' { t with stage := 5 }) ⦄ := by
  have hr := hy.keyed.row
  obtain ⟨t2, tn, -, -, k256, -⟩ := sizes ρ hr.mem
  unfold coordinator.Session.responded AtStage
  rw [hR]
  dsimp only
  rw [ready_at h hy.keyed.gid, bind_tc_ok]
  by_cases c0 : t.stage ≠ 4 ∨ v.length ≠ ρ.t
  · rw [if_pos (by exact c0)]
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok, spec_ok]; exact (if_pos c0).mpr ⟨⟨_, rfl, rfl⟩, h⟩
  rw [if_neg (by exact c0)]
  simp only [if_neg c0]
  obtain ⟨s0, hv⟩ : t.stage = 4 ∧ v.val.length = ρ.t := by simpa using c0
  refine try_ok _ _ (spec_bind (all_answers_spec (responds_spec hr h s0) v hv) ?_)
  rintro r ⟨fine, w, hw, ha⟩
  refine Rime.Tie.Heard.heard_bind ?_
  rw [hw.judging h.members fun m hm => by rw [entry_at hv hm, not_not]; rfl]
  cases fine
  · subst ha
    refine try_err _ _ ?_
    dsimp only; rw [Sess.residual, bind_tc_ok]; exact (spec_ok _).2 ⟨⟨_, rfl, rfl⟩, h⟩
  rw [if_pos rfl] at ha
  rw [Verdict, if_pos rfl] at hw
  obtain ⟨all, rfl, ha⟩ := ha
  have d : Fin ρ.n := ⟨0, by omega⟩
  obtain ⟨z₀, hz₀, kept⟩ := chosen (t := t) hv d hw ha
  obtain ⟨e1, e2, e3, e4⟩ := h.text (by omega)
  refine try_ok _ _ (spec_bind (combine_spec (x := { x with stage := 5#u8 }) hX hy (h.picks.2.1 s0).1 (fun _ _ => rfl) e1 e2 kept _
    hr.attempts) fun out ho => (spec_ok _).2 fun z hz => ?_)
  obtain ⟨-, fi⟩ := first_congr (O := O) (g := g) fun j hj => funext fun k => told_inj _ _
    (fun k => ((hz₀ j hj).2 k).trans ((hz j hj).2 k).symm) _ ((hz₀ j hj).1.symm.trans (hz j hj).1) k (List.mem_finRange k)
  exact ⟨⟨_, rfl, ho.trans fi⟩, rfl, by simp, h.bound, h.gid, h.set, h.members, h.handles, ⟨h.made.1, by simp⟩, ⟨h.passed.1, by simp⟩,
    fun _ => h.commits (by omega), fun _ => ⟨e1, e2, e3, e4⟩, by simp⟩
end Rime.Mldsa87.MaskedForm.Tie.Coord

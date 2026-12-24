import Refine.RimeEarned.Proof.Pick.Base
/-! # The point of an attempt -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
namespace Choice
open Basics ControlFlow Picks
theorem coarse_loop (h : IsRow x ρ) (base : Slice U16) (top : Slice U8) (o : Slice U32) (a : alloc.vec.Vec U32) {k : ℕ → ℤ} {O : ℕ → ℕ}
    (n : Usize) (hn : n.val = ρ.nP) (ha : a.val = []) (hb : base.length = ρ.nP) (ht : top.length = ρ.nP) (ho : IsImage ρ o.val O)
    (hk : ∀ p < ρ.nP, (top.val[p]!).val < 16 ∧
      k p = (((base.val[p]!).val : ℤ) + 16 * ρ.steps p - ρ.steps p * (top.val[p]!).val) % (16 * ρ.steps p)) :
    pick.point_loop0 ⟨0#usize, n⟩ x.number x.kind x.set x.t x.n x.h x.b1 x.bw x.ba x.bb x.l0 x.l x.ratio x.fine x.m x.hw x.ha x.hb x.cw x.ca x.cb x.d0 x.cap
      x.s0 x.ng x.nk x.listed x.peak x.squares x.k x.price x.ceiling x.lm x.x1 x.x2 x.p1 x.p2 x.gam x.nb1 x.nb2 x.chi x.a1 x.a2 x.nr x.fm x.fe
      x.nc x.lv x.dl x.counts x.sizes base top o a
      ⦃ r => r.val.length = ρ.nP ∧ ∀ p < ρ.nP, ((r.val[p]!).val : ℤ) = (ρ.grid p).dA * k p + O p ∧ (r.val[p]!).val < 2 ^ 25 ⦄ := by
  have big := @usize_big
  have ec := cell_val
  obtain ⟨lo, vo⟩ := nats_are ho.1
  have zP := h.sizes.nP
  have hb : base.val.length = ρ.nP := hb
  have ht : top.val.length = ρ.nP := ht
  unfold pick.point_loop0
  refine index_loop _ (fun i (r : alloc.vec.Vec U32) => r.val.length = i ∧
    ∀ p < i, ((r.val[p]!).val : ℤ) = (ρ.grid p).dA * k p + O p ∧ (r.val[p]!).val < 2 ^ 25) _ _ _ _ (by simp) ⟨by simp [ha], by simp⟩ ?_ ?_
  · rintro p it it' r hp e ⟨a1, a2⟩
    have hp : p.val < ρ.nP := hn ▸ hp
    unfold nextOf at e
    unfold pick.point_loop0.body
    simp only [e, bind_tc_ok, lift]
    obtain ⟨t16, ek⟩ := hk _ hp
    obtain ⟨z1, z2, z3, -⟩ := h.sizes.grid p.val
    refine spec_bind (steps_spec h p) fun l el => ?_
    have ed : (ρ.grid p.val).dA = 523776 / l.val := by rw [el]; rfl
    rw [← el] at z1 z2 z3 ek
    have z3 : l.val * (ρ.grid p.val).dA = 523776 := z3
    refine spec_bind (slice_index base p (by omega)) fun b eb => ?_
    have b16 : b.val < 2 ^ 16 := b.hBounds
    step as ⟨i50, e50⟩
    step as ⟨i51, e51⟩
    refine spec_bind (slice_index top p (by omega)) fun t et => ?_
    rw [← et] at t16 ek; rw [← eb] at ek
    have m1 : l.val * t.val ≤ l.val * 15 := Nat.mul_le_mul_left _ (by omega)
    step as ⟨i54, e54⟩
    simp only [core.convert.num.FromU32U8.from_val_eq, core.convert.num.FromU32U16.from_val_eq] at e51 e54
    step as ⟨i55, e55⟩
    step as ⟨i56, e56⟩
    step as ⟨kk, ekk⟩
    step as ⟨d, e57⟩
    rw [ec, ← ed] at e57
    have kl : kk.val < 16 * l.val := by rw [ekk, e56]; exact Nat.mod_lt _ (by omega)
    have m2 : d.val * kk.val ≤ 8380416 := by
      refine (Nat.mul_le_mul_left _ kl.le).trans ?_
      rw [e57, Nat.mul_left_comm, Nat.mul_comm _ l.val, z3]
    step as ⟨i58, e58⟩
    refine spec_bind (slice_index o p (by omega)) fun ov eo => ?_
    have eo' : ov.val = O p.val := by rw [eo]; exact vo _ hp
    have : O p.val < 8380417 := ho.2 _ hp
    step as ⟨i60, e60⟩
    step as ⟨r', er⟩
    refine ⟨_, rfl, by rw [er]; simp [a1], fun j hj => ?_⟩
    rw [er, get_concat]
    split
    · next c =>
      have : (kk.val : ℤ) = k p.val := by
        rw [ek, ekk]; push_cast
        congr 1
        · rw [e55, Nat.cast_sub (by omega), e51, e54, e50]; push_cast; ring
        · rw [e56]; push_cast; ring
      refine ⟨?_, by omega⟩
      rw [c, a1, e60, e58, eo', e57, ← this]; push_cast; ring
    · exact a2 j (by omega)
  · rintro it it' r e ⟨a1, a2⟩
    unfold nextOf at e
    unfold pick.point_loop0.body
    simp only [e, bind_tc_ok]
    rw [hn] at a1 a2
    exact (spec_ok _).2 ⟨_, rfl, a1, a2⟩
theorem fine_small (h : IsRow x ρ) : ρ.dB ≤ 10912 := by
  obtain ⟨s1, s2, -⟩ := h.sizes.steps
  have := h.sizes.L
  have := h.sizes.L'
  have s1 : ρ.L * ρ.dA = 523776 := s1
  have : 16 * ρ.dA ≤ ρ.L * ρ.dA := Nat.mul_le_mul_right _ (by omega)
  have : 3 * ρ.dB ≤ ρ.L' * ρ.dB := Nat.mul_le_mul_right _ (by omega)
  omega
theorem fine_loop (h : IsRow x ρ) (sum fine : Slice U16) {u I} (half : U32) (a : alloc.vec.Vec U32) {r : ℕ → ℤ} (hu : IsPlaces ρ u I)
    (eh : half.val = x.fine.val / 2) (hS : sum.length = ρ.nR) (hf : fine.length = ρ.nR)
    (ha : a.val.length = ρ.nP ∧ ∀ p < ρ.nP, (a.val[p]!).val < 2 ^ 25)
    (hr : ∀ i < ρ.nR, (fine.val[i]!).val ≤ 17 * ρ.L'' ∧
      r i = (((sum.val[i]!).val : ℤ) - (fine.val[i]!).val + ρ.L'' / 2) % ρ.L'' - ρ.L'' / 2) :
    pick.point_loop1 ⟨0#usize, u.at.len⟩ x.number x.kind x.set x.t x.n x.h x.b1 x.bw x.ba x.bb x.l0 x.l x.ratio x.fine x.m x.hw x.ha x.hb x.cw x.ca x.cb x.d0 x.cap
      x.s0 x.ng x.nk x.listed x.peak x.squares x.k x.price x.ceiling x.lm x.x1 x.x2 x.p1 x.p2 x.gam x.nb1 x.nb2 x.chi x.a1 x.a2 x.nr x.fm x.fe
      x.nc x.lv x.dl x.counts x.sizes sum fine u.m u.at half a
      ⦃ b => b.val.length = ρ.nP ∧ ∀ p < ρ.nP,
        ((b.val[p]!).val : ℤ) = (a.val[p]!).val + if p ∈ I then 8380416 + ρ.dB * r (I.idxOf p) else 0 ⦄ := by
  have eF := h.fine
  have zF := h.sizes.L''
  have zB := fine_small h
  have big := @usize_big
  have eq := q_val
  have ul := hu.length
  have Il := hu.2.2.1
  have nd := (places_scored h.sizes hu).1
  have hS : sum.val.length = ρ.nR := hS
  have hf : fine.val.length = ρ.nR := hf
  unfold pick.point_loop1
  refine index_loop _ (fun i (b : alloc.vec.Vec U32) => b.val.length = ρ.nP ∧ ∀ p < ρ.nP,
      ((b.val[p]!).val : ℤ) = (a.val[p]!).val + if p ∈ I.take i then 8380416 + ρ.dB * r (I.idxOf p) else 0)
    _ _ _ _ (by simp) ⟨ha.1, by simp⟩ ?_ ?_
  · rintro i it it' b hi e ⟨b1, b2⟩
    have hi : i.val < ρ.nR := by simpa [ul] using hi
    unfold nextOf at e
    unfold pick.point_loop1.body
    simp only [e, bind_tc_ok, lift]
    obtain ⟨f17, er⟩ := hr _ hi
    refine spec_bind (slice_index sum i (by omega)) fun s es => ?_
    have s16 : s.val < 2 ^ 16 := s.hBounds
    step as ⟨i52, e52⟩
    step as ⟨i53, e53⟩
    refine spec_bind (slice_index fine i (by omega)) fun f ef => ?_
    rw [← ef] at f17 er; rw [← es] at er
    simp only [core.convert.num.FromU32U16.from_val_eq] at e53
    step as ⟨i56, e56⟩
    simp only [core.convert.num.FromU32U16.from_val_eq] at e56
    step as ⟨i57, e57⟩
    step as ⟨rr, err⟩
    step as ⟨i58, e58⟩
    refine spec_bind (fine_step_spec h) fun d ed => ?_
    have rl : rr.val < 85 := by rw [err]; exact (Nat.mod_lt _ (by omega)).trans_le (by omega)
    have m1 : d.val * rr.val ≤ 10912 * 85 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i60, e60⟩
    step as ⟨i61, e61⟩
    refine spec_bind (fine_step_spec h) fun d' ed' => ?_
    have m2 : d'.val * half.val ≤ 10912 * 43 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i63, e63⟩
    step as ⟨i64, e64⟩
    refine spec_bind (places_place_spec h.sizes hu i hi) fun p ⟨pI, _, p15⟩ => ?_
    have hiI : i.val < I.length := by omega
    rw [getElem!_pos I _ hiI] at pI
    refine spec_bind (vec_mut b p (by omega)) fun ⟨v, back⟩ ⟨ev, eb⟩ => ?_
    have ni : I[i.val] ∉ I.take i.val := fun c => by
      obtain ⟨j, hj, ej⟩ := List.mem_take_iff_getElem.1 c
      have := (List.Nodup.getElem_inj_iff nd).1 ej
      omega
    have vb := b2 _ p15
    rw [← ev, pI, if_neg ni, add_zero, ← pI] at vb
    have va := ha.2 _ p15
    step as ⟨i67, e67⟩
    refine ⟨_, rfl, by rw [eb]; simpa using b1, fun j hj => ?_⟩
    rw [eb, get_set _ _ _ _ (by omega), List.take_add_one, List.getElem?_eq_getElem hiI, Option.toList_some]
    by_cases c : j = p.val
    · have rv : r i.val = (rr.val : ℤ) - half.val := by
        rw [er, err, eh, ← eF]; push_cast
        congr 1
        rw [e57, e56, Nat.cast_add, Nat.cast_sub (by omega), e53, e52, eh]; push_cast
        rw [show (s.val : ℤ) + 32 * x.fine.val - f.val + x.fine.val / 2 = s.val - f.val + x.fine.val / 2 + x.fine.val * 32 by ring,
          Int.add_mul_emod_self_left]
      rw [if_pos c, c, if_pos (by rw [pI]; exact List.mem_append_right _ (List.mem_singleton_self _)), pI,
        nd.idxOf_getElem _ hiI, ← pI, rv, e67, e64, Nat.cast_add, vb,
        Nat.cast_sub (by omega), e61, e60, e63, e58, ed, ed', eq]
      push_cast; ring
    · rw [if_neg c, b2 j hj]
      have : j ∈ I.take i.val ++ [I[i.val]] ↔ j ∈ I.take i.val := by simp [← pI, c]
      simp only [this]
  · rintro it it' b e ⟨b1, b2⟩
    unfold nextOf at e
    unfold pick.point_loop1.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, b1, ?_⟩
    rwa [vec_len_val, ul, ← Il, List.take_length] at b2
theorem reduce_loop (a : alloc.vec.Vec U32) (ha : a.val.length = ρ.nP) : pick.point_loop2 ⟨0#usize, a.len⟩ a
    ⦃ r => r.val.length = ρ.nP ∧ ∀ p < ρ.nP, (r.val[p]!).val = (a.val[p]!).val % 8380416 ⦄ := by
  have eq := q_val
  unfold pick.point_loop2
  refine spec_mono (fill_list (·.val) _ (fun j (u : U32) => u.val = (a.val[j]!).val % 8380416) _ _ a (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' s _ hi e hl _ h2
    have hi : i.val < ρ.nP := by rwa [vec_len_val, ha] at hi
    unfold nextOf at e
    unfold pick.point_loop2.body
    simp only [e, bind_tc_ok]
    step as ⟨m, em⟩
    refine spec_bind (vec_mut s i (by omega)) fun ⟨v, back⟩ ⟨ev, eb⟩ => ?_
    dsimp only at ev eb
    step as ⟨w, ew⟩
    exact ⟨_, w, by rw [ew, ev, h2 _ (.inr le_rfl), em, eq], eb w, rfl⟩
  · intro it it' s e
    unfold nextOf at e
    unfold pick.point_loop2.body
    simp [e]
  · rintro r ⟨hl, h1, -⟩
    exact ⟨hl.trans ha, fun p hp => h1 p (by simp) (by rwa [vec_len_val, ha])⟩
theorem point_spec (h : IsRow x g.ρ) (base : Slice U16) (top : Slice U8) (sum fine : Slice U16) {u I} (o : Slice U32) {B : List ℕ}
    {pads : (ℕ → ℤ) × (ℕ → ℤ)} {j O}
    (hb : base.length = g.ρ.nP ∧ ∀ p < g.ρ.nP, (base.val[p]!).val = B[g.ρ.nP * j + p]! ∧ B[g.ρ.nP * j + p]! < 16 * g.ρ.steps p)
    (ht : top.length = g.ρ.nP ∧ ∀ p < g.ρ.nP, ((top.val[p]!).val : ℤ) = pads.1 (g.ρ.nP * j + p) % 16)
    (hs : sum.length = g.ρ.nR ∧ ∀ e ∈ nats sum.val, e < g.ρ.L'')
    (hf : fine.length = g.ρ.nR ∧ ∀ i < g.ρ.nR, ((fine.val[i]!).val : ℤ) = pads.2 (g.ρ.nR * j + i) ∧ pads.2 (g.ρ.nR * j + i) ≤ 17 * g.ρ.L'')
    (hu : IsPlaces g.ρ u I) (ho : IsImage g.ρ o.val O) : pick.point x base top sum fine u o
      ⦃ a => a.length = g.ρ.nP ∧ ∀ p < g.ρ.nP, ((a.val[p]!).val : ℤ) = g.point B pads j O I (nats sum.val) p ∧ (a.val[p]!).val < q ⦄ := by
  unfold pick.point Group.point
  dsimp only
  generalize hk : (fun p => (nth B (g.ρ.nP * j + p) - g.ρ.steps p * pads.1 (g.ρ.nP * j + p)) % (16 * (g.ρ.steps p : ℤ))) = k
  have hk' p := congrFun hk p
  generalize hr : (fun i => (nth (nats sum.val) i - pads.2 (g.ρ.nR * j + i) + (g.ρ.L'' : ℤ) / 2) % g.ρ.L'' - g.ρ.L'' / 2) = r
  have hr' i := congrFun hr i
  simp only [hk', hr']
  step as ⟨half, eh⟩
  refine spec_bind (row_places_spec h) fun _ _ => spec_bind (row_places_spec h) fun n hn => ?_
  refine spec_bind (coarse_loop (k := k) h base top o _ n hn rfl hb.1 ht.1 ho fun p hp => ?_) fun a ⟨a1, a2⟩ => ?_
  · have t := ht.2 p hp
    refine ⟨by omega, ?_⟩
    rw [← hk', t, nth, ← (hb.2 p hp).1]
    generalize pads.1 (g.ρ.nP * j + p) = P
    generalize (g.ρ.steps p : ℤ) = L
    rw [show ((base.val[p]!).val : ℤ) + 16 * L - L * (P % 16) = (base.val[p]!).val - L * P + 16 * L * (1 + P / 16) by
      rw [Int.emod_def]; ring, Int.add_mul_emod_self_left]
  refine spec_bind (fine_loop (r := r) h sum fine half a hu eh hs.1 hf.1 ⟨a1, fun p hp => (a2 p hp).2⟩ fun i hi => ?_) fun b ⟨b1, b2⟩ => ?_
  · obtain ⟨f1, f2⟩ := hf.2 i hi
    refine ⟨by omega, ?_⟩
    have l : sum.val.length = g.ρ.nR := hs.1
    rw [← hr', f1, nth, getElem!_pos (nats sum.val) i (by simp; omega), getElem!_pos sum.val i (by omega)]
    simp [nats]
  refine spec_mono (reduce_loop b b1) fun c ⟨c1, c2⟩ => ⟨c1, fun p hp => ⟨?_, ?_⟩⟩
  · rw [c2 p hp, Int.natCast_mod, b2 p hp, (a2 p hp).1]
    show _ % (8380416 : ℤ) = _ % 8380416
    split <;> generalize ((g.ρ.grid p).dA : ℤ) * k p = y <;> generalize (g.ρ.dB : ℤ) * r (I.idxOf p) = y' <;> omega
  · rw [c2 p hp]
    exact (Nat.mod_lt _ (by norm_num)).trans (by show 8380416 < 8380417; norm_num)
end Choice
end Refine.RimeEarned

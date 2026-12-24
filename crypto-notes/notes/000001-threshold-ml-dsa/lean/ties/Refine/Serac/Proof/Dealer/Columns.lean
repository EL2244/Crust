import Refine.Serac.Proof.Dealer.Calls
/-! # Points modulo P and over K -/
noncomputable section
namespace Refine.Serac.Proof.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.key (Group Share)
open serac.profile (Profile Kind)
open Refine.NunatakCores (deg byPlace slotF coefficients elementsF valueAt drawnK)
open Refine.NunatakCores.Proof.Points Refine.NunatakCores.Proof.Keys
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA matrixVectorNTT ntt intt)
open Refine.Mldsa (vq AllRed Gives used matrixOf read SignedPoly)

/-- n rows of length L stand for these values. -/
def Grid {T β : Type} [Inhabited T] (R : T → β → Prop) (out : List (alloc.vec.Vec T)) (n L : ℕ) (a : ℕ → ℕ → β) : Prop :=
  out.length = n ∧ ∀ k < n, (out[k]!).val.length = L ∧ ∀ b < L, R (out[k]!).val[b]! (a k b)
theorem Grid.congr {T β : Type} [Inhabited T] {R : T → β → Prop} {out n L a a'} (h : Grid R out n L a) (e : ∀ k < n, ∀ b < L, a k b = a' k b) :
    Grid R out n L a' := ⟨h.1, fun k hk => ⟨(h.2 k hk).1, fun b hb => e k hk b hb ▸ (h.2 k hk).2 b hb⟩⟩
theorem Grid.set {T β : Type} [Inhabited T] {R : T → β → Prop} {out n L a} (h : Grid R out n L a) {j i : ℕ} (hj : j < n) (hi : i < L)
    {w : alloc.vec.Vec T} {x y} (hw : w.val = (out[j]!).val.set i x) (hx : R x y) :
    Grid R (out.set j w) n L fun k b => if k = j ∧ b = i then y else a k b := by
  refine ⟨by simp [h.1], fun k hk => ?_⟩
  rw [get_set _ _ _ _ (h.1 ▸ hj)]
  obtain ⟨l, r⟩ := h.2 k hk
  split
  · rename_i c
    subst c
    refine ⟨by rw [hw, List.length_set, l], fun b hb => ?_⟩
    rw [hw, get_set _ _ _ _ (l ▸ hi)]
    split
    · rename_i c; simpa [c] using hx
    · rename_i c; simpa [c] using r b hb
  · rename_i c
    exact ⟨l, fun b hb => by simpa [c] using r b hb⟩
theorem Grid.zero {T β : Type} [Inhabited T] {R : T → β → Prop} {z : alloc.vec.Vec T} {n L : ℕ} {x y} (hz : z.val = List.replicate L x) (hx : R x y) :
    Grid R (List.replicate n z) n L fun _ _ => y := ⟨by simp, fun k hk => by
  rw [show (List.replicate n z)[k]! = z by simp [hk], hz]
  exact ⟨by simp, fun b hb => by simpa [hb] using hx⟩⟩

theorem horner_p_spec (out : Slice (alloc.vec.Vec U64)) (i : Usize) (next : U64) {n L a c} (hn : n ≤ 31) (hi : i.val < L)
    (h : Grid IsP out.val n L a) (hc : IsP next c) :
    dealer.horner_p out i next ⦃ r => Grid IsP r.val n L fun k b => if b = i.val then a k b * pointP k + c else a k b ⦄ := by
  unfold dealer.horner_p dealer.horner_p_loop
  have len : (Slice.len out).val = n := by simp [h.1]
  refine index_loop _ (fun j (r : Slice (alloc.vec.Vec U64)) => Grid IsP r.val n L fun k b =>
    if k < j ∧ b = i.val then a k b * pointP k + c else a k b) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · rintro j it it' r hj e hr
    rw [len] at hj
    have h1 := hr.1
    obtain ⟨a1, a2⟩ := hr.2 _ hj
    simp only [dealer.horner_p_loop.body, e, bind_tc_ok, lift]
    step with Residue.slice_at_spec r j (by omega) as ⟨v, hv⟩
    rw [← hv] at a1 a2
    step as ⟨u, hu⟩
    have hu' := a2 _ hi
    simp only [getElem!_pos v.val i.val (by omega), ← hu, lt_irrefl, false_and, if_false] at hu'
    have e1 : (UScalar.cast .U64 j).val = j.val := by rw [UScalar.cast_val_eq]; simp; omega
    step as ⟨x, hx⟩
    step with p_mul u x hu' (isP_of_val (n := j.val + 1) (by omega) (by unfold wideP q; omega)) as ⟨m, hm⟩
    step with p_add m next hm hc as ⟨z, hz⟩
    step as ⟨v1, back, hv1, hb⟩
    have ev : v1 = r.val[j.val]! := by rw [hv1, getElem!_pos]
    have l1 : v1.val.length = L := by rw [ev, ← hv]; exact a1
    step as ⟨o, back1, ho, hb1⟩
    refine ⟨_, rfl, ?_⟩
    rw [hb, Slice.set_val_eq]
    refine (hr.set hj hi (by rw [hb1, alloc.vec.Vec.set_val_eq, ev]) hz).congr fun k _ b _ => ?_
    by_cases c1 : k = j.val <;> by_cases c2 : b = i.val <;> simp [c1, c2, pointP, le_iff_lt_or_eq]
  · rintro it it' r e hr
    simp only [dealer.horner_p_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr.congr fun k hk b _ => by simp only [len, hk, true_and]⟩

/-- The stream has given the first u values of the list l, which ends at place j. -/
def Left (t : Tape) (l : List ℕ) (j u : ℕ) (s : mldsa.keccak.Stream) : Prop :=
  ∃ i, Gives s t i ∧ manyBelowWide t (l.length - u) i = some (l.drop u, j)
theorem share_p_spec (W : Words64) {t i l j} (v : Slice U64) (g n : Usize) (s : mldsa.keccak.Stream) (hv : RedP v.val) (hf : g.val ≤ 31)
    (hn : n.val ≤ 31) (h : Gives s t i) (e : manyBelowWide t (g.val * v.val.length) i = some (l, j)) :
    dealer.share_p v g n s ⦃ r s' => r.val.length = n.val ∧ Gives s' t j ∧ ∀ k < n.val, (r.val[k]!).val.length = v.val.length ∧
      ∀ a < v.val.length, IsP (r.val[k]!).val[a]! (valueAt g.val (resP v.val[a]!) (fun d => (l[d * v.val.length + a]! : ℕ)) (pointP k)) ⦄ := by
  unfold dealer.share_p
  have := umax W
  have ll := (Pads.manyWide_far e).1
  step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 v.len rfl as ⟨z, hz, _⟩
  step with alloc.vec.from_elem_spec _ z n (clone_vec core.clone.CloneU64 (fun _ => rfl) z) as ⟨out, ho, _⟩
  step as ⟨top, htop⟩
  have lv : (Slice.len v).val = v.val.length := by simp
  rw [lv] at hz
  generalize hL : v.val.length = L at *
  obtain ⟨co, hco⟩ : ∃ co : ℕ → ℕ → Fp, co = fun a d => if d < g.val then ((l[d * L + a]! : ℕ) : Fp) else resP v.val[a]! := ⟨_, rfl⟩
  unfold dealer.share_p_loop0
  refine index_loop _ (fun d (x : mldsa.keccak.Stream × alloc.vec.Vec (alloc.vec.Vec U64)) => Left t l j (d * L) x.1 ∧
    Grid IsP x.2.val n.val L fun k a => steps (co a) (pointP k) d) _ _ _ _ (by simp)
    ⟨⟨i, h, by simpa [ll] using e⟩, ho ▸ Grid.zero hz ⟨by decide, by simp only [resP]; rfl⟩⟩ ?_ ?_
  · rintro d it it' ⟨st, r⟩ hd e' ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [dealer.share_p_loop0.body, e', bind_tc_ok]
    have key : dealer.share_p_loop0_loop0 ⟨0#usize, v.len⟩ v g st r d ⦃ s' r' => Left t l j ((d.val + 1) * L) s' ∧
        Grid IsP r'.val n.val L fun k a => steps (co a) (pointP k) (d.val + 1) ⦄ := by
      unfold dealer.share_p_loop0_loop0
      refine index_loop _ (fun m (x : mldsa.keccak.Stream × alloc.vec.Vec (alloc.vec.Vec U64)) => Left t l j (d.val * L + m) x.1 ∧
        Grid IsP x.2.val n.val L fun k a => steps (co a) (pointP k) (if a < m then d.val + 1 else d.val)) _ _ _ _ (by simp)
        ⟨h1, by simpa using h2⟩ ?_ ?_
      · rintro m it it' ⟨st, r⟩ hm e' ⟨⟨p, g1, g2⟩, g3⟩
        dsimp only at g1 g3
        rw [lv] at hm
        simp only [dealer.share_p_loop0_loop0.body, e', bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
        apply WP.spec_bind (Pₘ := fun x : mldsa.keccak.Stream × U64 => Left t l j (d.val * L + (m.val + 1)) x.1 ∧ IsP x.2 (co m.val d.val))
        · split
          · have hd' : d.val < g.val := by scalar_tac
            have b1 := Nat.mul_le_mul_right L (show d.val + 1 ≤ g.val from hd')
            rw [Nat.add_mul, Nat.one_mul] at b1
            rw [show l.length - (d.val * L + m.val) = l.length - (d.val * L + (m.val + 1)) + 1 by omega] at g2
            obtain ⟨x, k, l', c1, c2, c3⟩ := Pads.manyWide_cons g2
            rw [List.drop_eq_getElem_cons (by omega)] at c1
            obtain ⟨c0, c1⟩ := List.cons.inj c1
            step with p_draw st g1 c2 as ⟨y, st', hy, hs⟩
            refine ⟨⟨k, hs, by rw [c3, ← c1]; rfl⟩, ?_⟩
            simp only [hco, hd', if_true]
            rw [getElem!_pos l _ (by omega), c0]
            exact isP_of_val hy (Pads.belowWide_far c2).1
          · have hd' : g.val ≤ d.val := by scalar_tac
            have b1 := Nat.mul_le_mul_right L hd'
            step with Residue.slice_at_spec v m (by omega) as ⟨y, hy⟩
            refine ⟨⟨p, g1, ?_⟩, ?_⟩
            · rw [List.drop_of_length_le (by omega), Nat.sub_eq_zero_of_le (by omega)] at g2 ⊢
              exact g2
            · simp only [hco, hd'.not_gt, if_false, hy]
              exact isP_self (redP_get hv _)
        · rintro ⟨st', y⟩ ⟨c1, c2⟩
          simp only [uncurry_apply_pair]
          step with horner_p_spec r.slice m y hn hm g3 c2 as ⟨r', hr⟩
          refine ⟨_, rfl, c1, hr.congr fun k _ a _ => ?_⟩
          by_cases c : a = m.val
          · simp [c, steps]
          · simp only [c, if_false, show a < m.val + 1 ↔ a < m.val by omega]
      · rintro it it' ⟨st, r⟩ e' ⟨g1, g3⟩
        simp only [dealer.share_p_loop0_loop0.body, e', bind_tc_ok]
        rw [lv] at g1 g3
        exact (spec_ok _).2 ⟨_, rfl, by rwa [Nat.add_mul, Nat.one_mul], g3.congr fun k _ a ha => by simp only [ha, if_true]⟩
    step with key as ⟨s', r', q1, q2⟩
    exact ⟨_, rfl, q1, q2⟩
  · rintro it it' ⟨st, r⟩ e' ⟨⟨p, g1, g2⟩, h2⟩
    simp only [dealer.share_p_loop0.body, e', bind_tc_ok]
    rw [htop] at g2 h2
    rw [Nat.sub_eq_zero_of_le (by rw [ll, Nat.add_mul]; omega)] at g2
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj g2)
    refine (spec_ok _).2 ⟨_, rfl, h2.1, g1, fun k hk => ⟨(h2.2 k hk).1, fun a ha => ?_⟩⟩
    have := (h2.2 k hk).2 a ha
    rw [← steps_all]
    simpa only [hco] using this

theorem horner_k_spec (out : Slice (alloc.vec.Vec seed_engine.k.K)) (e : seed_engine.small.Small) (i : Usize) (next : seed_engine.k.K) {m n L a}
    (he : IsSmall e m) (hn : n ≤ 31) (hm : n < 2 ^ m) (hi : i.val < L) (h : Grid (elK · = ·) out.val n L a) :
    dealer.horner_k out e i next ⦃ r => Grid (elK · = ·) r.val n L fun k b => if b = i.val then a k b * pointE m k + elK next else a k b ⦄ := by
  unfold dealer.horner_k dealer.horner_k_loop
  have len : (Slice.len out).val = n := by simp [h.1]
  refine index_loop _ (fun j (r : Slice (alloc.vec.Vec seed_engine.k.K)) => Grid (elK · = ·) r.val n L fun k b =>
    if k < j ∧ b = i.val then a k b * pointE m k + elK next else a k b) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · rintro j it it' r hj e' hr
    rw [len] at hj
    have h1 := hr.1
    obtain ⟨a1, a2⟩ := hr.2 _ hj
    simp only [dealer.horner_k_loop.body, e', bind_tc_ok, lift]
    step with Residue.slice_at_spec r j (by omega) as ⟨v, hv⟩
    rw [← hv] at a1 a2
    step as ⟨u, hu⟩
    have hu' := a2 _ hi
    simp only [getElem!_pos v.val i.val (by omega), ← hu, lt_irrefl, false_and, if_false] at hu'
    have e1 : (UScalar.cast .U8 j).val = j.val := by rw [UScalar.cast_val_eq]; simp; omega
    step as ⟨y, hy⟩
    step with embedK_spec e y he (isE_point hm hj (by omega : y.val = j.val + 1)) as ⟨x, hx⟩
    step as ⟨w, hw⟩
    step as ⟨z, hz⟩
    step as ⟨v1, back, hv1, hb⟩
    have ev : v1 = r.val[j.val]! := by rw [hv1, getElem!_pos]
    have l1 : v1.val.length = L := by rw [ev, ← hv]; exact a1
    step as ⟨o, back1, ho, hb1⟩
    refine ⟨_, rfl, ?_⟩
    rw [hb, Slice.set_val_eq]
    refine (hr.set hj hi (by rw [hb1, alloc.vec.Vec.set_val_eq, ev]) (hz.trans (by rw [hw, hu', hx]))).congr fun k _ b _ => ?_
    by_cases c1 : k = j.val <;> by_cases c2 : b = i.val <;> simp [c1, c2, le_iff_lt_or_eq]
  · rintro it it' r e' hr
    simp only [dealer.horner_k_loop.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr.congr fun k hk b _ => by simp only [len, hk, true_and]⟩

theorem share_k_spec (W : Words64) {t i} (v : Slice seed_engine.k.K) (p : Profile) (s : mldsa.keccak.Stream) (hp : Row p) (h : Gives s t i) :
    dealer.share_k v p s ⦃ r s' => r.val.length = N p ∧ Gives s' t (i + 32 * (f p * v.val.length)) ∧ ∀ k < N p, elsK (r.val[k]!).val =
      (List.range v.val.length).map fun a => valueAt (f p) (elK v.val[a]!) (fun d => drawnK t i (d * v.val.length + a)) (pointE (deg p.cores) k) ⦄ := by
  unfold dealer.share_k
  have := umax W
  have sz := hp.sizes
  have hd : N p ≤ 31 ∧ N p < 2 ^ deg p.cores := by have := hp.cores.degree.2; unfold N slots at *; omega
  step with NunatakCores.Proof.small_spec' hp.cores as ⟨e, he⟩
  step with alloc.vec.from_elem_spec seed_engine.k.K.Insts.CoreCloneClone seed_engine.k.K.ZERO v.len rfl as ⟨z, hz, _⟩
  step with alloc.vec.from_elem_spec _ z p.cores.n (clone_vec seed_engine.k.K.Insts.CoreCloneClone (fun _ => rfl) z) as ⟨out, ho, _⟩
  step as ⟨top, htop⟩
  have lv : (Slice.len v).val = v.val.length := by simp
  rw [lv] at hz
  generalize hL : v.val.length = L at *
  generalize deg p.cores = m at *
  obtain ⟨co, hco⟩ : ∃ co : ℕ → ℕ → K, co = fun a d => if d < f p then drawnK t i (d * L + a) else elK v.val[a]! := ⟨_, rfl⟩
  unfold dealer.share_k_loop0
  refine index_loop _ (fun d (x : mldsa.keccak.Stream × alloc.vec.Vec (alloc.vec.Vec seed_engine.k.K)) =>
    Gives x.1 t (i + 32 * min (d * L) (f p * L)) ∧ Grid (elK · = ·) x.2.val (N p) L fun k a => steps (co a) (pointE m k) d) _ _ _ _ (by simp)
    ⟨by simpa using h, ho ▸ Grid.zero hz elK_zero⟩ ?_ ?_
  · rintro d it it' ⟨st, r⟩ hd' e' ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [dealer.share_k_loop0.body, e', bind_tc_ok]
    have key : dealer.share_k_loop0_loop0 ⟨0#usize, v.len⟩ v p.cores.f st e r d ⦃ s' r' => Gives s' t (i + 32 * min ((d.val + 1) * L) (f p * L)) ∧
        Grid (elK · = ·) r'.val (N p) L fun k a => steps (co a) (pointE m k) (d.val + 1) ⦄ := by
      unfold dealer.share_k_loop0_loop0
      refine index_loop _ (fun u (x : mldsa.keccak.Stream × alloc.vec.Vec (alloc.vec.Vec seed_engine.k.K)) =>
        Gives x.1 t (i + 32 * min (d.val * L + u) (f p * L)) ∧
        Grid (elK · = ·) x.2.val (N p) L fun k a => steps (co a) (pointE m k) (if a < u then d.val + 1 else d.val)) _ _ _ _ (by simp)
        ⟨h1, by simpa using h2⟩ ?_ ?_
      · rintro u it it' ⟨st, r⟩ hu e' ⟨g1, g3⟩
        dsimp only at g1 g3
        rw [lv] at hu
        simp only [dealer.share_k_loop0_loop0.body, e', bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
        apply WP.spec_bind (Pₘ := fun x : mldsa.keccak.Stream × seed_engine.k.K =>
          Gives x.1 t (i + 32 * min (d.val * L + (u.val + 1)) (f p * L)) ∧ elK x.2 = co u.val d.val)
        · split
          · have hd'' : d.val < f p := by scalar_tac
            have b1 := Nat.mul_le_mul_right L (show d.val + 1 ≤ f p from hd'')
            rw [Nat.add_mul, Nat.one_mul] at b1
            rw [Nat.min_eq_left (by omega)] at g1
            step with drawK_spec st g1 as ⟨y, st', hy, hs⟩
            refine ⟨by rwa [Nat.min_eq_left (by omega), ← Nat.add_assoc (d.val * L), Nat.mul_succ, ← Nat.add_assoc], ?_⟩
            simp only [hco, hd'', if_true, hy, drawnK]
          · have hd'' : f p ≤ d.val := by scalar_tac
            have b1 := Nat.mul_le_mul_right L hd''
            step with Residue.slice_at_spec v u (by omega) as ⟨y, hy⟩
            rw [Nat.min_eq_right (by omega)] at g1 ⊢
            exact ⟨g1, by simp only [hco, hd''.not_gt, if_false, hy]⟩
        · rintro ⟨st', y⟩ ⟨c1, c2⟩
          simp only [uncurry_apply_pair]
          step with horner_k_spec r.slice e u y he hd.1 hd.2 hu g3 as ⟨r', hr⟩
          refine ⟨_, rfl, c1, hr.congr fun k _ a _ => ?_⟩
          by_cases c : a = u.val
          · simp [c, steps, show elK y = _ from c2]
          · simp only [c, if_false, show a < u.val + 1 ↔ a < u.val by omega]
      · rintro it it' ⟨st, r⟩ e' ⟨g1, g3⟩
        simp only [dealer.share_k_loop0_loop0.body, e', bind_tc_ok]
        rw [lv] at g1 g3
        exact (spec_ok _).2 ⟨_, rfl, by rwa [Nat.add_mul, Nat.one_mul], g3.congr fun k _ a ha => by simp only [ha, if_true]⟩
    step with key as ⟨s', r', q1, q2⟩
    exact ⟨_, rfl, q1, q2⟩
  · rintro it it' ⟨st, r⟩ e' ⟨g1, h2⟩
    simp only [dealer.share_k_loop0.body, e', bind_tc_ok]
    rw [htop] at g1 h2
    rw [Nat.min_eq_right (by rw [Nat.add_mul]; exact Nat.le_add_right ..)] at g1
    refine (spec_ok _).2 ⟨_, rfl, h2.1, g1, fun k hk => ?_⟩
    obtain ⟨b1, b2⟩ := h2.2 k hk
    refine List.ext_getElem (by simpa [elsK] using b1) fun a q1 q2 => ?_
    have ha : a < L := by simpa using q2
    have := b2 a ha
    rw [getElem!_pos _ a (by omega)] at this
    simp only [elsK, List.getElem_map, List.getElem_range, ← steps_all]
    simpa only [hco] using this

end Refine.Serac.Proof.Dealer

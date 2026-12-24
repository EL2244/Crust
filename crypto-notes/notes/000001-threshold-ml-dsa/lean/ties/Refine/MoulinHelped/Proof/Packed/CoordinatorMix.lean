import Refine.MoulinHelped.Proof.Packed.CoordinatorBase
import Refine.MoulinHelped.Proof.Packed.Weights
import Refine.MoulinHelped.Proof.Rounding.Sums
open Moulin MoulinMajority MoulinHelped MoulinHelped.Packed
/-! # desk.rs: the roots, the mixed units and the rounded nonces -/
noncomputable section
namespace Refine.Helped.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
open Refine.Helped.Audit hiding deref_val coordinates_val
variable {G : Setup} {t : MoulinHelped.Task G} {l : packed.layout.Layout} {V : ℕ → ℕ → Fp} {n : ℕ}

theorem root_ne {y : Fp} : (invRootOf y).getD 0 ≠ 0 ↔ y ≠ 0 ∧ IsSquare y := by
  unfold invRootOf
  split
  · next c => exact ⟨fun _ => c, fun _ z => c.1 (by rw [← root_sq c.2, inv_eq_zero.1 z, zero_mul])⟩
  · next c => simpa using c
/-- The roots of the opened squares, and then their inverses. -/
theorem coordinator_roots_spec (hw : Usize.max = 2 ^ 64 - 1) (hk : 0 < t.slots ∧ t.slots ≤ 63) (hn : n ≤ 2 ^ 22) (v : Slice field.Fp)
    (hv : Tab IsP v.val (t.slots * n) fun x => V (x / t.slots) (x % t.slots)) :
    packed.desk.roots v ⦃ r => if ∀ g < n, ∀ s < t.slots, V g s ≠ 0 ∧ IsSquare (V g s) then ∃ w : alloc.vec.Vec field.Fp, r = some w ∧
      Tab IsP w.val (t.slots * (2 * n)) fun x => if x / t.slots < n then sqrtLow (V (x / t.slots) (x % t.slots)) else (sqrtLow (V (x / t.slots - n) (x % t.slots)))⁻¹
      else r = none ⦄ := by
  have b : t.slots * n ≤ 63 * 2 ^ 22 := Nat.mul_le_mul hk.2 hn
  have lv := hv.len
  set f : ℕ → Fp := fun x => V (x / t.slots) (x % t.slots) with hf
  unfold packed.desk.roots packed.desk.roots_loop
  refine spec_bind (inverse_roots_spec v fun x hx => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact (hv.get i hi).1) fun inv ⟨r1, r2⟩ => ?_
  have li : inv.val.length = v.val.length := by simpa using congrArg List.length r1
  have hi : Tab IsP inv.val (t.slots * n) fun x => (invRootOf (f x)).getD 0 := ⟨li.trans lv, fun j hj => ⟨r2 _ (List.getElem_mem hj), by
    have := congrArg (·[j]?) r1
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (li ▸ hj), Option.map_some, Option.some.injEq] at this
    exact this.trans (by rw [show fpOf v.val[j] = f j from (hv.get j (li ▸ hj)).2])⟩⟩
  step as ⟨i1, h1⟩
  refine spec_bind (Circ.span_loop _ (fun k (z : alloc.vec.Vec field.Fp × Bool) => Tab IsP z.1.val k (fun x => f x * (invRootOf (f x)).getD 0) ∧
      (z.2 = true ↔ ∀ x < k, f x ≠ 0 ∧ IsSquare (f x)))
    (fun z : alloc.vec.Vec field.Fp × Bool => Tab IsP z.1.val (t.slots * n) (fun x => f x * (invRootOf (f x)).getD 0) ∧
      (z.2 = true ↔ ∀ x < t.slots * n, f x ≠ 0 ∧ IsSquare (f x))) _ _ _ (by simp) ⟨Tab.nil _, by simp⟩
    (fun k it it' ⟨out, a⟩ _ hk' e ⟨I, J⟩ => ?_) fun it it' ⟨out, a⟩ e I => ?_) fun ⟨out, a⟩ ⟨I, J⟩ => ?_
  · have hk' : k.val < t.slots * n := by simpa [lv] using hk'
    have lo := I.len
    unfold packed.desk.roots_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (Pₘ := fun b : Bool => b = true ↔ ∀ x < k.val + 1, f x ≠ 0 ∧ IsSquare (f x)) ?_ fun b hb => ?_
    · rw [Nat.forall_lt_succ_right, ← J]
      split
      · refine spec_bind (tab_vec inv k hi hk') fun y hy => spec_mono (fpLaws.ne y field.Fp.ZERO) fun b hb => ?_
        rw [hb, ← root_ne, ne_eq, Fp1.inj hy Circ.zero_fp]; simp [*]
      · exact (spec_ok _).2 (by simp [*])
    refine spec_bind (tab_slice v k hv hk') fun x hx => spec_bind (tab_vec inv k hi hk') fun y hy => spec_bind (Circ.mul_spec _ _ _ _ hx hy) fun u hu => ?_
    step as ⟨o, ho⟩
    exact ⟨_, rfl, ho ▸ I.push hu, hb⟩
  · unfold packed.desk.roots_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [lv] using I⟩
  have lo := I.len
  refine spec_bind (extend_vec _ fp_clone out inv.deref (by rw [deref_val]; dsimp only at lo; omega)) fun w hw' => ?_
  have iff : (∀ x < t.slots * n, f x ≠ 0 ∧ IsSquare (f x)) ↔ ∀ g < n, ∀ s < t.slots, V g s ≠ 0 ∧ IsSquare (V g s) := by
    refine ⟨fun h g hg s hs => ?_, fun h x hx => h _ (Nat.div_lt_of_lt_mul hx) _ (Nat.mod_lt _ hk.1)⟩
    have := h (t.slots * g + s) (split_lt hs hg)
    simpa only [hf, div_form hs, Nat.mul_add_mod, Nat.mod_eq_of_lt hs] using this
  show spec (if a = true then _ else _) _
  split
  · have ok := J.1 ‹_›
    refine (spec_ok _).2 ?_
    rw [if_pos (iff.1 ok)]
    refine ⟨w, rfl, ?_⟩
    rw [hw', deref_val, show t.slots * (2 * n) = t.slots * n + t.slots * n by ring]
    refine (I.congr fun x hx => ?_).append (hi.congr fun x hx => ?_)
    · rw [if_pos (Nat.div_lt_of_lt_mul hx), invRootOf, if_pos (ok x hx), Option.getD_some]
      have z : sqrtLow (f x) ≠ 0 := fun z => (ok x hx).1 (by rw [← root_sq (ok x hx).2, z, zero_mul])
      conv_lhs => rw [← root_sq (ok x hx).2]
      rw [root_sq (ok x hx).2, ← root_sq (ok x hx).2, root_sq (ok x hx).2]
      exact (mul_inv_eq_iff_eq_mul₀ z).2 (root_sq (ok x hx).2).symm
    · rw [Nat.mul_add_div hk.1, Nat.mul_add_mod, if_neg (Nat.not_lt.2 (Nat.le_add_right _ _)), Nat.add_sub_cancel_left, invRootOf, if_pos (ok x hx), Option.getD_some]
  · exact (spec_ok _).2 (by rw [if_neg (iff.not.1 (J.not.1 ‹_›))])

/-- The value that the coordinator gives in reply 5 at slot s of polynomial g. -/
def mixedAt (t : MoulinHelped.Task G) (V : ℕ → ℕ → Fp) (g s : ℕ) : Fp :=
  mix (fun p => V (g - g % polysPerUnit t + p % polysPerUnit t) (p / polysPerUnit t)) (polysPerUnit t * s + g % polysPerUnit t)
theorem mix_units_spec (h : LayoutIs l t) (hB : polysPerVector t ≤ n) (hn : n ≤ 2 ^ 22) (v : Slice field.Fp)
    (hv : Tab IsP v.val (t.slots * n) fun x => V (x / t.slots) (x % t.slots)) : packed.desk.mix_units l v ⦃ r => Tab IsP r.val (t.slots * n)
      fun x => if x / t.slots < polysPerVector t then mixedAt t V (x / t.slots) (x % t.slots) else V (x / t.slots) (x % t.slots) ⦄ := by
  have F := h.facts; have m := h.max; have ck := F.c_k; have := F.c_le; have := F.c_pos; have := F.k63; have := F.k2; have ek := h.k; have ec := h.c
  have eb := h.b
  have b : t.slots * n ≤ 63 * 2 ^ 22 := Nat.mul_le_mul (by omega) hn
  have hU : polysPerVector t = polysPerUnit t * (11 * t.attempts) := by unfold polysPerVector; ring
  have place {u p : ℕ} (hu : u < 11 * t.attempts) (hp : p < polysPerUnit t * t.slots) : polysPerUnit t * u + p % polysPerUnit t < polysPerVector t ∧ p / polysPerUnit t < t.slots ∧
      t.slots * (polysPerUnit t * u + p % polysPerUnit t) + p / polysPerUnit t < t.slots * n := by
    have a1 : polysPerUnit t * u + p % polysPerUnit t < polysPerVector t := hU ▸ split_lt (Nat.mod_lt _ (by omega)) hu
    have a2 : p / polysPerUnit t < t.slots := Nat.div_lt_of_lt_mul hp
    exact ⟨a1, a2, split_lt a2 (by omega)⟩
  have index (u p : Usize) (hu : u.val < 11 * t.attempts) (hp : p.val < polysPerUnit t * t.slots) {β} {k : Usize → Result β} {Q}
      (hk : ∀ i : Usize, i.val = t.slots * (polysPerUnit t * u.val + p.val % polysPerUnit t) + p.val / polysPerUnit t → k i ⦃ Q ⦄) :
      (do let i2 ← l.c * u; let i3 ← p % l.c; let i4 ← i2 + i3; let i5 ← l.k * i4; let i6 ← p / l.c; let i7 ← i5 + i6; k i7) ⦃ Q ⦄ := by
    obtain ⟨a1, a2, a3⟩ := place hu hp
    rw [← ek, ← ec] at a3; rw [← ec] at a1
    step as ⟨i2, h2⟩; step as ⟨i3, h3⟩; step as ⟨i4, h4⟩
    rw [← h2, ← h3, ← h4] at a3
    step as ⟨i5, h5⟩; step as ⟨i6, h6⟩; step as ⟨i7, h7⟩
    exact hk i7 (by rw [h7, h5, h6, h4, h2, h3, ek, ec])
  have : l.c.val * l.k.val = polysPerUnit t * t.slots := by rw [ec, ek]
  unfold packed.desk.mix_units packed.desk.mix_units_loop0
  step as ⟨ck', h0⟩
  refine spec_bind (zeros_fp ck') fun un hun => ?_
  step as ⟨U, hU'⟩
  replace hU' : U.val = 11 * t.attempts := by rw [hU', eb, ec, hU, Nat.mul_div_cancel_left _ (by omega)]
  refine Circ.span_loop _ (fun u (z : Slice field.Fp × alloc.vec.Vec field.Fp) => (∃ f, Tab IsP z.2.val (polysPerUnit t * t.slots) f) ∧ Tab IsP z.1.val (t.slots * n)
    fun x => if x / t.slots < polysPerUnit t * u then mixedAt t V (x / t.slots) (x % t.slots) else V (x / t.slots) (x % t.slots)) _ _ _ _ (by simp)
    ⟨⟨_, by rwa [h0, this] at hun⟩, by simpa using hv⟩ (fun u it it' ⟨w, z⟩ _ hu e ⟨⟨f0, I⟩, J⟩ => ?_) fun it it' ⟨w, z⟩ e ⟨_, J⟩ => ?_
  · have hu : u.val < 11 * t.attempts := by omega
    have lz := I.len
    let f (p : ℕ) := V (polysPerUnit t * u.val + p % polysPerUnit t) (p / polysPerUnit t)
    unfold packed.desk.mix_units_loop0.body packed.desk.mix_units_loop0_loop0 packed.desk.mix_units_loop0_loop1
    simp only [e, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (Circ.span_loop _ (fun q (y : alloc.vec.Vec field.Fp) => Tab IsP y.val (polysPerUnit t * t.slots) fun p => if p < q then f p else f0 p)
      (fun y : alloc.vec.Vec field.Fp => Tab IsP y.val (polysPerUnit t * t.slots) f) _ _ _ (by simp) (by simpa using I)
      (fun p jt jt' y _ hp e K => ?_) fun jt jt' y e K => ?_) fun y hy => ?_
    · have hp : p.val < polysPerUnit t * t.slots := by simpa [show z.val.length = _ from lz] using hp
      obtain ⟨a1, a2, a3⟩ := place hu hp
      unfold packed.desk.mix_units_loop0_loop0.body
      simp only [e, bind_tc_ok]
      refine index u p hu hp fun i hi => spec_bind (tab_slice w i J (by omega)) fun x hx => ?_
      rw [hi, div_form a2, Nat.mul_add_mod, Nat.mod_eq_of_lt a2, if_neg (by omega)] at hx
      refine spec_bind (put_vec y p K hp (g := fun j => if j < p.val + 1 then f j else f0 j) fun j _ hj => ?_) fun ⟨_, back⟩ hb =>
        (spec_ok _).2 ⟨_, rfl, hb x (by rwa [if_pos (by omega)])⟩
      exact if_congr (by omega) rfl rfl
    · unfold packed.desk.mix_units_loop0_loop0.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, K.congr fun j hj => if_pos (by simpa [show z.val.length = _ from lz] using hj)⟩
    refine spec_bind (sylvester_spec _ field.Fp.Insts.CoreOpsArithAddFpFp field.Fp.Insts.CoreOpsArithSubFpFp IsP Circ.add_spec Circ.sub_spec y.slice f (by rw [show y.slice.val.length = _ from hy.len]; omega) hy.2)
      fun s ⟨s1, s2⟩ => ?_
    have hs : Tab IsP s.val (polysPerUnit t * t.slots) (mix f) := ⟨s1.trans hy.len, s2⟩
    have ls := hs.len
    refine spec_bind (Circ.span_loop _ (fun q (r : Slice field.Fp) => Tab IsP r.val (t.slots * n) fun x =>
        if x / t.slots < polysPerUnit t * u.val ∨ x / t.slots / polysPerUnit t = u.val ∧ polysPerUnit t * (x % t.slots) + x / t.slots % polysPerUnit t < q
        then mixedAt t V (x / t.slots) (x % t.slots) else V (x / t.slots) (x % t.slots))
      (fun r : Slice field.Fp => Tab IsP r.val (t.slots * n) fun x => if x / t.slots < polysPerUnit t * (u.val + 1)
        then mixedAt t V (x / t.slots) (x % t.slots) else V (x / t.slots) (x % t.slots)) _ _ _ (by simp) (by simpa using J)
      (fun p jt jt' r _ hp e K => ?_) fun jt jt' r e K => ?_) fun r hr => (spec_ok _).2 ⟨_, rfl, ⟨_, hs⟩, hr⟩
    · have hp : p.val < polysPerUnit t * t.slots := by simpa [ls] using hp
      obtain ⟨a1, a2, a3⟩ := place hu hp
      have pc := Nat.mod_lt p.val (show 0 < polysPerUnit t by omega); have pd := Nat.div_add_mod p.val (polysPerUnit t)
      have lr := K.len
      unfold packed.desk.mix_units_loop0_loop1.body
      simp only [e, bind_tc_ok]
      refine spec_bind (tab_vec ⟨s⟩ p hs hp) fun x hx => index u p hu hp fun i hi => ?_
      step as ⟨r', hr'⟩
      refine ⟨_, rfl, ?_⟩
      rw [hr', Slice.set_val_eq]
      refine K.set ?_ fun j _ hj => if_congr (or_congr_right (and_congr_right fun c => ⟨by omega, fun d => ?_⟩)) rfl rfl
      · rw [hi, div_form a2, Nat.mul_add_mod, Nat.mod_eq_of_lt a2, div_form pc, Nat.mul_add_mod, Nat.mod_mod, Nat.add_zero, if_pos (.inr ⟨rfl, by omega⟩),
          mixedAt, Nat.mul_add_mod, Nat.mod_mod, Nat.add_sub_cancel, pd]
        exact hx
      · by_contra a
        have e1 := split_eq (Nat.mod_lt (j / t.slots) (show 0 < polysPerUnit t by omega)) pc
          (show polysPerUnit t * (j % t.slots) + j / t.slots % polysPerUnit t = polysPerUnit t * (p.val / polysPerUnit t) + p.val % polysPerUnit t by omega)
        exact hj (by rw [hi, ← e1.1, ← e1.2, ← c, Nat.div_add_mod, Nat.div_add_mod])
    · unfold packed.desk.mix_units_loop0_loop1.body
      simp only [e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, K.congr fun j _ => if_congr ?_ rfl rfl⟩
      have q1 : polysPerUnit t * (j % t.slots) + j / t.slots % polysPerUnit t < polysPerUnit t * t.slots := split_lt (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
      have q2 := Nat.div_add_mod (j / t.slots) (polysPerUnit t); have q3 := Nat.mod_lt (j / t.slots) (show 0 < polysPerUnit t by omega)
      rw [show (alloc.vec.Vec.len (⟨s⟩ : alloc.vec.Vec field.Fp)).val = polysPerUnit t * t.slots by simp [ls], and_iff_left q1, Nat.mul_succ]
      refine ⟨fun a => a.elim (by omega) fun a => by rw [← a]; omega, fun a => (lt_or_ge _ _).imp_right fun b => ?_⟩
      rw [show j / t.slots = polysPerUnit t * u.val + (j / t.slots - polysPerUnit t * u.val) by omega, div_form (by omega)]
  · unfold packed.desk.mix_units_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hU', ← hU] at J⟩

/-- The rounded opened part of each nonce. -/
def nonceAt (t : MoulinHelped.Task G) (V : ℕ → ℕ → Fp) : Vals := ofQ fun x => (flat (rounded t (fun g =>
  V (polysPerUnit t * (11 * (x / 2816) + g / 256) + g % 256 % polysPerUnit t) (g % 256 / polysPerUnit t)) 0) (x % 2816) : ℤ)
theorem round_nonces_spec (h : LayoutIs l t) (d : packed.desk.Desk) (hd : d.nonces.val = []) (e : prepare.Early) (ha : e.task.attempts.val = t.attempts)
    (hp : ClassReads e.params (G.params t.committee)) (hB : polysPerVector t ≤ n) (hn : n ≤ 2 ^ 22) (v : Slice field.Fp)
    (hv : Tab IsP v.val (t.slots * n) fun x => V (x / t.slots) (x % t.slots)) : packed.desk.Desk.round_nonces d e l v ⦃ r =>
      r.layout = d.layout ∧ r.covers = d.covers ∧ HoldsQ r.nonces.val (2816 * t.attempts) (nonceAt t V) ⦄ := by
  have F := h.facts; have m := h.max; have ck := F.c_k; have := F.c_le; have := F.c_pos; have := F.k63; have := F.K32; have ek := h.k
  have C := coordinates_val
  have b : t.slots * n ≤ 63 * 2 ^ 22 := Nat.mul_le_mul (by omega) hn
  have hU : polysPerVector t = polysPerUnit t * (11 * t.attempts) := by unfold polysPerVector; ring
  unfold packed.desk.Desk.round_nonces packed.desk.Desk.round_nonces_loop0
  refine Circ.span_loop _ (fun i (z : packed.desk.Desk × packed.layout.Layout) => z.2 = l ∧ z.1.layout = d.layout ∧ z.1.covers = d.covers ∧
    Tab IsQ z.1.nonces.val (2816 * i) fun x => (nonceAt t V x).2) _ _ _ _ (by simp) ⟨rfl, rfl, rfl, hd ▸ Tab.nil _⟩
    (fun i it it' ⟨r, l'⟩ _ hi ex ⟨i1, i2, i3, I⟩ => ?_) fun it it' ⟨r, l'⟩ ex ⟨i1, i2, i3, I⟩ => ?_
  · obtain rfl : l' = l := i1
    let f (g : ℕ) := V (polysPerUnit t * (11 * i.val + g / 256) + g % 256 % polysPerUnit t) (g % 256 / polysPerUnit t)
    have li := I.len
    unfold packed.desk.Desk.round_nonces_loop0.body packed.desk.Desk.round_nonces_loop0_loop0
    simp only [ex, bind_tc_ok, Std.lift, Moulin.secret_deref]
    refine spec_bind (Circ.span_loop _ (fun g (y : alloc.vec.Vec field.Fp) => Tab IsP y.val g f)
      (fun z : packed.layout.Layout × alloc.vec.Vec field.Fp => z.1 = l' ∧ Tab IsP z.2.val 2816 f) _ _ _ (by simp) (Tab.nil _)
      (fun g jt jt' y _ hg e K => ?_) fun jt jt' y e K => ?_) fun ⟨l2, y⟩ ⟨y1, y2⟩ => ?_
    · have ly := K.len
      unfold packed.desk.Desk.round_nonces_loop0_loop0.body
      simp only [e, bind_tc_ok]
      refine spec_bind (h.coordinate_spec i g (by omega) (by omega)) fun x hx => ?_
      have x0 := congrArg (·[0]?) hx; have x1 := congrArg (·[1]?) hx
      rw [nats_at (by simp)] at x0 x1
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at x0 x1
      step as ⟨q, hq⟩; step as ⟨s, hs⟩
      rw [← hq] at x0; rw [← hs] at x1
      have a1 : q.val < polysPerVector t := by rw [x0, hU]; exact split_lt (Nat.mod_lt _ (by omega)) (by omega)
      have a2 : s.val < t.slots := by rw [x1]; exact Nat.div_lt_of_lt_mul (by omega)
      have a3 : t.slots * q.val + s.val < t.slots * n := split_lt a2 (by omega)
      rw [← ek] at a3
      step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
      refine spec_bind (tab_slice v i2 hv (by rw [← ek]; omega)) fun z hz => ?_
      rw [h2, h1, ek, div_form a2, Nat.mul_add_mod, Nat.mod_eq_of_lt a2, x0, x1] at hz
      step as ⟨y', hy'⟩
      exact ⟨_, rfl, hy' ▸ K.push hz⟩
    · unfold packed.desk.Desk.round_nonces_loop0_loop0.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, C ▸ K⟩
    refine spec_bind (rounded_spec hp (f := f) (e := fun _ => 0) y2.deref (by rw [Array.val_to_slice, Array.repeat_val]; exact Tab.replicate fun _ _ => rfl) (by simp)) fun w hw => ?_
    have lw := hw.len
    refine spec_bind (extend_vec _ (fun _ => rfl) r.nonces _ (by rw [deref_val]; dsimp only at li lw; omega)) fun u hu =>
      (spec_ok _).2 ⟨_, rfl, y1, i2, i3, ?_⟩
    dsimp only
    rw [hu, deref_val, Nat.mul_succ]
    refine I.append (hw.congr fun g hg => ?_)
    simp only [nonceAt, ofQ, show (2816 * i.val + g) / 2816 = i.val by omega, show (2816 * i.val + g) % 2816 = g by omega]
    rw [rounded_flat _ _ _ hg]
    congr 1; funext k; simp [flat, nth]
  · unfold packed.desk.Desk.round_nonces_loop0.body
    simp only [ex, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, i2, i3, tab_q.1 (ha ▸ I)⟩

theorem coordinator_new' {c : committee.Task} {parts} (hc : BatchTaskIs c t parts) (hk : t.slots ≠ 0) :
    packed.desk.Desk.new c ⦃ d => (∃ l, d.layout = some l ∧ LayoutIs l t) ∧ d.nonces.val = [] ⦄ := by
  have := hc.group.k
  unfold packed.desk.Desk.new
  rw [if_neg (by scalar_tac)]
  simp only [bind_assoc_eq, bind_tc_ok]
  exact spec_bind (of_spec hc hk) fun l hl => (spec_ok _).2 ⟨⟨l, rfl, hl⟩, rfl⟩
/-- x plus the values of attempt i among those that the coordinator holds. -/
theorem plus_nonce' {d : packed.desk.Desk} {K : ℕ} {y : Vals} (hd : HoldsQ d.nonces.val (2816 * K) y) (hK : K ≤ 32) (i : Usize) (hi : i.val < K)
    (x : Slice U32) {z : Vals} (hx : HoldsQ x.val n z) (hn : n ≤ 2816) :
    packed.desk.Desk.plus_nonce d i x ⦃ r => HoldsQ r.val n (z + after (2816 * i.val) y) ⦄ := by
  have C := coordinates_val; have := usize_big
  replace hd := tab_q.2 hd; replace hx := tab_q.2 hx
  have ld := hd.len; have lx := hx.len
  have ne : alloc.vec.Vec.is_empty Global d.nonces = ok false := by
    cases e : d.nonces.val with
    | nil => rw [e] at ld; simp at ld; omega
    | cons => simp [alloc.vec.Vec.is_empty, e]
  unfold packed.desk.Desk.plus_nonce packed.desk.Desk.plus_nonce_loop
  refine spec_bind (Pts.to_vec_q x) fun out ho => ?_
  simp only [ne, bind_tc_ok, Bool.false_eq_true, if_false]
  refine Circ.span_loop _ (fun k (r : alloc.vec.Vec field.Fq) => Tab IsQ r.val n fun g => if g < k then (z g).2 + (y (2816 * i.val + g)).2 else (z g).2)
    _ _ _ _ (by simp) (by simpa [ho] using hx) (fun g it it' r _ hg e I => ?_) fun it it' r e I => ?_
  · have hg : g.val < n := by simpa [ho, lx] using hg
    unfold packed.desk.Desk.plus_nonce_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (tab_vec r g I hg) fun a ha => ?_
    have : dist.COORDINATES.val * i.val = 2816 * i.val := by rw [C]
    step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
    refine spec_bind (tab_vec d.nonces i2 hd (by omega)) fun b hb => spec_bind (fqLaws.add a b ha.1 hb.1) fun c hc => ?_
    have pv := put_vec r g I hg (g := fun j => if j < g.val + 1 then (z j).2 + (y (2816 * i.val + j)).2 else (z j).2)
      fun j _ hj => if_congr (by omega) rfl rfl
    rw [alloc.vec.Vec.index_mut_slice_index] at pv
    refine spec_bind pv fun ⟨_, back⟩ h' => (spec_ok _).2 ⟨_, rfl, h' c ⟨hc.1, ?_⟩⟩
    rw [hc.2, ha.2, hb.2, if_neg (lt_irrefl _), if_pos (by omega), h2, h1, C]
  · unfold packed.desk.Desk.plus_nonce_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, tab_q.1 (I.congr fun g hg => if_pos (by simpa [ho, lx] using hg))⟩
end Refine.Helped.Packed

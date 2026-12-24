import Refine.RimeEarned.Proof.Nonce.First
import Refine.RimeEarned.Proof.Round
import Refine.RimeEarned.Proof.Math.Grids
/-! # The draws of a nonce -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Signed Draw

theorem Draw.coarse_range {r : RimeCapped.Row} (hr : Fx.Covers r) {u U : ℕ} {k : ℤ} (hu : u < q) (h : r.coarse.round u U = some k) :
    (-(r.hA : ℤ) ≤ k ∧ k < 16 * r.L + r.hA) ∧ |r.gA k - u| ≤ (r.hA * r.dA + 1 : ℕ) :=
  Grids.coarse_range hr.2.2.2.1 hr.2.2.2.2 hu (round_range _ h)
theorem Draw.covers (hρ : ρ ∈ rows) (p : ℕ) : Fx.Covers (ρ.grid p) := by
  unfold RimeCappedLevers.Row.grid; split
  exacts [(grids_ok ρ hρ).2.1, (grids_ok ρ hρ).1]
theorem Draw.or_zero (a b : U64) : (a ||| b).val = 0 ↔ a.val = 0 ∧ b.val = 0 := by rw [UScalar.val_or, Nat.or_eq_zero_iff]
theorem Draw.round_row_spec {σ : RimeCapped.Row} (h : Fx.Covers σ) {y} (hy : IsGrid y σ.coarse) (l : U32) (el : l.val = σ.L)
    (u : Poly) (hu : Red u) (b : Slice U8) (hb : b.length = 3072) (k n) :
    nonce.round_row y l u b k n ⦃ r => let f (i : ℕ) := σ.coarse.round (u.val[i]!).val (num (bytes b.val) (12 * i) 12)
      (r.1 = true ↔ ∀ i < 256, (f i).isSome) ∧
      ∀ i < 256, ∀ v ∈ f i, (r.2.1.val[i]!).val = v ∧ (r.2.2.val[i]!).val = σ.gA v - (u.val[i]!).val ⦄ := by
  have hL : 16 ≤ σ.L ∧ σ.L ≤ 32 := by have := h.2.2.2.1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
  have hh := h.2.2.2.2
  have hd : σ.dA ≤ 2 ^ 16 := (Nat.div_le_div_left hL.1 (by norm_num)).trans (by decide)
  unfold nonce.round_row nonce.round_row_loop
  refine spec_bind (U32.div_spec _ (by omega)) fun step es => ?_
  replace es : step.val = σ.dA := by rw [es, cell_val, el]; rfl
  step as ⟨points, ep⟩
  refine spec_bind (Pₘ := fun r : Array I16 256#usize × Array I32 256#usize × U64 =>
    let f (i : ℕ) := σ.coarse.round (u.val[i]!).val (num (bytes b.val) (12 * i) 12)
    (r.2.2.val = 0 ↔ ∀ i < 256, (f i).isSome) ∧
      ∀ i < 256, ∀ v ∈ f i, (r.1.val[i]!).val = v ∧ (r.2.1.val[i]!).val = σ.gA v - (u.val[i]!).val) ?_ ?_
  · refine index_loop _ (fun m (r : Array I16 256#usize × Array I32 256#usize × U64) =>
      let f (i : ℕ) := σ.coarse.round (u.val[i]!).val (num (bytes b.val) (12 * i) 12)
      (r.2.2.val = 0 ↔ ∀ i < m, (f i).isSome) ∧
        ∀ i < m, ∀ v ∈ f i, (r.1.val[i]!).val = v ∧ (r.2.1.val[i]!).val = σ.gA v - (u.val[i]!).val) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' ⟨k, n, failed⟩ hi e ⟨a1, a2⟩
      have hi : i.val < 256 := hi
      dsimp only at a1 a2
      simp only [nonce.round_row_loop.body, e, bind_tc_ok, lift]
      refine spec_bind (Mldsa.read_spec u i hi) fun w ew => ?_
      have lw : w.val < q := ew ▸ hu _ hi
      step as ⟨i3, e3⟩
      step as ⟨U, eU, lU⟩
      have e2 : (core.convert.num.FromU64U32.from w).val = w.val := by simp
      refine spec_bind (Fx.round_coarse h hy _ U (by rw [e2]; exact lw) lU) ?_
      rintro ⟨p, fail1⟩ hr
      simp only [Std.uncurry_apply_pair] at hr ⊢
      rw [e2, eU, e3, ew] at hr
      step as ⟨a, ea⟩
      refine spec_bind (Fx.round_point p step points (by omega) (by omega)) fun i6 e6 => ?_
      refine spec_bind (Mldsa.read_spec u i hi) fun w' ew' => ?_
      step as ⟨a', ea'⟩
      refine ⟨_, rfl, ?_, fun m hm v hv => ?_⟩
      · dsimp only
        rw [or_zero, a1, Nat.forall_lt_succ_right]
        refine and_congr_right fun _ => ?_
        unfold Rounded at hr
        split at hr <;> simp_all
      · dsimp only
        rw [ea, ea', Mldsa.set_get _ _ _ _ hi, Mldsa.set_get _ _ _ _ hi]
        split_ifs with c
        · subst c
          have hv : _ = some v := hv
          obtain ⟨⟨r1, r2⟩, r3⟩ := coarse_range h (ew ▸ lw) hv
          rw [hv] at hr
          obtain ⟨-, hp⟩ := hr
          have e6 : i6.val = σ.gA v := by
            rw [e6 (by omega) (by omega), hp, es, ep, el, RimeCapped.Row.gA]; push_cast; rfl
          have e8 : (UScalar.hcast .I32 w').val = (u.val[i.val]!).val := by
            rw [UScalar.hcast_val_eq, ew']; exact b32 (by rw [← ew, abs_lt]; change _ < 8380417 at lw; omega)
          have : σ.hA * σ.dA ≤ 9 * 2 ^ 16 := Nat.mul_le_mul hh hd
          refine ⟨?_, by rw [sub32, e6, e8]; rw [e6, e8]; omega⟩
          rw [IScalar.cast_val_eq, hp]
          exact Int.bmod_eq_of_le (by show -((2 ^ 16 : ℕ) / 2 : ℤ) ≤ _; omega) (by show _ < (((2 ^ 16 : ℕ) + 1) / 2 : ℤ); omega)
        · exact a2 m (by omega) v hv
    · rintro it it' ⟨k, n, failed⟩ e hI
      simp only [nonce.round_row_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hI⟩
  · rintro ⟨k1, n1, failed⟩ ⟨a1, a2⟩
    simp only [Std.uncurry_apply_pair, ct.open, bind_tc_ok, spec_ok, decide_eq_true_eq]
    exact ⟨(by rw [← a1]; exact ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩), a2⟩

theorem Draw.every_pos {α : Type} [Inhabited α] {n : ℕ} {f : ℕ → Option α} (h : ∀ i < n, (f i).isSome) :
    every n f = some fun i => (f i).getD default := if_pos h
theorem Draw.every_neg {α : Type} [Inhabited α] {n : ℕ} {f : ℕ → Option α} (h : ¬ ∀ i < n, (f i).isSome) : every n f = none := if_neg h
attribute [local irreducible] every
def Draw.Sized (ρ : Row) (v : nonce.Nonce) : Prop := v.y.val.length = ρ.l ∧ v.n.val.length = ρ.k ∧ v.k.val.length = ρ.k
theorem Draw.attempt_spec (C : Laws φ) (h : IsGroup gx g) (tk) (j r : U16) (v : nonce.Nonce)
    (hv : Sized g.ρ v) : nonce.attempt gx tk j r v ⦃ kept v' => Sized g.ρ v' ∧ match draw φ g.ρ g.A (bytes tk.val) j.val r.val with
      | none => kept = false
      | some a => kept = true ∧ IsNonce g.ρ v' a ⦄ := by
  have hk8 := h.row.sizes.k
  have np : g.ρ.nP = 256 * g.ρ.k := rfl
  unfold nonce.attempt nonce.attempt_loop
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  refine spec_bind (first_spec C h tk j r _ hv.1) ?_
  rintro ⟨good, y⟩ ⟨Y, hy, hY, eY⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (nonce_image_spec h _ (by rw [deref_val]; exact hy) hY) fun u ⟨lu, ru, eu⟩ => ?_
  refine spec_bind (k2_spec h.row) fun top et => ?_
  set f : ℕ → Option ℤ := fun p => (g.ρ.grid p).coarse.round (entries (g.A.times Y) p)
    (num (φ.stream (bytes tk.val) 2 j.val r.val (p / 256) 3072) (12 * (p % 256)) 12) with ef
  let I (m : ℕ) (n : List SignedPoly) (k : List (Array I16 256#usize)) (kept : Bool) : Prop := n.length = g.ρ.k ∧ k.length = g.ρ.k ∧
    (kept = true ↔ good = true ∧ ∀ p < 256 * m, (f p).isSome) ∧ (kept = true → ∀ l < m, ∀ i < 256, ∀ z ∈ f (256 * l + i),
      ((k[l]!).val[i]!).val = z ∧ ((n[l]!).val[i]!).val = (g.ρ.grid (256 * l + i)).gA z - entries (g.A.times Y) (256 * l + i))
  refine spec_bind (Pₘ := fun z : alloc.vec.Vec SignedPoly × alloc.vec.Vec (Array I16 256#usize) × Bool => I g.ρ.k z.1.val z.2.1.val z.2.2) ?_ ?_
  · refine index_loop _ (fun m (z : alloc.vec.Vec SignedPoly × alloc.vec.Vec (Array I16 256#usize) × Bool × alloc.vec.Vec Poly) =>
      z.2.2.2 = u ∧ I m z.1.val z.2.1.val z.2.2.1) _ _ _ _ (by simp) ⟨rfl, hv.2.1, hv.2.2, by simp, by simp⟩ ?_ ?_
    · rintro s it it' ⟨n, k, kept, u'⟩ hs e ⟨a0, a1, a2, a3, a4⟩
      dsimp only at a0 a1 a2 a3 a4
      obtain rfl : u = u' := a0.symm
      have hs : s.val < g.ρ.k := et ▸ hs
      simp only [nonce.attempt_loop.body, e, bind_tc_ok, lift]
      cases kept
      · exact (spec_ok _).2 ⟨_, rfl, rfl, a1, a2, ⟨by simp, fun ⟨c, d⟩ => a3.2 ⟨c, fun p hp => d p (by omega)⟩⟩, by simp⟩
      · simp only [Std.uncurry_apply_pair, if_true]
        refine spec_bind (bytes_spec C tk _ j r _ _) fun b ⟨eb, lb⟩ => ?_
        have es : (UScalar.cast .U8 s).val = s.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 8; omega)
        rw [es, show frame.COARSE.val = 2 by unfold frame.COARSE; rfl] at eb
        have eg (i : ℕ) (hi : i < 256) : g.ρ.grid (256 * s.val + i) = g.ρ.grid (256 * s.val) := if_congr (by omega) rfl rfl
        obtain ⟨y, L, hy, eL, ey⟩ : ∃ (y : round.Grid) (L : U32), IsGrid y (g.ρ.grid (256 * s.val)).coarse ∧
            L.val = (g.ρ.grid (256 * s.val)).L ∧ if s = 0#usize then gx.wide = y ∧ gx.row.l0 = L else gx.coarse = y ∧ gx.row.l = L := by
          by_cases c : s = 0#usize
          · exact ⟨gx.wide, _, by rw [c]; exact h.wide, by rw [c]; exact h.row.l0, by rw [if_pos c]; exact ⟨rfl, rfl⟩⟩
          · have c' : 256 ≤ 256 * s.val := by have : s.val ≠ 0 := fun d => c (UScalar.eq_of_val_eq d); omega
            exact ⟨gx.coarse, _, by rw [Row.grid_scored _ c']; exact h.coarse, by rw [Row.grid_scored _ c']; exact h.row.l,
              by rw [if_neg c]; exact ⟨rfl, rfl⟩⟩
        split_ifs at ey ⊢ <;> rw [ey.1, ey.2]
        all_goals
          refine spec_bind (vec_read u s (by omega)) fun a ea => ?_
          refine spec_bind (vec_write k s (by omega)) ?_
          rintro ⟨k0, back⟩ ⟨-, hb⟩
          simp only [Std.uncurry_apply_pair]
          refine spec_bind (vec_write n s (by omega)) ?_
          rintro ⟨n0, back'⟩ ⟨-, hb'⟩
          simp only [Std.uncurry_apply_pair]
          refine spec_bind (round_row_spec (covers h.row.1 _) hy L eL a (ea ▸ ru.2 _ hs) _ (by simpa using lb) k0 n0) ?_
          rintro ⟨kept1, k1, n1⟩ ⟨r1, r2⟩
          have ew (i : ℕ) (hi : i < 256) : (a.val[i]!).val = entries (g.A.times Y) (256 * s.val + i) := by
            rw [← eu, entries_vq ru (by omega), ea, show (256 * s.val + i) / 256 = s.val by omega, show (256 * s.val + i) % 256 = i by omega]
          have ef' (i : ℕ) (hi : i < 256) : (g.ρ.grid (256 * s.val)).coarse.round (a.val[i]!).val (num (bytes (alloc.vec.Vec.deref b).val) (12 * i) 12) =
              f (256 * s.val + i) := by
            rw [ef, deref_val, eb, ew i hi, ← eg i hi]
            simp only [show (256 * s.val + i) / 256 = s.val by omega, show (256 * s.val + i) % 256 = i by omega]; rfl
          dsimp only at r1 r2
          obtain ⟨c1, c2⟩ := a3.1 rfl
          refine (spec_ok _).2 ⟨_, rfl, rfl, by simp [hb', a1], by simp [hb, a2], ?_, fun _ l hl i hi z hz => ?_⟩
          · refine r1.trans ⟨fun d => ⟨c1, fun p hp => ?_⟩, fun d i hi => ef' i hi ▸ d.2 _ (by omega)⟩
            by_cases c : p < 256 * s.val
            · exact c2 p c
            · have := d (p - 256 * s.val) (by omega)
              rwa [ef' _ (by omega), show 256 * s.val + (p - 256 * s.val) = p by omega] at this
          · dsimp only
            rw [hb, hb', list_set _ _ _ _ (by omega), list_set _ _ _ _ (by omega)]
            split_ifs with c
            · subst c
              rw [← ew i hi, eg i hi]; exact r2 i hi z (ef' i hi ▸ hz)
            · exact a4 rfl l (by omega) i hi z hz
    · rintro it it' ⟨n, k, kept, _⟩ e ⟨-, hI⟩
      simp only [nonce.attempt_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [← et]; exact hI⟩
  · rintro ⟨n, k, kept⟩ ⟨a1, a2, a3, a4⟩
    dsimp only at a1 a2 a3 a4
    refine (spec_ok _).2 ⟨⟨hy.1, a1, a2⟩, ?_⟩
    simp only [draw, eY]
    cases good
    · simpa using a3
    · simp only [if_true, Option.bind_eq_bind, Option.bind_some]
      refine (Classical.em (∀ p < g.ρ.nP, (f p).isSome)).elim (fun c => ?_) fun c => ?_
      · rw [every_pos c]
        have hk := a3.2 ⟨rfl, c⟩
        have fz (p : ℕ) (hp : p < g.ρ.nP) : f p = some ((f p).getD default) := by
          obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 (c p hp); rw [e]; rfl
        have lt (p : ℕ) : entries (g.A.times Y) p < q := ZMod.val_lt _
        refine ⟨hk, hy, .of_at a1 fun l hl i hi => (a4 hk l hl i hi _ (fz _ (by omega))).2,
          .of_at a2 fun l hl i hi => (a4 hk l hl i hi _ (fz _ (by omega))).1, hY,
          fun p hp => (coarse_range (covers h.row.1 p) (lt p) (fz p hp)).2, fun p hp => (coarse_range (covers h.row.1 p) (lt p) (fz p hp)).1, fun p hp => ?_⟩
        have := lt p
        dsimp only; omega
      · rw [every_neg c]
        exact Bool.eq_false_iff.2 fun d => c (a3.1 d).2
theorem Draw.find_first {α : Type} (f : ℕ → Option α) {n r : ℕ} {a : α} (hr : r < n) (h0 : ∀ s < r, f s = none) (h : f r = some a) :
    (List.range n).findSome? f = some a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hr
  rw [Nat.add_assoc, List.range_add, List.findSome?_append, List.findSome?_eq_none_iff.2 fun s hs => h0 s (List.mem_range.1 hs),
    List.range_succ_eq_map]
  simp [h]
theorem Draw.nonce_some {A tk j r a} (hr : r < 1024) (h0 : ∀ s < r, draw φ ρ A tk j s = none) (h : draw φ ρ A tk j r = some a) :
    nonce φ ρ A tk j = some a := find_first _ hr h0 h
theorem Draw.nonce_none {A tk j} (h0 : ∀ s < 1024, draw φ ρ A tk j s = none) : nonce φ ρ A tk j = none :=
  List.findSome?_eq_none_iff.2 fun s hs => h0 s (List.mem_range.1 hs)
attribute [local irreducible] nonce draw
theorem draw_spec (C : Laws φ) (h : IsGroup gx g) (tk) (j : U16) :
    nonce.draw gx tk j ⦃ (Option.Rel (IsNonce g.ρ) · (nonce φ g.ρ g.A (bytes tk.val) j.val)) ⦄ := by
  have eD : nonce.DRAWS.val = 1024 := by unfold nonce.DRAWS; rfl
  unfold nonce.draw nonce.draw_loop
  refine spec_bind (l1_spec h.row) fun i0 e0 => ?_
  refine spec_bind (rows_spec _ (fun _ => rfl) _ _) fun y ly => ?_
  step as ⟨y', ey⟩
  refine spec_bind (k2_spec h.row) fun i1 e1 => ?_
  refine spec_bind (rows_spec _ (fun _ => rfl) _ _) fun n ln => ?_
  step as ⟨n', en⟩
  refine spec_bind (k2_spec h.row) fun i2 e2 => ?_
  refine spec_bind (rows_spec _ (fun _ => rfl) _ _) fun k lk => ?_
  step as ⟨k', ek⟩
  subst ey en ek
  refine spec_bind (Pₘ := fun z : nonce.Nonce × Bool => Option.Rel (IsNonce g.ρ) (if z.2 then some z.1 else none)
    (nonce φ g.ρ g.A (bytes tk.val) j.val)) ?_ ?_
  · refine loop.spec_decr_nat (fun z => 1024 - z.2.2.val) (fun z : nonce.Nonce × Bool × U16 => Sized g.ρ z.1 ∧ z.2.2.val ≤ 1024 ∧
      if z.2.1 then ∃ a, nonce φ g.ρ g.A (bytes tk.val) j.val = some a ∧ IsNonce g.ρ z.1 a
      else ∀ s < z.2.2.val, draw φ g.ρ g.A (bytes tk.val) j.val s = none) _ _ _ ?_ ⟨⟨by dsimp only; omega, by dsimp only; omega,
        by dsimp only; omega⟩, by simp, by simp⟩
    rintro ⟨v, kept, r⟩ ⟨a1, a2, a3⟩
    dsimp only at a1 a2 a3
    simp only [nonce.draw_loop.body]
    cases kept
    · simp only [Bool.false_eq_true, if_false] at a3 ⊢
      split_ifs with c
      · have c : r.val < 1024 := eD ▸ c
        refine spec_bind (attempt_spec C h tk j r v a1) ?_
        rintro ⟨kept1, v1⟩ ⟨b1, b2⟩
        simp only [Std.uncurry_apply_pair]
        step as ⟨r1, e1⟩
        refine ⟨b1, by omega, ?_, by omega⟩
        rcases e : draw φ g.ρ g.A (bytes tk.val) j.val r.val with _ | a <;> rw [e] at b2 <;> dsimp only at b2
        · rw [b2, if_neg (by simp)]
          intro s hs
          rcases Nat.lt_succ_iff_lt_or_eq.1 (e1 ▸ hs) with d | rfl
          exacts [a3 s d, e]
        · rw [b2.1, if_pos rfl]; exact ⟨a, nonce_some c a3 e, b2.2⟩
      · have c : ¬ r.val < 1024 := eD ▸ c
        rw [nonce_none fun s hs => a3 s (by omega)]
        exact (spec_ok _).2 .none
    · obtain ⟨a, e, ha⟩ := a3
      simp only [if_true, spec_ok, e]
      exact .some ha
  · rintro ⟨v, kept⟩ hr
    cases kept <;> simpa using hr
end Refine.RimeEarned

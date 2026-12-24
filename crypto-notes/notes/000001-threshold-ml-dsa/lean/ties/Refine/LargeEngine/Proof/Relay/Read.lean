import Refine.LargeEngine.Proof.Run.Gather
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)
open Calls Proof
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

theorem residual_eq (α : Type) (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
theorem forall₂_set {α β : Type} {Q : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ Q a b) (i : ℕ) {x y} (hx : Q x y) :
    List.Forall₂ Q (a.set i x) (b.set i y) := by
  induction h generalizing i with
  | nil => simp
  | cons h t ih => cases i with
    | zero => exact .cons hx t
    | succ i => exact .cons h (ih i)
theorem forall₂_at {α β : Type} {Q : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ Q a b) {i : ℕ} (hi : i < a.length) (d : β) :
    Q a[i] (b.getD i d) := by
  have := h.length_eq
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact (List.forall₂_iff_get.1 h).2 i hi (by omega)
theorem foldlM_keeps {σ ι ε : Type} {f : σ → ι → Except ε σ} (Q : σ → Prop) (hf : ∀ z x y, Q z → f z x = .ok y → Q y) :
    ∀ (l : List ι) {z y}, Q z → l.foldlM f z = .ok y → Q y
  | [], _, _, h, e => by cases e; exact h
  | x :: l, z, y, h, e => by
    rw [List.foldlM_cons] at e
    cases hx : f z x with
    | error _ => rw [hx] at e; cases e
    | ok w => rw [hx] at e; exact foldlM_keeps Q hf l (hf z x w h hx) e
theorem addFrom_shape {ρ bits a count z x y} (h : addFrom ρ bits a count z x = .ok y) :
    y.1.planes = z.1.planes ∧ y.1.count = z.1.count ∧ y.2.length = z.2.length := by
  unfold addFrom at h
  cases e : takeValues ρ bits count (z.2.getD x.1 []) <;> rw [e] at h <;> cases h
  simp [Grid.setPlane]
theorem added_shape {ρ bits a count z y} {l : List (ℕ × ℕ)} (h : l.foldlM (addFrom ρ bits a count) z = .ok y) :
    y.1.planes = z.1.planes ∧ y.1.count = z.1.count ∧ y.2.length = z.2.length :=
  foldlM_keeps (fun y : Summing => y.1.planes = z.1.planes ∧ y.1.count = z.1.count ∧ y.2.length = z.2.length)
    (fun _ _ _ q e => by have := addFrom_shape e; omega) l ⟨rfl, rfl, rfl⟩ h
theorem addPoints_shape {ρ bits a count z y} (h : addPoints ρ bits a count z = .ok y) :
    y.1.planes = z.1.planes ∧ y.1.count = z.1.count ∧ y.2.length = z.2.length := added_shape h
theorem addTerms_shape {ρ bits a count z y} (h : addTerms ρ bits a count z = .ok y) :
    y.1.planes = z.1.planes ∧ y.1.count = z.1.count ∧ y.2.length = z.2.length := added_shape h

section
variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {ρ : Ring} [Laws B ρ]
  (texts : Slice Text) (L : List Bits) (x : Planes Self (UScalar ty)) (g : Grid) (a count bits : Usize)
theorem take_plane (t : Text) (l : Bits) (s : Slice (UScalar ty)) (n : ℕ) (f : ℕ → ℤ) (ht : Reads t l) (hs : Plane ρ n s.val f)
    (hn : n < 2 ^ 44) (hw : Width ρ bits.val) (ha : a.val + count.val ≤ n) : Text.take B t s a count bits ⦃ r t' s' =>
      match takeValues ρ bits.val count.val l with
      | .ok y => r = .Ok () ∧ Reads t' y.2 ∧
          Plane ρ n s'.val fun i => f i + if a.val ≤ i ∧ i < a.val + count.val then (y.1.getD (i - a.val) 0 : ℕ) else 0
      | .error e => r = .Err e ⦄ := by
  have hl := le_wordsFor ρ n
  step with Text.take_spec B t l ht s a count bits hw (by omega) (by rw [hs.length]; omega) (by omega) hs.reduced as ⟨r, t', s', h1, h2⟩
  split <;> rename_i e <;> rw [e] at h2
  · obtain ⟨h3, h4, h5, h6, h7⟩ := h2
    refine ⟨h3, h4, h1.trans hs.length, h6, fun i hi => ?_, fun i hi => ?_⟩
    · rw [h7 i (by rw [hs.length]; omega)]; dsimp only; rw [hs.inside i hi]; split <;> simp
    · by_cases c : i < per ρ * s.val.length
      · have e1 := h7 i c
        dsimp only at e1
        rw [if_neg (by omega), add_zero, see, see, hs.outside i hi] at e1
        have := h6 i
        rw [Nat.cast_zero, ZMod.natCast_eq_zero_iff] at e1
        exact Nat.eq_zero_of_dvd_of_lt e1 this
      · exact lane_past (by rw [h1]; omega)
  · exact h2.1

theorem points_spec (ht : List.Forall₂ Reads texts.val L) (hx : Holds ρ x g) (hp : g.planes ≤ L.length * coords ρ) (hw : Width ρ bits.val)
    (ha : a.val + count.val ≤ g.count) : relay.Relay.points B texts x (a, count) bits ⦃ o texts' x' =>
      match addPoints ρ bits.val a.val count.val (g, L) with
      | .ok y => o = .Ok () ∧ Holds ρ x' y.1 ∧ List.Forall₂ Reads texts'.val y.2
      | .error e => o = .Err e ⦄ := by
  have : Fact Words64 := ⟨Laws.words64 B⟩
  have cw : 0 < coords ρ := by cases ρ <;> simp [coords]
  unfold relay.Relay.points relay.Relay.points_loop
  simp only [uncurry_apply_pair]
  step as ⟨r, hr⟩
  subst hr
  step as ⟨w, hw'⟩
  set l := (List.range g.planes).map fun k => (k / coords r, k) with hl
  refine exit_loop _ (fun i (s : Slice Text × Planes Self (UScalar ty)) => ∃ z, (l.take i).foldlM (addFrom r bits.val a.val count.val) (g, L) = .ok z ∧
    Holds r s.2 z.1 ∧ List.Forall₂ Reads s.1.val z.2) _ _ _ ⟨_, rfl, hx, ht⟩ ?_ ?_
  · rintro k it it' ⟨T, y⟩ hk e ⟨z, h1, h2, h3⟩
    obtain ⟨s1, s2, s3⟩ := added_shape h1
    dsimp only at s1 s2 s3 h2 h3
    have hk' : k.val < g.planes := hx.planes ▸ hk
    have hj : k.val / coords r < T.val.length := by
      rw [h3.length_eq, s3]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    simp only [relay.Relay.points_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨j, ej⟩
    rw [hw'] at ej
    step as ⟨t, back, e1, e2⟩
    step with Calls.Planes.plane_mut_spec B y z.1 h2 k (by omega) as ⟨s, pback, e3, e4⟩
    have rd : Reads t (z.2.getD j.val []) := by rw [e1]; exact forall₂_at h3 _ _
    step with take_plane B a count bits t _ s _ _ rd e3 h2.caps.2 hw (by omega) as ⟨o, t', s', e5⟩
    have nx := foldlM_next (i := k.val) (by simpa [hl] using hk') h1
    have el : l[k.val]'(by simpa [hl] using hk') = (j.val, k.val) := by simp [hl, ej]
    rw [el] at nx
    split at e5 <;> rename_i ev
    · obtain ⟨rfl, e6, e7⟩ := e5
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok]
      refine .inl ⟨_, rfl, _, by rw [nx, addFrom, ev]; rfl, e4 _ _ e7, ?_⟩
      simp only [e2, Slice.set_val_eq]
      exact forall₂_set h3 _ e6
    · subst e5
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, residual_eq]
      refine .inr ⟨_, rfl, ?_⟩
      rw [addPoints, foldlM_error (i := k.val) (by simpa [hl] using hk') h1 (by rw [el, addFrom, ev]; rfl)]
  · rintro it it' ⟨T, y⟩ e ⟨z, h1, h2, h3⟩
    simp only [relay.Relay.points_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simp [hl, hx.planes])] at h1
    simp only [addPoints, ← hl, h1]
    exact ⟨rfl, h2, h3⟩

theorem values_spec (ht : List.Forall₂ Reads texts.val L) (hx : Holds ρ x g) (hn : L.length ≤ 256) (hw : Width ρ bits.val)
    (ha : a.val + count.val ≤ g.count) : relay.Relay.values B texts x (a, count) bits ⦃ o texts' x' =>
      match addTerms ρ bits.val a.val count.val (g, L) with
      | .ok y => o = .Ok () ∧ Holds ρ x' y.1 ∧ List.Forall₂ Reads texts'.val y.2
      | .error e => o = .Err e ⦄ := by
  have : Fact Words64 := ⟨Laws.words64 B⟩
  have um := Calls.wide
  have c1 := hx.caps.1
  have p1 := hx.planes
  have l1 := ht.length_eq
  unfold relay.Relay.values relay.Relay.values_loop
  simp only [uncurry_apply_pair]
  have : texts.val.length * x.planes.val ≤ 256 * 2 ^ 16 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨n, en⟩
  have en' : n.val = L.length * g.planes := by rw [en, ← l1, ← p1]; simp
  set l := (List.range (L.length * g.planes)).map fun k => (k / g.planes, k % g.planes) with hl
  refine exit_loop _ (fun i (s : Slice Text × Planes Self (UScalar ty)) => ∃ z, (l.take i).foldlM (addFrom ρ bits.val a.val count.val) (g, L) = .ok z ∧
    Holds ρ s.2 z.1 ∧ List.Forall₂ Reads s.1.val z.2) _ _ _ ⟨_, rfl, hx, ht⟩ ?_ ?_
  · rintro k it it' ⟨T, y⟩ hk e ⟨z, h1, h2, h3⟩
    obtain ⟨s1, s2, s3⟩ := added_shape h1
    dsimp only at s1 s2 s3 h2 h3
    have hk' : k.val < L.length * g.planes := en' ▸ hk
    have gp : 0 < g.planes := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hk') |> fun h => h
    have yp : y.planes.val = g.planes := h2.planes.trans s1
    have hj : k.val / g.planes < T.val.length := by
      rw [h3.length_eq, s3]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have hm := Nat.mod_lt k.val gp
    simp only [relay.Relay.values_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, ev'⟩
    step as ⟨j, ej⟩
    rw [yp] at ej ev'
    step as ⟨t, back, e1, e2⟩
    step with Calls.Planes.plane_mut_spec B y z.1 h2 v (by omega) as ⟨s, pback, e3, e4⟩
    have rd : Reads t (z.2.getD j.val []) := by rw [e1]; exact forall₂_at h3 _ _
    step with take_plane B a count bits t _ s _ _ rd e3 h2.caps.2 hw (by omega) as ⟨o, t', s', e5⟩
    have nx := foldlM_next (i := k.val) (by simpa [hl] using hk') h1
    have el : l[k.val]'(by simpa [hl] using hk') = (j.val, v.val) := by simp [hl, ej, ev']
    rw [el] at nx
    split at e5 <;> rename_i ev
    · obtain ⟨rfl, e6, e7⟩ := e5
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok]
      refine .inl ⟨_, rfl, _, by rw [nx, addFrom, ev]; rfl, e4 _ _ e7, ?_⟩
      simp only [e2, Slice.set_val_eq]
      exact forall₂_set h3 _ e6
    · subst e5
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, residual_eq]
      refine .inr ⟨_, rfl, ?_⟩
      rw [addTerms, foldlM_error (i := k.val) (by simpa [hl] using hk') h1 (by rw [el, addFrom, ev]; rfl)]
  · rintro it it' ⟨T, y⟩ e ⟨z, h1, h2, h3⟩
    simp only [relay.Relay.values_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simp [hl, en'])] at h1
    simp only [addTerms, ← hl, h1]
    exact ⟨rfl, h2, h3⟩
end

theorem part_spec {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) {ρ : Ring} [HeldLaws H ρ] (r : relay.Relay)
    (held : List (List Vector)) (w : Words) (part count : Usize) (planes n : ℕ) (h : List.Forall₂ (fun a b => AreData a.val b) r.held.val held)
    (hs : Sized ((held.getD w.pool.val []).getD part.val none) ρ planes n) (hc : w.at.val + count.val ≤ n) :
    relay.Relay.part H r w part count ⦃ x => Holds ρ x (wordsIn held w part.val count.val) ⦄ := by
  obtain ⟨g, e, -, hg⟩ := hs
  have l1 : w.pool.val < r.held.val.length := by
    rw [h.length_eq]; by_contra c
    rw [List.getD_eq_default held _ (by omega)] at e; cases e
  have a1 : AreData r.held.val[w.pool.val].val (held.getD w.pool.val []) := forall₂_at h l1 []
  have l2 : part.val < r.held.val[w.pool.val].val.length := by
    rw [a1.length_eq]; by_contra c
    rw [List.getD_eq_default _ _ (by omega)] at e; cases e
  have a2 := forall₂_at a1 l2 none
  rw [e] at a2
  unfold relay.Relay.part
  step as ⟨v, ev⟩
  subst ev
  step as ⟨d, ed⟩
  subst ed
  step with seen_spec H _ g a2 as ⟨p, hp, hp'⟩
  step with Calls.Planes.part_spec H.BaseInst p g hp w.at count (by omega) as ⟨y, hy⟩
  rw [wordsIn, gridAt, e]; exact hy

end Refine.LargeEngine

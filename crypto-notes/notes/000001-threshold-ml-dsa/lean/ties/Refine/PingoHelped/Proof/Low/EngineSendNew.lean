import Refine.Pingo.Proof.Engine.Send.New
import Refine.PingoHelped.Proof.Low.EngineSendOrder
import Refine.PingoHelped.Statement.Engine
/-! # The start -/
noncomputable section
namespace Refine.PingoHelped.Eng
open Refine.Pingo Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
open Refine.Pingo.Rig (sentIn maskedPlaces width shown batch fairAt)
open Engine.Setting (last replies claim toward shownCoins points delta keep padOf termOf message send group pair)
open Refine.Pingo.Eng.Sn hiding words_lt top_lt att_val len chain_le mu_eq fair_eq nodup att_mem bits_eq level_eq last_eq
open Refine.PingoHelped.Eng.Sn
variable {Γ : Family} {R : Rig Γ} {L : R.G.Lay} {p : Parts} {n : ℕ} (c : Ctx R L p n)
include c

theorem engine_new_spec (pid : Digest) (ℓ : Layout) (hl : ℓ.blocks.val = R.K.blocks ∧ ℓ.attempts.val = R.K.size) :
    Engine.new p pid ℓ ⦃ e k => Frame R p n e ⟨dig pid, []⟩ ∧ Ready (wide n) n (pointsOf R L ⟨dig pid, []⟩) k 1 ∧ e.at.val = rowsBelow Γ 1 * wide n ⦄ := by
  unfold Engine.new
  have big := c.words.max; have pos := c.pos; have most := c.most
  obtain ⟨p1, p2, p3, p4⟩ := c.plan
  obtain ⟨b1, b2, b3⟩ := words_lt c
  obtain ⟨c1, c2, c3, c4⟩ := counts c.parts.row
  have ch := chain_le c
  have R25 : circuit.ROUNDS.val = 25 := by simp [circuit.ROUNDS]
  have S13 : params.SCORE_BITS.val = 13 := by simp [params.SCORE_BITS]
  step with count_spec c hl as ⟨m, hm⟩
  step as ⟨w, hw⟩
  have vw : w.val = wide n := by rw [hw, hm]; rfl
  step with order_new_spec c.words c.parts as ⟨o, ho⟩
  step with fair_spec c.parts.row as ⟨f, hf⟩
  step with levels_spec c hl as ⟨plan, hp⟩
  have pl : plan.val.length = Engine.levels (batch Γ n) := by simpa [nats] using congrArg List.length hp
  step as ⟨i1, h1⟩
  have l0 : Engine.new_loop0 ⟨1#usize, i1⟩ p.d.row f ⦃ r => r.val = 94 + Γ.row.nE + (Rig.circuit Γ).order.length ⦄ := by
    unfold Engine.new_loop0
    refine index_loop _ (fun k (r : Usize) => 1 ≤ k ∧ r.val = 94 + Γ.row.nE + ∑ j ∈ range (k - 1), (sentIn Γ (j + 1)).length) _ _ _ _ (by simp; omega)
      (by simp [hf]) ?_ ?_
    · rintro k it it' r hk en ⟨q0, q⟩
      simp only [Engine.new_loop0.body, en, bind_tc_ok]
      step with outputs_spec c.parts.row k (by omega) as ⟨x, hx⟩
      have s : ∑ j ∈ range (k.val + 1 - 1), (sentIn Γ (j + 1)).length = ∑ j ∈ range (k.val - 1), (sentIn Γ (j + 1)).length + x.val := by
        rw [show k.val + 1 - 1 = k.val - 1 + 1 by omega, Finset.sum_range_succ, show k.val - 1 + 1 = k.val by omega, hx]
      have le : ∑ j ∈ range (k.val + 1 - 1), (sentIn Γ (j + 1)).length ≤ (Rig.circuit Γ).order.length := by
        rw [Sn.order_length]; exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      step with Usize.add_spec (x := r) (y := x) (by omega) as ⟨y, hy⟩
      exact ⟨_, rfl, by omega, by omega⟩
    · rintro it it' r en ⟨-, q⟩
      simp only [Engine.new_loop0.body, en, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, by rw [q, Sn.order_length, show i1.val - 1 = 25 by omega]⟩
  step with l0 as ⟨rows, hrows⟩
  have l1 : Engine.new_loop1 ⟨0#usize, plan.len⟩ 1#usize plan ⦃ r => r.val = offset Γ n (Engine.levels (batch Γ n)) + 1 ⦄ := by
    unfold Engine.new_loop1
    refine index_loop _ (fun k (r : Usize) => r.val = offset Γ n k + 1) _ _ _ _ (by simp) (by simp [offset]) ?_ ?_
    · rintro k it it' r hk en q
      have hk : k.val < Engine.levels (batch Γ n) := pl ▸ hk
      simp only [Engine.new_loop1.body, en, bind_tc_ok]
      step with alloc.vec.Vec.index_usize_spec plan k (by show _ < plan.val.length; omega) as ⟨b, hb⟩
      have vb : b.val = Engine.blocks (batch Γ n) (k.val + 1) := by
        have := congrArg (·[k.val]?) hp
        simp only [nats, List.getElem?_map, List.getElem?_range hk, List.getElem?_eq_getElem (pl ▸ hk), Option.map_some, Option.some.injEq] at this
        rw [hb, ← this]
      have := (p4 _ hk).1
      have le : offset Γ n k.val ≤ offset Γ n (Engine.levels (batch Γ n)) := Finset.sum_le_sum_of_subset (Finset.range_mono hk.le)
      step with Usize.mul_spec (x := 2#usize) (y := b) (by simp; omega) as ⟨x, hx⟩
      step with Usize.sub_spec (x := x) (y := 2#usize) (by scalar_tac) as ⟨y, hy⟩
      step with Usize.add_spec (x := r) (y := y) (by omega) as ⟨z, hz⟩
      have : offset Γ n (k.val + 1) = offset Γ n k.val + (2 * b.val - 2) := by rw [vb]; exact Finset.sum_range_succ _ _
      exact ⟨_, rfl, by omega⟩
    · rintro it it' r en q
      simp only [Engine.new_loop1.body, en, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, by rw [q, ← pl]; rfl⟩
  step with l1 as ⟨els, hels⟩
  have ba := below_all (Γ := Γ)
  have le2 : rowsBelow Γ 26 * wide n ≤ 2 ^ 11 * 2 ^ 10 := Nat.mul_le_mul b1 b2
  step with Usize.sub_spec (x := rows) (y := params.SCORE_BITS) (by omega) as ⟨i3, h3⟩
  have v3 : i3.val = rowsBelow Γ 26 := by omega
  step with Usize.mul_spec (x := i3) (y := w) (by rw [v3, vw]; omega) as ⟨i4, h4⟩
  step with Usize.mul_spec (x := 4#usize) (y := els) (by simp; omega) as ⟨i5, h5⟩
  rw [v3, vw] at h4
  step with Usize.add_spec (x := i4) (y := i5) (by omega) as ⟨words, hwords⟩
  have vwd : words.val = drawnWords Γ n := by unfold drawnWords; omega
  simp only [lift, bind_tc_ok]
  step with planes_draw_spec c.words c.parts ho (label_ok "pingo/coin-draw" (by simp)) pid.to_slice (by simp) words (by omega) as ⟨d, hd⟩
  have ep : List.ofFn (dig pid) = bytes pid.val := by
    refine List.ext_getElem (by simp [bytes]) fun i h1 h2 => ?_
    rw [List.getElem_ofFn]; exact List.getD_eq_getElem _ _ h2
  rw [vwd, show bytes pid.to_slice.val = List.ofFn (dig pid) by simpa using ep.symm] at hd
  step with fair_spec c.parts.row as ⟨f1, hf1⟩
  step with fair_spec c.parts.row as ⟨f2, hf2⟩
  have fb : 94 + Γ.row.nE ≤ rowsBelow Γ 26 := by omega
  have l2 : Engine.new_loop2 ⟨0#usize, f2⟩ w d (alloc.vec.Vec.with_capacity small.Wire f1) ⦃ r => r.length = 94 + Γ.row.nE ∧ ∀ i, ∀ u ∈ r.val[i]?,
      IsWire R.τ (wide n) n u fun k => R.π.point (fun U => ((bitsOf (R.K.ofSet "pingo/coin-draw" (List.ofFn (dig pid)) U)
        (64 * (i * wide n) + k)).toNat : R.τ.E)) R.K.j ⦄ := by
    unfold Engine.new_loop2
    refine index_loop _ (fun j (r : alloc.vec.Vec small.Wire) => r.length = j ∧ ∀ i, ∀ u ∈ r.val[i]?,
      IsWire R.τ (wide n) n u fun k => R.π.point (fun U => ((bitsOf (R.K.ofSet "pingo/coin-draw" (List.ofFn (dig pid)) U)
        (64 * (i * wide n) + k)).toNat : R.τ.E)) R.K.j) _ _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
    · rintro k it it' r hk en ⟨q1, q2⟩
      simp only [Engine.new_loop2.body, en, bind_tc_ok]
      have le : (k.val + 1) * wide n ≤ rowsBelow Γ 26 * wide n := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul] at le
      have hk : k.val < f2.val := hk
      step with Usize.mul_spec (x := k) (y := w) (by rw [vw]; omega) as ⟨x, hx⟩
      rw [vw] at hx
      step with wire_spec c.words hd x w (by unfold drawnWords; omega) (by unfold drawnWords; omega) n (by rw [vw]; unfold wide; omega) as ⟨u, hu⟩
      step with alloc.vec.Vec.push_spec r u (by show r.length < _; omega) as ⟨r', hr'⟩
      refine ⟨_, rfl, by simp [hr', ← q1], fun i y hy => ?_⟩
      rw [hr'] at hy
      rcases lt_trichotomy i r.val.length with l | rfl | l
      · exact q2 i y (by rwa [List.getElem?_append_left l] at hy)
      · simp at hy; rw [← hy, show r.val.length = k.val from q1, ← hx, ← vw]; exact hu
      · rw [List.getElem?_eq_none (by simp; omega)] at hy; cases hy
    · rintro it it' r en ⟨q1, q2⟩
      simp only [Engine.new_loop2.body, en, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, q1.trans hf2, q2⟩
  step with l2 as ⟨fair, g1, g2⟩
  have le3 : (94 + Γ.row.nE) * wide n ≤ rowsBelow Γ 26 * wide n := Nat.mul_le_mul_right _ fb
  step with Usize.mul_spec (x := fair.len) (y := w) (by simp [vw, g1]; omega) as ⟨a, ha⟩
  step as ⟨far, hfar⟩
  step with masks_spec c.words c.parts ho pid ℓ hl.1 hl.2 (c.count ▸ pos) (c.count ▸ most) as ⟨ms, m1, m2⟩
  generalize hv : (⟨dig pid, []⟩ : R.G.View) = v
  have vp : v.pid = dig pid := by rw [← hv]
  have f1 : ∀ i, ∀ u ∈ fair.val[fairAt i]?, IsWire R.τ (wide n) n u fun k => (pointsOf R L v).x k (.inl i) := fun i u hu =>
    ⟨(g2 _ u hu).1, fun k hk => by rw [(g2 _ u hu).2 k hk]; beta_reduce; rw [fair_eq c v hk i, vp]⟩
  have f2 : ∀ (s : Fin Γ.row.active) (l : Fin 13), ∀ u ∈ ms.val[13 * s.val + l.val]?,
      IsWire R.τ (wide n) n u fun k => (pointsOf R L v).x k (.inr (s, l)) := fun s l u hu => by
    have := m2 s l u hu
    rw [← c.count] at this
    exact ⟨this.1, fun k hk => by rw [this.2 k hk]; beta_reduce; rw [bits_eq c v hk s l, vp, ep]⟩
  have ff : far.val = Γ.row.far / 256 := by rw [hfar, ← c.parts.row.1.far]; simp
  refine spec_bind (new_spec (I := pointsOf R L v) c.parts.row far w ff vw b2 (by unfold wide; omega) fair ms ⟨g1, f1⟩ ⟨m1, f2⟩) fun k hk => ?_
  refine (spec_ok _).2 ⟨⟨hl, ho, vp ▸ hd, by rw [← hv]; rfl, by rw [← hv]; exact ep.symm⟩, hk, ?_⟩
  show a.val = _
  rw [below_one, ha, vw]; simp [g1]

end Refine.PingoHelped.Eng

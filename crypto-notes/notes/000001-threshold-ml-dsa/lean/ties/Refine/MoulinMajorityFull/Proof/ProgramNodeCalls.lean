import Refine.MoulinMajorityFull.Proof.ProgramNodeLoop
import Refine.MoulinMajorityFull.Proof.ProgramNodeMake
open Moulin moulin_majority_full.program
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Node
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull
open moulin_majority_full.program (Program Wire)
variable {c : program.Program} {m : Prog}

theorem path_lt (m : Prog) (v : ℕ → Fp) {j : ℕ} (hj : j < m.values.length) : m.path v j = m.values.getD j 0 := by
  simp [Prog.path, hj]
theorem lane_path (m : Prog) (b : By) (n : ℕ) (hr : ∀ e ∈ b.reads n, e < m.values.length) (v v' : ℕ → Fp) {i : ℕ} (hi : i < n) :
    b.lane m.kept (m.path v) i = b.lane m.kept (m.path v') i := by
  cases b with
  | num s => rfl
  | kept s f => rfl
  | shown f =>
    have := hr (f + n - 1) (by simp [By.reads]; omega)
    simp only [By.lane]; rw [path_lt m v (by omega), path_lt m v' (by omega)]

theorem lanes_spec (h : Is c m) (inputs : Slice (program.Wires × program.By)) (hi : inputs.val.length < 2 ^ 32) (l : List (Wv × By))
    (hl : List.Forall₂ (fun z y => IsW c z.1 y.1 ∧ IsBy z.2 y.2) inputs.val l) (pre : m.PreLanes l)
    (hk : ∀ z ∈ l, ∀ s f, z.2 = .kept s f → m.follows = false → f + z.1.len ≤ m.kept.length) :
    c.lanes inputs ⦃ r => Is r.2 (m.lanes l).2 ∧ IsW r.2 r.1 (m.lanes l).1 ∧ Ext c r.2 ⦄ := by
  have hw := h.wide
  have hmax : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, UScalarTy.numBits, Usize.numBits, hw]
  have hsz := h.sizes
  have hwires := h.wires
  have hll := hl.length_eq
  obtain ⟨hne, hpn, hall⟩ := pre
  obtain ⟨z0, l', rfl⟩ : ∃ z0 l', l = z0 :: l' := by cases l with | nil => exact absurd rfl hne | cons a t => exact ⟨a, t, rfl⟩
  obtain ⟨p0, in', hin⟩ : ∃ p0 in', inputs.val = p0 :: in' := by
    cases hq : inputs.val with | nil => rw [hq] at hll; simp at hll | cons a t => exact ⟨a, t, rfl⟩
  have hp0 : IsW c p0.1 z0.1 ∧ IsBy p0.2 z0.2 := by rw [hin] at hl; exact (List.forall₂_cons.1 hl).1
  have hLANES : program.LANES.val = 1 := by unfold program.LANES; rfl
  have hw0 : p0.1.len.val = z0.1.len := by rw [hp0.1.1]; rfl
  have hn32 : z0.1.len < 2 ^ 32 := by rw [← hw0]; scalar_tac
  unfold program.Program.lanes
  step as ⟨b, eb⟩
  rw [massert, if_pos (by simp [eb, hin]), bind_tc_ok]
  step as ⟨w0, by0, ew0⟩
  have ew0' : (w0, by0) = p0 := by rw [ew0]; simp [hin]
  step as ⟨len, elen⟩
  have hlenv : len.val = z0.1.len := by rw [elen, ← hw0, ← ew0']
  step with lanes_loop_spec h inputs (z0 :: l') hl ⟨hne, hpn, hall⟩ len (by rw [hlenv]; rfl) (by rw [hlenv]; exact hn32)
    (Slice.len inputs) (by simp) as ⟨s1, w, mo, hs1, hwt, hmo⟩
  subst s1

  have hcount : c.count.val = m.count := h.count
  have hext : c.inputs.val.length + inputs.val.length ≤ Usize.max := by
    rw [hmax]
    have : c.inputs.val.length ≤ 2 ^ 32 * (2 ^ 32 - 2) :=
      hsz.2.2.2.2.trans (Nat.mul_le_mul_left _ (by have := h.room.1.1; omega))
    omega
  refine spec_bind (?_ : _ ⦃ fun (s2 : program.Program) => s2 = c ⦄) fun s2 hs2 => ?_
  · rcases mo with _ | last
    · exact (spec_ok _).2 rfl
    · have hlast := hmo last rfl
      dsimp only
      have hlc : last.val < c.count.val := by rw [hcount]; exact hlast
      rw [massert, if_pos (show last < c.count from hlc), bind_tc_ok]
      exact (spec_ok _).2 rfl
  subst s2
  step with Vec.extend_spec (BuiltinClone (program.Wires × program.By)) (fun _ => rfl) c.inputs inputs hext as ⟨v, ev⟩
  have hvl : v.val.length = c.inputs.val.length + inputs.val.length := by rw [ev, List.length_append]
  have hpos : w = true → 0 < len.val := fun hwt' => by
    rw [hwt] at hwt'
    obtain ⟨z, hz, hwz⟩ := List.any_eq_true.1 hwt'
    simp only [waitsIn, decide_eq_true_eq] at hwz
    by_contra h0
    have h0 : len.val = 0 := by omega
    rcases hwz with ⟨e, he, -⟩ | ⟨i, hi', -⟩
    · rw [h0] at he; cases hb : z.2 <;> simp [hb, By.reads] at he
    · have := (hall z hz).1; simp at this; omega
  have hnw : w = false → ∀ z ∈ z0 :: l', waitsIn m len.val z = false := fun hwf z hz => by
    rw [hwt] at hwf; exact Bool.eq_false_iff.2 fun e => by have := List.any_eq_false.1 hwf z hz; simp [e] at this
  have hni : ∀ c'' : program.Program, c''.inputs = v → ∀ nd : program.Node, nd.first = alloc.vec.Vec.len c.inputs →
      nd.count = Slice.len inputs → nodeInputs c'' nd = inputs.val := by
    intro c'' e1 nd e2 e3; simp [nodeInputs, e1, e2, e3, ev]
  refine spec_mono (node_spec (f := fun ys i => ((z0 :: l').map fun z => z.2.lane m.kept ys i * m.val ys (z.1.get m.lists i)).sum)
    h c.terms v c.maps List.prefix_rfl (by rw [ev]; exact List.prefix_append _ _) List.prefix_rfl len program.LANES
    (alloc.vec.Vec.len c.inputs) (Slice.len inputs) w (by rw [hlenv]; exact hpn)
    ⟨by have := hsz.2.2.2.1; omega, by rw [hvl]; have := hsz.2.2.2.2; omega, by have := hsz.2.2.1; omega⟩
    (fun hwt' => ⟨hpos hwt', fun nd hnd c'' e1 e2 e3 e4 e5 e6 e7 => ?_⟩)
    (fun hwf => ⟨.inr ⟨?_, by simp, rfl, ?_, fun _ => rfl⟩, fun nd hnd P₁ W₁ hW1 hP1 hF1 => ?_⟩)) ?_
  · obtain ⟨ho, hl', hk', hf, hcn, -⟩ := hnd
    have hni' := hni c'' e2 nd hf hcn
    have hlen' : nd.len.val = len.val := hl'
    have hzl : ∀ z ∈ z0 :: l', z.1.len = len.val := fun z hz => by have := (hall z hz).1; simp at this; rw [hlenv]; exact this
    refine ⟨by rw [hlen']; exact hpos hwt', by rw [ho]; exact hwires.2,
      by show nd.out.val + nd.len.val ≤ m.wires + len.val; rw [ho, hlen'],
      .inr (.inl ⟨by rw [hk', hLANES], by rw [hf, hcn, e2, hvl]; simp, z0 :: l',
        by rw [hni']; exact hl.imp fun _ _ x => ⟨x.1.ext_of (by rw [e4]) (by rw [e5]), x.2⟩,
        fun z hz => ⟨by rw [hlen']; exact hzl z hz, fun i hi' => ?_, fun e he => (hall z hz).2.2 e he, fun s f hs hf' => ?_⟩,
        fun ys i hi' => ?_⟩)⟩
    · rw [ho]; exact (hall z hz).2.1 i (by rw [hzl z hz, ← hlen']; exact hi')
    · have := hk z hz s f hs hf'; rw [hzl z hz] at this; rw [hlen']; exact this
    · rw [ho, (node_new m len.val _ w (i := i) (by rw [← hlen']; exact hi')).1 ys]
      congr 1; apply List.map_congr_left; intro z hz
      have hget := (hall z hz).2.1 i (by rw [hzl z hz, ← hlen']; exact hi')
      show By.lane m.kept ys z.2 i * m.val ys (z.1.get m.lists i) = By.lane m.kept ys z.2 i * (m.node _ _ w).2.val ys (z.1.get m.lists i)
      rw [(node_old m len.val _ w (x := z.1.get m.lists i) hget).1 ys]
  · unfold program.LANES program.TERMS; intro e; have := congrArg UScalar.val e; simp at this
  · intro e; exfalso; revert e; unfold program.LANES program.MAP; intro e; have := congrArg UScalar.val e; simp at this
  · by_cases hfo : m.follows = true
    · have hcf : c.follows.val = 1 := by rw [h.follows, hfo]; rfl
      refine spec_mono (evaluate_follower _ nd hcf) ?_
      rintro c₃ rfl
      exact ⟨P₁, rfl, (fun e => by rw [hfo] at e; cases e), fun _ => rfl⟩
    · have hfo' : m.follows = false := by simpa using hfo
      have hcf : c.follows.val = 0 := by rw [h.follows]; simp [hfo']
      obtain ⟨q1, q2⟩ := h.points hfo'
      obtain ⟨ho, hl', hk', hf, hcn, -⟩ := hnd
      have hlen' : nd.len.val = len.val := hl'
      have hP1' := hP1 hfo'
      have hni' := hni { c with terms := c.terms, inputs := v, maps := c.maps, points := P₁, wires := W₁ } rfl nd hf hcn
      have hzl : ∀ z ∈ z0 :: l', z.1.len = len.val := fun z hz => by have := (hall z hz).1; simp at this; rw [hlenv]; exact this
      have hP1get : ∀ x < m.wires, (P₁ : alloc.vec.Vec field.Fp).val[x]? = (pts c)[x]? := fun x hx => by
        rw [hP1', List.getElem?_append_left (by rw [q1]; exact hx)]
      have hread : ∀ z ∈ z0 :: l', ∀ e ∈ z.2.reads len.val, e < c.values.val.length := fun z hz e he => by
        rw [← List.length_map fpOf, h.values.1]; by_contra hc
        have := hnw hwf z hz
        simp [waitsIn] at this
        exact hc (this.1 e he)
      have hnwt : ∀ z ∈ z0 :: l', ∀ i < len.val, m.wait (z.1.get m.lists i) = false := fun z hz i hi' => by
        rw [Bool.eq_false_iff]; intro e
        have := hnw hwf z hz
        simp [waitsIn, show m.Waits z.1 from ⟨i, by rw [hzl z hz]; exact hi', e⟩] at this
      refine spec_mono (evaluate_lanes_spec _ nd (fun x => fpOf ((pts c).getD x 0#u64)) (m.path fun _ => 0) (z0 :: l') hcf
        (by rw [hk', hLANES]) (by rw [hf, hcn]; simp [hvl])
        (by show nd.out.val + nd.len.val ≤ (P₁ : alloc.vec.Vec field.Fp).val.length; rw [hP1', ho, hlen']; simp [q1])
        (by rw [hni']; exact hl.imp fun _ _ x => ⟨x.1.ext ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, id⟩, x.2⟩)
        (fun j hj => by
          have hj' : j < m.values.length := by rw [← h.values.1, List.length_map]; exact hj
          rw [path_lt m _ hj', ← h.values.1, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
          simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj])
        (fun z hz => ⟨by rw [hlen', hzl z hz], fun i hi' => ?_, fun e he => hread z hz e (by rw [← hlen']; exact he),
          fun s f hs => by have := hk z hz s f hs hfo'; rw [hzl z hz] at this; rw [hlen', ← List.length_map fpOf, h.kept.1]; exact this⟩)
        h.kept.2 h.values.2
        (fun i hi' => ⟨fpOf field.Fp.ZERO, field.Fp.ZERO, ?_, zero_ok, rfl⟩)) ?_
      · have hget := (hall z hz).2.1 i (by rw [hzl z hz, ← hlen']; exact hi')
        rw [h.lists]
        refine ⟨by rw [ho]; exact hget, (pts c).getD (z.1.get m.lists i) 0#u64, ?_, (q2 _ hget).1, rfl⟩
        show (P₁ : alloc.vec.Vec field.Fp).val[z.1.get m.lists i]? = _
        rw [hP1get _ hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [q1]; exact hget)]; rfl
      · show (P₁ : alloc.vec.Vec field.Fp).val[nd.out.val + i]? = _
        rw [hP1', ho, ← q1]
        simp [show i < len.val by rw [← hlen']; exact hi']
      · rintro c₃ ⟨a, ha, p, rfl, hpl, hoff, hpt⟩
        refine ⟨p, rfl, fun _ => ⟨?_, fun x hx => ?_, fun i hi' => ?_⟩, (fun e => by rw [hfo'] at e; cases e)⟩
        · rw [hpl]; show (P₁ : alloc.vec.Vec field.Fp).val.length = _; rw [hP1']; simp [q1]
        · rw [hoff x (.inl (by rw [ho]; exact hx)), ← hP1get x hx]; rfl
        · have hi2 : i < nd.len.val := by rw [hlen']; exact hi'
          obtain ⟨y, hy, hy1, hy2⟩ := hpt i hi2
          obtain ⟨y0, hy0, -, hy02⟩ := ha i hi2
          have hz0 : y0 = field.Fp.ZERO := by
            have : (P₁ : alloc.vec.Vec field.Fp).val[nd.out.val + i]? = some field.Fp.ZERO := by
              rw [hP1', ho, ← q1]; simp [hi']
            simp only [pts] at hy0; rw [this] at hy0; cases hy0; rfl
          have ha0 : a i = 0 := by rw [← hy02, hz0]; simp [fpOf, zero_val]
          rw [ho] at hy
          have hg : (p : alloc.vec.Vec field.Fp).val.getD (m.wires + i) 0#u64 = y := by
            rw [List.getD_eq_getElem?_getD]; simp only [pts] at hy; rw [hy]; rfl
          refine ⟨hg ▸ hy1, fun vv => ?_⟩
          rw [hg, hy2]; beta_reduce; rw [ha0, zero_add]
          show (List.map (fun z => By.lane (c.kept.val.map fpOf) (m.path fun _ => 0) z.2 i *
            fpOf ((pts c).getD (z.1.get (c.lists.val.map (·.val)) i) 0#u64)) (z0 :: l')).sum = _
          rw [h.kept.1, h.lists]
          congr 1; apply List.map_congr_left; intro z hz
          have hget := (hall z hz).2.1 i (by rw [hzl z hz]; exact hi')
          rw [lane_path m z.2 len.val (fun e he => by rw [← h.values.1, List.length_map]; exact hread z hz e he) _ vv hi',
            (q2 _ hget).2.1 (hnwt z hz i hi') vv]
  · rintro ⟨wr, c'⟩ ⟨hIs, hIsW, hExt⟩
    refine ⟨?_, ?_, hExt⟩
    · show Is c' (m.node ((z0 :: l').headD (⟨0, 0, 0, 0⟩, .one)).1.len _ _).2
      rw [show ((z0 :: l').headD (⟨0, 0, 0, 0⟩, By.one)).1.len = len.val by rw [hlenv]; rfl]
      show Is c' (m.node len.val _ ((z0 :: l').any (waitsIn m len.val))).2
      rw [← hwt]
      exact hIs
    · show IsW c' wr (Wv.run m.wires ((z0 :: l').headD (⟨0, 0, 0, 0⟩, By.one)).1.len)
      rw [show ((z0 :: l').headD (⟨0, 0, 0, 0⟩, By.one)).1.len = len.val by rw [hlenv]; rfl]
      exact hIsW

theorem combine_spec (h : Is c m) {x y : program.Wires} {vx vy : Wv} (hx : IsW c x vx) (hy : IsW c y vy) (a b : field.Fp)
    (ha : FpOk a) (hb : FpOk b) (pre : m.PreLanes [(vx, .num (fpOf a)), (vy, .num (fpOf b))]) :
    c.combine x a y b ⦃ r => Is r.2 (m.combine vx (fpOf a) vy (fpOf b)).2 ∧ IsW r.2 r.1 (m.combine vx (fpOf a) vy (fpOf b)).1 ∧ Ext c r.2 ⦄ := by
  unfold program.Program.combine program.By.number
  simp only [bind_tc_ok, Std.lift]
  exact lanes_spec h _ (by simp) [(vx, .num (fpOf a)), (vy, .num (fpOf b))]
    (by simp only [Array.to_slice, Slice.from_val, Array.make]; exact .cons ⟨hx, none_val, ha, rfl⟩ (.cons ⟨hy, none_val, hb, rfl⟩ .nil)) pre
    (fun z hz s f hs => by simp at hz; rcases hz with rfl | rfl <;> cases hs)
end Refine.MoulinMajorityFull.Prog.Node

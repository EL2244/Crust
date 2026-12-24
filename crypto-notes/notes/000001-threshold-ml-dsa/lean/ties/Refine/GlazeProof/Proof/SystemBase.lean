import Refine.GlazeProof.Proof.Setup
/-! # Building a global constraint, term by term -/
noncomputable section
namespace Refine.Glaze.Argument
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_proof Finset Classical

/-- The constraint g has at most n terms of each kind, the form φ and the target τ. -/
structure Has (g : lppc.Global) (n : ℕ) (φ : Reading → F) (τ : F) : Prop where
  (inside : Inside g) (lin : g.lin.val.length ≤ n) (quad : g.quad.val.length ≤ n) (target : fp g.target = τ)
  (form : ∀ r, formOf g r = φ r)
variable {g : lppc.Global} {n : ℕ} {φ : Reading → F} {τ : F}

theorem Has.mono (h : Has g n φ τ) {m : ℕ} {ψ : Reading → F} (hn : n ≤ m) (hf : ∀ r, φ r = ψ r) : Has g m ψ τ :=
  ⟨h.inside, h.lin.trans hn, h.quad.trans hn, h.target, fun r => (h.form r).trans (hf r)⟩
theorem Has.is (h : Has g n φ τ) (G : Global) (hn : n ≤ 4096) (hf : ∀ r, φ r = G.form r) (ht : τ = G.target) : GlobalIs g G :=
  ⟨h.inside, h.quad.trans hn, h.target.trans ht, fun r => (h.form r).trans (hf r)⟩
theorem Has.aim (h : Has g n φ τ) (t : field.Fp) (c : Canon t) : Has { g with target := t } n φ (fp t) :=
  ⟨⟨h.inside.lin, h.inside.quad, c⟩, h.lin, h.quad, rfl, h.form⟩
theorem Has.addLin (h : Has g n φ τ) {v} {r c : Usize} {x : field.Fp} (hv : v.val = g.lin.val ++ [(r, c, x)])
    {p : Place} (hp : (r.val, c.val) = p) (h1 : p.1 < 146) (h2 : p.2 < 16) (hx : Canon x) :
    Has { g with lin := v } (n + 1) (fun R => φ R + fp x * R.one p) τ := by
  subst hp
  refine ⟨⟨fun t ht => ?_, h.inside.quad, h.inside.target⟩, by simp [hv, h.lin], h.quad.trans (by omega), h.target, fun R => ?_⟩
  · rw [hv, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact h.inside.lin t ht
    · exact ⟨h1, h2, hx⟩
  · rw [← h.form R]
    simp only [formOf, hv, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
theorem Has.addQuad (h : Has g n φ τ) {v} {a b c : Usize} {x : field.Fp} (hv : v.val = g.quad.val ++ [(a, b, c, x)])
    {p q : Place} (hp : (a.val, c.val) = p) (hq : (b.val, c.val) = q) (h1 : p.1 < 146) (h2 : p.2 < 16) (h3 : q.1 < 146)
    (hx : Canon x) : Has { g with quad := v } (n + 1) (fun R => φ R + fp x * R.two p q) τ := by
  subst hp hq
  refine ⟨⟨h.inside.lin, fun t ht => ?_, h.inside.target⟩, h.lin.trans (by omega), by simp [hv, h.quad], h.target, fun R => ?_⟩
  · rw [hv, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact h.inside.quad t ht
    · exact ⟨h1, h3, h2, hx⟩
  · rw [← h.form R]
    simp only [formOf, hv, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring

theorem default_has : lppc.Global.Insts.CoreDefaultDefault.default ⦃ g => Has g 0 (fun _ => 0) 0 ⦄ := by
  unfold lppc.Global.Insts.CoreDefaultDefault.default
  simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, field.Fp.Insts.CoreDefaultDefault.default, bind_tc_ok, spec_ok]
  have z : (core.default.DefaultU64.default : U64).val = 0 := rfl
  refine ⟨⟨by simp, by simp, by show _ < _; rw [z]; norm_num⟩, by simp, by simp,
    by show fp _ = 0; rw [fp, z]; simp, fun r => by simp [formOf]⟩

/-- A loop whose turn i adds the form ψ i, in at most κ i terms. -/
theorem add_loop (body : Span × lppc.Global → Result (ControlFlow (Span × lppc.Global) lppc.Global)) (ψ : ℕ → Reading → F)
    (κ : ℕ → ℕ) (b : Usize) (N : ℕ) (hb : b.val = N) (h : Has g n φ τ) (cap : n + ∑ i ∈ range N, κ i ≤ 4096)
    (hs : ∀ (i : Usize) it it' g m χ, i.val < N → nextOf it = ok (some i, it') → Has g m χ τ → m + κ i.val ≤ 4096 →
      body (it, g) ⦃ r => ∃ g', r = cont (it', g') ∧ Has g' (m + κ i.val) (fun R => χ R + ψ i.val R) τ ⦄)
    (hd : ∀ it it' g, nextOf it = ok (none, it') → body (it, g) ⦃ r => r = done g ⦄) :
    loop body (⟨0#usize, b⟩, g) ⦃ g' => Has g' (n + ∑ i ∈ range N, κ i) (fun R => φ R + ∑ i ∈ range N, ψ i R) τ ⦄ := by
  subst hb
  refine index_loop body (fun k g' => Has g' (n + ∑ i ∈ range k, κ i) (fun R => φ R + ∑ i ∈ range k, ψ i R) τ) _ _ _ _
    (by simp) (h.mono (by simp) (by simp)) ?_ ?_
  · intro i it it' g' hi e hg
    have : ∑ j ∈ range (i.val + 1), κ j ≤ ∑ j ∈ range b.val, κ j := sum_le_sum_of_subset (range_subset_range.2 hi)
    rw [sum_range_succ] at this
    refine spec_mono (hs i it it' g' _ _ hi e hg (by omega)) ?_
    rintro r ⟨g'', rfl, hg'⟩
    exact ⟨g'', rfl, hg'.mono (by rw [sum_range_succ]; omega) fun R => by rw [sum_range_succ]; ring⟩
  · intro it it' g' e hg
    exact spec_mono (hd it it' g' e) fun r hr => ⟨g', hr, hg⟩

/-- A loop whose turn i appends the constraint G i. -/
theorem append_loop {α β : Type} (Is : α → β → Prop)
    (body : Span × alloc.vec.Vec α → Result (ControlFlow (Span × alloc.vec.Vec α) (alloc.vec.Vec α))) (G : ℕ → β)
    (b : Usize) (N : ℕ) (hb : b.val = N) (v : alloc.vec.Vec α) (Gs : List β) (h : List.Forall₂ Is v.val Gs)
    (cap : Gs.length + N ≤ 4096)
    (hs : ∀ (i : Usize) it it' v, i.val < N → nextOf it = ok (some i, it') → v.val.length < 4096 →
      body (it, v) ⦃ r => ∃ v' x, r = cont (it', v') ∧ v'.val = v.val ++ [x] ∧ Is x (G i.val) ⦄)
    (hd : ∀ it it' v, nextOf it = ok (none, it') → body (it, v) ⦃ r => r = done v ⦄) :
    loop body (⟨0#usize, b⟩, v) ⦃ v' => List.Forall₂ Is v'.val (Gs ++ (List.range N).map G) ⦄ := by
  subst hb
  refine index_loop body (fun k v' => List.Forall₂ Is v'.val (Gs ++ (List.range k).map G)) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · intro i it it' v' hi e hv
    have := hv.length_eq
    refine spec_mono (hs i it it' v' hi e (by simp at this; omega)) ?_
    rintro r ⟨v'', x, rfl, e', hx⟩
    refine ⟨v'', rfl, ?_⟩
    rw [e', List.range_succ, List.map_append, ← List.append_assoc]
    exact List.rel_append hv (.cons hx .nil)
  · intro it it' v' e hv
    exact spec_mono (hd it it' v' e) fun r hr => ⟨v', hr, hv⟩

/-- The block starts at the row a. -/
def Blk (block : Usize) (a : ℕ) : Prop :=
  block.val < 10 ∧ [0, 68, 69, 77, 102, 106, 108, 110, 112, 129].getD block.val 0 = a
theorem blkAD : Blk relation.AD 0 := by simp [Blk, relation.AD]
theorem blkTAIL : Blk relation.TAIL 68 := by simp [Blk, relation.TAIL]
theorem blkKV : Blk relation.KV 69 := by simp [Blk, relation.KV]
theorem blkKD : Blk relation.KD 77 := by simp [Blk, relation.KD]
theorem blkDIGITS : Blk relation.DIGITS 102 := by simp [Blk, relation.DIGITS]
theorem blkJB : Blk relation.JB 106 := by simp [Blk, relation.JB]
theorem blkJT : Blk relation.JT 108 := by simp [Blk, relation.JT]
theorem blkHB : Blk relation.HB 110 := by simp [Blk, relation.HB]
theorem blkKB : Blk relation.KB 112 := by simp [Blk, relation.KB]
theorem blkFB : Blk relation.FB 129 := by simp [Blk, relation.FB]

variable {l : relation.Layout}
theorem at_blk (hl : LayoutIs l) {block : Usize} {a : ℕ} (hb : Blk block a) (i : Usize) :
    relation.Layout.at l block i ⦃ r c => (r.val, c.val) = entry a i.val ⦄ := hb.2 ▸ at_spec l hl block i hb.1
theorem entry_col (a i : ℕ) : (entry a i).2 < 16 := Nat.mod_lt _ (by norm_num)

theorem put_has (hl : LayoutIs l) (h : Has g n φ τ) (hn : n < 4096) {block : Usize} {a : ℕ} (hb : Blk block a) (i : Usize)
    (j : ℕ) (hj : i.val = j) (hi : a + j / 16 < 146) (x : field.Fp) (hx : Canon x) :
    relation.put l g block i x ⦃ g' => Has g' (n + 1) (fun R => φ R + fp x * R.one (entry a j)) τ ⦄ := by
  subst hj
  unfold relation.put
  have := h.lin
  step with at_blk hl hb i as ⟨r, c, e⟩
  step as ⟨v, hv⟩
  exact h.addLin hv e hi (entry_col _ _) hx

theorem pow9 (k : Usize) (hk : k.val ≤ 10) :
    core.num.I64.pow 9#i64 (UScalar.cast .U32 k) ⦃ y => y.val = 9 ^ k.val ⦄ := by
  have e : (UScalar.cast .U32 k).val = k.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  have b : (9 : ℤ) ^ k.val ≤ 9 ^ 10 := pow_le_pow_right₀ (by norm_num) hk
  have p : (0 : ℤ) < 9 ^ k.val := by positivity
  have n9 : (9#i64 : I64).val = 9 := rfl
  refine spec_mono (core.num.I64.pow_spec _ _ (by rw [e, n9]; omega)) fun y hy => by rw [hy, e, n9]

theorem nine_has (k : Usize) (hk : k.val ≤ 10) : relation.nine k ⦃ y => Canon y ∧ fp y = 9 ^ k.val ⦄ := by
  unfold relation.nine
  have b : (9 : ℤ) ^ k.val ≤ 9 ^ 10 := pow_le_pow_right₀ (by norm_num) hk
  have p : (0 : ℤ) < 9 ^ k.val := by positivity
  step as ⟨i, hi⟩
  subst hi
  step with pow9 k hk as ⟨y, hy⟩
  refine spec_mono (from_i64_spec y (by rw [hy, abs_of_pos p]; omega)) fun r hr => ⟨hr.1, ?_⟩
  rw [hr.2, hy]; push_cast; rfl

theorem half_has (m : Usize) (hm : m.val ≤ 10) : relation.half m ⦃ y => y.val = half m.val ⦄ := by
  unfold relation.half
  have b : (9 : ℤ) ^ m.val ≤ 9 ^ 10 := pow_le_pow_right₀ (by norm_num) hm
  have p : (0 : ℤ) < 9 ^ m.val := by positivity
  step as ⟨i, hi⟩
  subst hi
  step with pow9 m hm as ⟨y, hy⟩
  step as ⟨z, hz⟩
  step as ⟨w, hw⟩
  rw [hw, hz, hy, half, Int.tdiv_eq_ediv_of_nonneg (by omega)]

theorem plan_has (l : relation.Layout) : relation.Layout.plan l ⦃ d => d.norm.val = 0 ∧ d.low.val = 8 ∧ d.high.val = 12 ∧
    d.sigma.val = 16 ∧ d.pad_low.val = 22 ∧ d.pad_high.val = 28 ∧ d.n1.val = 34 ∧ d.n0.val = 42 ∧ d.slack.val = 48 ⦄ := by
  unfold relation.Layout.plan
  step*

theorem digits_has (hl : LayoutIs l) (h : Has g n φ τ) {block : Usize} {a : ℕ} (hb : Blk block a) (i m : Usize) (j k : ℕ)
    (hj : i.val = j) (hk : m.val = k) (h10 : k ≤ 10) (hn : n + k ≤ 4096) (hi : a + (j + k - 1) / 16 < 146) (s : I64)
    (hs : s.val = 1 ∨ s.val = -1) :
    relation.digits_term l g block i m s ⦃ g' => Has g' (n + k) (fun R => φ R + (s.val : F) * R.digits (entry a) j k) τ ⦄ := by
  subst hj hk
  unfold relation.digits_term relation.digits_term_loop
  refine index_loop _ (fun k (q : lppc.Global × I64) => q.2.val = 9 ^ k ∧
    Has q.1 (n + k) (fun R => φ R + (s.val : F) * R.digits (entry a) i.val k) τ) _ _ _ _ (by simp)
    ⟨by simp, h.mono (by simp) (by simp [Reading.digits])⟩ ?_ ?_
  · rintro k it it' ⟨g', p⟩ hk e ⟨hp, hg⟩
    have hp : p.val = 9 ^ k.val := hp
    have b : (9 : ℤ) ^ k.val ≤ 9 ^ 10 := pow_le_pow_right₀ (by norm_num) (by omega)
    have p0 : (0 : ℤ) < 9 ^ k.val := by positivity
    have := hg.lin
    simp only [relation.digits_term_loop.body, e, bind_tc_ok]
    have hlt : k.val < m.val := hk
    have hik : i.val + k.val < 4096 := by omega
    step as ⟨x, hx⟩
    step with at_blk hl hb x as ⟨r, c, ep⟩
    step as ⟨y, hy⟩
    · rcases hs with hs | hs <;> rw [hs, hp] <;> scalar_tac
    · rcases hs with hs | hs <;> rw [hs, hp] <;> scalar_tac
    step with from_i64_spec y (by rcases hs with hs | hs <;> rw [hy, hs, hp, abs_lt] <;> omega) as ⟨f, cf, ef⟩
    step as ⟨v, hv⟩
    step as ⟨p', hp'⟩
    refine ⟨(_, p'), rfl, by show p'.val = _; rw [hp', hp, pow_succ], (hg.addLin hv ep (by show a + _ < _; omega) (entry_col _ _) cf).mono (by omega) fun R => ?_⟩
    simp only [Reading.digits, sum_range_succ, ef, hy, hp, hx]
    push_cast; ring
  · rintro it it' ⟨g', p⟩ e ⟨_, hg⟩
    simp only [relation.digits_term_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨g', rfl, hg⟩

end Refine.Glaze.Argument

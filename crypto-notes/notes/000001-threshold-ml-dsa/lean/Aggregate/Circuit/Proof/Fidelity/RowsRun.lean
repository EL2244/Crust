import Aggregate.Circuit.Proof.Fidelity.RowsAlgTwo
import Aggregate.Circuit.Proof.Fidelity.RowsOver
import Aggregate.Circuit.Proof.Fidelity.Tree
open Aggregate.Iop.Inner

open Finset hiding val toList

namespace Aggregate.Iop.Fidelity.Rows

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Top Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner

variable {K R E : Type} [Field K] [Algebra (ZMod 2) K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  {X : Model K R} (φ : R →ₐ[K] E) {σ : ℕ → K} {M : Rm K} {kw0 kw1 : List (ℕ × ℕ)}

variable [Fintype E]

omit [Algebra (ZMod 2) K] [Fintype E] in
theorem andT {α} {p : T R α} {Φ Ψ : Mach K → α → Mach K → Prop} (h : SpecT X σ p Φ) (h' : SpecT X σ p Ψ) :
    SpecT X σ p fun m a m' => Φ m a m' ∧ Ψ m a m' := fun t s g =>
  ⟨(h t s g).1, (h t s g).2, (h' t s g).2⟩

omit [Algebra (ZMod 2) K] [Fintype E] in
theorem over_rest (r : Lc R → Lc R → T R (Lc R × Lc R)) (hr : ∀ q c, SpecT X σ (r q c) fun _ _ _ => True) :
    ∀ (ks : List ℕ) (st : Lc R × Pt R), SpecT X σ (along X.O r ks st) fun _ o _ =>
      ∀ k ∉ ks, o.2 k = st.2 k
  | [], st => monoT (pureT st) fun _ _ _ _ h _ _ => by rw [h.1]
  | k :: ks, st => by
    refine monoT (bindT liftT_flush fun _ => bindT (hr (st.2 k) st.1) fun o =>
      over_rest r hr ks (o.1, Tree.put st.2 k o.2)) ?_
    rintro _ m o m' ⟨u, m₁, -, a, m₂, -, h⟩ j hj
    rw [List.mem_cons, not_or] at hj
    rw [h j hj.2]; exact if_neg hj.1

omit [Algebra (ZMod 2) K] in
theorem rounds_exact {S : List (Step K)} (r : Lc R → T R (Lc R × Lc R)) (t : E → Circuit.Rounds.Prot (E × E))
    (hr : ∀ c, SpecT X σ (r c) fun m o m' => Runs X (t (val φ σ c)) S m (val φ σ o.1, val φ σ o.2) m')
    (n : ℕ) (c : Lc R) : SpecT X σ (rounds X.O r (List.range n) c) fun m o m' =>
      Runs X (machRounds t (List.range n) (val φ σ c)) (times n S) m (sv φ σ o) m' ∧
        pv φ σ (ofList (toList n o.2)) = pv φ σ o.2 := by
  refine monoT (andT (rounds_runs r t hr (List.range n) c) (closedT (over_rest (fun _ c => r c)
    (fun _ c => monoT (hr c) fun _ _ _ _ _ => trivial) (List.range n) (c, fun _ => [])))) ?_
  rintro - m o m' ⟨h1, h2⟩
  refine ⟨by simpa using h1, funext fun k => ?_⟩
  by_cases hk : k < n
  · exact V.vals_toList φ _ hk
  · rw [show pv φ σ o.2 k = 0 by simp [pv, h2 k (by simpa using hk)]]
    exact V.vals_past φ (by simpa using hk)

omit [Algebra (ZMod 2) K] [Fintype E] in
theorem draws_one {m m₁ : Mach K} {a : Lc R} (h : Draws X σ m [a] m₁) :
    ∃ e, m.squeeze X 4 = some (e, m₁) ∧ first (elems X φ (ahead X [4] m)) = val φ σ a := by
  cases h with
  | cons e he hs ha h =>
    cases h
    exact ⟨e, hs, by rw [ahead_one hs]; simp [first, elems, val, ha, ← he]⟩

variable (H : Steps X σ)
include H

omit [Fintype E] in
theorem t_draw : SpecT X σ (draw X.O (shapeOf M kw0 kw1)) fun m ch m' => ∃ l, l.length = 14 ∧
    Draws X σ m l m' ∧ let c := pv φ σ (ofList l)
    ((∀ i < 9, c i ≠ 0) ∧ c 9 ≠ 1) ∧ Lists φ σ ch.eta 9 c ∧ val φ σ ch.chi = c 9 ∧
      val φ σ ch.chip = c 10 ∧ val φ σ ch.etap = c 11 ∧
      Lists φ σ ch.zeta (M.lclear + 1) (fun k => c 12 ^ 2 ^ k) ∧
      Lists φ σ ch.xi (M.lr + 1) fun k => c 13 ^ 2 ^ k := by
  refine monoT (bindT (t_chals H 9) fun eta => bindT (t_chal H) fun chi => bindT (t_chal H) fun chip =>
    bindT (t_chal H) fun etap => bindT (t_chal H) fun z => bindT (liftT (alg_ladder φ _ z)) fun zeta =>
    bindT (t_chal H) fun x => bindT (liftT (alg_ladder φ _ x)) fun xi =>
    bindT (liftT (spec_each _ (fun a _ => val φ σ a ≠ 0) eta fun a _ => (V.inv φ a).mono fun _ _ h => h.1))
    fun _ => bindT (liftT (V.inv φ _)) fun _ => pureT _) ?_
  rintro h1 m _ _ ⟨eta, m1, ⟨l1, d1⟩, chi, m2, d2, chip, m3, d3, etap, m4, d4, z, m5, d5, zeta, _, ⟨a1, rfl⟩,
    x, m6, d6, xi, _, ⟨a2, rfl⟩, iv, _, ⟨a3, rfl⟩, _, _, ⟨a4, rfl⟩, rfl, rfl⟩
  refine ⟨eta ++ [chi, chip, etap, z, x], by simp [l1],
    d1.append (d2.append (d3.append (d4.append (d5.append d6)))), ?_⟩
  intro c
  have lo : ∀ i < 9, vals φ σ eta i = c i := fun i hi => by
    change _ = vals φ σ _ i; rw [V.vals_append, l1, if_pos hi]
  have hi : ∀ i, c (9 + i) = vals φ σ [chi, chip, etap, z, x] i := fun i => by
    change vals φ σ _ _ = _; rw [V.vals_append, l1, if_neg (by omega), Nat.add_sub_cancel_left]
  refine ⟨⟨fun i h => ?_, fun h => a4.1 ?_⟩, ⟨l1, lo⟩, (hi 0).symm, (hi 1).symm, (hi 2).symm,
    by rw [hi 3]; exact a1, by rw [hi 4]; exact a2⟩
  · rw [← lo i h, V.vals_getElem φ (l1 ▸ h)]
    exact (V.forall₂_at a3).2 i (l1 ▸ h) ((V.forall₂_at a3).1 ▸ l1 ▸ h)
  · rw [V.val_add, V.val_one φ h1, show val φ σ chi = c 9 from (hi 0).symm, h]
    linear_combination V.two φ X

def valB2 (σ : ℕ → K) (b : Top.B2 R) : Inner.B2 E :=
  ⟨pv φ σ (ofList b.pt), val φ σ b.lt, val φ σ b.ll, val φ σ b.nl, val φ σ b.rt, val φ σ b.rk⟩

theorem t_r1 (ch : Chal R) : SpecT X σ (r1 X.O (shapeOf M kw0 kw1) ch) fun m b m' =>
    b.pt.length = M.lr + 1 ∧ ∀ u : E, Lists φ σ ch.xi (M.lr + 1) (fun k => u ^ 2 ^ k) →
      Runs X (M.r1 (vals φ σ ch.eta 0) u) (r1Steps X φ M) m (valB2 φ σ b) m' := by
  refine monoT (bindT (rounds_exact φ _ _ (fun c => ok_poly H 4 (by omega) c) _ []) fun o =>
    bindT (t_readEs H 5) fun v => bindT (liftT (alg_r1End φ ch o.1 o.2 (ofList v))) fun _ => pureT _) ?_
  rintro - m _ _ ⟨o, m1, ⟨a1, a2⟩, v, m2, ⟨l1, d1⟩, _, _, ⟨a3, rfl⟩, rfl, rfl⟩
  refine ⟨V.length_toList _ _, fun u hu => ?_⟩
  rw [val_nil] at a1
  refine Runs.bind a1 (d1.runs l1 (chk (a3 u hu) (runs_ret ?_)))
  simp only [valB2]; erw [a2]; rfl

theorem t_r2 (hM : M.Ok) (x : Pt R) (lt : Lc R) :
    SpecT X σ (r2 X.O (shapeOf M kw0 kw1) x lt) fun m o m' => ∃ g,
      Runs X (M.r2 (pv φ σ x) (val φ σ lt)) (r2Steps X φ M) m g m' ∧ g.1 = pv φ σ o.1 ∧
        g.2.1 = val φ σ o.2.1 ∧ Leaves φ σ ⟨toList (M.lmc + 5) o.2.2.1, toList M.lc o.1, o.2.2.2⟩ g.2.2 1
          (M.lmc + 5) M.lc := by
  have h3 := hM.sizes.2.2.2.2.1
  refine monoT (bindT (t_readE H) fun lm => bindT (bindT ((forced (φ := φ) H).denseWith E [4]
      (fun ws => first (elems X φ ws)) (M.lmc + 1) 0 5 _ (by omega) (by omega)) fun l =>
      bindT (t_chal H) fun lam => pureT _) fun l => bindT (liftT (alg_r2Start φ x lt lm l.1.1 l.2)) fun c =>
    bindT (rounds_exact φ _ _ (fun c => ok_plain H [] c) _ c) fun o => bindT (t_readEs H 2) fun v =>
    bindT (liftT (alg_r2End φ x _ _ _ _ _)) fun _ => pureT _) ?_
  rintro - m _ _ ⟨lm, m1, d1, _, _, ⟨l, m2, a1, lam, m3, d2, rfl, rfl⟩, c, _, ⟨a2, rfl⟩, o, m4, ⟨a3, -⟩,
    v, m5, ⟨l1, d3⟩, _, _, ⟨a4, rfl⟩, rfl, rfl⟩
  obtain ⟨s, ⟨s1, s2⟩, a5⟩ := a1 (val φ σ lm, fun k => if k < M.lmc then pv φ σ x k else pv φ σ x M.lr)
    ⟨rfl, fun k _ => (apply_ite (val φ σ) _ _ _).symm⟩
  obtain ⟨e, e1, e2⟩ := draws_one φ d2
  rw [e2] at a5
  rw [a2, ← s1] at a3
  refine ⟨_, d1.runs rfl (Runs.bind a5 (.more e1 (Runs.bind a3 (d3.runs l1 (chk ?_ (runs_ret rfl)))))),
    rfl, rfl, rfl, ⟨V.length_toList _ _, fun k hk => (V.vals_toList φ _ hk).trans ?_⟩,
    ⟨V.length_toList _ _, fun k hk => V.vals_toList φ _ hk⟩, rfl⟩
  · rw [s2 M.lmc (by omega)]; exact a4
  · change val φ σ (if k < M.lmc then l.2 k else l.2 (k + 1)) = if k < M.lmc then s.2 k else s.2 (k + 1)
    split_ifs
    exacts [(s2 k (by omega)).symm, (s2 (k + 1) (by omega)).symm]

theorem t_r45 (hM : M.Ok) (b : Top.B2 R) (g : GClaims R) (c : Cells R) :
    SpecT X σ (r45 X.O (shapeOf M kw0 kw1) b g c) fun m o m' => ∀ (lo : Inner.LinkOut E) (c' : CellOut E),
      (∀ k < M.n + 2, lo.gPt k = vals φ σ g.g.1 k) → lo.half = vals φ σ g.g.1 (M.n + 2) →
      (∀ k < M.n, lo.gkPt k = vals φ σ g.gk.1 k) → lo.half = vals φ σ g.gk.1 M.n →
      lo.gVal = val φ σ g.g.2 → lo.gkVal = val φ σ g.gk.2 → c'.v = val φ σ c.v →
      c'.xp M.lc = pv φ σ c.xp M.lc → c'.lp = pv φ σ c.lp → c'.d = vec 64 (pv φ σ (ofList c.d)) →
      ∃ x, Shows φ σ M o.1 x ∧ Runs X (M.r45 (valB2 φ σ b) lo c') (r45Steps X φ M) m
        (x, pv φ σ o.2.1, val φ σ o.2.2.1, ⟨2, skip M.lc c'.xp, pv φ σ o.2.1, val φ σ o.2.2.2⟩) m' := by
  refine monoT (bindT (t_chals H 6) fun pb => bindT (liftT (alg_limbClaim φ c pb)) fun limb =>
    bindT (t_chals H _) fun pk => bindT (t_chal H) fun lam => bindT (liftT (alg_basesStart φ _ _ _ _ _ lam))
    fun s => bindT (rounds_exact φ _ _ (fun c => ok_plain H [] c) _ s.1) fun o => bindT (t_readEs H 2)
    fun v => bindT (liftT (alg_basesEnd φ hM _ _ _ _ _ _ _ _ _)) fun _ => pureT _) ?_
  rintro - m _ _ ⟨pb, m1, ⟨l1, d1⟩, limb, _, ⟨a1, rfl⟩, pk, m2, ⟨l2, d2⟩, lam, m3, d3, s, _, ⟨a2, rfl⟩,
    o, m4, ⟨a3, -⟩, v, m5, ⟨l3, d4⟩, _, _, ⟨a4, rfl⟩, rfl, rfl⟩ lo c' g1 g2 g3 g4 g5 g6 c1 c2 c3 c4
  change pk.length = M.lck + 1 at l2
  have hl : (pb ++ (pk ++ [lam])).length = 6 + (M.lck + 1) + 1 := by simp [l1, l2]; omega
  have hp := point_vec (φ := φ) (σ := σ) hl
  obtain ⟨P, hP⟩ : ∃ P, pv φ σ (ofList (pb ++ (pk ++ [lam]))) = P := ⟨_, rfl⟩
  have p1 : ∀ k < 6, vals φ σ pb k = P k := fun k hk => by
    rw [← hP]; change _ = vals φ σ _ k; rw [V.vals_append, l1, if_pos hk]
  have p2 : ∀ k, drop 6 P k = vals φ σ (pk ++ [lam]) k := fun k => by
    rw [← hP]; change vals φ σ _ (6 + k) = _
    rw [V.vals_append, l1, if_neg (by omega), Nat.add_sub_cancel_left]
  have p3 : ∀ k ≤ M.lck, drop 6 P k = pv φ σ (ofList pk) k := fun k hk => by
    rw [p2, V.vals_append, l2, if_pos (by omega)]; rfl
  have p4 : drop 6 P (M.lck + 1) = val φ σ lam := by
    rw [p2, V.vals_append, l2, if_neg (by omega), Nat.sub_self]; rfl
  refine ⟨_, a1 l1 P p1, (d1.append (d2.append d3)).runs hl ?_⟩
  simp only [hp.trans hP, p4, c1, c3, c4, g5, g6]
  rw [a2] at a3
  refine Runs.bind a3 (d4.runs l3 (chk ?_ (runs_ret rfl)))
  simp only [hp.trans hP, p4]
  rw [c2, V.eqPt_congr g1 fun _ _ => rfl, V.eqPt_congr g3 fun _ _ => rfl,
    V.eqPt_congr (fun k hk => p3 k hk.le) fun _ _ => rfl, p3 _ le_rfl]
  have a5 := a4
  simp only [show pv φ σ (ofList g.g.1) (M.n + 2) = lo.half from g2.symm,
    show pv φ σ (ofList g.gk.1) M.n = lo.half from g4.symm] at a5
  exact a5

theorem t_r6 (hM : M.Ok) (hT : TableOk X φ σ M kw0 kw1) (eta : List (Lc R)) (px : Pt R) (uv : Lc R) :
    SpecT X σ (r6 X.O (shapeOf M kw0 kw1) eta px uv) fun m o m' => ∀ η : ℕ → E,
      Lists φ σ eta 9 η → (∀ t < 9, η t ≠ 0) → ∃ x,
      Runs X (M.r6 η (pv φ σ px) (val φ σ uv)) (r6Steps X φ M) m x m' ∧ Shows φ σ M o.1 x.1 ∧
        Shows φ σ M o.2 x.2 := by
  have h3 := hM.sizes.2.2.2.1
  have hc := hb_cut M
  refine monoT (bindT (scopeT_spec ((forced (φ := φ) H).tree4 M.lm (M.cut + 1) (M.cut + 4) _ h3 (by omega)
    (by omega))) fun o => bindT (liftT (hT eta o)) fun _ => bindT (t_readEs H 3) fun v =>
    bindT (t_chal H) fun mu => bindT (liftT (alg_split φ _ _ _)) fun _ =>
    liftT (spec_scope (alg_fixed φ o (ofList v) mu))) ?_
  rintro h1 m x _ ⟨o, m1, a1, _, _, ⟨a2, rfl⟩, v, m2, ⟨l1, d1⟩, mu, m3, d2, _, _, ⟨a3, rfl⟩, a4, rfl⟩ η e1 e2
  obtain ⟨s, a5, hb⟩ := a1 (val φ σ uv + 1, pv φ σ px)
    ⟨by rw [V.val_add, V.val_one φ h1], fun _ _ => rfl⟩
  obtain ⟨-, b2, -, b4, b5, b6, b7, b8⟩ := id hb
  refine ⟨_, Runs.bind a5 (chk (a2 η s e1 e2 b5 b6 b7 b8) (d1.runs l1 (d2.runs rfl (chk ?_ (runs_ret rfl))))),
    a4 s hb⟩
  have w : ∀ k ≤ M.cut, drop 3 s.word k = pv φ σ (frm 3 o.word) k := fun k hk => b2 _ (by omega)
  have w' : ∀ a, ∏ j ∈ Ico a M.cut, (1 + drop 3 s.word j) = ∏ j ∈ Ico a M.cut, (1 + pv φ σ (frm 3 o.word) j) :=
    fun a => prod_congr rfl fun j hj => by rw [w j (mem_Ico.1 hj).2.le]
  rw [w', w', w M.hb (by omega), b4, ← a3]
  simp only [V.eqv_congr (fun k (hk : k < M.cut) => w k hk.le)]

theorem t_r7 (h1 : RankStartOk X φ σ M kw0 kw1) (h2 : RankEndOk X φ σ M) (chi chip : Lc R)
    (bits sb : List (Lc R)) : SpecT X σ (r7 X.O (shapeOf M kw0 kw1) chi chip bits sb) fun m o m' =>
      Bits φ σ M bits sb → val φ σ chi ≠ 1 → ∀ η' : E,
      let ww : ℕ → E := fun w => if w < 5 then η' ^ w else 0
      let e₁ : ℕ → E := fun k => if k < M.n then pv φ σ o.1 k else 0
      let e₂ : ℕ → E := fun k => if k < 2 then 0 else if k < M.n + 2 then pv φ σ o.1 (k - 2)
        else Iop.bitsOf (M.we >>> (M.n + 2)) (k - (M.n + 2))
      Runs X (M.r7 (val φ σ chi) (val φ σ chip) η') (r7Steps X φ M) m
        (M.onC3 (M.region 2 e₁ ww) M.k64 (η' ^ 5) e₁ (pv φ σ o.2 0),
          M.onC3 (M.region 0 e₂ ww) M.k64 (η' ^ 5) e₂ (pv φ σ o.2 1)) m' := by
  refine monoT (bindT (liftT (h1 chi bits sb)) fun step =>
    bindT (rounds_exact φ _ _ (fun c => ok_poly H 2 (by omega) c) _ []) fun o => bindT (t_readEs H 2)
    fun v => bindT (liftT (h2 chi chip o.1 step bits sb o.2 (ofList v))) fun _ => pureT _) ?_
  rintro - m _ _ ⟨step, _, ⟨a1, rfl⟩, o, m1, ⟨a2, -⟩, v, m2, ⟨l1, d1⟩, _, _, ⟨a3, rfl⟩, rfl, rfl⟩ hb hc η'
    ww e₁ e₂
  obtain ⟨b1, b2, b3, b4, b5⟩ := a1 hb
  rw [val_nil] at a2
  exact chk ⟨b3, b4⟩ (Runs.bind a2 (d1.runs l1 (chk (a3 _ hb b1 b2 b5 hc b3) (runs_ret rfl))))

end Aggregate.Iop.Fidelity.Rows

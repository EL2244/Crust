import NistP.Cert.Inv.NeonLong
import NistP.Word.NormSound
import NistP.Word.Table
/-! # A pass of the inversion in NEON lanes -/
namespace NistP.Cert.Inv.Neon
open Isa NistP.Arith NistP.Inversion NistP.Word Isa.Word

/-- What is checked of a shape by evaluation. -/
structure Shape.Ok (p : Shape) : Prop where
  n : 4 ≤ p.n
  some : 0 < p.passes
  few : p.passes ≤ 24
  odd : p.m % 2 = 1
  lt : p.m < 2 ^ p.bits
  bits : p.bits = 384 ∨ p.bits = 521
  big : 2 ^ (60 * (p.last - 1) + 5) ≤ p.m
  fg : rowsOk p p.fg = true
  de : rowsOk p p.de = true
  zero : signedAll p.rowsZero.out = true
  none : ∀ j ∈ [3, 4, 8, 9], p.fg.outs.getD (2 * p.n + j) (.c 1) = .c 0
  enter : signedAll p.enters.out = true
  four : allRanged p.enters.out.words [(p.n, 1), (0, -4)] = true
  lastIn : signedAll p.lastIn = true
  lastAll : allRanged p.lastIn.words ((List.range (5 + 2 * p.n)).map (·, 1)) = true
  lastZero : signedAll p.lastZero.out = true
  lastTop : allRanged p.lasts.out.words [(p.last - 1, 1), (p.last, 1), (p.last + 1, 1), (p.last + 2, 1)] = true
  lastLow : noneRanged p.lasts.out.words ((List.range (p.last - 1)).map (·, 1)) = true
  fold : noneRanged p.folds.inp.words ((List.range (p.last - 1)).map (·, 1)) = true
  plus : noneRanged p.pluses.inp.words ((List.range (p.full - 1)).map (·, 1)) = true
  wf : wfTable 0 (table p) = true
  main : (main p).wf = true
  full : p.full < vbase
  last : p.last < vbase
  limbs : Inv.num 30 (fun i => (p.m / 2 ^ (30 * i) % 2 ^ 30 : Nat)) 0 p.n = p.m

instance (p : Shape) : Decidable p.Ok :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, q, r, s, t, u, v, w, x, y, z⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, q, r, s, t, u, v, w, x, y, z⟩,
     fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, q, r, s, t, u, v, w, x, y, z⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, q, r, s, t, u, v, w, x, y, z⟩⟩

/-- The state after `i` passes. -/
def Invariant (p : Shape) (X : Int) (i : Nat) (v : Nat → W) : Prop :=
  ∃ f g d e P, let s := run periodThree (start p.m X) (60 * i)
    Lag p.m X 60 (1 + i * p.m) s.f s.g f g d e P ∧ |f| ≤ p.m ∧ |g| ≤ p.m ∧ Low v s ∧ Rows v 3 P ∧
      Limbs v 11 p.n f ∧ Limbs v (11 + p.n) p.n g ∧ Limbs v (11 + 2 * p.n) p.n d ∧ Limbs v (11 + 3 * p.n) p.n e

theorem two_getD (σ : Nat → W) (a k b l j : Nat) (h : j < k + l) :
    ((nodes a k ++ nodes b l).map (·.eval σ)).getD j 0 = if j < k then σ (a + j) else σ (b + (j - k)) := by
  simp only [nodes, List.map_append, List.map_map, List.getD_eq_getElem?_getD]
  split
  · rw [List.getElem?_append_left (by simpa)]; simp [*, Atom.eval]
  · rw [List.getElem?_append_right (by simp; omega)]; simp [show j - k < l by omega, Atom.eval]

theorem nodes_getD (σ : Nat → W) (a k j : Nat) (h : j < k) : ((nodes a k).map (·.eval σ)).getD j 0 = σ (a + j) := by
  simpa [h, nodes] using two_getD σ a k 0 0 j h

theorem three_getD (σ : Nat → W) (a k b l c m j : Nat) (h : j < k + l + m) : ((nodes a k ++ nodes b l ++ nodes c m).map (·.eval σ)).getD j 0 =
    if j < k then σ (a + j) else if j < k + l then σ (b + (j - k)) else σ (c + (j - k - l)) := by
  by_cases e : j < k + l
  · rw [List.map_append, List.getD_append _ _ _ _ (by simpa [nodes] using e), two_getD _ _ _ _ _ _ e, if_pos e]
  · rw [List.map_append, List.getD_append_right _ _ _ _ (by simpa [nodes] using e), nodes_getD _ _ _ _ (by simp [nodes]; omega), if_neg (by omega), if_neg e]
    exact congrArg σ (by simp [nodes]; omega)

theorem Rows.move {v v' : Nat → W} {s s' P} (h : Rows v s P) (e : ∀ i, i < 8 → v' (s' + i) = v (s + i)) : Rows v' s' P := by
  have e0 := e 0 (by omega)
  simp only [Rows, Nat.add_zero] at *
  rw [e0, e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega), e 5 (by omega), e 6 (by omega), e 7 (by omega)]; exact h

variable {p : Shape} {C : Calls}

/-- The long parts meet their specifications. -/
structure Shape.Long (p : Shape) (C : Calls) : Prop where
  fg : (p.rows p.fg).Holds C
  de : (p.rows p.de).Holds C
  zero : p.rowsZero.Holds C
  enter : p.enters.Holds C
  last : p.lasts.Holds C
  lastZero : p.lastZero.Holds C
  fold : p.folds.Holds C
  plus : p.pluses.Holds C

theorem Shape.Long.of (h : ∀ t ∈ p.parts, t.Holds C) : p.Long C := by
  simp only [Shape.parts, List.forall_mem_cons] at h
  obtain ⟨a, b, c, d, e, f, g, i, -⟩ := h
  exact ⟨a, b, c, d, e, f, g, i⟩

theorem fixed (I : Implements C (table p)) : Fixed C := fun i f h x => by
  refine (I i f ?_ x).1
  have : i < 16 := by by_contra c; rw [List.getElem?_eq_none (by simpa using c)] at h; cases h
  interval_cases i <;> cases h <;> rfl

theorem pass_spec (ok : p.Ok) (I : Implements C (table p)) (H : p.Long C) {X : Int} (x0 : 0 ≤ X) (x1 : X < p.m)
    {i : Nat} (hi : i < p.passes) {w : List W} (h : Invariant p X i (w.getD · 0)) : Invariant p X (i + 1) ((C.fn 18 w).getD · 0) := by
  obtain ⟨hn, hp, hm, o1, o2, o3, wf⟩ := And.intro ok.n (And.intro ok.few (And.intro ok.odd (And.intro ok.fg (And.intro ok.de (And.intro ok.zero ok.wf)))))
  have z1 := ok.none 3 (by simp); have z2 := ok.none 4 (by simp); have z3 := ok.none 8 (by simp); have z4 := ok.none 9 (by simp)
  obtain ⟨f, g, d, e, P, lag, sf, sg, low, rows, lf, lg, ld, le⟩ := h
  have mo : (p.m : Int) % 2 = 1 := by omega
  have m0 : (0 : Int) < p.m := by omega
  rw [(I 18 _ rfl w).1]
  have sat := (pass p.n).nodes_sat C w (wfTable_get _ _ wf 18 _ rfl).1
  have inp : ∀ j, j < 11 + 4 * p.n → (pass p.n).nodes C.fn w j = w.getD j 0 := (pass p.n).nodes_in C w
  simp only [Fn.eval]
  generalize (pass p.n).nodes C.fn w = σ at sat inp
  obtain ⟨s1, s2, s3, -⟩ := sat
  simp only [Stmt.Sat, Stmt.width, pass, (I 16 _ rfl _).1, (I 17 _ rfl _).1] at s1 s2 s3
  have bi : 1 + (i : Int) * p.m ≤ 32 * p.m := by have : (i : Int) ≤ 24 := by omega
                                                 nlinarith
  have arg : ∀ b j, j < 8 + 2 * p.n → b + 2 * p.n ≤ 11 + 4 * p.n → ((nodes 3 8 ++ nodes b (2 * p.n)).map (·.eval σ)).getD j 0 =
      if j < 8 then w.getD (3 + j) 0 else w.getD (b + (j - 8)) 0 := fun b j h1 h2 => by
    rw [two_getD _ _ _ _ _ _ h1]; split <;> exact inp _ (by omega)
  have len : ∀ b, ((nodes 3 8 ++ nodes b (2 * p.n)).map (·.eval σ)).length = 8 + 2 * p.n := fun b => by simp [nodes]
  have R : ∀ b, b + 2 * p.n ≤ 11 + 4 * p.n → Rows (((nodes 3 8 ++ nodes b (2 * p.n)).map (·.eval σ)).getD · 0) 0 P := fun b hb =>
    rows.move fun j hj => by rw [arg _ _ (by omega) hb, if_pos (by omega), Nat.zero_add]
  have L : ∀ b c t a, b + 2 * p.n ≤ 11 + 4 * p.n → t ≤ p.n → c = b + t → Limbs (w.getD · 0) c p.n a →
      Limbs (((nodes 3 8 ++ nodes b (2 * p.n)).map (·.eval σ)).getD · 0) (8 + t) p.n a := fun b c t a hb ht hc h =>
    h.move fun j hj => by rw [arg _ _ (by omega) hb, if_neg (by omega)]; exact congrArg (w.getD · 0) (by omega)
  obtain ⟨⟨F, lF, eF, mF, bF⟩, ⟨G, lG, eG, mG, bG⟩⟩ := rows_spec H.fg o1 (len 11) (R _ (by omega)) lag.rows
    (L 11 _ 0 _ (by omega) (by omega) rfl lf) (L 11 _ p.n _ (by omega) (by omega) rfl lg) (by omega) (by omega)
  obtain ⟨⟨D, lD, eD, -, bD⟩, ⟨E, lE, eE, -, bE⟩⟩ := rows_spec H.de o2 (len (11 + 2 * p.n)) (R _ (by omega)) lag.rows
    (L _ _ 0 _ (by omega) (by omega) rfl ld) (L _ _ p.n _ (by omega) (by omega) (by omega) le) (lag.size_d.trans bi) (lag.size_e.trans bi)
  obtain ⟨-, -, -, k⟩ := H.zero _ ((len (11 + 2 * p.n)).trans rfl)
    (rows_within (R _ (by omega)) lag.rows (L _ _ 0 _ (by omega) (by omega) rfl ld) (L _ _ p.n _ (by omega) (by omega) (by omega) le)
      (lag.size_d.trans bi) (lag.size_e.trans bi)) (by simp [Shape.rowsZero, Shape.rowsIn, side])
  rw [map_signed o3] at k
  have k1 := k.2 0; have k2 := k.2 1; have k3 := k.2 2; have k4 := k.2 3
  simp only [Shape.rowsZero, side, List.map_cons, List.map_nil, valWith, Slp.eval, Slp.runLines, Expr.eval, List.replicate, List.cons_append,
    List.nil_append, List.getD_cons_zero, List.getD_cons_succ, Int.cast_id, Nat.cast_pow, Nat.cast_ofNat] at k1 k2 k3 k4
  have zero : ∀ j, p.fg.outs.getD j (.c 1) = .c 0 → ∀ x, sAt (p.fg.eval C x) j = 0 := fun j h x => by
    simp only [sAt, Fn.eval, List.getD_eq_getElem?_getD, List.getElem?_map] at h ⊢
    cases e : p.fg.outs[j]? <;> simp_all [Atom.eval]
  rw [zero _ z1, zero _ z2] at eF
  rw [show 2 * p.n + 5 + 3 = 2 * p.n + 8 from rfl, show 2 * p.n + 5 + 4 = 2 * p.n + 9 from rfl, zero _ z3, zero _ z4] at eG
  change ∀ j, j < _ → _ = (p.fg.eval C _).getD j 0 at s1
  change ∀ j, j < _ → _ = (p.de.eval C _).getD j 0 at s2
  generalize p.fg.eval C _ = A at *
  generalize p.de.eval C _ = B at *
  generalize hs : run periodThree (start p.m X) (60 * i) = s at *
  have so : s.f % 2 = 1 := hs ▸ run_odd _ _ mo _
  have sz := hs ▸ run_abs_le periodThree (start p.m X) mo (B := p.m) (by simp [start]) (by simp only [start, abs_le]; omega) (60 * i)
  have sy : |s.y| < 2 ^ 39 := by have := hs ▸ run_y_abs_le periodThree (start p.m X) (60 * i); simp only [start] at this; push_cast at this; simp at this; omega
  have b1 := bF 1 (by omega) (by omega); have b2 := bF 2 (by omega) (by omega); have b3 := bG 1 (by omega) (by omega); have b4 := bG 2 (by omega) (by omega)
  obtain rfl : F = s.f := (eq_of_quotient lag.row_f (l := sAt A (2 * p.n + 1) + 2 ^ 30 * sAt A (2 * p.n + 2)) (by linear_combination eF) (by omega) (by omega)).1
  obtain rfl : G = s.g := (eq_of_quotient lag.row_g (l := sAt A (2 * p.n + 5 + 1) + 2 ^ 30 * sAt A (2 * p.n + 5 + 2)) (by linear_combination eG) (by omega) (by omega)).1
  obtain ⟨-, f1, f2⟩ := lF.second hn
  obtain ⟨-, g1, g2⟩ := lG.second hn
  have t1 : ∀ {a : Int}, (word (a / 2 ^ 30 % 2 ^ 30)).toInt = a / 2 ^ 30 % 2 ^ 30 := word_toInt (by omega) (by omega)
  have sh := short_spec (fixed I) so sy low.2.1 (hf := A.getD (2 * p.n) 0) (hg := A.getD (2 * p.n + 5) 0)
    (mF.congr (by rw [sAt, f1, t1]; omega)) (mG.congr (by rw [sAt, g1, t1]; omega))
  have ea : (nodes 0 3 ++ [2 * p.n, 2 * p.n + 5, 1, p.n + 1, 2, p.n + 2].map fun j => Atom.n (11 + 4 * p.n + j)).map (·.eval σ) =
      [word (s.f % 2 ^ 30), w.getD 1 0, word (-s.y), A.getD (2 * p.n) 0, A.getD (2 * p.n + 5) 0, word (s.f / 2 ^ 30 % 2 ^ 30),
        word (s.g / 2 ^ 30 % 2 ^ 30), word (s.f / 2 ^ 60 % 2 ^ 30), word (s.g / 2 ^ 60 % 2 ^ 30)] := by
    simp only [nodes, List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil, List.nil_append, List.cons_append, Atom.eval]
    rw [inp _ (by omega), inp _ (by omega), inp _ (by omega), s1 _ (by omega), s1 _ (by omega), s1 _ (by omega), s1 _ (by omega), s1 _ (by omega),
      s1 _ (by omega), ← f1, ← f2, ← g1, ← g2, ← low.1, ← low.2.2]
  rw [ea] at s3
  generalize C.fn 15 _ = S at sh s3
  have out : ∀ j, j < 11 + 4 * p.n → ((pass p.n).outs.map (·.eval σ)).getD j 0 =
      if j < 11 then S.getD j 0 else if j < 11 + 2 * p.n then A.getD (j - 11) 0 else B.getD (j - 11 - 2 * p.n) 0 := fun j hj => by
    rw [show (pass p.n).outs = nodes (31 + 8 * p.n) 11 ++ nodes (11 + 4 * p.n) (2 * p.n) ++ nodes (21 + 6 * p.n) (2 * p.n) from rfl,
      three_getD σ _ _ _ _ _ _ j (by omega)]
    split_ifs
    · exact (congrArg σ (by omega)).trans (s3 j ‹_›)
    · exact s1 _ (by omega)
    · exact (congrArg σ (by omega)).trans (s2 _ (by omega))
  have c1 := bD 1 (by omega) (by omega); have c2 := bD 2 (by omega) (by omega); have c3 := bD 3 (by omega) (by omega); have c4 := bD 4 (by omega) (by omega)
  have c5 := bE 1 (by omega) (by omega); have c6 := bE 2 (by omega) (by omega); have c7 := bE 3 (by omega) (by omega); have c8 := bE 4 (by omega) (by omega)
  rw [show 2 * p.n + 5 + 1 = 2 * p.n + 6 from rfl] at c5 eE
  rw [show 2 * p.n + 5 + 2 = 2 * p.n + 7 from rfl] at c6 eE
  obtain ⟨m1, m2⟩ := mat_spec periodThree s so 60
  refine ⟨s.f, s.g, D, E, mat periodThree s 60, ?_⟩
  rw [show 60 * (i + 1) = 60 * i + 60 from rfl, run_add, hs, show periodThree.drop (60 * i) = periodThree by
    rw [show 60 * i = 3 * (20 * i) by omega]; exact periodThree_drop _]
  refine ⟨?_, sz.1, sz.2, ?_, sh.2.move fun j hj => ?_, lF.move fun j hj => ?_, lG.move fun j hj => ?_, lD.move fun j hj => ?_, lE.move fun j hj => ?_⟩
  · rw [show (1 : Int) + (i + 1 : Nat) * p.m = 1 + i * p.m + p.m by push_cast; ring]
    exact lag.pass mo m0.le (t := sAt B (2 * p.n + 3) + 2 ^ 30 * sAt B (2 * p.n + 4)) (t' := sAt B (2 * p.n + 5 + 3) + 2 ^ 30 * sAt B (2 * p.n + 5 + 4))
      (by rw [abs_le]; omega) (by rw [abs_le]; omega)
      (by rw [show sAt B (2 * p.n + 1) = 0 by omega, show sAt B (2 * p.n + 2) = 0 by omega] at eD; linear_combination eD)
      (by rw [show sAt B (2 * p.n + 6) = 0 by omega, show sAt B (2 * p.n + 7) = 0 by omega] at eE; linear_combination eE) m1 m2 (mat_rowsLe _ _ _)
      fun hx => by rw [mat_of_g_zero _ _ (by rw [← hs]; exact (run_of_g_zero periodThree (start p.m X) (Nat.zero_le _) hx).1)]
  · simpa only [Low, out 0 (by omega), out 1 (by omega), out 2 (by omega), Nat.reduceLT, reduceIte] using sh.1
  all_goals
    rw [out _ (by omega)]
    split_ifs <;> first | omega | exact congrArg (A.getD · 0) (by omega) | exact congrArg (B.getD · 0) (by omega) | exact congrArg (S.getD · 0) (by omega)

end NistP.Cert.Inv.Neon

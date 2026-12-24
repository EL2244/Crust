import Model.PE.CoreA
set_option linter.unusedSectionVars false
namespace E2E.PE
open Lean.Grind MM MM.Pg Fields Classical
attribute [local irreducible] keygen keygenShape Par.rounds Par.log Par.nsm Par.nP Par.nq Par.M2

variable {R : Par} [Plain R] {c0 : List Common}
theorem dimP : XP.dim = 12 := Setting.dimP
theorem dimQ : XQ.dim = 32 := Setting.dimQ
theorem el_in (e k : Nat) : InP R (R.layout.el e k) ∧ ¬ LowP R (R.layout.el e k) := by
  simp only [Par.layout, InP, LowP, Par.c1]; omega
theorem blk_cases' {t k : Nat} (hk : k < 12) :
    (t ≤ 2 * 972 + 2 * R.M2 + 3 ∧ (chkOf R c0).blk t k = .inl (R.nsm + 12 * t + k)) ∨
    (2 * 972 + 2 * R.M2 + 3 < t ∧ (chkOf R c0).blk t k = .inr (R.nP + k)) := by
  unfold Chk.blk
  by_cases e : t ≤ 2 * 972 + 2 * R.M2 + 3
  · refine .inl ⟨e, (if_pos e).trans (congrArg Sum.inl ?_)⟩
    show R.nsm + 12 * min t _ + k % 12 = R.nsm + 12 * t + k
    omega
  · exact .inr ⟨by omega, if_neg e⟩
theorem own_iff (v : Val) : (chkOf R c0).Own v ↔ InP R v ∧ ¬ LowP R v := by
  have hN : (chkOf R c0).N = 2 * 972 + 2 * R.M2 + 3 + 2 := rfl
  have hd : (chkOf R c0).L.X.dim = 12 := dimP
  constructor
  · rintro ⟨t, k, _, h2, h3, rfl⟩
    rcases blk_cases' (R := R) (c0 := c0) (t := t) (hd ▸ h3 : k < 12) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b] <;>
      simp only [InP, LowP, Par.c1] <;> omega
  · intro ⟨a, b⟩
    cases v with
    | inl n =>
      simp only [InP, LowP, Par.c1] at a b
      refine ⟨(n - R.nsm) / 12, (n - R.nsm) % 12, Nat.zero_le _, by omega, by omega, ?_⟩
      rcases blk_cases' (R := R) (c0 := c0) (t := (n - R.nsm) / 12) (show (n - R.nsm) % 12 < 12 by omega) with ⟨x, y⟩ | ⟨x, y⟩
      · rw [y]; congr 1; omega
      · omega
    | inr n =>
      simp only [InP, LowP] at a b
      refine ⟨2 * 972 + 2 * R.M2 + 4, n - R.nP, Nat.zero_le _, by omega, by omega, ?_⟩
      rcases blk_cases' (R := R) (c0 := c0) (t := 2 * 972 + 2 * R.M2 + 4) (show n - R.nP < 12 by omega) with ⟨x, y⟩ | ⟨x, y⟩
      · omega
      · rw [y]; congr 1; omega
theorem layout_ok (h : R.Ok) : R.layout.Ok := by
  obtain ⟨a, b, -, -, -, c⟩ := size_facts h
  exact ⟨(by decide : 0 < 972), b, zetaL_pow_inj, fun x y hx hy => nat_inj
    (by have : x ≤ 2 * R.M2 := hx; unfold P; omega) (by have : y ≤ 2 * R.M2 := hy; unfold P; omega)⟩
theorem chk_ok (h : R.Ok) {t : RunSt} (s : Struct R t c0) : (chkOf R c0).Ok := by
  have g := prg h s
  have hd : (chkOf R c0).L.X.dim = 12 := dimP
  have hN : (chkOf R c0).N = 2 * 972 + 2 * R.M2 + 3 + 2 := rfl
  have eb : (chkOf R c0).L.eblind = 2 * 972 + 2 * R.M2 + 3 := rfl
  refine ⟨layout_ok h, ?_, ?_, ?_, ?_, fun _ _ n hn o => ((own_iff n).1 o).2 (g.log_low hn), ?_⟩
  · show R.layout.Takes (R.log (c0.take R.k))
    rw [log_take]; exact toLog_takes _ _ rfl rfl g.M_le
  · intro t t' k k' ht ht' hk hk' e
    rcases blk_cases' (R := R) (c0 := c0) (t := t) (hd ▸ hk : k < 12) with ⟨a, b⟩ | ⟨a, b⟩ <;>
      rcases blk_cases' (R := R) (c0 := c0) (t := t') (hd ▸ hk' : k' < 12) with ⟨a', b'⟩ | ⟨a', b'⟩ <;> rw [b, b'] at e
    · have := Sum.inl.inj e; omega
    · cases e
    · cases e
    · have := Sum.inr.inj e; omega
  · rintro t ht ⟨u, k, h1, _, hk, e⟩
    have ht : t < R.c1 - 12 := ht
    rcases blk_cases' (R := R) (c0 := c0) (t := u) (hd ▸ hk : k < 12) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b] at e
    · have : R.nsm + 12 * u + k = t := Sum.inl.inj e
      unfold Par.c1 at ht; omega
    · cases e
  · rintro t ht ⟨u, k, h1, _, hk, e⟩
    have ht : t < R.nP := ht
    rcases blk_cases' (R := R) (c0 := c0) (t := u) (hd ▸ hk : k < 12) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b] at e
    · cases e
    · have : R.nP + k = t := Sum.inr.inj e
      omega
  · have := (s.tests (R.k + 4) (by omega)).1.2.2.2.2.2.1 (by rw [List.length_take, s.len]; omega)
    exact this.2

theorem agree_in (g : Prg R c0) {s s' : Val → FP} (e : ∀ v, InP R v → s v = s' v) :
    Layout.Agree R.layout (R.log (c0.take R.k)) s s' ∧ ∀ n, R.layout.elt n s = R.layout.elt n s' :=
  have el : ∀ n, R.layout.elt n s = R.layout.elt n s' := fun n => XP.ofCoords_congr fun k _ => e _ (el_in n k).1
  ⟨⟨fun _ _ n hn => e n (g.log_low hn).in, fun n _ => el n⟩, el⟩
theorem cw_in {s s' : Val → FP} (e : ∀ v, InP R v → s v = s' v) : (chkOf R c0).cw s = (chkOf R c0).cw s' :=
  comb_congr _ _ _ _ _ (fun k _ => e _ (el_in _ k).1) fun t ht => e _ (by have : t < R.c1 - 12 := ht; show t < R.c1; omega)
theorem co_in {s s' : Val → FP} (e : ∀ n, n < R.nP + 12 → s (.inr n) = s' (.inr n)) : (chkOf R c0).co s = (chkOf R c0).co s' :=
  comb_congr _ _ _ _ _ (fun k hk => e _ (by have : k < 12 := dimP ▸ hk; omega)) fun t ht => e _ (by have : t < R.nP := ht; omega)
theorem same_in (h : R.Ok) (g : Prg R c0) {s s' : Val → FP} (e : ∀ v, InP R v → s v = s' v) : (chkOf R c0).Same s s' := by
  obtain ⟨A, el⟩ := agree_in g e
  have ok := layout_ok h
  exact ⟨fun n _ => el n, fun n _ _ => A.term1 _ n, fun n _ _ => A.term2 ok _ _ n, congrFun (A.X2 ok _ _) _,
    congrFun (A.Y2 ok _) _, A.z2 _ _ _ _ _, cw_in e, co_in fun n hn => e _ hn⟩
theorem _root_.MM.Chk.Same.symm' {K : Chk FP EP Val} {a b : Val → FP} (x : K.Same a b) : K.Same b a :=
  ⟨fun e h => (x.coins e h).symm, fun e h h' => (x.sum2 e h h').symm, fun e h h' => (x.sum4 e h h').symm, x.x.symm, x.y.symm,
    x.z.symm, x.cw.symm, x.co.symm⟩
theorem _root_.MM.Chk.Same.trans' {K : Chk FP EP Val} {a b c : Val → FP} (x : K.Same a b) (y : K.Same b c) : K.Same a c :=
  ⟨fun e h => (x.coins e h).trans (y.coins e h), fun e h h' => (x.sum2 e h h').trans (y.sum2 e h h'),
    fun e h h' => (x.sum4 e h h').trans (y.sum4 e h h'), x.x.trans y.x, x.y.trans y.y, x.z.trans y.z, x.cw.trans y.cw,
    x.co.trans y.co⟩
theorem trueOn_low (g : Prg R c0) {a b : Val → FP} (x : TrueOn R c0 a) (e : ∀ v, LowP R v → b v = a v) : TrueOn R c0 b :=
  (g.trueOn (s := fun p => a (R.plc c0 p)) fun _ hp => e _ (g.low hp)).2 x

noncomputable def fillP (R : Par) (c0 : List Common) (a a0 : Val → FP) (v : Val) : FP :=
  if InP R v then
    (if h : ∃ a', (∀ n, ¬ (chkOf R c0).Own n → a' n = a0 n) ∧ (chkOf R c0).Same a a' then choose h v else a0 v)
  else 0
noncomputable def fillQ (R : Par) (c0 : List Common) (b b0 : Val → Fq) : Val → Fq
  | .inl k => if k < 32 then b (.inl k) else 0
  | .inr n => if n < R.nq then b0 (.inr n) else if n < R.nq + 32 then
      XQ.coord (combQ R c0 b - lsum (List.range R.nq) fun t => R.coinQ c0 ^ (t + 1) * XQ.emb (b0 (.inr t))) (n - R.nq) else 0
theorem fillP_low (a a0 : Val → FP) (v : Val) (x : LowP R v) : fillP R c0 a a0 v = a0 v := by
  unfold fillP; rw [if_pos x.in]; split
  · rename_i e; exact (choose_spec e).1 v fun o => ((own_iff v).1 o).2 x
  · rfl
theorem fillQ_low (b b0 : Val → Fq) (v : Val) (x : LowQ R v) : fillQ R c0 b b0 v = b0 v := by
  cases v with
  | inl _ => cases x
  | inr n => exact if_pos x
theorem fill_target (h : R.Ok) {t : RunSt} (s : Struct R t c0) (a : Val → FP) (b : Val → Fq) (a0 : Val → FP) (b0 : Val → Fq)
    (x : TrueOn R c0 a) (y : TrueOn R c0 a0) : Target R c0 a b (fillP R c0 a a0) (fillQ R c0 b b0) := by
  have g := prg h s
  obtain ⟨a', e1, e2, -⟩ := (chkOf R c0).adds_nothing (chk_ok h s) a a0 fun t ht => (trueOn_log x ht).trans (trueOn_log y ht).symm
  have e : ∃ a', (∀ n, ¬ (chkOf R c0).Own n → a' n = a0 n) ∧ (chkOf R c0).Same a a' := ⟨a', e1, e2⟩
  refine ⟨trueOn_low g y (fillP_low a a0), (choose_spec e).2.trans' (same_in h g fun v hv => ?_), fun k hk => if_pos hk, ?_,
    fun v hv => if_neg hv, fun v hv => ?_⟩
  · unfold fillP; rw [if_pos hv, dif_pos e]
  · have e1 : XQ.ofCoords (fun k => fillQ R c0 b b0 (.inr (R.nq + k))) =
        combQ R c0 b - lsum (List.range R.nq) fun t => R.coinQ c0 ^ (t + 1) * XQ.emb (b0 (.inr t)) :=
      (XQ.ofCoords_congr fun k hk => by
        have : k < 32 := dimQ ▸ hk
        simp only [fillQ, show ¬ R.nq + k < R.nq by omega, show R.nq + k < R.nq + 32 by omega, if_true, if_false,
          Nat.add_sub_cancel_left]).trans (XQ.ofCoords_coord _)
    have e2 : lsum (List.range R.nq) (fun t => R.coinQ c0 ^ (t + 1) * XQ.emb (fillQ R c0 b b0 (.inr t))) = _ :=
      lsum_congr (g := fun t => R.coinQ c0 ^ (t + 1) * XQ.emb (b0 (.inr t))) fun t ht => by
        rw [fillQ_low b b0 (.inr t) (List.mem_range.1 ht)]
    show XQ.ofCoords _ + lsum _ _ = _
    rw [e1, e2]; grind
  · cases v with
    | inl k => exact if_neg hv
    | inr n => have : ¬ n < R.nq + 32 := hv; simp only [fillQ, this, show ¬ n < R.nq by omega, if_false]
theorem target_unique (h : R.Ok) {t : RunSt} (s : Struct R t c0) {a₁ a₂ a' : Val → FP} {b₁ b₂ b' : Val → Fq}
    (x₁ : TrueOn R c0 a₁) (T₁ : Target R c0 a₁ b₁ a' b') (T₂ : Target R c0 a₂ b₂ a' b')
    (z : ∀ v, ¬ InP R v → a₁ v = a₂ v) (z' : ∀ v, ¬ InQ R v → b₁ v = b₂ v)
    (l : ∀ v, LowP R v → a₁ v = a₂ v) (l' : ∀ v, LowQ R v → b₁ v = b₂ v) : a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · obtain ⟨u, -, -, e⟩ := (chkOf R c0).adds_nothing (chk_ok h s) a' a₁ fun t ht => (trueOn_log T₁.rel ht).trans (trueOn_log x₁ ht).symm
    rw [e a₁ (fun _ _ => rfl) T₁.same.symm', e a₂ (fun n hn => ?_) T₂.same.symm']
    by_cases c : InP R n
    · exact (l n (byContradiction fun c' => hn ((own_iff n).2 ⟨c, c'⟩))).symm
    · exact (z n c).symm
  · have e : combQ R c0 b₁ = combQ R c0 b₂ := T₁.comb.symm.trans T₂.comb
    have e2 : lsum (List.range R.nq) (fun t => R.coinQ c0 ^ (t + 1) * XQ.emb (b₁ (.inr t))) = _ :=
      lsum_congr (g := fun t => R.coinQ c0 ^ (t + 1) * XQ.emb (b₂ (.inr t))) fun t ht => by rw [l' (.inr t) (List.mem_range.1 ht)]
    have e3 : XQ.ofCoords (fun k => b₁ (.inr (R.nq + k))) = XQ.ofCoords fun k => b₂ (.inr (R.nq + k)) := by
      unfold combQ comb at e; rw [e2] at e; grind
    funext v
    by_cases c : InQ R v
    · cases v with
      | inl k => exact (T₁.coin k c).symm.trans (T₂.coin k c)
      | inr n =>
        by_cases c2 : n < R.nq
        · exact l' (.inr n) c2
        · have c : n < R.nq + 32 := c
          have := XQ.ofCoords_inj e3 (n - R.nq) (by rw [dimQ]; omega)
          rwa [show R.nq + (n - R.nq) = n by omega] at this
    · exact z' v c

end E2E.PE

import Sylvanite.Proof.Math.Cost.Goals
import Sylvanite.Proof.Math.Cost.SampHard
/-! One-more unforgeability in terms of the reduction on strings. -/
open ENNReal
namespace Sylvanite.Cost
open Suite Seeding Bridge Privacy
variable {S : Suite} {Z : Seeding S} {W : S.Codec} {β : Bridge Bytes Block Z.Q Z.R} {Y : Parts S}
  {star : S.OmuAdv → S.OmuAdv} {ext : S.Ext} {cpre : ℕ} {εs : ℕ → ℕ → ℝ≥0∞}
  {X : S.pk.Sim} {Zl : PMF X.Z} {res : S.P.MatA → PMF S.H.RA} {δp : ℕ → ℝ≥0∞}

theorem close_true {ε} {p q : PMF Bool} (h : Close ε p q) :
    p true ≤ q true + ε ∧ q true ≤ p true + ε := by
  simpa only [pr_true_eq] using h (· = true)

/-- The typed game from the tables `T` against publication from them. -/
theorem play_close (hs : StrictHyp Y.X star ext cpre εs) (hp : PubHyp Y X Zl res δp)
    {F : S.OmuAdv} {qH qE qV T₀ : ℕ} (hF : F.Bounded qH qE qV) {T : S.Logs} (hT : S.Leftover T₀ T)
    (M mat G) :
    let p := (Setup.play ⟨star F, ext, X, Zl, res, PMF.pure T⟩ M mat).eval G true
    let q := published Y M mat (serveT Y.X F M G) T true
    p ≤ q + (εs qH qE + δp T₀) ∧ q ≤ p + (εs qH qE + δp T₀) := by
  intro p q
  obtain ⟨h1, h2⟩ := close_true (hp.close T₀ T hT M mat (serveT Y.X F M G))
  have e : p = Ex (PMF.uniformOfFintype S.H.Seed) fun seed => Ex (res M) fun raw =>
      Ex X.Dchal fun ρ => Ex Zl fun z => Ex (X.sim ⟨seed, mat⟩ M ρ z T.2.2) fun o =>
        o.1.elim 0 fun π => (S.onLogs (hash (.kid ⟨seed, mat⟩ π))
          (⟨.expA seed, raw⟩ :: T.1, T.2.1, o.2) >>= fun o =>
          S.extPlay (star F) ext ⟨⟨seed, mat⟩, π, o.1, M⟩ o.2).eval G true := by
    simp only [p, Setup.play, Comp.eval_bind, Comp.eval_coin, PMF.pure_bind, bind_apply_ex]
    iterate 5 (congr 1; funext _)
    rename_i o; obtain ⟨_ | π, L⟩ := o
    · simp
    · simp only [Comp.eval_bind, bind_apply_ex, Option.elim]
  simp only [bind_apply_ex] at h1 h2
  constructor
  · rw [add_comm (εs _ _), ← add_assoc, e]
    refine le_trans ?_ (add_le_add h2 le_rfl)
    iterate 5 refine ex_le_add _ fun _ _ => ?_
    rename_i o _; obtain ⟨_ | π, L⟩ := o
    · exact zero_le
    · exact (close_true (hs.play hF _ π M G (_, T.2.1, L) hT.2.2.1)).1
  · rw [← add_assoc, e]
    refine h1.trans (add_le_add ?_ le_rfl)
    iterate 5 refine ex_le_add _ fun _ _ => ?_
    rename_i o _; obtain ⟨_ | π, L⟩ := o
    · simp
    · exact (close_true (hs.play hF _ π M G (_, T.2.1, L) hT.2.2.1)).2

theorem typedFrom_bounded {t₀} {A : Adv S} {qH qE qV} (h : (eraseW A).Bounded qH qE qV) (t) :
    (typedFrom W β t₀ A t).Bounded qH qE qV := by
  have h := parseOmu_bounded (Z := Z) (W := W) h t₀
  exact typedOmu_bounded fun pk π =>
    ⟨(cost_raiseStr β toOmu (by rintro (q | q) <;> exact Comp.Cost.ask _) (fun _ => rfl)
        (fun _ => rfl) (h pk π).1 _).map _,
      (cost_raiseStr_zero β toOmu (by rintro (q | q) <;> exact Comp.Cost.ask _) (fun _ => rfl)
        (h pk π).2.1 _).map _,
      (cost_raiseStr_zero β toOmu (by rintro (q | q) <;> exact Comp.Cost.ask _) (fun _ => rfl)
        (h pk π).2.2 _).map _⟩

theorem ex_sum {α ι} (p : PMF α) (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    (Ex p fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, Ex p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ex_const]
  | insert i s hi ih => simp only [Finset.sum_insert hi, ex_add, ih]

theorem ex_const_mul {α} (p : PMF α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    (Ex p fun a => c * f a) = c * Ex p f := by
  simp only [mul_comm c, ex_mul_const]

variable (W β Y) in
/-- The chance that the reduction's game is won with a real key. -/
noncomputable def realMid (c : List Word → Comp Bytes (RB Bytes Block) Bool) (A : Adv S) : ℝ≥0∞ :=
  Ex (PMF.uniformOfFintype S.P.MatA) fun M => Ex S.keyCoins fun k =>
    (play W β Y c A M (k.pub M)).ideal.eval (symK k.k) true

variable {cp cv cp' cv' : ℕ} {ε δ : ℕ → ℝ≥0∞} {φ : ℝ≥0∞ → ℝ≥0∞}
  {Ck ε₁ εT : ℝ≥0∞} {c : List Word → Comp Bytes (RB Bytes Block) Bool} {A : Adv S}
  {qH qE qV T₀ : ℕ} {t₀ : S.H.Tag} {δl : ℝ≥0∞}

/-- **From the real game to the reduction's game.** `a` is at most the success rate of an attempt,
and `φ x ≤ κ x + d`. -/
theorem wire_le_real (h : ∀ F DL, OmuHyp ⟨F, ext, X, Zl, res, DL⟩ cp cv cp' cv' ε δ φ Ck ε₁ εT)
    (hs : StrictHyp Y.X star ext cpre εs) (hp : PubHyp Y X Zl res δp) (hW : W.Ok)
    {Dcl Dpk εc} (hZ : Z.Faithful Dcl Dpk εc) (hA : (eraseW A).Bounded qH qE qV)
    {a δr κ d : ℝ≥0∞} (hφ : ∀ x, φ x ≤ κ * x + d) (ht : RateTyped S T₀ a)
    (hf : ∀ j, KeyOnly (fails S j)) (hpub : ∀ M mat, Public (after W β Y A M mat))
    (hl : LowerReal W β Y t₀ A δl) (hr : RateReal β Y c a δr) :
    a * wireOmuAdv W β (eraseW A) ≤
      a * (Z.keyErr εc qH + εs qH qE + ε (qH + qE * cpre + 1 + qE * cv))
      + (δ (T₀ + (qH + qE * cpre + 1)) + T₀ / Fintype.card S.H.Seed + d + κ * (εs qH qE + δp T₀))
      + κ * (realMid W β Y c A + δr + δl) := by
  set F := typedFrom W β t₀ A ([], [])
  have hF : F.Bounded qH qE qV := typedFrom_bounded hA _
  have hF' := hs.bounded hF
  have h0 := h (star F) (PMF.pure S.noLogs)
  set n := S.P.keyTries
  set e := δ (T₀ + (qH + qE * cpre + 1)) + T₀ / Fintype.card S.H.Seed + d + κ * (εs qH qE + δp T₀)
  let V := fun (M : S.P.MatA) (k : S.P.KeyCoins) (T : S.Logs) =>
    published Y M (k.pub M) (serveT Y.X F M (symK k.k)) T true
  have one : ∀ T, S.Leftover T₀ T → Ex (S.keyAttempt.run S.rom T) (wonAfter (star F) ext) ≤
      e + κ * Ex (PMF.uniformOfFintype S.P.MatA) fun M => Ex S.keyCoins fun k => V M k T := by
    intro T hT
    have h1 := h (star F) (PMF.pure T)
    have := attempt_le (keysDecrypt h1.noWrap) h1.clCosts ⟨star F, ext, X, Zl, res, PMF.pure T⟩ hF'
      h1.zk h1.mono h1.hides h1.expands (T₀ := T₀) (T := T₀ + (qH + qE * cpre + 1))
      (fun L hL => by obtain rfl : L = T := by simpa using hL
                      exact hT) (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    rw [ex_pure] at this
    refine this.trans ?_
    have r : (Setup.real ⟨star F, ext, X, Zl, res, PMF.pure T⟩) true ≤
        (Ex (PMF.uniformOfFintype S.P.MatA) fun M => Ex S.keyCoins fun k => V M k T)
          + (εs qH qE + δp T₀) := by
      simp only [Setup.real, bind_apply_ex]
      exact ex_le_add _ fun M _ => ex_le_add _ fun k _ => (play_close hs hp hF hT M _ _).1
    grw [hφ, r]
    exact le_of_eq (by simp only [e]; ring)
  let U := fun j (M : S.P.MatA) (k : S.P.KeyCoins) => outU (onPub (strs β (fails S j)) >>= fun b =>
    if b then after W β Y A M (k.pub M) else pure false) (symK k.k) {} true
  have step : ∀ j ∈ Finset.range n, (Ex ((fails S j).run S.rom S.noLogs) fun o =>
        if o.1 then Ex (S.keyAttempt.run S.rom o.2) (wonAfter (star F) ext) else 0) ≤
      outS (fails S j) S.noLogs true * e +
        κ * ((Ex (PMF.uniformOfFintype S.P.MatA) fun M => Ex S.keyCoins fun k => U j M k)
          + outS (fails S j) S.noLogs true * δl) := by
    intro j hj
    calc _ ≤ Ex ((fails S j).run S.rom S.noLogs) fun o => (if o.1 = true then 1 else 0) * e +
          κ * Ex (PMF.uniformOfFintype S.P.MatA) fun M => Ex S.keyCoins fun k =>
            if o.1 then V M k o.2 else 0 := by
          refine ex_mono _ fun o ho => ?_
          split_ifs with b
          · simpa using one _ (ht.1 j (Finset.mem_range.1 hj) o ho b)
          · exact zero_le
      _ ≤ _ := by
          rw [ex_add, ex_mul_const, ex_ite_eq_pr, ex_const_mul]
          gcongr
          · rw [outS, ← pr_true_eq, Pr_map]
          rw [ex_swap]
          refine ex_le_add _ fun M _ => ?_
          rw [ex_swap]
          refine ex_le_add _ fun k _ => le_trans (le_of_eq ?_)
            (hl _ (hf j) M (k.pub M) (symK k.k))
          rw [bind_apply_ex]
          congr 1; funext o
          split_ifs
          · rfl
          · simp
  have rate : a * ∑ j ∈ Finset.range n, (Ex (PMF.uniformOfFintype S.P.MatA) fun M =>
      Ex S.keyCoins fun k => U j M k) ≤ realMid W β Y c A + δr := by
    rw [← ex_sum, ← ex_const_mul]
    refine ex_le_add _ fun M _ => ?_
    rw [← ex_sum, ← ex_const_mul]
    refine ex_le_add _ fun k _ => ?_
    rw [Upper.ideal_eval]
    exact hr _ (hpub M _) _
  have won : a * Ex (S.keyGen.run S.rom S.noLogs) (wonAfter (star F) ext) ≤
      e + κ * (realMid W β Y c A + δr + δl) := by
    refine (mul_le_mul' le_rfl ((ht.2.2 _ fun _ => rfl).trans (Finset.sum_le_sum step))).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.sum_mul, mul_add, ← mul_assoc a _ e, mul_left_comm a κ, mul_add a, ← mul_assoc a]
    gcongr <;> exact (mul_le_mul' ht.2.1 le_rfl).trans (one_mul _).le
  have real : wireOmuAdv W β (eraseW A) ≤ S.omuAdv F + Z.keyErr εc qH := by
    rw [wireOmuAdv_eq β hW t₀]
    exact byte_omu_le β hZ (parseOmu_bounded hA t₀)
  grw [real, hs.real hF, omuAdv_le_won h0.clCosts h0.extracts hF']
  calc _ = a * (Z.keyErr εc qH + εs qH qE + ε (qH + qE * cpre + 1 + qE * cv))
        + a * Ex (S.keyGen.run S.rom S.noLogs) (wonAfter (star F) ext) := by ring
    _ ≤ _ := by rw [add_assoc _ e]; gcongr

/-- **The reduction's game with a random function for the symbols**, for any matrices. -/
theorem mid_ideal_le (h : ∀ F DL, OmuHyp ⟨F, ext, X, Zl, res, DL⟩ cp cv cp' cv' ε δ φ Ck ε₁ εT)
    (hs : StrictHyp Y.X star ext cpre εs) (hp : PubHyp Y X Zl res δp)
    (hA : (eraseW A).Bounded qH qE qV) (hl : LowerIdeal W β Y t₀ A δl) (hr : RateIdeal Y c T₀)
    (M mat) :
    (Ex (PMF.uniformOfFintype (Fin S.P.e → S.P.F)) fun k₁ =>
      Ex (PMF.uniformOfFintype (S.P.F → S.P.Mu)) fun f =>
        (play W β Y c A M mat).ideal.eval (fun q => (f (q.2 + q.1 ⬝ᵥ k₁) : S.P.F)) true)
    ≤ (S.symQueries qE qV : ℝ≥0∞) ^ 2 / (2 * S.P.p)
      + S.idealBound ε₁ εT (qH + qE * cpre + 1) qE qV + (εs qH qE + δp T₀) + δl := by
  refine le_of_eq_of_le ?_ (hr ((PMF.uniformOfFintype (Fin S.P.e → S.P.F)).bind fun k₁ =>
      (PMF.uniformOfFintype (S.P.F → S.P.Mu)).map (k₁, ·)) (after W β Y A M mat)
    (fun i q => (i.2 (q.2 + q.1 ⬝ᵥ i.1) : S.P.F)) _ fun L sv pr hL hT => ?_)
  · simp only [ex_bind, ex_map, Upper.ideal_eval]; rfl
  obtain ⟨μ, hμ, hc⟩ := hl L hL
  refine (ex_mono _ fun i _ => (close_true (hc M mat _ sv pr)).1).trans ?_
  rw [ex_add, ex_const]
  gcongr
  simp only [bind_apply_ex]
  rw [ex_swap]
  refine ex_le_of_le _ fun x hx => ?_
  have hF := typedFrom_bounded (W := W) (β := β) (t₀ := t₀) hA x.2
  have hx' := (hμ x hx).mono hT
  refine (ex_mono _ fun i _ => (play_close hs hp hF hx' M mat _).2).trans ?_
  rw [ex_add, ex_const]
  gcongr
  set C : S.Setup := ⟨star (typedFrom W β t₀ A x.2), ext, X, Zl, res, PMF.pure x.1⟩
  have h1 := h C.A C.DL
  let p : Comp S.SymQ (fun _ => S.P.Mu) Bool :=
    (C.play M mat).subst fun q => Subtype.val <$> Comp.ask q
  have hp' : p.QBound (S.symQueries qE qV) :=
    Comp.Cost.subst (fun q => (Comp.Cost.ask q).map _) (C.play_qbound (hs.bounded hF) M mat)
  have ev : ∀ G : S.SymQ → S.P.Mu, p.eval G = (C.play M mat).eval fun q => (G q : S.P.F) :=
    fun G => Comp.eval_subst_of (fun q => (G q : S.P.F)) G _ (fun _ => rfl) _
  have t := (close_true (Tweak.tweak_sq hp')).1
  simp only [ev, ZMod.card, bind_apply_ex] at t
  have i := C.play_ideal_le h1.spread h1.fold (hs.bounded hF) (T₀ := T₀)
    (fun L hL => by obtain rfl : L = x.1 := by simpa [C] using hL
                    exact hx') M mat
  simp only [pr_true_eq] at i
  rw [ex_bind]; simp only [ex_map]
  exact t.trans ((add_le_add i le_rfl).trans_eq (add_comm _ _))

variable (W β Y) in
/-- The reduction's game: the symbol for a query `(h, a)` is asked at `a + h · k₁`. -/
noncomputable def midPlay (c : List Word → Comp Bytes (RB Bytes Block) Bool) (A : Adv S) :
    Play S.P := fun k₁ M mat =>
  (play W β Y c A M mat).ideal.subst fun q => Comp.ask (q.2 + q.1 ⬝ᵥ k₁)

/-- The advantages against Module-LWE and the PRF of the programs built on `play`. -/
noncomputable def hard (P : Params) (play : Play P) : ℝ≥0∞ :=
  ∑ i, mlweAdv P (Consts.cbdElt P) (Fin P.n) (redB play i)
    + ∑ j, mlweAdv P (Consts.cbdElt P) (Fin P.n ⊕ Fin P.m) (redUV play j)
    + (1 + (P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) * prfAdv P (redPrf play)

theorem realMid_le (hη : S.η = Consts.cbdElt S.P) (hk : S.Dk = wideLaw S.P)
    (h : ∀ F DL, OmuHyp ⟨F, ext, X, Zl, res, DL⟩ cp cv cp' cv' ε δ φ Ck ε₁ εT)
    (hs : StrictHyp Y.X star ext cpre εs) (hp : PubHyp Y X Zl res δp)
    (hA : (eraseW A).Bounded qH qE qV) (hl : LowerIdeal W β Y t₀ A δl) (hr : RateIdeal Y c T₀) :
    realMid W β Y c A ≤ hard S.P (midPlay W β Y c A)
      + (1 + (S.P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) ^ (S.P.e + 1) *
        ((S.symQueries qE qV : ℝ≥0∞) ^ 2 / (2 * S.P.p)
          + S.idealBound ε₁ εT (qH + qE * cpre + 1) qE qV + (εs qH qE + δp T₀) + δl)
      + hardErr S.P := by
  have ev : ∀ k₁ M mat (H : S.P.F → S.P.F), (midPlay W β Y c A k₁ M mat).eval H =
      (play W β Y c A M mat).ideal.eval fun q => H (q.2 + q.1 ⬝ᵥ k₁) := fun k₁ M mat H =>
    Comp.eval_subst_of (fun q : S.SymQ => H (q.2 + q.1 ⬝ᵥ k₁)) H _ (fun _ => rfl) _
  refine le_of_eq_of_le ?_ ((real_le S hη hk (midPlay W β Y c A)).trans ?_)
  · simp only [realMid, bind_apply_ex, Play.key, ev]
    congr 1; funext M; congr 1; funext k; congr 2; funext q
    rw [symK, ← tagKey_cons, Fin.cons_self_tail]
  · rw [hard]
    gcongr
    simp only [Play.ideal, ev]
    iterate 4 (rw [ex_swap]; refine ex_le_of_le _ fun _ _ => ?_)
    exact mid_ideal_le h hs hp hA hl hr _ _

end Sylvanite.Cost

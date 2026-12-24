import DealtWrap.Protocol.Witness.Sums
/-! # Points of runs, and the controls on the lock -/
noncomputable section
namespace DealtWrap.Protocol.Witness
open Common Finset Classical Function
open Gyre.Online (Bounds bounds mem_boxInt)
open DealtWrap.Witness (wide wide_val psi_small vAt_eq V_eq)
open scoped ENNReal
set_option synthInstance.maxSize 4096
attribute [local irreducible] check onVec onDig star sampleInBall lock response

/-- The response of the nonce 0 passes beside the stored value 0, whatever `w₁` is. -/
theorem test_zero {A s c} (hb : Bounds c s (image A s)) (w1 : Vec 6 (ZMod 16)) :
    Test A (image A s) c w1 (wide 0 + fun i => ((scale c s.1 i : ℤ) : ZMod M)) fun _ => 0 := by
  have h0 : DealtWrap.Witness.Fits 0 := fun i => by simp
  have hA (j) : A.app (modq 0) j = (0 : ℤ) := by rw [modq_zero, app_zero]; simp
  set psi : Vec 5 (ZMod M) := wide 0 + fun i => ((scale c s.1 i : ℤ) : ZMod M)
  have hψ (i) : ((psi i).val : ℤ) = (0 : Vec 5 ℤ) i + scale c s.1 i + 524000 := psi_small h0 (by simp) (hb.one i)
  have hv (j) : vAt A (image A s) c w1 psi 0 j = -scale c s.2 j := by
    have := abs_le.1 (hb.two j)
    have := ZMod.val_lt (w1 j)
    rw [vAt_eq (l := 16 * (261880 - scale c s.2 j)) (P := 0) (w := (w1 j).val) hψ rfl (hA j) (by simp) le_rfl (by norm_num)
      (by congr 1; ring) (by omega) (by omega) rfl]
    omega
  have : Passes .V A (image A s) c (w1, psi, 0) := by
    refine passes_iff.2 ⟨fun i => ?_, fun j => ?_, ?_⟩
    · have := hψ i; have := abs_le.1 (hb.one i); simp only [Pi.zero_apply] at *; unfold M; omega
    · have := abs_le.1 (hb.two j); erw [hv]; omega
    · refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ => ?_)).trans_le (Nat.zero_le _)
      have := abs_le.1 (hb.two j); have := abs_le.1 (hb.low j); erw [hv]; omega
  simpa only [Passes, stored, Pi.zero_apply, ZMod.val_zero, Nat.zero_div] using this
attribute [local irreducible] Test Passes

/-- Constant answers, but for a digest that tells the key 0 from the others. -/
def G₀ : (z : Oracle five) → z.Answer
  | .padW .. => 0 | .padV .. => 0 | .digV .. => 0 | .dig _ k _ _ => if k = 0 then 1 else 0 | .stream .. => 0 | .request _ => 0 | .tag .. => 0
theorem ranged (W : World) : World.Ranged { W with G := G₀ } := fun z => by
  cases z
  case stream => exact mem_boxInt fun i => by simp [G₀]
  all_goals exact PMF.mem_support_uniformOfFintype _
theorem zero_mem : (0 : Vec 6 ℤ) ∈ (boxInt 6 (-9) 17).support := mem_boxInt fun i => by simp
/-- Draws with the vector 8, the key 1 for the texts, no masks and the nonce `ξ`. -/
def plant (W : World) (ch : Change) (o : Side) (p : Plan) (xi : Vec 5 (ZMod M)) : Full :=
  ⟨⟨{ W with G := G₀ }, ch, o, p, fun i => if i = 2 then ((0, 0, 4 - modq W.s.1 - p.shift - o.forSet.1.2.2.1, 0, 0), 0) else 0⟩,
    fun i => if i = 2 then ((1 - o.forTry.1.1, xi - o.forTry.1.2), 0) else 0, 0, 0, 0⟩
variable (W : World) (ch : Change) (o : Side) (p : Plan) (xi : Vec 5 (ZMod M))
theorem set_r (x : SetShare) : (ch.set x).1.2.2.1 = x.1.2.2.1 := by cases ch <;> rfl
theorem plant_D : (plant W ch o p xi).D = 8 := by
  have r : (plant W ch o p xi).g.keys.2.2.1 = 4 - modq W.s.1 - p.shift := by
    change (plant W ch o p xi).sum.1.2.2.1 = _
    rw [Base.sum, sum_honest]
    change o.forSet.1.2.2.1 + ((ch.set _).1.2.2.1 + (ch.set _).1.2.2.1) = _
    rw [set_r, set_r]
    change o.forSet.1.2.2.1 + (4 - modq W.s.1 - p.shift - o.forSet.1.2.2.1 + 0) = _
    abel
  rw [Base.D_eq, r]
  change modq W.s.1 + 4 + (4 - modq W.s.1 - p.shift) + p.shift = 8
  ring
theorem plant_ok : (plant W ch o p xi).Ok := fun j => by rw [plant_D]; exact le_of_eq (by decide +kernel : 8 = (8 : Fq).val)
theorem plant_ready : (plant W ch o p xi).Ready :=
  (Classical.em o.holds).imp_right fun _ => ⟨plant_ok _ _ _ _ _, .inr (show (0 : Bits) = if o.holds then 0 else 0 from (ite_self _).symm)⟩
theorem plant_sum : (plant W ch o p xi).tsum.1 = (1, xi) := by
  rw [Full.tsum, sum_honest]
  change o.forTry.1 + ((1 - o.forTry.1.1, xi - o.forTry.1.2) + 0) = _
  exact Prod.ext (by simp) (by simp)
theorem plant_V (h : p.own = none) : (plant W ch o p xi).vText.vals = fun _ => 0 := by
  rw [Full.vText_eq _ h]
  funext j
  have : (plant W ch o p xi).d.V j = ((16 * (0 : ℤ) : ℤ) : Fq) := V_eq (m := (0, 0)) (by rw [modq_zero, app_zero]) j
  rw [this]; simp
theorem plant_fit : ((plant W ch o p xi).end' zero_mem (plant_ready ..)).Fit ∨ p.shift ≠ 0 := by
  refine (Classical.em (p.shift = 0)).imp_left fun z => .inr fun j => ?_
  have := (plant W ch o p xi).D_eq
  rw [show (plant W ch o p xi).p.shift = 0 from z, add_zero] at this
  exact (congrArg (fun D : Vec 5 Fq => 8 ≤ (D j).val) this).mp (plant_ok W ch o p xi j)
theorem bounds_c (f : Full) (msg) : Bounds (f.c msg) f.W.s (image f.W.A f.W.s) := bounds _ f.W.short _
/-- On the nonce 0 and the true key, both tests pass beside a stored value 0. -/
theorem plant_T (z : p.shift = 0) (r : p.report = id) (v : (plant W ch o p (wide 0)).vText.vals = fun _ => 0)
    (hc : (plant W ch o p (wide 0)).c (plant W ch o p (wide 0)).msg' = (plant W ch o p (wide 0)).c o.msg) :
    (plant W ch o p (wide 0)).T o.msg ∧ (plant W ch o p (wide 0)).T (plant W ch o p (wide 0)).msg' := by
  have : (plant W ch o p (wide 0)).T o.msg := by
    refine .inr ?_
    rw [v, Full.told, show (plant W ch o p (wide 0)).p.report = id from r, id,
      Full.psi_eq (msg := (plant W ch o p (wide 0)).o.msg) _ hc, Base.key_true' _ (.inr (plant_ok _ _ _ _ _)) z,
      plant_sum]
    refine (congrArg (fun y => Test _ _ _ _ (wide 0 + y) _) ?_).mp (test_zero (bounds_c _ o.msg) _)
    exact funext fun i => cast_scale ..
  exact ⟨this, by rw [Full.T, hc]; exact this⟩
/-- Not all coefficients of `c s₁` reach 196. Otherwise each of the 49 terms is 4 at each place, and two terms ask for opposite signs where one
of them wraps past `X^256 = -1` and the other does not. -/
theorem not_all_top (o : Out) {v : Vec 5 ℤ} (h : ∀ i, |v i| ≤ 4) : ∃ i, scale (sampleInBall o) v i ≠ 196 := by
  by_contra all
  have all (i) : scale (sampleInBall o) v i = 196 := not_not.1 fun n => all ⟨i, n⟩
  have one := sampleInBall_abs o
  have few := sampleInBall_sum o
  generalize sampleInBall o = c at all one few
  let T (k e : Fin 256) : ℤ := (if e ≤ k then c (k - e) else -c (k - e)) * v (finProdFinEquiv (0, e))
  have hk (k) : ∑ e, T k e = 196 := by
    simpa only [scale, ringMul, Negacyclic.divNat_pair, Negacyclic.modNat_pair, Int.cast_id] using all (finProdFinEquiv (0, k))
  have hs (k : Fin 256) : ∑ e, 4 * |c (k - e)| = 4 * ∑ d, |c d| := by
    rw [← mul_sum]; exact congrArg _ (Equiv.sum_comp (Equiv.subLeft k) fun d => |c d|)
  have le (k e) : T k e ≤ 4 * |c (k - e)| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm]
    refine mul_le_mul (h _) (le_of_eq ?_) (abs_nonneg _) (by norm_num)
    split_ifs
    exacts [rfl, abs_neg _]
  have tight (e d) : T (e + d) e = 4 * |c d| := by
    have := (sum_eq_sum_iff_of_le fun x _ => le (e + d) x).1
      (le_antisymm (sum_le_sum fun x _ => le _ x) (by rw [hk, hs]; omega)) e (mem_univ _)
    rwa [add_sub_cancel_left] at this
  have many : 1 < #{d | c d ≠ 0} := by
    have a : (196 : ℤ) ≤ 4 * ∑ d, |c d| := by rw [← hk 0, ← hs 0]; exact sum_le_sum fun x _ => le _ x
    have b : ∑ d, |c d| ≤ (#{d | c d ≠ 0} : ℤ) := by
      rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter]
      refine sum_le_sum fun d _ => ?_
      split_ifs with z
      exacts [one d, by rw [not_not.1 z, abs_zero]]
    omega
  have clash {d d' : Fin 256} (lt : d < d') (z : c d ≠ 0) (z' : c d' ≠ 0) : False := by
    have a := tight 0 d; have a' := tight 0 d'; have b := tight d.rev d; have b' := tight d.rev d'
    have n : d.rev ≤ d.rev + d := by rw [Fin.le_def, Fin.val_add, Fin.val_rev]; omega
    have n' : ¬ d.rev ≤ d.rev + d' := by rw [Fin.le_def, Fin.val_add, Fin.val_rev]; have := Fin.lt_def.1 lt; omega
    simp only [T, add_sub_cancel_left, Fin.zero_le, if_true, if_pos n, if_neg n'] at a a' b b'
    have r := abs_le.1 (one d); have r' := abs_le.1 (one d')
    obtain e | e : c d = 1 ∨ c d = -1 := by omega
    all_goals obtain e' | e' : c d' = 1 ∨ c d' = -1 := by omega
    all_goals rw [e] at a b; rw [e'] at a' b'; norm_num at a a' b b'; omega
  obtain ⟨d, hd, d', hd', ne⟩ := one_lt_card.1 many
  exact ne.lt_or_gt.elim (fun l => clash l (mem_filter.1 hd).2 (mem_filter.1 hd').2) fun l => clash l (mem_filter.1 hd').2 (mem_filter.1 hd).2
/-- On the nonce `ξ = 0` test (a) fails, for each short `s₁`. -/
theorem zero_out (o : Out) {v : Vec 5 ℤ} (h : size v ≤ 4) : ¬ ∀ i, 196 ≤ ((0 : ZMod M) + ((scale (sampleInBall o) v i : ℤ) : ZMod M)).val ∧
    ((0 : ZMod M) + ((scale (sampleInBall o) v i : ℤ) : ZMod M)).val < M - 196 := fun ok => by
  have hv (i) : |v i| ≤ 4 := by exact_mod_cast size_le_iff_abs.1 h i
  obtain ⟨i, ne⟩ := not_all_top o hv
  have a := ok i
  have b := abs_le.1 (abs_scale_challenge o v 4 hv i)
  have c := add_val (0 : ZMod M) (scale (sampleInBall o) v i)
  simp only [ZMod.val_zero] at c
  unfold M at a c
  omega
theorem plant_fails : ¬ ((plant W ch o p 0).end' zero_mem (plant_ready ..)).Passes := by
  have : (plant W ch o p 0).d.xi = 0 := congrArg Prod.snd (plant_sum W ch o p 0)
  change ¬ Passes .V _ _ ((plant W ch o p 0).c o.msg) (_, (fun i => (plant W ch o p 0).d.xi i + _), _)
  rw [this]
  exact fun ok => zero_out _ W.short.1 (passes_iff.1 ok).1

theorem maySign : MaySign := fun W o => ⟨G₀, ranged W, (plant W .none o {} (wide 0)).end' zero_mem (plant_ready ..),
  (plant_fit ..).resolve_right (not_not.2 rfl), by
    have x := honest_at ((plant W .none o {} (wide 0)).end' zero_mem (plant_ready ..)) (.inl rfl) rfl
    exact ((x.2.2 ((plant_fit ..).resolve_right (not_not.2 rfl))).2.2.2.2.1.1
      ((Full.locked_iff _).2 (plant_T W .none o {} rfl rfl (plant_V _ _ _ _ _ rfl) rfl))).resolve_left nofun⟩

theorem keys_sum (b : Base) : b.g.keys = b.o.forSet.1 + ((b.ch.set (b.sh 2)).1 + (b.ch.set (b.sh 3)).1) := by
  change b.sum.1 = _
  rw [Base.sum, sum_honest]; rfl
theorem mask_of {W ch o p} (x : End W ch o p) (l : x.v.locked) (h : ∀ f : Full, f.W = W → f.ch = ch → f.o = o → f.p = p →
    f.T f.o.msg ∧ f.T f.msg' → f.key = f.κ) : x.v.mask = x.e.m := by
  obtain ⟨f, rfl, rfl, rfl, rfl, -, -, t, e1, -, -, e4⟩ := x.locked_draws l
  rewrite [e1, e4]
  exact congrArg (fun z => f.W.G (.stream slot z)) (h f rfl rfl rfl rfl t)
theorem same_msg (f : Full) (h : f.p.other = none) : f.msg' = f.o.msg := by rw [Full.msg', h]; rfl

theorem needsMac : NeedsMac := by
  refine ⟨fun W o r x z l => mask_of x l fun f _ hc ho hp t => ?_, fun W o => ?_⟩
  · have ms := same_msg f (by rw [hp])
    refine f.opens t (congrArg _ ms) (.inl ?_) (.inr (by rw [hp])) (.inr ms)
    rw [keys_sum, hc, ho, Prod.fst_add, z]
    exact (zero_add _).trans (add_zero _)
  · let c := (plant W .mac o {} 0).c o.msg
    refine ⟨G₀, fun _ => wide 0 + fun i => ((scale c W.s.1 i : ℤ) : ZMod M), ranged W, (plant W .mac o _ 0).end' zero_mem (plant_ready ..),
      (Full.locked_iff _).2 (and_self_iff.2 (.inr ?_)), plant_fails _ _ _ _⟩
    rw [plant_V _ _ _ _ _ rfl]
    exact test_zero (bounds_c (plant W .mac o {} 0) o.msg) _

theorem needsDigest : NeedsDigest := by
  refine ⟨fun W o w x z l => mask_of x l fun f _ hc ho hp t => ?_, fun W o => ?_⟩
  · have ms := same_msg f (by rw [hp])
    refine f.opens t (congrArg _ ms) (.inr (by rw [Full.told, hp]; rfl)) (.inl ?_) (.inr ms)
    rw [keys_sum, hc, ho, Prod.snd_add, Prod.fst_add, z]
    exact (zero_add _).trans (add_zero _)
  · refine ⟨G₀, (0, .of 19 fun _ => 0), ranged W, (plant W .digest o _ (wide 0)).end' zero_mem (plant_ready ..),
      (Full.locked_iff _).2 (plant_T W .digest o _ rfl rfl (Text.vals_of fun _ => by norm_num) rfl), ?_⟩
    have k : (plant W .digest o { own := some (0, .of 19 fun _ => 0) } (wide 0)).tsum.1.1 = 1 := congrArg Prod.fst (plant_sum ..)
    change (if (0 : Bits) = 0 then 1 else 0 : Dig) ≠ if (plant W .digest o _ (wide 0)).tsum.1.1 = 0 then 1 else 0
    rw [k, if_pos rfl, if_neg fun e => absurd (congrFun (congrFun e 0) 0) (by decide)]
    exact fun e => absurd (congrFun e 0) (by decide)

theorem needsRequest : NeedsRequest := by
  intro W o msg' ne mu
  have same (f : Full) (hW : f.W.H = W.H ∧ f.W.a₀ = W.a₀ ∧ f.W.s = W.s) (ho : f.o = o) (hp : f.p = { other := some msg' }) :
      f.msg' = msg' ∧ f.c f.msg' = f.c f.o.msg := by
    have : f.msg' = msg' := by rw [Full.msg', hp]; rfl
    refine ⟨this, ?_⟩
    rw [Full.c, Full.c, this, ho, World.t, hW.1, hW.2.1, hW.2.2, mu]
  refine ⟨fun x hr l => ?_, G₀, ranged W, (plant W .request o _ (wide 0)).end' zero_mem (plant_ready ..),
    (Full.locked_iff _).2 (plant_T W .request o _ rfl rfl (plant_V _ _ _ _ _ rfl) (same _ ⟨rfl, rfl, rfl⟩ rfl rfl).2)⟩
  obtain ⟨f, hW, hc, ho, hp, hm, r, t, e1, e2, -, e4⟩ := x.locked_draws l
  obtain ⟨ms, cs⟩ := same f (by rw [hW]; exact ⟨rfl, rfl, rfl⟩) ho hp
  subst hW ho
  have tl : f.told = f.psi f.o.msg f.msg' := by rw [Full.told, hp]; rfl
  have ow : f.p.own = none := by rw [hp]
  have z : f.p.shift = 0 := by rw [hp]
  have k := f.opens t cs (.inr tl) (.inr ow) (.inl (by rw [Base.share, hc]; rfl))
  have tv := tl.trans (f.true_view ((f.ready_of z).1 r) z cs)
  refine ⟨by rewrite [e1, e4]; exact congrArg (fun z => f.W.G (.stream slot z)) k, ?_, ?_, ?_⟩
  · rewrite [End.Accepted, e1]
    exact (f.signs hr hm ow tv k ((f.test_iff ow tv).1 (t.1.resolve_left (by rw [hc]; nofun)))).2
  · rewrite [e2]
    rintro ⟨a, g, hg, all⟩
    cases hg
    by_cases e : a = slot
    · subst e; exact ne (ms.symm.trans ((f.all_last _).1 all).2)
    · obtain ⟨y, hy, -⟩ := all 2 two
      cases (f.last_req.2.2 a e 2).symm.trans hy
  · rewrite [e2]
    rintro ⟨a, g, hg, all⟩
    cases hg
    by_cases e : a = slot
    · subst e; exact ne ((f.all_last _).1 all).1.symm
    · obtain ⟨y, hy, -⟩ := all 2 two
      cases (f.last_req.2.2 a e 2).symm.trans hy

theorem needsTest : NeedsTest := by
  refine ⟨fun W o x h => ?_, fun W o => ⟨G₀, ranged W, (plant W .test o {} 0).end' zero_mem (plant_ready ..),
    (plant_fit ..).resolve_right (not_not.2 rfl), plant_fails _ _ _ _⟩⟩
  obtain ⟨-, -, -, -, a, b, -⟩ := (honest_at x (.inr rfl) rfl).2.2 h
  exact ⟨a.2 (.inl rfl), (b (a.2 (.inl rfl))).2⟩

theorem other_key (s : Pair) : ∃ s' : Vec 5 ℤ, size s' ≤ 4 ∧ modq s' ≠ modq s.1 := by
  by_cases z : modq s.1 = 0
  · exact ⟨1, size_le_iff_abs.2 fun _ => by simp, by rw [z]; exact fun e => absurd (congrFun e 0) (by simp [modq])⟩
  · exact ⟨0, size_zero.trans_le (Nat.zero_le _), by rw [modq_zero]; exact Ne.symm z⟩
theorem check_parts : (∀ W o δ (x : End W .check o { shift := δ }), x.v.locked → x.v.mask = x.e.m) ∧
    ∀ W o δ (x : End W .none o { shift := δ }), ¬ o.holds → x.v.locked → W.G (.tag 0 x.v.check) = W.G (.tag 0 x.g.keys.2.2.2.1) ∧
      x.v.check = check W.a₀.2 (image W.a₀.2 W.s) (x.D + δ) (x.g.keys, setValues false W.a₀.2 W.s x.g.keys) := by
  refine ⟨fun W o δ x l => mask_of x l fun f _ _ _ hp t => ?_, fun W o δ x n l => ?_⟩
  · have ms := same_msg f (by rw [hp])
    exact f.opens t (congrArg _ ms) (.inr (by rw [Full.told, hp]; rfl)) (.inr (by rw [hp])) (.inr ms)
  · obtain ⟨f, rfl, hc, rfl, hp, -, r, -, e1, -, e3, -⟩ := x.locked_draws l
    obtain ⟨ok, op⟩ := r.resolve_left n
    have y : x.v.check = f.chk := by rewrite [e1]; exact congrArg (·.2.2) (if_neg n : f.y = _)
    rewrite [y, End.D, e3]
    refine ⟨(op.resolve_left (by rw [hc]; nofun)).trans (if_neg n), ?_⟩
    rw [f.chk_eq ok, f.D_eq, hp, Base.total, Bool.eq_false_iff.2 n]
end DealtWrap.Protocol.Witness

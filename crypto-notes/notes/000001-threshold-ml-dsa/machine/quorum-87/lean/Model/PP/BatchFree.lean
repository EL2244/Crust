import Model.PP.BatchMk
set_option linter.unusedSectionVars false
namespace E2E.PP.B
open Lean.Grind MM Fields Classical E2E.PE
open MM.Packed.Lay (nS nW baseW isrc iρb oS oU oX oE)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] Par.task Par.lay

section
variable (R : Par) (t : RunSt) (c0 : List Common)
noncomputable def sigW (ω : Om) : Nat → Nat → Bool := signOf R (secS R ω t)
noncomputable def aOf (c : Nat) : Nat := if h : ∃ a, a < R.K ∧ R.live c0 a = c then choose h else R.K
noncomputable def free (ω : Om) (φ : ΦB R.K R.f) : ΦB R.K R.f :=
  ((fun j e => signsAt R (sigW R t ω) false j e, fun j e => signsAt R (sigW R t ω) true j e),
   fun a u => if isM u then φ.2.1 a u else coinOf R (sigW R t ω) (a / R.kap) (a % R.kap) u,
   fun a s => if (R.candP c0 a).isSome then Fin.ofNat _ (candR R (sigW R t ω) (2 * (a / R.kap) + s) (a % R.kap)) else φ.2.2.1 a s,
   (fun n => Fin.ofNat _ (secW R ω t (oS R.task + n)).val,
    fun n => if R.inX (xb + n) then Fin.ofNat _ (secW R ω t (oX R.task + R.xNo (xb + n))).val else φ.2.2.2.1.2 n),
   fun a i m => Fin.ofNat _ (aX R t ω (hI R i) (3840 * R.live c0 a + m)).val,
   fun a i m k => ω.2.2 (hI R i, cF (R.live c0 a), m, k))
variable (ω : Om) (φ : ΦB R.K R.f)
noncomputable def newCoin (ι s x : Nat) : Bool :=
  if R.kap * ι + s < 80 ∧ ¬ isM x then tab2 φ.2.1 (R.kap * ι + s) x
  else if isM x ∧ (R.candP c0 (R.kap * ι + s)).isSome then (fR φ (R.kap * ι + s) (sideM x)).testBit (x - Index.oR (sideM x))
  else coinOf R (sigW R t ω) ι s x
noncomputable def newSg (n s : Nat) : Bool :=
  if h : ∃ y, Vs y ∧ npl R y = (n, s) then fSg φ (choose h).1 (choose h).2.1 (choose h).2.2
  else if 5600 * R.task.c ≤ n then newCoin R t c0 ω φ ((n - 5600 * R.task.c) / 356) s ((n - 5600 * R.task.c) % 356)
  else sigW R t ω n s
noncomputable def newBk (x : Bx) : Fin (2 ^ 128) :=
  if x.1 ∈ R.H0 ∧ aOf R c0 x.2.1 < R.K then fBk φ (aOf R c0 x.2.1) (R.H0.idxOf x.1) x.2.2.1 x.2.2.2 else ω.2.2 x
noncomputable def tF (j : Id) (n : Nat) : FP := (fUs φ (aOf R c0 (n / 3840)) (R.H0.idxOf j) (n % 3840) : FP)
def IsX (m : Nat) : Prop := ∃ n, R.inX n ∧ m = oX R.task + R.xNo n
noncomputable def exW (m : Nat) : FP := if h : IsX R m then (fEx φ (choose h - xb) : FP) else secW R ω t m
variable {R t c0} (G : CoreSpec R t c0) (W : ValSpec R c0)
noncomputable def solS : Nat → Nat → FP := W.mkS (secS R ω t) (exW R t ω φ) (newSg R t c0 ω φ) fun n => (fSh φ n : FP)
noncomputable def solW : Nat → FP := W.mkW (secS R ω t) (exW R t ω φ) (newSg R t c0 ω φ) fun n => (fSh φ n : FP)
noncomputable def tS : Nat → Nat → FP := G.fillS (secS R ω t) (secW R ω t) (solS (t := t) ω φ W) (solW (t := t) ω φ W)
noncomputable def tW : Nat → FP := G.fillW (secS R ω t) (secW R ω t) (solS (t := t) ω φ W) (solW (t := t) ω φ W)
noncomputable def tX (j : Id) (n : Nat) : FP :=
  if aOf R c0 (n / 3840) < R.K then
    (if j ∈ R.H0.take R.f then tF R c0 φ j n
     else if j = hI R R.f then aX R t ω j n + (tW ω φ G W (R.xAt n) - secW R ω t (R.xAt n)) -
        lsum (R.H0.take R.f) fun j' => tF R c0 φ j' n - aX R t ω j' n
     else aX R t ω j n)
  else aX R t ω j n
noncomputable def tQ0 (n : Nat) : Fq := secQ R ω t n +
  lsum (R.hon R.D) fun j => roundQ n (tX ω φ G W j n) (ditherB R t (newBk R c0 ω φ) j n) - aR R t ω j n
noncomputable def tQ : Nat → Fq := G.fillQ (secQ R ω t) (tQ0 ω φ G W)
noncomputable def mvB : Om := mkB G (tS ω φ G W) (tW ω φ G W) (tQ ω φ G W) (tX ω φ G W) (newBk R c0 ω φ) ω
end

variable {R : Par} (h : R.Ok) (hk : R.pk) {t : RunSt} {c0 : List Common} (G : CoreSpec R t c0) (W : ValSpec R c0)
  {ω : Om} {φ : ΦB R.K R.f}
theorem pair_aOf {c : Nat} (hc : aOf R c0 c < R.K) : R.live c0 (aOf R c0 c) = c := by
  unfold aOf at hc ⊢; split at hc
  · rename_i e; rw [dif_pos e]; exact (choose_spec e).2
  · omega
include h hk
theorem kap_pos : 0 < R.kap := Nat.pos_of_ne_zero hk.2
include W in
theorem live_lt {a : Nat} (ha : a < R.K) : R.live c0 a < R.task.Kc := W.live.1.lt a ((task_eq h hk).2.1 ▸ ha)
include W in
theorem aOf_pair {a : Nat} (ha : a < R.K) : aOf R c0 (R.live c0 a) = a := by
  have e : ∃ b, b < R.K ∧ R.live c0 b = R.live c0 a := ⟨a, ha, rfl⟩
  unfold aOf; rw [dif_pos e]
  have k := (task_eq h hk).2.1
  exact W.live.1.inj _ _ (by rw [k]; exact (choose_spec e).1) (by rw [k]; exact ha) (choose_spec e).2
omit h hk in
theorem newSg_npl {y : Bool × Nat × Nat} (hy : Vs y) : newSg R t c0 ω φ (npl R y).1 (npl R y).2 = fSg φ y.1 y.2.1 y.2.2 := by
  have e : ∃ y', Vs y' ∧ npl R y' = ((npl R y).1, (npl R y).2) := ⟨y, hy, rfl⟩
  unfold newSg; rw [dif_pos e, npl_inj R (choose_spec e).1 hy (choose_spec e).2]
theorem coin_newSg (ι s : Nat) {u : Nat} (hu : u < 356) : coinOf R (newSg R t c0 ω φ) ι s u = newCoin R t c0 ω φ ι s u := by
  unfold coinOf newSg
  rw [dif_neg fun ⟨y, hy, e⟩ => by have := (npl_lt h hk hy).1; rw [e] at this; simp only at this; omega, if_pos (by omega),
    show (5600 * R.task.c + (356 * ι + u) - 5600 * R.task.c) / 356 = ι by omega,
    show (5600 * R.task.c + (356 * ι + u) - 5600 * R.task.c) % 356 = u by omega]
omit h hk in
theorem mask_at {s j : Nat} (hs : s < 2) (hj : j < 34) : Index.oR s + j < 356 ∧ isM (Index.oR s + j) ∧ sideM (Index.oR s + j) = s := by
  unfold isM sideM Index.oR Index.oA; refine ⟨by omega, by omega, ?_⟩; split <;> omega
theorem candR_newSg (x s : Nat) : candR R (newSg R t c0 ω φ) x s =
    if (R.candP c0 (R.kap * (x / 2) + s)).isSome then fR φ (R.kap * (x / 2) + s) (x % 2) else candR R (sigW R t ω) x s := by
  unfold candR Index.wordR Sig.Circ.drop
  have k : ∀ j, j < 34 → coinOf R (newSg R t c0 ω φ) (x / 2) s (Index.oR (x % 2) + j) =
      if (R.candP c0 (R.kap * (x / 2) + s)).isSome then (fR φ (R.kap * (x / 2) + s) (x % 2)).testBit j
      else coinOf R (sigW R t ω) (x / 2) s (Index.oR (x % 2) + j) := fun j hj => by
    obtain ⟨m1, m2, m3⟩ := mask_at (s := x % 2) (by omega) hj
    rw [coin_newSg h hk _ _ m1, newCoin, if_neg fun y => y.2 m2, m3, Nat.add_sub_cancel_left]
    simp only [m2, true_and]
  rw [Sig.Circ.numN_congr k]
  split
  · rw [Sig.Circ.numN_testBit]; have := fR_lt φ (R.kap * (x / 2) + s) (x % 2); omega
  · rfl
theorem att_place {a : Nat} (ha : a < 80) : R.kap * (a / R.kap) + a % R.kap = a ∧ a % R.kap < R.kap ∧ a / R.kap < R.task.G := by
  obtain ⟨t1, t2, _⟩ := task_eq h hk
  have := R.task.coverT
  rw [t1, nKit] at this
  exact ⟨Nat.div_add_mod _ _, Nat.mod_lt _ (kap_pos h hk), Index.div_lt_of_lt_mul' (by omega)⟩
omit h hk in
theorem coin_lt {ι u : Nat} (hι : ι < R.task.G) (hu : u < 356) : 5600 * R.task.c + (356 * ι + u) < R.task.R := by
  unfold Index.Task.R; omega
theorem exW_off {m : Nat} (hm : ¬ (oX R.task ≤ m ∧ m < oE R.task)) : exW R t ω φ m = secW R ω t m :=
  dif_neg fun ⟨n, hn, e⟩ => hm (by have := ext_lt h hk hn; omega)
omit h hk in
theorem exW_on {n : Nat} (hn : R.inX n) : exW R t ω φ (oX R.task + R.xNo n) = (fEx φ (n - xb) : FP) := by
  have e : IsX R (oX R.task + R.xNo n) := ⟨n, hn, rfl⟩
  rw [exW, dif_pos e, xNo_inj (choose_spec e).1 hn (by have := (choose_spec e).2; omega)]
variable (g : Good R ω t c0)
include g
theorem new_bits (W : ValSpec R c0) : BitsOk R c0 (newSg R t c0 ω φ) := fun x hx s hs => by
  rw [candR_newSg h hk]
  split
  · rename_i c
    have := (cand_spec c).2 (x % 2) (by omega)
    rw [Index.divmod_div _ hs, Index.divmod_mod _ hs, Nat.div_add_mod] at this
    rw [this, Sig.iv_true (fR_lt φ _ _)]
  · exact W.bits _ _ g.rel x hx s hs
theorem sol_spec : TrueOn R c0 (solS (t := t) ω φ W) (solW (t := t) ω φ W) ∧
    SameRet R (secS R ω t) (solS (t := t) ω φ W) (secW R ω t) (solW (t := t) ω φ W) ∧
    (∀ n s, n < R.task.R → s < R.kap → signOf R (solS (t := t) ω φ W) n s = newSg R t c0 ω φ n s) ∧
    (∀ x, x < 3840 → solW (t := t) ω φ W (oS R.task + x) = (fSh φ x : FP)) ∧
    (∀ n s, FreeS R n → s < R.kap → solS (t := t) ω φ W n s = secS R ω t n s) ∧
    ∀ n, FreeW R c0 n → solW (t := t) ω φ W n = exW R t ω φ n := by
  obtain ⟨a, b, c⟩ := W.mk_true _ (exW R t ω φ) _ (fun n => (fSh φ n : FP)) (W.ext _ _ _ g.rel fun _ hn => exW_off h hk hn)
    (new_bits h hk g W)
  have o := oS_le R.task
  exact ⟨a, ⟨b.1, fun n hn => (b.2 n hn).trans (exW_off h hk (by have := hn.1; omega))⟩, c⟩
theorem t_target : G.Tg (secS R ω t) (secW R ω t) (secQ R ω t) (tS ω φ G W) (tW ω φ G W) (tQ ω φ G W) :=
  G.fill_target _ _ _ _ _ _ g.rel (sol_spec h hk W g).1 (sol_spec h hk W g).2.1
theorem tW_free {n : Nat} (hn : FreeW R c0 n) : tW ω φ G W n = exW R t ω φ n := by
  have := oS_le R.task
  rw [tW, G.fillW_low _ _ _ _ _ (.inl (by rcases hn with hn | hn <;> have := hn.1 <;> omega)), (sol_spec h hk W g).2.2.2.2.2 n hn]
theorem tW_ex {n : Nat} (hn : R.inX n) : tW ω φ G W (oX R.task + R.xNo n) = (fEx φ (n - xb) : FP) :=
  (tW_free h hk G W g (.inr ⟨Nat.le_add_right _ _, ext_lt h hk hn⟩)).trans (exW_on hn)
theorem tW_ret {n : Nat} (hn : RetW R n) : tW ω φ G W n = secW R ω t n := by
  rw [tW, G.fillW_low _ _ _ _ _ (.inr hn), (sol_spec h hk W g).2.1.2 n hn]
theorem tW_dead {n : Nat} (hn : n < 3840 * R.task.Kc) (hd : ¬ aOf R c0 (n / 3840) < R.K) :
    tW ω φ G W (R.xAt n) = secW R ω t (R.xAt n) := by
  obtain ⟨t1, t2, _⟩ := task_eq h hk
  refine (tW_free h hk G W g (.inl ⟨xAt_lt R hn, fun r j s u hs e => ?_⟩)).trans
    (exW_off h hk (by have := xAt_lt R hn; have := oX_le R.task; omega))
  refine R.task.audited_apart (live := R.live c0) (v := n / 3840) (g := n % 3840) (by omega) (Nat.mod_lt _ (by decide))
    (fun i hi x => hd ?_) u (t1 ▸ hs) e.symm
  rw [← x, aOf_pair h hk W (t2 ▸ hi)]; exact t2 ▸ hi
theorem tX_sum {n : Nat} (hn : n < 3840 * R.task.Kc) :
    lsum R.H0 (fun j => tX ω φ G W j n - aX R t ω j n) = tW ω φ G W (R.xAt n) - secW R ω t (R.xAt n) ∧
    ∀ j, j ∉ R.H0 → tX ω φ G W j n = aX R t ω j n := by
  by_cases c : aOf R c0 (n / 3840) < R.K
  · refine ⟨?_, fun j hj => ?_⟩
    · rw [H0_split h, lsum_append, lsum_cons, lsum_nil,
        lsum_congr (g := fun j => tF R c0 φ j n - aX R t ω j n) fun j hj => by simp only [tX, c, hj, if_true]]
      simp only [tX, c, last_not h, if_true, if_false]; grind
    · have a : j ∉ R.H0.take R.f := fun x => hj ((List.take_sublist _ _).subset x)
      have b : j ≠ hI R R.f := fun x => hj (x ▸ (hI_facts h (Nat.lt_succ_self _)).1)
      simp only [tX, c, a, b, if_true, if_false]
  · refine ⟨?_, fun j _ => by simp only [tX, c, if_false]⟩
    rw [tW_dead h hk G W g hn c, lsum_eq_zero fun j _ => by simp only [tX, c, if_false]; grind]; grind
omit h hk g in
theorem tQ_low {n : Nat} (hn : n < 3840 * R.task.Kc) : tQ ω φ G W n = tQ0 ω φ G W n := G.fillQ_low _ _ _ hn
theorem sums : Sums (R := R) (t := t) (tW ω φ G W) (tQ ω φ G W) (tX ω φ G W) (newBk R c0 ω φ) ω := by
  refine ⟨fun n hn => ?_, fun n hn => by rw [tQ_low G W hn, tQ0]; grind⟩
  obtain ⟨a, b⟩ := tX_sum h hk G W g (φ := φ) hn
  exact (lsum_subset (hon_nodup h) (H0_facts h).2.1 (H0_facts h).2.2 fun j _ hj => by rw [b j hj]; grind).trans a
theorem mvB_good : Good R (mvB ω φ G W) t c0 ∧ secS R (mvB ω φ G W) t = tS ω φ G W ∧ secW R (mvB ω φ G W) t = tW ω φ G W ∧
    secQ R (mvB ω φ G W) t = tQ ω φ G W := G.core_good _ _ _ _ _ g (t_target h hk G W g) (mkB_near G)
theorem round_stays {j : Id} {n : Nat} (hn : n < 3840 * R.task.Kc) (c : j ∉ R.H0 ∨ ¬ aOf R c0 (n / 3840) < R.K) :
    tX ω φ G W j n = aX R t ω j n ∧ ditherB R t (newBk R c0 ω φ) j n = aE R t ω j n ∧
    roundQ n (tX ω φ G W j n) (ditherB R t (newBk R c0 ω φ) j n) = aR R t ω j n := by
  have K := (task_eq h hk).2.2.2
  have a : tX ω φ G W j n = aX R t ω j n := c.elim ((tX_sum h hk G W g hn).2 j) fun c => by simp only [tX, c, if_false]
  have b : ditherB R t (newBk R c0 ω φ) j n = aE R t ω j n := by
    rw [aE_eq]; refine ditherB_congr (by omega) fun x e1 e2 => ?_
    unfold newBk; rw [if_neg fun y => c.elim (fun c => c (e1 ▸ y.1)) fun c => c (e2 ▸ y.2)]
  exact ⟨a, b, by rw [a, b, aR_eq]⟩
theorem tQ_eq {n : Nat} (hn : n < 3840 * R.task.Kc) : tQ ω φ G W n = secQ R ω t n +
    lsum R.H0 fun j => roundQ n (tX ω φ G W j n) (ditherB R t (newBk R c0 ω φ) j n) - aR R t ω j n := by
  rw [tQ_low G W hn, tQ0, lsum_subset (hon_nodup h) (H0_facts h).2.1 (H0_facts h).2.2 fun j _ hj => by
    rw [(round_stays h hk G W g hn (.inl hj)).2.2]; grind]
theorem mvB_X {j : Id} (hj : j ∈ R.hon R.D) {n : Nat} (hn : n < 3840 * R.task.Kc) : aX R t (mvB ω φ G W) j n = tX ω φ G W j n ∧
    aR R t (mvB ω φ G W) j n = roundQ n (tX ω φ G W j n) (ditherB R t (newBk R c0 ω φ) j n) := by
  have a : aX R t (mvB ω φ G W) j n = tX ω φ G W j n := mkB_X h hk G g (t_target h hk G W g) (sums h hk G W g) hj hn
  exact ⟨a, by rw [aR_eq, a]; rfl⟩
theorem mvB_send (hS : Struct R t c0) : SameSend R ω t (mvB ω φ G W) := by
  obtain ⟨p1, p2, p3⟩ := W.live
  refine mkB_send h hk G g (t_target h hk G W g) hS p2 (sums h hk G W g) fun c hc => ?_
  have d : ¬ aOf R c0 c < R.K := fun x => p3 _ x (by rw [pair_aOf x]; exact hc)
  have lt := p2.2.2.1 c hc
  refine ⟨fun m hm => ?_, fun x e => by unfold newBk; rw [if_neg fun y => d (e ▸ y.2)]⟩
  have d' : ¬ aOf R c0 ((3840 * c + m) / 3840) < R.K := by rwa [show (3840 * c + m) / 3840 = c by omega]
  refine ⟨tW_dead h hk G W g (by omega) d', ?_⟩
  rw [tQ_eq h hk G W g (by omega), lsum_eq_zero fun j _ => by rw [(round_stays h hk G W g (by omega) (.inr d')).2.2]; grind]; grind

end E2E.PP.B

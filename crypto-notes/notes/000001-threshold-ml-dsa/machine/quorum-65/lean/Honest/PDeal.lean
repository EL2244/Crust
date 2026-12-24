import Honest.PBase
/-! True sums give shares on polynomials, and true offsets give the targets of masks. -/
namespace E2E.Hon.P
open Lean.Grind MM Fields Classical E2E.PP
open MM.Index (rank cdiv)
open MM.Packed (outPoly Layout)
open MM.Packed.Lay
attribute [local instance] Semiring.natCast Ring.intCast

theorem getD_map_idxOf {α β : Type} [BEq α] [LawfulBEq α] {l : List α} {x : α} (hx : x ∈ l) (f : α → β) (r : List β) (d : β) :
    (l.map f ++ r).getD (l.idxOf x) d = f x := by
  have hi := List.idxOf_lt_length_of_mem hx
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_map]; exact hi), List.getElem?_map,
    List.getElem?_eq_getElem hi, List.getElem_idxOf]
  rfl
theorem getD_flat {α β : Type} (F : α → List β) {k g : Nat} (hg : g < k) (z : β) (hF : ∀ a, (F a).length = k) :
    ∀ (l : List α) (ι : Nat) (h : ι < l.length), (l.flatMap F).getD (k * ι + g) z = (F l[ι]).getD g z
  | a :: l, 0, _ => by
    rw [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, Snd.getD_left _ _ _ (by rw [hF]; exact hg)]; rfl
  | a :: l, ι + 1, h => by
    rw [List.flatMap_cons, show k * (ι + 1) + g = k + (k * ι + g) by rw [Nat.mul_succ]; omega, Snd.getD_right _ _ _ (hF a),
      getD_flat F hg z hF l ι (by simpa using h)]; rfl
theorem headD_getD {α : Type} (l : List α) (d : α) : l.headD d = l.getD 0 d := by cases l <;> rfl

section
variable {F : Type} [Field F] {pt : Id → F} {S G : List Id} {dg wd cnt : Nat}
theorem corrs_eq (st : Id → Id → Nat → F) (i : Id) : corrs pt G dg wd cnt st i =
    (corrIx G dg wd cnt i).map fun x => Packed.corr pt G (openSet G dg x.2) (fun a b => st a b x.2) i x.1 := by
  simp only [corrs, corrIx, List.map_flatMap, List.map_map, Function.comp_def]
theorem corrs_len (st : Id → Id → Nat → F) (i : Id) : (corrs pt G dg wd cnt st i).length = (corrIx G dg wd cnt i).length := by
  rw [corrs_eq, List.length_map]
theorem deal_gen (hS : S.Nodup) (hGS : G ⊆ S) (hG : Distinct pt G) (ho : ∀ x, Packed.Open G (openSet G dg x) dg) (hwd : 0 < wd)
    (s : Id → Id → Nat → F) (v : Id → Id → Id → Nat → F) (hv : ∀ i a b n, v i a b n = if a ≠ i ∧ b ≠ i then 0 else s a b n)
    (x : Id → List F) (hx : ∀ i ∈ S, ∃ r, x i = corrs pt G dg wd cnt (v i) i ++ r) {j : Id} (hj : j ∈ G) {m : Nat} (hm : m < cnt) :
    pshare pt S G dg wd cnt (v j) (sums pt S G dg wd cnt x j) j m =
      outPoly pt S G (openSet G dg (m / wd)) (fun a b => s a b (m / wd)) (m % wd) (pt j) := by
  have e1 : ∀ i, (fun b => v i i b (m / wd)) = fun b => s i b (m / wd) := fun i => funext fun b => by rw [hv]; simp
  have e2 : ∀ i k, v k i k (m / wd) = s i k (m / wd) := fun i k => by rw [hv]; simp
  rw [← (Packed.deal_correct hS hGS hG (ho (m / wd)) (fun a b => s a b (m / wd)) (m % wd)).2 j hj]
  unfold pshare Packed.share
  simp only [e1, e2]
  congr 1
  split
  · rename_i hB
    have hm' : m ∈ summed G dg wd cnt j := by simp [summed, hm, hB]
    have := getD_map_idxOf hm' (fun n => lsum S fun i => if j ∈ Packed.corrSet G (openSet G dg (n / wd)) i then
      pt i ^ (n % wd) * (x i).getD ((corrIx G dg wd cnt i).idxOf (j, n / wd)) 0 else 0) [] 0
    rw [List.append_nil] at this
    unfold sums Packed.corrSum
    rw [this]
    refine lsum_congr fun i hi => ?_
    split
    · rename_i hc
      obtain ⟨r, er⟩ := hx i hi
      have hin : (j, m / wd) ∈ corrIx G dg wd cnt i := by
        simp only [corrIx, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨j, hj, m / wd, ⟨Index.div_lt_cdiv hwd hm, hc⟩, rfl⟩
      rw [er, corrs_eq, getD_map_idxOf hin]
      simp only [Packed.corr, e1]
      rw [congrFun (e1 i) j]
    · rfl
  · rfl
end

/-- The true streams of the deals and of the masks. -/
def strT (R : Par) (ω : Om) : Packed.Streams FP Id (Packed.Lay.A R.task) (D R.task) :=
  (fun a i j => match a with | .inl x => sP ω (.point false) i j x | .inr x => sP ω (.point true) i j x,
   fun d i j => sP ω (.deal false) i j d)
theorem str1 (R : Par) (ω : Om) (i : Id) (a) : (R.strms (vw ω i)).1 a i = (strT R ω).1 a i := by
  funext j; cases a <;> simp [Par.strms, strT, vw_p]
theorem str2 (R : Par) (ω : Om) (i : Id) (d) : (R.strms (vw ω i)).2 d i = (strT R ω).2 d i ∧
    ∀ k, (R.strms (vw ω i)).2 d k i = (strT R ω).2 d k i :=
  ⟨funext fun j => by simp [Par.strms, strT, vw_p], fun k => by simp [Par.strms, strT, vw_p]⟩
theorem zp_eq (R : Par) (ω : Om) (i : Id) (d) : (R.lay []).X.dp (R.strms (vw ω i)) i = (R.lay []).X.dp (strT R ω) i ∧
    (R.lay []).X.zp (R.strms (vw ω i)) d i = (R.lay []).X.zp (strT R ω) d i := by
  have e : (R.lay []).X.dp (R.strms (vw ω i)) i = (R.lay []).X.dp (strT R ω) i := by
    funext a; unfold Packed.Sys.dp; rw [str1]
  exact ⟨e, by unfold Packed.Sys.zp; rw [e, (str2 R ω i d).1]⟩

variable {R : Par} {A : Mat} {ω : Om} {key : Id → Vec} {sd : Side} (H : Hyp R sd)
include H
theorem deal_eq {i : Id} (hi : i ∈ R.places) : deal (hs R A ω key sd) i = R.pDeal (vw ω i) i := by
  unfold deal
  rw [headD_getD, msg_at H (by omega), if_pos hi, send_give, if_pos (by simp)]
theorem first_prv (j : Id) : ((tr R A ω key sd j).headD .nil).prv.gS =
      sums ptP R.places R.places R.task.fb R.task.wd R.task.n0 (fun i => (deal (hs R A ω key sd) i).p) j ∧
    ((tr R A ω key sd j).headD .nil).prv.gW =
      ⟨sums ptP R.places R.S R.f R.task.wd R.task.n1 (fun i => (deal (hs R A ω key sd) i).p.drop (len0 R i)) j,
       sums ptQ R.places R.S R.f R.task.wd R.task.n2 (fun i => (deal (hs R A ω key sd) i).q) j⟩ := by
  have e : deal ((hs R A ω key sd).take (0 + 1)) = deal (hs R A ω key sd) := by
    funext i; unfold deal; rw [headD_take _ _ (Nat.le_refl _)]
  rw [headD_getD, rep_at R A ω key sd (r := 0) (by omega)]
  simp only [prv, (last_take R A ω key sd (r := 0) (by omega)).1, e, H.pk, not_true_eq_false, if_false, if_true]
  exact ⟨trivial, trivial⟩
theorem S_nd : R.S.Nodup := (pl_nodup H.ok H.pk).sublist (List.sublist_append_left _ _)
theorem d_poly (m : Nat) : IsPoly (R.task.fb + 1) (d0 R ω m) ∧ IsPoly (R.f + 1) (d1 R ω m) ∧ IsPoly (R.f + 1) (d2 R ω m) :=
  ⟨Packed.outPoly_isPoly (openS H.ok H.pk _) _ _ _, Packed.outPoly_isPoly (openW H.ok H.pk _) _ _ _,
    Packed.outPoly_isPoly (openW H.ok H.pk _) _ _ _⟩
theorem deal_S {j : Id} (hj : j ∈ R.places) {m : Nat} (hm : m < R.task.n0) :
    pshare ptP R.places R.places R.task.fb R.task.wd R.task.n0 ((vw ω j).s.p (.point false)) ((tr R A ω key sd j).headD .nil).prv.gS j m =
      d0 R ω m (ptP j) := by
  rw [(first_prv H j).1]
  exact deal_gen (pl_nodup H.ok H.pk) (fun _ h => h) (sepP H.ok H.pk).party (openS H.ok H.pk) R.task.wd_pos (sP ω (.point false))
    (fun i => (vw ω i).s.p (.point false)) (fun i a b n => vw_p ω i _ a b n) _
    (fun i hi => ⟨_, by rw [deal_eq H hi]; unfold Par.pDeal; exact List.append_assoc _ _ _⟩) hj hm
theorem deal_W {j : Id} (hj : j ∈ R.S) {m : Nat} (hm : m < R.task.n1) :
    pshare ptP R.places R.S R.f R.task.wd R.task.n1 ((vw ω j).s.p (.point true)) ((tr R A ω key sd j).headD .nil).prv.gW.p j m = d1 R ω m (ptP j) := by
  rw [(first_prv H j).2]
  exact deal_gen (pl_nodup H.ok H.pk) S_sub ((sepP H.ok H.pk).party.subset (S_nd H) S_sub) (openW H.ok H.pk) R.task.wd_pos (sP ω (.point true))
    (fun i => (vw ω i).s.p (.point true)) (fun i a b n => vw_p ω i _ a b n) _
    (fun i hi => ⟨_, by
      rw [deal_eq H hi]; unfold Par.pDeal len0
      dsimp only
      rw [List.append_assoc]; exact List.drop_left' (corrs_len _ _)⟩) hj hm
theorem deal_Q {j : Id} (hj : j ∈ R.S) {m : Nat} (hm : m < R.task.n2) :
    pshare ptQ R.places R.S R.f R.task.wd R.task.n2 ((vw ω j).s.q (.point true)) ((tr R A ω key sd j).headD .nil).prv.gW.q j m = d2 R ω m (ptQ j) := by
  rw [(first_prv H j).2]
  exact deal_gen (pl_nodup H.ok H.pk) S_sub ((distQ H.ok H.pk).subset (S_nd H) S_sub) (openW H.ok H.pk) R.task.wd_pos (sQ ω (.point true))
    (fun i => (vw ω i).s.q (.point true)) (fun i a b n => vw_q ω i _ a b n) _
    (fun i hi => ⟨[], by rw [deal_eq H hi, List.append_nil]; rfl⟩) hj hm
theorem out_eq' (h : Nat) : (R.lay []).X.out R.places (strT R ω) h = fun a => dOut R ω a h := by
  funext a
  cases a with
  | inl x => rfl
  | inr x =>
    have e : R.places.take R.task.w = R.S := by rw [(task_eq H.ok H.pk).2.2.2.2, take_w]
    show outPoly ptP R.places (R.places.take R.task.w) _ _ _ = _
    rw [e]; rfl
theorem mask {μ : Nat} (hμ : μ < R.task.wd * nD R.task) : ∃ Z : FP → FP, IsPoly R.places.length Z ∧
    (∀ j ∈ R.places, Z (ptP j) = R.zAt (vw ω j) j μ) ∧ ∀ g, g < R.kap → Z (slP g) = tgt R ω μ g + off R (hs R A ω key sd) μ g := by
  have hX := X_ok H.ok H.pk []
  have hι : μ / R.task.wd < nD R.task := Nat.div_lt_of_lt_mul hμ
  have nd := pl_nodup H.ok H.pk
  refine ⟨(R.lay []).X.zpoly R.places (strT R ω) (D0 R.task (μ / R.task.wd)) (μ % R.task.wd),
    Packed.Sys.zpoly_isPoly hX (fun _ h => h) _ _ _, fun j hj => ?_, fun g hg => ?_⟩
  · have z := Packed.Sys.zsh_eq hX (H := R.places) nd (fun _ h => h) (strT R ω) (D0 R.task (μ / R.task.wd)) (μ % R.task.wd) hj
    have eb : Packed.Sys.bad (R.lay []).X.S R.places = [] := by
      show Packed.Sys.bad R.places R.places = []
      simp [Packed.Sys.bad]
    rw [eb, lsum_nil] at z
    have e : R.zAt (vw ω j) j μ = (R.lay []).X.zsh (strT R ω) (D0 R.task (μ / R.task.wd)) (μ % R.task.wd) j := by
      unfold Par.zAt Packed.Sys.zsh
      exact lsum_congr fun i _ => by rw [(zp_eq R ω j _).2, (str2 R ω j _).2]
    rw [e, z]
    show _ = _ + 0
    exact (AddCommMonoid.add_zero _).symm
  · have x := Packed.Sys.extraction hX R.places (strT R ω) (D0 R.task (μ / R.task.wd)) (μ % R.task.wd) g
    rw [out_eq' H] at x
    refine x.trans ?_
    unfold tgt
    congr 1
    unfold off
    split
    · rename_i g0; rw [g0]; exact Packed.Sys.off_zero hX _ _ _ _
    · rename_i g0
      unfold Packed.Sys.off
      refine lsum_congr fun i hi => ?_
      rw [deal_eq H hi]
      unfold Par.pDeal
      dsimp only
      rw [Snd.getD_right _ _ _ (by rw [List.length_append, corrs_len, corrs_len]; rfl),
        getD_flat _ (k := R.kap - 1) (by omega) _ (fun d => by simp [tab]) _ _ (by rw [List.length_finRange]; exact hι),
        Snd.tab_getD _ _ (by omega), show g - 1 + 1 = g by omega]
      have ed : (List.finRange (nD R.task))[μ / R.task.wd]'(by rw [List.length_finRange]; exact hι) = D0 R.task (μ / R.task.wd) :=
        Fin.ext (by rw [Layout.D0_val hι]; simp)
      rw [ed]
      unfold Packed.Sys.offs
      rw [(zp_eq R ω i (D0 R.task (μ / R.task.wd))).1, (zp_eq R ω i _).2]
      rfl
omit H in
theorem X_T (d : D R.task) (g : Nat) (p : Packed.Lay.A R.task → FP → FP) : (R.lay []).X.T d g p =
    if d.1 < R.task.nmx then Packed.mix 8 ((2 : FP) ^ 8)⁻¹
      (Packed.unit slP R.task.c (fun r => A0 R.task (R.task.c * (d.1 / R.task.c) + r)) p) (R.task.c * g + d.1 % R.task.c)
    else if d.1 < R.task.nmx + R.task.nun then p (A1 R.task (R.task.κ * (d.1 - R.task.nmx) + g)) (slP 0) else 0 := rfl
theorem tgt_mx {p : Nat} (hp : p < R.task.b) (g : Nat) : tgt R ω (R.task.mx p) g = Packed.mix 8 ((2 : FP) ^ 8)⁻¹
    (fun e => d0 R ω (R.task.mx (R.task.c * (p / R.task.c) + e % R.task.c)) (slP (e / R.task.c))) (R.task.c * g + p % R.task.c) := by
  have c0 := R.task.c_pos
  have w0 := R.task.wd_pos
  have hu : p / R.task.c < 11 * R.task.K := Nat.div_lt_of_lt_mul (R.task.b_eqc ▸ hp)
  have lt : ∀ r, r < R.task.c → R.task.c * (p / R.task.c / R.task.wd) + r < R.task.nmx := fun r hr =>
    Layout.unit_lt (x := p / R.task.c % R.task.wd) (by rw [Nat.div_add_mod]; exact hu) hr
  have m := R.task.mx_dealing (u := p / R.task.c) (Nat.mod_lt p c0)
  rw [Nat.div_add_mod] at m
  have l1 := lt _ (Nat.mod_lt p c0)
  have n0 : R.task.nmx ≤ a0 R.task := by
    have a := Index.le_mul_cdiv R.task.n0 w0
    have b : R.task.wd * R.task.nmx ≤ R.task.n0 := by rw [n0_eq]; omega
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans b a) w0
  unfold tgt
  rw [X_T, m.1, m.2, Layout.D0_val (by unfold nD; omega), if_pos l1, Index.divmod_div _ (Nat.mod_lt p c0),
    Index.divmod_mod _ (Nat.mod_lt p c0)]
  congr 1
  funext e
  have he := Nat.mod_lt e c0
  have m' := R.task.mx_dealing (u := p / R.task.c) he
  have l2 := lt _ he
  unfold Packed.unit d0 A0 dOut
  rw [m'.1, m'.2]
  simp only [Nat.mod_eq_of_lt (show R.task.c * (p / R.task.c / R.task.wd) + e % R.task.c < a0 R.task by omega)]
theorem tgt_un {n g : Nat} (hn : n < R.task.wd * R.task.nun) (hg : g < R.kap) :
    tgt R ω (R.task.wd * R.task.nmx + n) g = d1 R ω (R.task.un n g) 0 := by
  have w0 := R.task.wd_pos
  have hg' : g < R.task.κ := by rw [kap_eq H.ok H.pk]; exact hg
  have h1 : n / R.task.wd < R.task.nun := Nat.div_lt_of_lt_mul hn
  have u := Layout.un_divmod (T := R.task) n (g := g)
  have l : R.task.un n g / R.task.wd < a1 R.task := Index.div_lt_cdiv w0 (by
    have := R.task.un_lt hn hg'
    unfold Index.Task.n1; omega)
  have g1 : ¬ R.task.nmx + n / R.task.wd < R.task.nmx := Nat.not_lt.2 (Nat.le_add_right _ _)
  have g2 : R.task.nmx + n / R.task.wd < R.task.nmx + R.task.nun := Nat.add_lt_add_left h1 _
  unfold tgt
  rw [X_T, Nat.mul_add_div w0, Nat.mul_add_mod, Layout.D0_val (Nat.lt_of_lt_of_le g2 (Nat.le_add_right _ _)), if_neg g1, if_pos g2,
    Nat.add_sub_cancel_left, slP_zero, ← u.1]
  unfold d1 A1 dOut
  simp only [Nat.mod_eq_of_lt l, u.2]
theorem tgt_zero {μ : Nat} (h1 : R.task.wd * (R.task.nmx + R.task.nun) ≤ μ) (h2 : μ < R.task.wd * nD R.task) (g : Nat) : tgt R ω μ g = 0 := by
  have a : R.task.nmx + R.task.nun ≤ μ / R.task.wd := (Nat.le_div_iff_mul_le R.task.wd_pos).2 (by rw [Nat.mul_comm]; exact h1)
  unfold tgt
  rw [X_T, Layout.D0_val (Nat.div_lt_of_lt_mul h2), if_neg (by omega), if_neg (by omega)]
end E2E.Hon.P

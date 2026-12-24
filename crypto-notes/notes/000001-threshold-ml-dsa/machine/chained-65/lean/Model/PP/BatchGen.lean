import Model.PP.Lay
import Model.PP.Carry
import Model.PE.Late
set_option linter.unusedSectionVars false
namespace E2E.PP.B
open Lean.Grind MM Fields Classical E2E.PE
open MM.Packed.Lay (nS nW baseW isrc iρb oS oU oX oE)
attribute [local instance] Semiring.natCast Ring.intCast

theorem wt_ellB {p : Nat} [FermatPrime p] (hp : 256 < p) {R : Par} (h : R.Ok) :
    lsum (R.hon R.D) (fun j => R.wt (placePt : Id → Zp p) j * ell placePt R.cOld (placePt j)) = 1 := by
  have e := interp_poly (distinct_sub h hp (D_nodup h) (D_sub h)) (ell_isPoly (placePt : Id → Zp p) R.cOld)
    (by have := h.S_cor; have := D_len h; omega) 0
  rw [ell_zero fun c _ => placePt_ne hp c] at e
  rw [← e]; unfold interp
  rw [lsum_subset (m := R.hon R.D) (D_nodup h) ((D_nodup h).filter fun i => !R.C i) (fun i hi => (mem_hon.1 hi).1) fun i hi hn => by
    have hc : R.C i = true := by
      cases c : R.C i
      · exact absurd (mem_hon.2 ⟨hi, c⟩) hn
      · rfl
    simp only [ell_pt _ (mem_cOld h (D_sub h hi) hc)]; grind]
  exact lsum_congr fun j hj => by unfold Par.wt; rw [if_pos (mem_hon.1 hj).1]

theorem padAt_mix {F : Type} [Field F] {C link : Id → Bool} {alt : Id → Alt} {i : Id} {t t' : Ix → F} (kn : Amt F) {l : Lab} (e : ∀ x : Ix, x.2.1 = l → t x = t' x)
    (G : List Id) (n : Nat) : padAt (mix C link alt i t kn) l G i n = padAt (mix C link alt i t' kn) l G i n := by
  unfold padAt; congr 1; funext a b
  unfold mix rdS
  by_cases c : n < 2 ^ 22
  · simp only [dif_pos c]; rw [e _ rfl]
  · simp only [dif_neg c]
theorem headD_take {α : Type} (l : List α) {r : Nat} (hr : r ≠ 0) (d : α) : (l.take r).headD d = l.headD d := by
  cases r with
  | zero => exact absurd rfl hr
  | succ r => cases l <;> rfl

section
variable {K f : Nat} (φ : ΦB K f)
def fSg (two : Bool) (j e : Nat) : Bool := if two then tab2 φ.1.2 j e else tab2 φ.1.1 j e
def fR (a s : Nat) : Nat := if h : a < 80 then (ofFin (φ.2.2.1 ⟨a, h⟩) 0 s).val else 0
def fSh (n : Nat) : Nat := (ofFin φ.2.2.2.1.1 0 n).val
def fEx (n : Nat) : Nat := (ofFin φ.2.2.2.1.2 0 n).val
def fUs (a i m : Nat) : Nat := if h : a < K ∧ i < f then (ofFin (φ.2.2.2.2.1 ⟨a, h.1⟩ ⟨i, h.2⟩) 0 m).val else 0
def fBk (a i : Nat) (m : Fin 2816) (k : Fin 21) : Fin (2 ^ 128) :=
  if h : a < K ∧ i < f + 1 then φ.2.2.2.2.2 ⟨a, h.1⟩ ⟨i, h.2⟩ m k else 0
theorem ofFin_ltB {α : Type} {n : Nat} (v : Fin n → α) (z : α) {i : Nat} (h : i < n) : ofFin v z i = v ⟨i, h⟩ := dif_pos h
theorem tab2_lt {n m : Nat} (v : Fin n → Fin m → Bool) {j e : Nat} (hj : j < n) (he : e < m) : tab2 v j e = v ⟨j, hj⟩ ⟨e, he⟩ := by
  unfold tab2; rw [dif_pos hj, ofFin_ltB _ _ he]
theorem fR_lt (a s : Nat) : fR φ a s < 16291530649 := by unfold fR; split; exact Fin.isLt _; decide
theorem fUs_lt (a i m : Nat) : fUs φ a i m < 16291530649 := by unfold fUs; split; exact Fin.isLt _; decide
end

def hI (R : Par) (i : Nat) : Id := R.H0.getD i 0
def cF (c : Nat) : Fin 64 := Fin.ofNat 64 c
section
variable {R : Par} (h : R.Ok)
include h
theorem H0_facts : R.H0.length = R.f + 1 ∧ R.H0.Nodup ∧ R.H0 ⊆ R.hon R.D := by
  have a := hon_len h (D_nodup h) (D_sub h); have b := D_len h
  exact ⟨by simp only [Par.H0, List.length_take]; omega, ((D_nodup h).filter _).sublist (List.take_sublist _ _),
    (List.take_sublist _ _).subset⟩
theorem hon_nodup : (R.hon R.D).Nodup := (D_nodup h).filter _
theorem H0_split : R.H0 = R.H0.take R.f ++ [hI R R.f] := by
  have a := (H0_facts h).1
  rw [hI, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, List.take_append_getElem,
    List.take_of_length_le (by omega)]
theorem last_not : hI R R.f ∉ R.H0.take R.f := fun x => by
  have a := (H0_facts h).2.1
  rw [H0_split h, List.nodup_append] at a
  exact a.2.2 _ x _ (List.mem_singleton.2 rfl) rfl
theorem hI_facts {i : Nat} (hi : i < R.f + 1) : hI R i ∈ R.H0 ∧ R.H0.idxOf (hI R i) = i ∧ (i < R.f → hI R i ∈ R.H0.take R.f) := by
  obtain ⟨a, b, _⟩ := H0_facts h
  have e : hI R i = R.H0[i] := by rw [hI, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [e]
  exact ⟨List.getElem_mem _, b.idxOf_getElem _ _, fun x => List.mem_take_iff_getElem.2 ⟨i, by omega, rfl⟩⟩
theorem of_mem_H0 {j : Id} (hj : j ∈ R.H0) : R.H0.idxOf j < R.f + 1 ∧ hI R (R.H0.idxOf j) = j := by
  have a := List.idxOf_lt_length_of_mem hj
  refine ⟨(H0_facts h).1 ▸ a, ?_⟩
  rw [hI, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a, Option.getD_some, List.getElem_idxOf]
theorem of_mem_take {j : Id} (hj : j ∈ R.H0.take R.f) : R.H0.idxOf j < R.f := by
  have a := of_mem_H0 h ((List.take_sublist _ _).subset hj)
  have : R.H0.idxOf j ≠ R.f := fun e => last_not h (by rw [← e, a.2, e]; exact hj)
  omega
theorem lsum_H0 {F : Type} [Field F] (g : Id → F) : lsum R.H0 g = Sig.sumTo (R.f + 1) fun i => g (hI R i) := by
  rw [← Pg.lsum_range, ← lsum_map (List.range _) (hI R) g]
  congr 1
  apply List.ext_getElem (by simp [(H0_facts h).1])
  intro i h1 h2
  simp [hI, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
theorem honD_honS {j : Id} (hj : j ∈ R.hon R.D) : j ∈ R.hon R.S := mem_hon.2 ⟨D_sub h (mem_hon.1 hj).1, (mem_hon.1 hj).2⟩
end
section
variable {R : Par} {t : RunSt}
theorem aE_eq (ω : Om) (j : Id) (n : Nat) : aE R t ω j n = ditherB R t ω.2.2 j n := rfl
theorem partOf_congr (p : Lighter.Part) {σ τ : Nat → Nat → Bool} (k : ∀ j e, j < p.n → e ≤ p.signs → σ j e = τ j e) :
    partOf p σ = partOf p τ := by
  unfold partOf
  congr 1
  · funext j; split
    · rw [k j _ ‹_› (Nat.le_refl _)]
    · rfl
  · funext j; split
    · rename_i hj
      unfold Lighter.Part.entry
      congr 1
      refine Sig.sumTo_congr fun i hi => ?_
      rw [k j i hj (by unfold Lighter.Part.signs; omega), Sig.sumTo_congr (g := fun e => (p.rows.getD e []).getD i 0 * sgn (τ j (p.a.length + e)))
        fun e he => by rw [k j _ hj (by unfold Lighter.Part.signs; omega)]]
    · rfl
theorem part_sizes : rowL.p1.n = 40960 ∧ rowL.p1.signs = 8 ∧ rowL.p2.n = 49152 ∧ rowL.p2.signs = 13 := by decide
/-- The places of the masks among the bits of a coin, and their side. -/
def isM (x : Nat) : Prop := (169 ≤ x ∧ x < 203) ∨ 322 ≤ x
instance (x : Nat) : Decidable (isM x) := by unfold isM; infer_instance
def sideM (x : Nat) : Nat := if x < 203 then 0 else 1
theorem sumN_congr {n : Nat} {f g : Nat → Nat} (k : ∀ i, i < n → f i = g i) : Sig.sumTo n f = Sig.sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => show Sig.sumTo n f + f n = Sig.sumTo n g + g n; rw [ih fun i hi => k i (by omega), k n (by omega)]
theorem kitOf_congr {σ τ : Nat → Bool} {r r' : Nat → Nat} (k : ∀ m, m < 356 → ¬ isM m → σ m = τ m) (e : ∀ s, s < 2 → r s = r' s) :
    kitOf σ r = kitOf τ r' := by
  unfold kitOf
  congr 1
  · exact Sig.Circ.numN_congr fun j hj => k j (by omega) (by unfold isM; omega)
  · funext s; split
    · unfold Index.fineW
      rw [show Index.wordA σ s = Index.wordA τ s from Sig.Circ.numN_congr fun j hj =>
          k _ (by unfold Index.oA; omega) (by unfold isM Index.oA; omega),
        sumN_congr (n := 3) (f := Index.wordV σ s) (g := Index.wordV τ s) fun i hi => Sig.Circ.numN_congr fun j hj =>
          k _ (by unfold Index.oA; omega) (by
            have : s = 0 ∨ s = 1 := by omega
            unfold isM Index.oA; rcases this with rfl | rfl <;> omega)]
    · rfl
  · funext s; split
    · exact e s ‹_›
    · rfl
theorem ditherB_eq (bk : Bx → Fin (2 ^ 128)) (j : Id) {c : Nat} (hc : c < 64) (m : Fin 2816) :
    ditherB R t bk j (2816 * c + m) = ditherL R.f m fun k => Sig.gauss gaussM (ofFin (fun k => bk (j, cF c, m, k)) 0 k).val := by
  have e1 : (2816 * c + m.val) % 2816 = m.val := by omega
  have e2 : (2816 * c + m.val) / 2816 = c := by omega
  have e3 : cF c = ⟨c, hc⟩ := Fin.ext (Nat.mod_eq_of_lt hc)
  simp only [ditherB, aE, Par.dither, Par.viewAt, view, e1, e2, e3]
  congr 1; funext k; congr 1
  unfold ofFin
  by_cases x : k < 21
  · rw [dif_pos ⟨hc, m.isLt, x⟩, dif_pos x]
  · rw [dif_neg (fun y => x y.2.2), dif_neg x]; rfl
theorem ditherB_congr {bk bk' : Bx → Fin (2 ^ 128)} {j : Id} {n : Nat} (hn : n < 2816 * 64)
    (e : ∀ x : Bx, x.1 = j → x.2.1.val = n / 2816 → bk x = bk' x) : ditherB R t bk j n = ditherB R t bk' j n := by
  have a : n = 2816 * (n / 2816) + (⟨n % 2816, Nat.mod_lt _ (by omega)⟩ : Fin 2816) := (Nat.div_add_mod n 2816).symm
  rw [a, ditherB_eq _ _ (by omega), ditherB_eq _ _ (by omega)]
  congr 1; funext k; congr 3; funext k
  exact e _ rfl (Nat.mod_eq_of_lt (by omega))
theorem fp_val (x : FP) : (((Fin.ofNat 16291530649 x.val).val : Nat) : FP) = x := by
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt x.val_lt]; exact Sig.ZP.natCast_val x
end

section
variable {R : Par} (h : R.Ok) (hk : R.pk)
include h hk
theorem K_facts : R.K = 32 := (h.K_ok hk.1).1
theorem task_eq : R.task.κ = R.kap ∧ R.task.K = R.K ∧ R.task.k = R.K / 4 ∧ R.task.Kc ≤ 40 := by
  have a := K_facts h hk
  obtain ⟨p1, p2, _⟩ := h.P_ok hk
  have e : R.task.κ = R.kap ∧ R.task.k = R.K / 4 := by
    unfold Par.task; rw [dif_pos ⟨h.f_pos, p1, p2, h.S_len, by omega⟩]; exact ⟨rfl, rfl⟩
  have e' : R.task.K = R.K := by unfold Index.Task.K; omega
  refine ⟨e.1, e', e.2, ?_⟩
  unfold Index.Task.Kc Index.Task.Ka; omega
end
theorem ext_lt {R : Par} (h : R.Ok) (hk : R.pk) {n : Nat} (hn : R.inX n) : oX R.task + R.xNo n < oE R.task := by
  have a := K_facts h hk
  obtain ⟨p1, p2, _⟩ := h.P_ok hk
  have w : R.task.w = R.S.length := by unfold Par.task; rw [dif_pos ⟨h.f_pos, p1, p2, h.S_len, by omega⟩]
  have := xNo_lt hn
  rw [← (task_eq h hk).2.1, ← w] at this
  unfold oE oX; omega
theorem ext_onto {R : Par} (h : R.Ok) (hk : R.pk) {m : Nat} (h1 : oX R.task ≤ m) (h2 : m < oE R.task) :
    ∃ n, R.inX n ∧ m = oX R.task + R.xNo n := by
  have a := K_facts h hk
  obtain ⟨p1, p2, _⟩ := h.P_ok hk
  have w : R.task.w = R.S.length := by unfold Par.task; rw [dif_pos ⟨h.f_pos, p1, p2, h.S_len, by omega⟩]
  have wl : R.S.length ≤ 128 := w ▸ Nat.le_trans R.task.hwm (PP.m_le h hk)
  have l : m - oX R.task < 24 * (10 + 60 * R.S.length) := by
    have : oE R.task = oX R.task + nExt R.task.K R.task.w := rfl
    rw [(task_eq h hk).2.1, w, nExt, nPh] at this; omega
  generalize hD : 10 + 60 * R.S.length = D at l
  have D0 : 0 < D := by omega
  have q := Nat.mod_lt (m - oX R.task) D0
  have d := Nat.div_add_mod (m - oX R.task) D
  have e1 : (xb + (8192 * ((m - oX R.task) / D) + (m - oX R.task) % D) - xb) / 8192 = (m - oX R.task) / D := by omega
  have e2 : (xb + (8192 * ((m - oX R.task) / D) + (m - oX R.task) % D) - xb) % 8192 = (m - oX R.task) % D := by omega
  refine ⟨xb + (8192 * ((m - oX R.task) / D) + (m - oX R.task) % D), ?_, ?_⟩
  · simp only [Par.inX, nPh, e1, e2, hD, decide_eq_true_eq]
    exact ⟨Nat.le_add_right _ _, (Nat.div_lt_iff_lt_mul D0).2 l, q⟩
  · simp only [Par.xNo, e1, e2, hD]; omega
theorem oX_le (T : Index.Task) : oS T + 2816 ≤ oX T ∧ oX T ≤ oE T := by unfold oE oX oU; omega
theorem oS_le (T : Index.Task) : oS T + 2816 ≤ oE T ∧ oE T + 8 ≤ baseW T ∧ baseW T ≤ nW T ∧ 2816 * T.Kc ≤ T.n2 := by
  unfold oE oU baseW nW Index.Task.n2 baseW Index.Task.n1 oS; omega
theorem xAt_lt (R : Par) {n : Nat} (hn : n < 2816 * R.task.Kc) : R.xAt n < oS R.task :=
  R.task.xhat_lt (by omega) (Nat.mod_lt _ (by decide))
theorem onW_take (R : Par) (v : View) (i : Id) (tr : List Reply) {r : Nat} (hr : r ≠ 0) {n : Nat} (hn : n < baseW R.task) :
    R.onW v i (tr.take r) n = R.onW v i tr n := by
  simp only [Par.onW, Packed.Layout.srcWN, if_pos hn, headD_take tr hr]
theorem onQ_take (R : Par) (v : View) (i : Id) (tr : List Reply) {r : Nat} (hr : r ≠ 0) : R.onQ v i (tr.take r) = R.onQ v i tr := by
  funext n; simp only [Par.onQ, headD_take tr hr]
theorem rowP_congr {F : Type} [Field F] {R : Par} {cs : List Common} (ok : R.pDrawOk (R.pDraw cs).1 (R.pDraw cs).2) {x y : Nat → F}
    (e : ∀ c ∈ (R.pDraw cs).1, ∀ m, m < 2816 → x (2816 * c + m) = y (2816 * c + m)) : R.rowP cs x = R.rowP cs y := by
  funext j
  unfold Par.rowP
  refine lsum_congr fun n hn => ?_
  have hn := List.mem_range.1 hn
  have hl : n / 2816 < (R.pDraw cs).1.length := by rw [ok.2.1]; omega
  split
  · refine e _ ?_ _ (Nat.mod_lt _ (by decide))
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem _
  · rfl
theorem cand_spec {R : Par} {c0 : List Common} {x : Nat} (h : (R.candP c0 x).isSome) :
    x < 80 ∧ ∀ s, s < 2 → R.opened c0 (2 * (x / R.kap) + s) (x % R.kap) = 1 := by
  unfold Par.candP at h
  simp only at h
  split at h
  · rename_i g
    refine ⟨g.1, fun s hs => ?_⟩
    have : s = 0 ∨ s = 1 := by omega
    rcases this with rfl | rfl
    · exact g.2.1
    · exact g.2.2
  · cases h
/-- The coordinates of signs. -/
def Vs (y : Bool × Nat × Nat) : Prop := if y.1 then y.2.1 < 49152 ∧ y.2.2 < 14 else y.2.1 < 40960 ∧ y.2.2 < 9
def npl (R : Par) (y : Bool × Nat × Nat) : Nat × Nat := nplace R y.1 y.2.1 y.2.2
def unitOf (y : Bool × Nat × Nat) : Nat :=
  if y.1 then 11 * (y.2.1 / 256 / 6) + 5 + y.2.1 / 256 % 6 else 11 * (y.2.1 / 256 / 5) + y.2.1 / 256 % 5
def shOf (R : Par) (y : Bool × Nat × Nat) : Nat := R.task.c * unitOf y + y.2.1 % 256 % R.task.c
theorem npl_eq (R : Par) (y : Bool × Nat × Nat) : npl R y = (R.task.src y.2.2 (shOf R y), y.2.1 % 256 / R.task.c) := rfl
theorem shOf_ok (R : Par) {y : Bool × Nat × Nat} (hy : Vs y) : shOf R y / R.task.c = unitOf y ∧ shOf R y % R.task.c = y.2.1 % 256 % R.task.c ∧
    y.2.2 < R.task.nrun (shOf R y) ∧ shOf R y < R.task.b := by
  have hr := Nat.mod_lt (y.2.1 % 256) R.task.c_pos
  have d : shOf R y / R.task.c = unitOf y := Index.divmod_div _ hr
  obtain ⟨b, j, e⟩ := y
  refine ⟨d, Index.divmod_mod _ hr, ?_, ?_⟩
  · have n : R.task.nrun (shOf R (b, j, e)) = if unitOf (b, j, e) % 11 < 5 then 9 else 14 := by
      rw [← d]; rfl
    rw [n]
    cases b <;> simp only [Vs, unitOf, Bool.false_eq_true, if_false, if_true] at hy ⊢ <;> split <;> omega
  · rw [R.task.b_eq, Nat.mul_comm 352]
    refine Index.divmod_lt hr ?_
    cases b <;> simp only [Vs, unitOf, Bool.false_eq_true, if_false, if_true] at hy ⊢ <;> omega
theorem npl_inj (R : Par) {y y' : Bool × Nat × Nat} (hy : Vs y) (hy' : Vs y') (e : npl R y = npl R y') : y = y' := by
  rw [npl_eq, npl_eq] at e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain ⟨a1, a2, a3, _⟩ := shOf_ok R hy
  obtain ⟨b1, b2, b3, _⟩ := shOf_ok R hy'
  obtain ⟨a, b⟩ := R.task.src_inj a3 b3 e1
  have l1 := Nat.div_add_mod (y.2.1 % 256) R.task.c
  have l2 := Nat.div_add_mod (y'.2.1 % 256) R.task.c
  rw [b, b1] at a1; rw [b, b2] at a2; rw [e2, ← a2, l2] at l1
  obtain ⟨t, j, x⟩ := y; obtain ⟨t', j', x'⟩ := y'
  simp only at a l1
  cases t <;> cases t' <;> simp only [Vs, unitOf, Bool.false_eq_true, if_false, if_true] at hy hy' a1 <;>
    first | omega | (congr 2; omega)
theorem npl_lt {R : Par} (h : R.Ok) (hk : R.pk) {y : Bool × Nat × Nat} (hy : Vs y) :
    (npl R y).1 < 4128 * R.task.c ∧ (npl R y).2 < R.kap := by
  obtain ⟨_, _, a3, a4⟩ := shOf_ok R hy
  rw [npl_eq]
  exact ⟨R.task.src_lt a3 a4, by rw [← (task_eq h hk).1]; exact R.task.crd_slot_lt 0 y.2.1⟩
def retAt (R : Par) (x m : Nat) : Nat := baseW R.task + R.task.κ * (R.task.crd x m).1 + (R.task.crd x m).2
theorem retAt_ret {R : Par} (h : R.Ok) (hk : R.pk) {x m : Nat} (hx : x < R.K) (hm : m < 2816) : RetW R (retAt R x m) := by
  have a : (R.task.crd x m).1 < R.task.b := R.task.crd_lt ((task_eq h hk).2.1 ▸ hx) hm
  have b := Index.divmod_lt (R.task.crd_slot_lt x m) a
  unfold RetW retAt nW; omega
theorem outP_x {R : Par} {c0 : List Common} (b : Nat → FP) (u : Nat → Fq) {x m : Nat} (hx : x < R.K) (hK : R.K ≤ 32) (hm : m < 2816) :
    (R.outP c0 b u).p (base x + m) = b (R.xAt (2816 * R.live c0 x + m)) + b (retAt R x m) := by
  have e5 : ¬ xb ≤ base x + m := by unfold base xb; omega
  have e6 : m < 3464 := by omega
  have e1 : (base x + m - 2816) / 3710 = x := by unfold base; omega
  have e2 : (base x + m - 2816) % 3710 = m := by unfold base; omega
  have e3 : ¬ base x + m < 2816 := by unfold base; omega
  have e4 : R.xAt (2816 * R.live c0 x + m) = R.task.un (R.task.n6 (R.live c0) (R.task.crd x m).1) (R.task.crd x m).2 := by
    rw [R.task.xhat_match _ _ hm, Par.xAt, show (2816 * R.live c0 x + m) / 2816 = R.live c0 x by omega,
      show (2816 * R.live c0 x + m) % 2816 = m by omega]
  simp only [Par.outP, e1, e2, e3, e5, e6, hx, hm, _root_.not_true, if_true, if_false]
  rw [e4]
  show lsum [(1, _), (1, _)] (fun p : FP × Nat => p.1 * b p.2) + 0 = _
  simp only [lsum_cons, lsum_nil, retAt]
  show 1 * b (R.task.un (R.task.n6 (R.live c0) _) _) + _ + _ = _
  grind
theorem outP_q {R : Par} {c0 : List Common} (b : Nat → FP) (u : Nat → Fq) (n : Nat) : (R.outP c0 b u).q n =
    if n / 2816 < R.K then u (2816 * R.live c0 (n / 2816) + n % 2816) else 0 := rfl

end E2E.PP.B

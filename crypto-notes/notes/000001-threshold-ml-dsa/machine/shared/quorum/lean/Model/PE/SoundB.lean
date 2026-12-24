import Model.PE.SoundA
set_option linter.unusedSectionVars false
namespace E2E.PE.Snd
open Lean.Grind MM MM.Pg Fields Classical
attribute [local irreducible] keygen keygenShape Par.rounds Par.log Par.plc Par.zp Par.draw Par.pts1 Par.pts2

def keptOf : Val → Bool | .inl _ => false | .inr _ => true
def numOf : Val → Nat | .inl n => n | .inr n => n
theorem valOf_eq (v : Val) : valOf (keptOf v) (numOf v) = v := by cases v <;> rfl
theorem keptOf_valOf (b : Bool) (n : Nat) : keptOf (valOf b n) = b := by cases b <;> rfl
def zeroA (F : Type) [Field F] : Amt F := fun _ _ _ _ => 0
theorem zeroA_quiet {F : Type} [Field F] (C : Id → Bool) : Quiet C (zeroA F) := fun _ _ _ _ _ => rfl
theorem sh_zero {F : Type} [Field F] {i : Id} {st st' : Amt F} (h : Sh (fun _ => True) i (zeroA F) st st') : st' = st := by
  funext l a b n; rw [h l trivial]; unfold zeroA; split <;> grind
theorem sh_deal {F : Type} [Field F] {i : Id} {d st st' : Amt F} (h : Sh (fun _ => True) i d st st') : Sh IsDeal i d st st' :=
  fun l _ => h l trivial

section Gen
variable {p : Nat} [FermatPrime p] {R : Par} (h : R.Ok) [Plain R] (hk : R.kind ≠ .reshare) (hp : 256 < p)
local notation "ptp" => (placePt : Id → Zp p)
include hk in
theorem recv_eq (v : Val) : R.hon (R.recv (keptOf v)) = rcvH R v := by cases v <;> simp [keptOf, Par.recv, hk, rcvH]
include hk in
theorem deg_eq (b : Bool) : R.deg b = R.f := by simp [Par.deg, hk]
include h hk in
theorem recv_sub (b : Bool) : R.recv b ⊆ R.S := by
  have := D_sub h; cases b <;> simp [Par.recv, hk, this]
include h in
theorem wd_ge : 2 ≤ R.wd := by have := D_len h; have := h.f_pos; unfold Par.wd; omega
noncomputable def extD {In : Val → Prop} (δ : {v // In v} → Zp p → Zp p) (v : Val) : Zp p → Zp p :=
  if hv : In v then δ ⟨v, hv⟩ else fun _ => 0
theorem extD_val {In : Val → Prop} (δ : {v // In v} → Zp p → Zp p) (v : {v // In v}) : extD δ v.1 = δ v := dif_pos v.2
include h hp in
theorem share_all {δ : Val → Zp p → Zp p} (hδ : Adm R δ) (hz : ∀ v, 2 ^ 22 + 32 ≤ numOf v → ∀ x, δ v x = 0)
    {st st' : Amt (Zp p)} {i : Id} (hs : Sh IsDeal i (dealD R δ) st st') (kept : Bool) (del : Id → List (Zp p))
    (hi : i ∈ R.recv kept) (n : Nat) : R.share ptp st' kept del i n = R.share ptp st kept del i n + δ (valOf kept n) (ptp i) := by
  by_cases hn : n / R.wd < 2 ^ 22
  · exact share_sh h hp hδ hs kept del hi hn
  · have w := wd_ge h
    have : 2 ^ 22 + 32 ≤ n := by
      have : 2 ^ 22 * R.wd ≤ n := (Nat.le_div_iff_mul_le (by omega)).1 (by omega)
      have : 2 ^ 22 * 2 ≤ 2 ^ 22 * R.wd := Nat.mul_le_mul_left _ w
      omega
    rw [hz _ (by cases kept <;> exact this)]
    have e : ∀ x a b, st' (.inl x) a b (n / R.wd) = st (.inl x) a b (n / R.wd) := fun x a b => by
      rw [hs _ ⟨x, rfl⟩]; simp only [dealD, hn, if_false]; split <;> grind
    simp only [Par.share, Par.dpoly, Lab.point, Lab.deal, e]; grind

def J0 : Join := ⟨fun _ => false, ⟨fun _ _ _ _ => 0, fun _ _ _ _ => 0⟩, .nil⟩
noncomputable def mkDealt (In : Val → Prop) (hIn : ∀ v, In v → numOf v < 2 ^ 22 + 32) (st : Om → Id → Amt (Zp p))
    (sft : Amt (Zp p) → Om → Om) (hinj : ∀ d a b, sft d a = sft d b → a = b)
    (hsh : ∀ d, Quiet R.C d → ∀ ω i, Sh IsDeal i d (st ω i) (st (sft d ω) i)) : Dealt (Zp p) Id {v // In v} Om Unit where
  pt := ptp
  deg _ := R.f
  good v := rcvH R v.1
  bad v := R.cor (R.recv (keptOf v.1))
  distinct v := by
    have a := (recv_facts h (keptOf v.1)).1
    rw [← recv_eq hk]
    refine distinct_sub h hp (List.nodup_append.2 ⟨a.filter _, a.filter _, fun x hx y hy e => ?_⟩) fun x hx => ?_
    · subst e; have := (mem_hon.1 hx).2; rw [(mem_cor.1 hy).2] at this; cases this
    · rcases List.mem_append.1 hx with y | y
      · exact recv_sub h hk _ (mem_hon.1 y).1
      · exact recv_sub h hk _ (mem_cor.1 y).1
  pt_ne _ j _ := placePt_ne hp j
  bad_le v := Nat.le_trans (List.Nodup.length_le_of_subset ((recv_facts h _).1.filter _) fun i hi =>
    mem_cOld h (recv_sub h hk _ (mem_cor.1 hi).1) (mem_cor.1 hi).2) h.S_cor
  good_ge v := by
    have a := recv_facts h (keptOf v.1)
    have := hon_len h a.1 (recv_sub h hk _)
    rw [← recv_eq hk]; have := a.2.1; rw [deg_eq hk] at this; omega
  share ω v j := R.share ptp (st ω j) (keptOf v.1) (fun _ => []) j (numOf v.1)
  view _ := ()
  shift δ := sft (dealD R (extD δ))
  shift_inj δ := hinj _
  shift_view _ _ _ := rfl
  shift_share δ hδ ω v j hj := by
    have a : Adm R (extD δ) := fun kept n => by
      unfold extD; split
      · rename_i c
        rw [deg_eq hk]
        exact ⟨(hδ ⟨_, c⟩).1, fun x hx hc => (hδ ⟨_, c⟩).2 x (mem_cor.2 ⟨by rw [keptOf_valOf]; exact hx, hc⟩)⟩
      · exact ⟨IsPoly.zero _, fun _ _ _ => rfl⟩
    rw [share_all h hp a (fun v hv x => by
        have : ¬ In v := fun c => by have := hIn v c; omega
        simp only [extD, this, dif_neg, not_false_eq_true])
      (hsh _ (dealD_quiet h a) ω j) _ _ (by rw [← recv_eq hk] at hj; exact (mem_hon.1 hj).1), valOf_eq, extD_val]
include hk in
theorem adm_ext {In : Val → Prop} {δ : {v // In v} → Zp p → Zp p}
    (hδ : ∀ n, IsPoly (R.f + 1) (δ n) ∧ ∀ c ∈ R.cor (R.recv (keptOf n.1)), δ n (ptp c) = 0) : Adm R (extD δ) := fun kept n => by
  unfold extD; split
  · rename_i c
    rw [deg_eq hk]
    exact ⟨(hδ ⟨_, c⟩).1, fun x hx hc => (hδ ⟨_, c⟩).2 x (mem_cor.2 ⟨by rw [keptOf_valOf]; exact hx, hc⟩)⟩
  · exact ⟨IsPoly.zero _, fun _ _ _ => rfl⟩
end Gen

def sftP (d : Amt FP) : Om → Om := tr ⟨d, zeroA Fq⟩
def sftQ (d : Amt Fq) : Om → Om := tr ⟨zeroA FP, d⟩
theorem hpP : 256 < P := by decide
theorem hpQ : 256 < q := by decide
section
variable {R : Par} (h : R.Ok) [Plain R] (hk : R.kind ≠ .reshare)
include h hk
theorem inP_lt (v : Val) (hv : InP R v) : numOf v < 2 ^ 22 + 32 := by
  have z := sz h hk; have := z.work; have := z.nP; cases v <;> simp only [InP, numOf] at hv ⊢ <;> omega
theorem inQ_lt (v : Val) (hv : InQ R v) : numOf v < 2 ^ 22 + 32 := by
  have z := sz h hk; have := z.nq; cases v <;> simp only [InQ, numOf] at hv ⊢ <;> omega
noncomputable def dealtP : Dealt FP Id {v // InP R v} Om Unit :=
  mkDealt h hk hpP (InP R) (inP_lt h hk) (fun ω i => (view R.C ω i J0).s.p) sftP (fun _ _ _ => tr_inj)
    fun d hd ω i => (view_tr (d := ⟨d, zeroA Fq⟩) hd (zeroA_quiet _) ω i J0).1 |> sh_deal
noncomputable def dealtQ : Dealt Fq Id {v // InQ R v} Om Unit :=
  mkDealt h hk hpQ (InQ R) (inQ_lt h hk) (fun ω i => (view R.C ω i J0).s.q) sftQ (fun _ _ _ => tr_inj)
    fun d hd ω i => (view_tr (d := ⟨zeroA FP, d⟩) (zeroA_quiet _) hd ω i J0).2.1 |> sh_deal

omit hk in
theorem ndeal_le {c : Nat} (hc : c ≤ 2 ^ 22 + 32) : ndeal c R.wd ≤ 2 ^ 22 := by
  have w := wd_ge h
  unfold ndeal
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  have : 2 * 2 ^ 22 ≤ R.wd * 2 ^ 22 := Nat.mul_le_mul_right _ w
  omega

theorem send_congr {v v' : View} {i : Id} {tr : List Reply} (c : Nat) (hc : c ≤ 2) (hm : tr.length < R.k + 2 * c)
    (deal : R.dealMsg v' i = R.dealMsg v i) (padP : ∀ x, v'.s.p (.inr x) = v.s.p (.inr x))
    (padQ : ∀ x, v'.s.q (.inr x) = v.s.q (.inr x)) (blk : v'.blk = v.blk)
    (oP : ∀ n, R.shP v' i tr (.inr n) = R.shP v i tr (.inr n)) (oQ : ∀ n, R.shQ v' i tr (.inr n) = R.shQ v i tr (.inr n))
    (wP : i ∈ R.D → ∀ x, ¬ R.layout.IsCoord c x → R.shP v' i tr x = R.shP v i tr x)
    (wQ : i ∈ R.D → 0 < c → ∀ n, R.shQ v' i tr (.inl n) = R.shQ v i tr (.inl n)) :
    R.sendKB v' i tr = R.sendKB v i tr := by
  have z := sz h hk
  have dim : R.layout.X.dim = 12 := Setting.dimP
  have pa : ∀ x G l, addPad v'.s.p (.inr x) G i l = addPad v.s.p (.inr x) G i l := fun x G l => by
    simp only [addPad, padAt, padP]
  have low : ∀ x, LowP R x → ¬ R.layout.IsCoord c x := fun x hx ⟨k, _, e⟩ => by
    subst e; simp only [Par.layout, LowP] at hx; omega
  have el : i ∈ R.D → ∀ e, e ≠ c → R.layout.elt e (R.shP v' i tr) = R.layout.elt e (R.shP v i tr) := fun hi e he =>
    R.layout.X.ofCoords_congr fun k hk => wP hi _ fun ⟨k', hk', x⟩ => by
      rw [dim] at hk hk'
      have := Sum.inl.inj x
      have := z.M2_pos
      omega
  have ag : i ∈ R.D → ∀ cs, Layout.Agree R.layout (R.log cs) (R.shP v' i tr) (R.shP v i tr) := fun hi cs =>
    ⟨fun t _ n hn => wP hi n (low n (log_reads h hk cs hn)), fun e he => el hi e (by omega)⟩
  have e1 : i ∈ R.D → ∀ cs, R.reveal v' i cs (R.shP v' i tr) = R.reveal v i cs (R.shP v i tr) := fun hi cs => by
    unfold Par.reveal Lab.show
    rw [pa, List.map_congr_left fun e he => ?_]
    have he' : e ∈ (R.rounds cs).flatten := by
      rw [List.getD_eq_getElem?_getD] at he
      cases x : (R.rounds cs)[cs.length - 1]? with
      | none => rw [x] at he; cases he
      | some l => rw [x] at he; exact List.mem_flatten.2 ⟨l, List.mem_of_getElem? x, he⟩
    rw [mapR_eval, mapR_eval, Rel.eval_congr _ fun p hp => wP hi _ (low _ ((log_facts h hk _).2.2 e he' p hp))]
  have e2 : R.rounding v' i (R.shP v' i tr) (R.shQ v' i tr) = R.rounding v i (R.shP v i tr) (R.shQ v i tr) := by
    simp only [Par.rounding, Par.rounded, Par.addShare, Par.dither, padAt, Lab.round, padP, padQ, blk, oP, oQ]
  have e3 : ∀ cs, R.audit cs (R.shP v' i tr) (R.shQ v' i tr) = R.audit cs (R.shP v i tr) (R.shQ v i tr) := fun cs => by
    simp only [Par.audit, oP, oQ]
  unfold Par.sendKB
  simp only []
  by_cases r0 : tr.length = 0
  · simp only [r0, if_true, deal]
  have r5 : tr.length ≠ R.k + 5 := by omega
  simp only [r0, r5, if_false]
  by_cases rk : tr.length < R.k
  · simp only [rk, if_true, blk, e2, e3]
    by_cases hi : i ∈ R.D
    · simp only [hi, if_true, e1 hi]
    · simp only [hi, if_false]
  simp only [rk, if_false]
  by_cases hi : i ∈ R.D
  · simp only [hi, _root_.not_true, if_false, Lab.show, pa, (ag hi _).term1, (ag hi _).term2 (layout_ok h hk)]
    by_cases a0 : tr.length = R.k
    · simp only [a0, if_true, el hi 0 (by omega), wQ hi (by omega)]
    by_cases a2 : tr.length = R.k + 2
    · simp only [a2, el hi 1 (by omega)]; simp
    · have a4 : tr.length ≠ R.k + 4 := by omega
      simp only [a0, a2, a4, if_false]
  · simp only [hi, not_false_eq_true, if_true]
end

end E2E.PE.Snd

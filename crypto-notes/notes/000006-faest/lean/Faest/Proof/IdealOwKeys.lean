import Faest.Proof.IdealOwAes
/-! Runs that record the keys of their calls, and one-wayness by the number of keys. -/
namespace Faest.Ideal.Pk
open Prog hiding pure bind
open Ow
variable {κ n : Nat} {α : Type}

/-- Expectation at the end of a lazy run that records the keys. -/
def ev (g : α → List (BitVec κ) → Rat) : Pr κ n α → Tab κ n → List (BitVec κ) → Rat
  | .pure a, _, ks => g a ks
  | .unif _ f, t, ks => avg fun i => ev g (f i) t ks
  | .query (.inl e) _, _, _ => nomatch e
  | .query (.inr c) f, t, ks => (lazyE c t).expect fun r => ev g (f r.1) r.2 (c.key :: ks)

def KB (out : α → List (BitVec κ)) (p : Nat) (P : Pr κ n α) (ks : List (BitVec κ)) : Prop :=
  (P.simulate (S := Sig.empty.cipher κ n)
    (fun q ks => (ask q).bind fun r => .pure (r, q.elim (fun _ => ks) (·.key :: ks))) ks).Always
    fun r => (out r.1 ++ r.2).eraseDups.length ≤ p

theorem ev_le {out : α → List (BitVec κ)} {p g c} (h : ∀ a ks, (out a ++ ks).eraseDups.length ≤ p → g a ks ≤ c)
    (P : Pr κ n α) : ∀ t ks, KB out p P ks → ev g P t ks ≤ c := by
  induction P using Pr.ind with
  | h1 a => exact fun _ ks hk => h a ks hk
  | h2 j f ih => exact fun t ks hk => avg_le fun i => ih i t ks (hk i)
  | h3 c f ih => exact fun t ks hk => expect_le _ fun r => ih _ _ _ (hk r.1)

theorem le_ev {g : α → List (BitVec κ) → Rat} {c} (P : Pr κ n α) :
    ∀ t ks, (∀ a l, c ≤ g a (l ++ ks)) → c ≤ ev g P t ks := by
  induction P using Pr.ind with
  | h1 a => exact fun _ ks h => h a []
  | h2 j f ih => exact fun t ks h => le_avg fun i => ih i t ks h
  | h3 c f ih =>
    exact fun t ks h => le_expect_on (all_of_forall (P := fun _ => True) (fun _ => trivial) _) fun r _ =>
      ih _ _ _ fun a l => by simpa using h a (l ++ [c.key])

theorem ev_le' {g : α → List (BitVec κ) → Rat} {c} (h : ∀ a l, g a l ≤ c) (P : Pr κ n α) : ∀ t ks, ev g P t ks ≤ c := by
  induction P using Pr.ind with
  | h1 a => exact fun _ ks => h a ks
  | h2 j f ih => exact fun t ks => avg_le fun i => ih i t ks
  | h3 c f ih => exact fun t ks => expect_le _ fun r => ih _ _ _

theorem ev_lsum {β : Type} (l : List β) (g : β → α → List (BitVec κ) → Rat) (P : Pr κ n α) :
    ∀ t ks, lsum l (fun b => ev (g b) P t ks) = ev (fun a ks => lsum l fun b => g b a ks) P t ks := by
  induction P using Pr.ind with
  | h1 a => exact fun _ _ => rfl
  | h2 j f ih => intro t ks; simp only [ev]; rw [← avg_lsum]; exact avg_congr fun i => ih i t ks
  | h3 c f ih => intro t ks; simp only [ev]; rw [← expect_lsum]; congr 1; funext r; exact ih _ _ _

theorem cexp_ev (F : α → Rat) (P : Pr κ n α) :
    ∀ t ks, WF t → cexp t (fun E => (P.given E).expect F) = ev (fun a _ => F a) P t ks := by
  induction P using Pr.ind with
  | h1 a => exact fun t _ ht => cexp_const ht _
  | h2 j f ih =>
    intro t ks ht
    simp only [given_unif_expect, ev]
    rw [cexp_avg]; exact avg_congr fun i => ih i t ks ht
  | h3 c f ih =>
    intro t ks ht
    simp only [given_query, ev]
    rw [cexp_step ht c fun a E => ((f a).given E).expect F]
    exact expect_congr_on (all_lazyE ht c) fun r hr => ih _ _ _ hr.1

theorem count_le {K : List (BitVec κ)} (hK : K.Nodup) (l : List (BitVec κ)) :
    lsum K (fun k => ind (k ∈ l)) ≤ l.eraseDups.length :=
  lsum_ind_le_length hK fun _ _ h => List.mem_eraseDups.2 h

/-- Number of distinct keys. -/
noncomputable def dn (l : List (BitVec κ)) : Rat := lsum Enum.elems fun k => ind (k ∈ l)

theorem dn_mono {l l' : List (BitVec κ)} (h : ∀ k ∈ l, k ∈ l') : dn l ≤ dn l' := lsum_mono fun k _ => ind_mono (h k)

theorem dn_cons {k : BitVec κ} {l} (h : k ∉ l) : dn (k :: l) = dn l + 1 := by
  have := lsum_ind_eq_of_nodup (Enum.nodup (α := BitVec κ)) k
  rw [ind_true (Enum.complete k)] at this
  rw [← this, dn, dn, ← lsum_add]
  refine lsum_congr fun a _ => ?_
  by_cases e : a = k
  · subst e; rw [ind_true (.head _), ind_false h, ind_true rfl]; grind
  · rw [ind_false e, Rat.add_zero]; exact ind_congr (by simp [e])

section
variable {xs ys : List (BitVec n)} {y : Rat} {k : BitVec κ} {u : Tab κ n}
  (hy : ∀ (t : Tab κ n) k, WF t → (∀ e ∈ t, e.k ≠ k) → cexp t (fun E => ind (xs.map (E.enc k) = ys)) ≤ y)
  (h0 : 0 ≤ y) (hu : ∀ e ∈ u, e.k = k)
include hy h0 hu

theorem new_key {t : Tab κ n} {ks} (ht : WF (t ++ u)) (hs : ∀ e ∈ t, e.k ∈ ks) {k'} (hk : k ≠ k') :
    cexp (t ++ u) (fun E => ind (∃ j ∈ k' :: ks, xs.map (E.enc j) = ys)) + y * dn ks ≤
      cexp (t ++ u) (fun E => ind (∃ j ∈ ks, xs.map (E.enc j) = ys)) + y * dn (k' :: ks) := by
  by_cases h : k' ∈ ks
  · have a : cexp (t ++ u) (fun E => ind (∃ j ∈ k' :: ks, xs.map (E.enc j) = ys)) ≤ _ :=
      cexp_mono (g := fun E => ind (∃ j ∈ ks, xs.map (E.enc j) = ys)) fun E _ _ => ind_mono fun ⟨j, hj, e⟩ =>
        ⟨j, (List.mem_cons.1 hj).elim (· ▸ h) id, e⟩
    have b := Rat.mul_le_mul_of_nonneg_left (dn_mono (l := ks) (l' := k' :: ks) fun _ => .tail _) h0
    grind
  · have a := hy (t ++ u) k' ht fun e he e' => by
      rcases List.mem_append.1 he with he | he
      · exact h (e' ▸ hs e he)
      · exact hk ((hu e he).symm.trans e')
    have b := cexp_mono (t := t ++ u) (f := fun E => ind (∃ j ∈ k' :: ks, xs.map (E.enc j) = ys)) fun E _ _ =>
      Rat.le_trans (ind_mono fun ⟨j, hj, e⟩ => (List.mem_cons.1 hj).elim (fun h => .inr (h ▸ e)) fun h => .inl ⟨j, h, e⟩)
        (ind_or_le (∃ j ∈ ks, xs.map (E.enc j) = ys) (xs.map (E.enc k') = ys))
    rw [cexp_add] at b
    rw [dn_cons h]; grind

theorem main (P : Pr κ n (BitVec κ)) : ∀ t ks, WF (t ++ u) → (∀ e ∈ t, e.k ∈ ks) →
    cexp (t ++ u) (fun E => (P.given E).expect fun k' => ind (xs.map (E.enc k') = ys)) + y * dn ks ≤
      ev (fun a l => ind (k ∈ a :: l) + y * dn (a :: l)) P t ks +
        cexp (t ++ u) (fun E => ind (∃ j ∈ ks, xs.map (E.enc j) = ys)) := by
  have one (P : Pr κ n (BitVec κ)) (t) (ht : WF (t ++ u)) :=
    cexp_le ht (f := fun E => (P.given E).expect fun k' => ind (xs.map (E.enc k') = ys))
      fun E _ _ => expect_le _ fun _ => ind_le_one _
  have nn (t) (ks : List (BitVec κ)) := cexp_nonneg (t := t ++ u) fun E => ind_nonneg (∃ j ∈ ks, xs.map (E.enc j) = ys)
  induction P using Pr.ind with
  | h1 a =>
    intro t ks ht hs
    simp only [ev]
    by_cases h : k = a
    · have := one (.pure a) t ht
      have := nn t ks
      have b := Rat.mul_le_mul_of_nonneg_left (dn_mono (l := ks) (l' := a :: ks) fun _ => .tail _) h0
      rw [ind_true (h ▸ .head _)]; grind
    · have a1 := new_key hy h0 hu ht hs h
      have a2 : cexp (t ++ u) (fun E => ((Prog.pure a : Pr κ n _).given E).expect fun k' => ind (xs.map (E.enc k') = ys)) ≤ _ :=
        cexp_mono (g := fun E => ind (∃ j ∈ a :: ks, xs.map (E.enc j) = ys)) fun E _ _ => ind_mono fun e => ⟨a, .head _, e⟩
      have := ind_nonneg (k ∈ a :: ks)
      grind
  | h2 j f ih =>
    intro t ks ht hs
    simp only [given_unif_expect, ev]
    have := avg_mono fun i => ih i t ks ht hs
    rwa [avg_add, avg_add, avg_const, avg_const, ← cexp_avg] at this
  | h3 c f ih =>
    intro t ks ht hs
    by_cases hk : k = c.key
    · have := one (.query (.inr c) f) t ht
      have := nn t ks
      have : 1 + y * dn ks ≤ ev (fun a l => ind (k ∈ a :: l) + y * dn (a :: l)) (.query (.inr c) f) t ks :=
        le_expect_on (all_of_forall (P := fun _ => True) (fun _ => trivial) _) fun r _ => le_ev _ _ _ fun a l => by
          have b := Rat.mul_le_mul_of_nonneg_left (dn_mono (l := ks) (l' := a :: (l ++ c.key :: ks)) fun _ h => by simp [h]) h0
          rw [ind_true (by simp [hk])]; grind
      grind
    have hc : ∀ e ∈ u, e.k ≠ c.key := fun e he h => hk ((hu e he).symm.trans h)
    have hall := all_lazyE ht c
    have s1 := cexp_step ht c fun a E => ((f a).given E).expect fun k' => ind (xs.map (E.enc k') = ys)
    have s2 := cexp_step ht c fun _ E => ind (∃ j ∈ c.key :: ks, xs.map (E.enc j) = ys)
    have s3 := new_key hy h0 hu ht hs hk
    rw [aes_lazy_append hc] at hall s1 s2
    rw [expect_bind] at s1 s2
    simp only [given_query, ev]
    rw [s1]
    have s4 := expect_mono_on (all_bind.1 hall) fun x hx => ih x.1 x.2 (c.key :: ks) hx.1 fun e he => by
      rcases hx.2.2 with g | ⟨-, -, g⟩
      · exact .tail _ (hs e (List.append_cancel_right g ▸ he))
      · rw [List.append_cancel_right (g.trans (List.cons_append ..).symm)] at he
        rcases List.mem_cons.1 he with rfl | he
        · rw [mk_k]; exact .head _
        · exact .tail _ (hs e he)
    rw [expect_add, expect_add, expect_const] at s4
    simp only [expect_pure] at s2 ⊢
    grind
end

theorem generic {xs : List (BitVec n)} {y : Rat} {K : List (BitVec κ)} (hK : K.Nodup)
    (hy : ∀ ys (t : Tab κ n) k, WF t → (∀ e ∈ t, e.k ≠ k) → cexp t (fun E => ind (xs.map (E.enc k) = ys)) ≤ y)
    (h0 : 0 ≤ y) (I : List (BitVec n) → Pr κ n (BitVec κ)) {p : Nat} (hI : ∀ ys, (I ys).Keys ([·]) p) :
    lsum K (fun k => icm fun E => ((I (xs.map (E.enc k))).given E).expect fun k' =>
      ind (xs.map (E.enc k') = xs.map (E.enc k))) ≤ p + K.length * (p * y) := by
  have a (k : BitVec κ) : (icm fun E => ((I (xs.map (E.enc k))).given E).expect fun k' =>
      ind (xs.map (E.enc k') = xs.map (E.enc k))) ≤
      (reveal (0 : BitVec κ) xs []).expect (fun r => ev (fun a l => ind (k ∈ a :: l) + y * dn (a :: l)) (I r.1) [] []) := by
    rw [← cexp_nil, cexp_reveal WF.nil k xs fun ys E => ((I ys).given E).expect fun k' => ind (xs.map (E.enc k') = ys)]
    have e := aes_reveal_key k 0 xs [] fun ys => ev (fun a l => ind (k ∈ a :: l) + y * dn (a :: l)) (I ys) [] []
    simp only [aes_tab, List.map_nil] at e
    rw [← e]
    refine expect_mono_on (all_reveal WF.nil k xs) fun r ⟨h1, _, u, h2, _, h3⟩ => ?_
    rw [List.append_nil] at h2
    have m := main (hy r.1) h0 (u := r.2) (k := k) (fun e he => (h3 e (h2 ▸ he)).1) (I r.1) [] [] h1 (by simp)
    have z : cexp ([] ++ r.2) (fun E => ind (∃ j ∈ ([] : List (BitVec κ)), xs.map (E.enc j) = r.1)) = 0 := by
      rw [← cexp_zero ([] ++ r.2)]
      exact cexp_congr fun E _ _ => ind_false (by simp)
    have := Rat.mul_nonneg h0 (lsum_nonneg (l := Enum.elems) fun (k : BitVec κ) _ => ind_nonneg (k ∈ ([] : List (BitVec κ))))
    rw [z, Rat.add_zero, List.nil_append, dn] at m
    grind
  refine Rat.le_trans (lsum_mono fun k _ => a k) ?_
  rw [← expect_lsum]
  refine expect_le _ fun r => ?_
  rw [ev_lsum]
  refine ev_le (out := ([·])) (fun a l h => ?_) _ _ _ (hI _)
  have h : ((a :: l).eraseDups.length : Rat) ≤ p := Rat.natCast_le_natCast.2 h
  rw [lsum_add, lsum_const]
  have b1 := count_le hK (a :: l)
  have b2 := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left
    (Rat.le_trans (count_le Enum.nodup (a :: l)) h) h0) (Rat.natCast_nonneg (a := K.length))
  unfold dn; grind

theorem ctx (C : Ctx) (β : Nat) (hem : C.P.em = false) (hl : 2 ≤ C.P.lam) (hny : C.P.ny = β * C.P.nx) {y : Rat} (h0 : 0 ≤ y)
    (hy : ∀ x ys (t : Tab C.P.lam C.P.nx) k, WF t → (∀ e ∈ t, e.k ≠ k) →
      cexp t (fun E => ind ((aes_pts β x).map (E.enc k) = ys)) ≤ y)
    (I : PK C.P → Pr C.P.lam C.P.nx C.Key) {p : Nat} (hI : ∀ pk, (I pk).Keys ([·]) p) :
    icm (fun E => { C with owf := C.owfOf β E.enc }.advOW fun pk => (I pk).given E) ≤
      p / (3 / 4 * 2 ^ C.P.lam) + p * y := by
  have ho (E : Cipher C.P.lam C.P.nx) (x k) :
      C.owfOf β E.enc x k = ofBits _ (bitsL ((aes_pts β x).map (E.enc k))) := by
    simp [Ctx.owfOf, hem, aes_pts, Function.comp_def]
  have a (E : Cipher C.P.lam C.P.nx) : ({ C with owf := C.owfOf β E.enc }.advOW fun pk => (I pk).given E) ≤
      avg fun x : BitVec C.P.nx => 1 / (3 / 4 * 2 ^ C.P.lam) * lsum (keyList C.P.lam) fun k =>
        ((I ⟨x, ofBits _ (bitsL ((aes_pts β x).map (E.enc k)))⟩).given E).expect fun k' =>
          ind ((aes_pts β x).map (E.enc k') = (aes_pts β x).map (E.enc k)) := by
    simp only [Ctx.advOW, prob_eq, bind_eq, pure_eq, expect_bind, expect_pure]
    rw [keyGen_eq]
    refine avg_mono fun x => ?_
    rw [keyList_length hl, Rat.div_def, Rat.mul_comm, Rat.div_def 1, Rat.one_mul]
    refine Rat.mul_le_mul_of_nonneg_left (lsum_mono fun k _ => ?_)
      (Rat.le_of_lt (Rat.inv_pos.2 (Rat.mul_pos (by decide +kernel) (Rat.pow_pos (by decide)))))
    simp only [ho]
    refine expect_mono _ fun k' => ind_mono fun h => ?_
    simp only [Ctx.validKey, Bool.and_eq_true, beq_iff_eq, ho] at h
    have := congrArg toBits h.2
    rw [toBits_ofBits (by simp [hny, aes_pts]), toBits_ofBits (by simp [hny, aes_pts])] at this
    exact bitsL_inj (by simp) this
  refine Rat.le_trans (expect_mono _ a) ?_
  rw [expect_avg_comm]
  refine avg_le fun x => ?_
  rw [expect_mul_left, expect_lsum]
  have g := generic (keyList_nodup hl) (hy x) h0 (fun ys => I ⟨x, ofBits _ (bitsL ys)⟩) fun _ => hI _
  rw [keyList_length hl] at g
  have hp : (0 : Rat) < 3 / 4 * 2 ^ C.P.lam := Rat.mul_pos (by decide +kernel) (Rat.pow_pos (by decide))
  generalize (3 / 4 * 2 ^ C.P.lam : Rat) = M at *
  have hi := Rat.mul_inv_cancel M (by grind)
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left g (by
    rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.2 hp))) (aes_le_of_eq ?_)
  simp only [Rat.div_def]; grind

theorem ow_keys (s : ParamSet) (T : Tables s.params) (b : Bool) (hs : (faest s T b).P.em = false)
    (I : PK (faest s T b).P → Pr (faest s T b).P.lam (faest s T b).P.nx (faest s T b).Key) (p : Nat)
    (hI : ∀ pk, (I pk).Keys ([·]) p) :
    icm (fun E => { faest s T b with owf := (faest s T b).owfOf s.owf.beta E.enc }.advOW fun pk => (I pk).given E) ≤
      (faest s T b).ideal.ow p := by
  have hx : s.params.nx = 128 ∧ 2 ≤ s.params.lam ∧ s.params.ny = s.owf.beta * s.params.nx ∧
      s.owf.beta = if s.params.lam = 128 then 1 else 2 := by
    replace hs : s.params.em = false := hs
    clear hI I T; revert hs; cases s <;> decide
  generalize s.owf.beta = β at *
  have hP : (faest s T b).P = s.params := rfl
  rw [← hP] at hx
  generalize faest s T b = C at *
  obtain ⟨h1, h2, h3, h4⟩ := hx
  simp only [Ctx.ideal, hs, Bool.not_false, ite_true]
  by_cases hl : C.P.lam = 128
  · rw [ite_eq_left hl] at h4 ⊢
    subst h4
    refine Rat.le_trans (ctx C 1 hs h2 h3 (y := 1 / 2 ^ C.P.nx) ?_ (fun x => aes_one _) I hI) (aes_le_of_eq ?_)
    · rw [h1]; decide +kernel
    · rw [h1, Rat.div_def _ (Nat.cast _), show ((2 ^ 128 : Nat) : Rat)⁻¹ = 1 / 2 ^ 128 by decide +kernel]
  · rw [ite_eq_right hl] at h4 ⊢
    subst h4
    refine Rat.le_trans (ctx C 2 hs h2 h3 (y := 1 / 2 ^ C.P.nx * (1 / (2 ^ C.P.nx - 1))) ?_
      (fun x => aes_two (by rw [h1]; decide) fun e => ?_) I hI) (aes_le_of_eq ?_)
    · rw [h1]; decide +kernel
    · have := congrArg BitVec.toNat ((BitVec.xor_right_inj x).1 e)
      simp only [BitVec.toNat_ofNat, h1] at this
      omega
    · rw [h1, Rat.div_def _ (Nat.cast _),
        show ((2 ^ 128 * (2 ^ 128 - 1) : Nat) : Rat)⁻¹ = 1 / 2 ^ 128 * (1 / (2 ^ 128 - 1)) by decide +kernel]

end Faest.Ideal.Pk

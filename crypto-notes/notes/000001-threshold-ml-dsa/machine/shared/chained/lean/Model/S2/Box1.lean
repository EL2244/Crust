import Model.S2.BoxT
import Model.S2.BoxH
import Model.S2.BoxP
import Model.S2.BoxI
namespace E2E.S2.Bx
open MM Fields Classical Skel Skel.Dist Skel.Q E2E E2E.RO E2E.SB E2E.S2
set_option linter.unusedSectionVars false
variable {K : Kem1} {R : OReg K} {zs : List (Call K)} {cd : Codec} {nk cm : Nat}

theorem mnn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
theorem cinv {e : Rat} (he : 0 < e) : 0 ≤ 1 + e⁻¹ := Rat.add_nonneg zero_le_one' (inv_nonneg' (Rat.le_of_lt he))
theorem one_add {e : Rat} (he : 0 < e) : 1 ≤ 1 + e := by grind
theorem ge0 {a : Rat} (h : 1 ≤ a) : 0 ≤ a := Rat.le_trans zero_le_one' h
theorem one_mul2 {a b : Rat} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by
  have := Rat.mul_le_mul_of_nonneg_left hb (ge0 ha); grind
theorem one_pw {a : Rat} (ha : 1 ≤ a) (n : Nat) : 1 ≤ a ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero]; exact Rat.le_refl
  | succ n ih => rw [Rat.pow_succ]; exact one_mul2 ih ha
theorem pw_add (a : Rat) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
  | succ n ih => rw [← Nat.add_assoc, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]
theorem pw_le {a : Rat} (ha : 1 ≤ a) {m n : Nat} (h : m ≤ n) : a ^ m ≤ a ^ n := by
  rw [show n = m + (n - m) by omega, pw_add]
  have := Rat.mul_le_mul_of_nonneg_left (one_pw ha (n - m)) (ge0 (one_pw ha m))
  rwa [Rat.mul_one] at this
theorem mul_le' {a b c d : Rat} (h : a ≤ b) (h' : c ≤ d) (hb : 0 ≤ b) (hc : 0 ≤ c) : a * c ≤ b * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h hc) (Rat.mul_le_mul_of_nonneg_left h' hb)
theorem ar_up {u g f' f X Z' A Z : Rat} (hu : u ≤ g * (f' * (X + Z') + A)) (hg : 0 ≤ g) (hf' : 1 ≤ f') (hf : g * f' ≤ f)
    (hZ : Z' + A ≤ Z) (hX : 0 ≤ X) (z0 : 0 ≤ Z') (a0 : 0 ≤ A) : u ≤ f * (X + Z) := by
  have a1 := Rat.mul_le_mul_of_nonneg_right hf' a0
  have a2 := Rat.mul_le_mul_of_nonneg_left (show X + Z' + A ≤ X + Z by grind) (ge0 hf')
  have a3 := Rat.mul_le_mul_of_nonneg_left (show f' * (X + Z') + A ≤ f' * (X + Z) by grind) hg
  have a4 := Rat.mul_le_mul_of_nonneg_right hf (show 0 ≤ X + Z by grind)
  grind
theorem E_fill {β : Type} {d : Dist β} (hm : d.mass = 1) (X Z : β → Rat) {A B : Rat} (hB : 0 ≤ B) (h : ∀ b, d.Supp b → Z b + A ≤ B) :
    d.E (fun b => X b + Z b) + A ≤ d.E X + B := by
  have a := E_le_const d (f := fun b => Z b + A) hB h
  rw [E_add, E_const, hm, Rat.one_mul] at a
  rw [E_add]; grind
theorem U_zero {s : ISt K} {g : Gh K} {k : SB.KS K} {F : RS K → Rat} (h : ∀ G, Good s g G → ∀ r, Rel s g k G r → F r = 0) : U s g k F ≤ 0 :=
  Rat.le_trans (U_le (X := fun _ => 0) (fun _ => Rat.le_refl) fun G hg r hr => le_of_eq' (h G hg r hr)) (le_of_eq' (E_zero _))

noncomputable def rest (zs : List (Call K)) (M : Nat) (p l w : Rat) (s : ISt K) (Ψ : Fam R) : Rat :=
  l * Nf (univ Big) zs Ψ + w * Dn (univ Big) zs s.ro Ψ + p * Pt zs M s Ψ
section
variable {M : Nat} {p l w : Rat} (p0 : 0 ≤ p) (l0 : 0 ≤ l) (w0 : 0 ≤ w) {s s' : ISt K} {Ψ : Fam R}
theorem rest_add (κ θ : Rat) : rest zs M p l w s Ψ + (κ * Nf (univ Big) zs Ψ + θ * Dn (univ Big) zs s.ro Ψ) = rest zs M p (l + κ) (w + θ) s Ψ := by
  unfold rest; grind
theorem rest_mono {l' w' : Rat} (h : l ≤ l') (h' : w ≤ w') : rest zs M p l w s Ψ ≤ rest zs M p l' w' s Ψ := by
  have a := Rat.mul_le_mul_of_nonneg_right h (Nf_nonneg (uY := univ Big) (zs := zs) Ψ)
  have b := Rat.mul_le_mul_of_nonneg_right h' (Dn_nonneg (uY := univ Big) (zs := zs) s.ro Ψ)
  unfold rest; grind
include p0 l0 w0
theorem rest_nn (s : ISt K) (Ψ : Fam R) : 0 ≤ rest zs M p l w s Ψ :=
  Rat.add_nonneg (Rat.add_nonneg (mnn l0 (Nf_nonneg _)) (mnn w0 (Dn_nonneg _ _))) (mnn p0 (Pt_nonneg _ _ _))
theorem three {a b c a' b' c' : Rat} (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c') : l * a + w * b + p * c ≤ l * a' + w * b' + p * c' :=
  add_le' (add_le' (Rat.mul_le_mul_of_nonneg_left h1 l0) (Rat.mul_le_mul_of_nonneg_left h2 w0)) (Rat.mul_le_mul_of_nonneg_left h3 p0)
theorem rest_record (hn : zs.Nodup) {x : Call K} (ho : own s x = none) :
    Skel.lsum (univ Big) (fun b => rest zs M p l w (record s x b) (cut (fun g => g x) b Ψ)) ≤ rest zs M p l w s Ψ := by
  unfold rest
  simp only [record_ro]
  rw [Skel.lsum_add, Skel.lsum_add, Skel.lsum_mul_left, Skel.lsum_mul_left, Skel.lsum_mul_left]
  exact three p0 l0 w0 (Nf_cut nodup_univ _ Ψ) (Dn_cut full_big hn s.ro x Ψ) (Pt_record ho)
theorem rest_read (hn : zs.Nodup) {x : Call K} (ho : own s x = none) :
    Skel.lsum (univ Big) (fun b => rest zs M p l w s (cut (fun g => g x) b Ψ)) ≤ rest zs M p (l + (w + p * (M * w384)) * 4) w s Ψ := by
  unfold rest
  rw [Skel.lsum_add, Skel.lsum_add, Skel.lsum_mul_left, Skel.lsum_mul_left, Skel.lsum_mul_left]
  refine Rat.le_trans (three p0 l0 w0 (Nf_cut nodup_univ _ Ψ) (Dn_read hn s.ro x) (Pt_read hn ho)) (le_of_eq' ?_)
  grind
theorem rest_meas {β : Type} (I : Ins R β) :
    Skel.lsum I.l (fun o => rest zs M p l w s fun g => R.app (I.M o) (Ψ g)) ≤ rest zs M p l w s Ψ := by
  unfold rest
  rw [Skel.lsum_add, Skel.lsum_add, Skel.lsum_mul_left, Skel.lsum_mul_left, Skel.lsum_mul_left]
  exact three p0 l0 w0 (Nf_meas I Ψ) (Dn_meas I s.ro Ψ) (Pt_meas I)
theorem rest_qry (hn : zs.Nodup) (u t : Tab K) (h : ∀ x ∈ R.pts, ¬ Unread s x) :
    rest zs M p l w s (fun g => R.orc (Q.over u (Q.over t g)) (Ψ g)) ≤ rest zs M p (l + (w + p * (M * w384)) * 4) w s Ψ := by
  unfold rest
  refine Rat.le_trans (three p0 l0 w0 (le_of_eq' (Nf_qry _ Ψ)) (Dn_qry' hn u s.ro t) (Pt_qry hn u t h)) (le_of_eq' ?_)
  grind
theorem rest_fill {L : List (Call K)} (hM : s.opened.length ≤ M) (h : (fillL L s).Supp s') : rest zs M p l w s' Ψ +
    p * Skel.lsum zs (fun x => if x ∈ L ∧ Unread s x then Dx (univ Big) zs x Ψ else 0) ≤ rest zs M p l w s Ψ := by
  have a := Rat.mul_le_mul_of_nonneg_left (Pt_fill (zs := zs) (Ψ := Ψ) hM h) p0
  obtain ⟨t, e, _⟩ := fill_eq h
  have b : s'.ro = s.ro := by rw [e]
  unfold rest; rw [b]; grind
theorem rest_step (hl : ∀ e ∈ s.link, e.2.2.length = 64) (k : SB.KS K) (q : BQ K) :
    (istep cd nk cm (s, k) q).E (fun y => rest zs M p l w y.2.1 Ψ) ≤ rest zs M p l w s Ψ := by
  unfold rest
  rw [E_add, E_mul_left]
  refine add_le' (E_le_const _ (Rat.add_nonneg (mnn l0 (Nf_nonneg _)) (mnn w0 (Dn_nonneg _ _))) fun y hy => ?_)
    (Rat.mul_le_mul_of_nonneg_left (Pt_step hl k q) p0)
  exact Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left (Dn_mono (istep_dom hy) Ψ) w0)
end

section
variable {s : ISt K} {g : Gh K} {k : SB.KS K} {h : BH K} {c o : Nat}
theorem lsum_nn {ι : Type} (l : List ι) (p : ι → Prop) [DecidablePred p] {φ : ι → Rat} (h : ∀ x, 0 ≤ φ x) :
    0 ≤ Skel.lsum l fun x => if p x then φ x else 0 := lsum_nonneg fun x _ => by
  split
  · exact h x
  · exact Rat.le_refl
theorem fill_le (hn : zs.Nodup) (H : SB.Full cd h s g k c o) {e : Rat} (he : 0 < e) (T : TT R) (h' : BH K) (Ψ : Fam R) (L : List (Call K))
    (hz : ∀ x ∈ L, x ∈ zs) : U s g k (FR zs cd nk cm T h' Ψ) ≤ (1 + e) * (fillL L s).E (fun s' => U s' g k (FR zs cd nk cm T h' Ψ)) +
      (1 + e⁻¹) * Skel.lsum zs fun x => if x ∈ L ∧ Unread s x then Dx (univ Big) zs x Ψ else 0 := by
  have a : U s g k (FR zs cd nk cm T h' Ψ) ≤ U s g k fun r =>
      (1 + e) * (lazyAll (L.filter fun x => (own s x).isSome) r.1.ro).E (fun t => FR zs cd nk cm T h' Ψ (setRo r t)) +
      (1 + e⁻¹) * Skel.lsum zs fun x => if x ∈ L ∧ Unread s x then Dx (univ Big) zs x Ψ else 0 := U_mono fun G _ r hr => by
    refine Rat.le_trans (FR_rows hn he T (L.filter fun x => (own s x).isSome) fun x hx _ => hz x (List.mem_filter.1 hx).1)
      (Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left (lsum_le fun x _ => ?_) (cinv he)))
    by_cases m : x ∈ (L.filter fun x => (own s x).isSome) ∧ look r.1.ro x = none
    · obtain ⟨m1, m2⟩ := List.mem_filter.1 m.1
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 m2
      rw [if_pos m, if_pos ⟨m1, y, hy, (own_look H.inv hr hy).symm.trans m.2⟩]; exact Rat.le_refl
    · rw [if_neg m]; split
      · exact Dx_nonneg _ _
      · exact Rat.le_refl
  rw [U_add, U_smul] at a
  exact Rat.le_trans a (add_le' (Rat.mul_le_mul_of_nonneg_left (U_fill H (FR_fn T h' Ψ) L) (ge0 (one_add he)))
    (U_le_const (mnn (cinv he) (lsum_nn _ _ fun x => Dx_nonneg x Ψ)) fun _ => Rat.le_refl))
theorem op_le {M : Nat} (H : SB.Full cd h s g k c o) (ho : o ≤ M) : s.opened.length ≤ M :=
  Nat.le_trans H.inv.op_le (Nat.le_trans H.bd.names ho)
theorem probe_cA {N M : Nat} (H : SB.Full cd h s g k c o) (ho : o ≤ M) : w256 + s.names.length * w384 ≤ cA N M := by
  have a := cast_le (Nat.le_trans H.bd.names ho) w384_nn
  have b := cast_nn N w512_nn
  unfold cA; ar
end

section
variable {δ γ e₁ : Rat} (hK : K.toKem.Good δ γ) (hγ : 0 ≤ γ) (h₁ : 0 < e₁) (hn : zs.Nodup) {N M : Nat} {q : BQ K} {f : BA K → TT R}
  {h : BH K} {f' l' w' : Rat} (hf' : 1 ≤ f') (l0 : 0 ≤ l') (w0 : 0 ≤ w') {c₀ o₀ : Nat}
  (IH : ∀ a s g k c o Ψ, SB.Full cd ((q, a) :: h) s g k c o → c ≤ c₀ → o ≤ o₀ → U s g k (FR zs cd nk cm (f a) ((q, a) :: h) Ψ) ≤
    f' * (XI zs cd nk cm (f a) ((q, a) :: h) Ψ (s, k) + rest zs M (1 + e₁⁻¹) l' w' s Ψ)) (hN : c₀ ≤ N) (hM : o₀ ≤ M) (hf : Fair cd h q)
include hK hγ h₁ hn hf' l0 w0 IH hN hM hf
theorem held {e : Rat} (he : 0 < e) {s : ISt K} {g : Gh K} {k : SB.KS K} {c o : Nat} (H : SB.Full cd h s g k c o) (hc : c + q.isCall ≤ c₀)
    (ho : o + q.isOwn ≤ o₀) (hd : ∀ x ∈ need s q, Done s x) (Ψ : Fam R) : U s g k (FR zs cd nk cm (.ask q f) h Ψ) ≤
      (1 + e) ^ (if S2.isPair q = 1 then 2 else q.isCall) * f' * (XL zs cd nk cm q f h Ψ [] s k + rest zs M (1 + e₁⁻¹) (l' + SB.cost γ N M q)
        (w' + (1 + e⁻¹) * (if S2.isPair q = 1 then 2 * w256 else q.isCall * w384)) s Ψ) := by
  have g1 := one_add he
  have p0 := ge0 (one_pw g1 (if S2.isPair q = 1 then 2 else q.isCall))
  have f0 := ge0 hf'
  have a : U s g k (FR zs cd nk cm (.ask q f) h Ψ) ≤ U s g k fun r => (1 + e) ^ (if S2.isPair q = 1 then 2 else q.isCall) *
      (stepF zs cd nk cm q f h Ψ r + (1 + e⁻¹) *
        Skel.lsum (rds r.1 q) fun x => if look r.1.ro x = none ∧ x ∈ zs then Dx (univ Big) zs x Ψ else 0) := U_mono fun G hg r hr =>
    Rat.le_trans (FR_fill hn he) (Rat.mul_le_mul_of_nonneg_right (pw_le g1 (rds_len r.1 q)) (Rat.add_nonneg
      (E_nonneg _ fun _ => (FR_fn _ _ _).nn _) (mnn (cinv he) (lsum_nn _ _ fun x => Dx_nonneg x Ψ))))
  rw [U_smul, U_add, U_smul] at a
  have b := Rat.mul_le_mul_of_nonneg_left (U_hid (zs := zs) H hf hd fun x => Dx_nonneg (uY := univ Big) (zs := zs) x Ψ) (cinv he)
  have st := step_N (nk := nk) (cm := cm) (N := N) (M := M) hK hγ H (F := fun x => FR zs cd nk cm (f x) ((q, x) :: h) Ψ)
    (fun x => FR_fn _ _ _) (X := fun y => f' * (XI zs cd nk cm (f y.1) ((q, y.1) :: h) Ψ y.2 + rest zs M (1 + e₁⁻¹) l' w' y.2.1 Ψ))
    (by omega) (by omega) hf (fun x s' g' k' H' => IH x s' g' k' _ _ Ψ H' hc ho)
    fun y => mnn f0 (Rat.add_nonneg (XI_nonneg ..) (rest_nn (cinv h₁) l0 w0 _ _))
  rw [E_mul_left, E_add, ← XL_nil] at st
  have rs := Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left (c := XL zs cd nk cm q f h Ψ [] s k).2
    (rest_step (cd := cd) (nk := nk) (cm := cm) (zs := zs) (M := M) (Ψ := Ψ) (cinv h₁) l0 w0 (fun e m => (H.inv.link e m).2.2.2.2.1.1) k q)) f0
  have κ0 : 0 ≤ SB.cost γ N M q := Rat.add_nonneg (Rat.add_nonneg (cast_nn _ cA_nn) (cast_nn _ (Rat.add_nonneg cB_nn
    (mnn (by decide) (mnn (cast_nn N hγ) w256_nn))))) (cast_nn _ w256_nn)
  have θ0 : 0 ≤ (1 + e⁻¹) * (if S2.isPair q = 1 then 2 * w256 else q.isCall * w384) := mnn (cinv he) (by
    split
    · exact mnn (by decide) w256_nn
    · exact cast_nn _ w384_nn)
  rw [← Rat.mul_assoc] at b
  refine ar_up (A := SB.cost γ N M q * Nf (univ Big) zs Ψ +
      (1 + e⁻¹) * (if S2.isPair q = 1 then 2 * w256 else q.isCall * w384) * Dn (univ Big) zs s.ro Ψ)
    (Rat.le_trans a (Rat.mul_le_mul_of_nonneg_left ?_ p0)) p0 hf' Rat.le_refl (le_of_eq' (rest_add _ _)) (XL_nonneg _)
    (rest_nn (cinv h₁) l0 w0 _ _) (Rat.add_nonneg (mnn κ0 (Nf_nonneg _)) (mnn θ0 (Dn_nonneg _ _)))
  rw [← Rat.add_assoc]
  exact add_le' (Rat.le_trans st (Rat.add_le_add_right.2 rs)) b
end

section
variable {e₁ : Rat} (h₁ : 0 < e₁) (hn : zs.Nodup) {N M : Nat} {q : BQ K} {f : BA K → TT R} {h : BH K} {F L W : Rat} (hF : 1 ≤ F)
  (l0 : 0 ≤ L) (w0 : 0 ≤ W) {c₁ o : Nat} (ho : o ≤ M) (hf : Fair cd h q)
  (HH : ∀ s g k c Ψ, SB.Full cd h s g k c o → c ≤ c₁ → (∀ x ∈ need s q, Done s x) →
    U s g k (FR zs cd nk cm (.ask q f) h Ψ) ≤ F * (XL zs cd nk cm q f h Ψ [] s k + rest zs M (1 + e₁⁻¹) L W s Ψ))
include h₁ hn hF l0 w0 ho hf HH
theorem noted (l : List (Call K)) : ∀ s g k c (Ψ : Fam R), SB.Full cd h s g k c o → c + l.length ≤ c₁ → (∀ x ∈ l, x ∈ need s q) →
    (∀ x ∈ need s q, x ∈ l ∨ Done s x) → U s g k (FR zs cd nk cm (.ask q f) h Ψ) ≤
      (1 + e₁) ^ l.length * F * (XL zs cd nk cm q f h Ψ l s k + rest zs M (1 + e₁⁻¹) (L + l.length * cA N M) W s Ψ) := by
  have g1 := one_add h₁
  have p0 := cinv h₁
  induction l with
  | nil =>
    intro s g k c Ψ H hc _ hd
    have := HH s g k c Ψ H hc fun x hx => (hd x hx).resolve_left (by simp)
    simpa using this
  | cons x l ih =>
    intro s g k c Ψ H hc hs hd
    rw [List.length_cons] at hc ⊢
    have F1 := one_mul2 (one_pw g1 l.length) hF
    have L0 : 0 ≤ L + l.length * cA N M := Rat.add_nonneg l0 (cast_nn _ cA_nn)
    have A0 : (0 : Rat) ≤ cA N M := cA_nn
    have e1 : (1 + e₁) ^ (l.length + 1) * F = (1 + e₁) * ((1 + e₁) ^ l.length * F) := by rw [Rat.pow_succ]; grind
    have e2 : L + ((l.length + 1 : Nat) : Rat) * cA N M = L + l.length * cA N M + cA N M := by
      rw [Rat.natCast_add]; have : ((1 : Nat) : Rat) = 1 := rfl
      rw [this]; grind
    have up : rest zs M (1 + e₁⁻¹) (L + l.length * cA N M) W s Ψ ≤ rest zs M (1 + e₁⁻¹) (L + l.length * cA N M + cA N M) W s Ψ :=
      rest_mono (by grind) Rat.le_refl
    have r0 := rest_nn (zs := zs) (M := M) p0 L0 w0 s Ψ
    have one : 1 * ((1 + e₁) ^ l.length * F) ≤ (1 + e₁) * ((1 + e₁) ^ l.length * F) := Rat.mul_le_mul_of_nonneg_right g1 (ge0 F1)
    rw [e1, e2]
    by_cases z : x ∈ zs
    case neg =>
      exact Rat.le_trans (U_zero fun G _ r hr => FR_out (need_sub H hf hr x (hs x List.mem_cons_self)) z)
        (mnn (mnn (ge0 g1) (ge0 F1)) (Rat.add_nonneg (XL_nonneg _) (Rat.le_trans r0 up)))
    cases ow : own s x with
    | some y =>
      have a := fill_le (nk := nk) (cm := cm) hn H h₁ (.ask q f) h Ψ [x] fun u hu => List.mem_singleton.1 hu ▸ z
      have b : (fillL [x] s).E (fun s' => U s' g k (FR zs cd nk cm (.ask q f) h Ψ)) ≤ (fillL [x] s).E fun s' =>
          (1 + e₁) ^ l.length * F * (XL zs cd nk cm q f h Ψ l s' k + rest zs M (1 + e₁⁻¹) (L + l.length * cA N M) W s' Ψ) :=
        E_mono_supp fun s' hs' => ih s' g k c Ψ (Full_fill H hs') (by omega)
          (fun u hu => by rw [fill_need hs']; exact hs u (List.mem_cons_of_mem _ hu)) fun u hu => by
            rw [fill_need hs'] at hu
            rcases hd u hu with m | m
            · rcases List.mem_cons.1 m with m | m
              · subst m
                refine .inr ⟨fun e => ?_, fill_read hs' _ List.mem_cons_self⟩
                obtain ⟨t, e', _⟩ := fill_eq hs'
                have : own s' u = own s u := by rw [e']; cases u <;> rfl
                rw [this, ow] at e; cases e
              · exact .inl m
            · exact .inr (m.fill hs')
      rw [E_mul_left] at b
      have d := E_fill (fill_mass [x] s) (fun s' => XL zs cd nk cm q f h Ψ l s' k)
        (fun s' => rest zs M (1 + e₁⁻¹) (L + l.length * cA N M) W s' Ψ) r0 fun s' hs' => rest_fill p0 L0 w0 (op_le H ho) hs'
      rw [XL_own l (by rw [ow]; rfl)]
      have S0 := mnn p0 (lsum_nn zs (fun u => u ∈ [x] ∧ Unread s u) fun u => Dx_nonneg (uY := univ Big) (zs := zs) u Ψ)
      have b' := Rat.mul_le_mul_of_nonneg_left b (ge0 g1)
      have t := one_mul2 g1 F1
      have d' := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans d (Rat.add_le_add_left.2 up)) (ge0 t)
      have s1 := Rat.mul_le_mul_of_nonneg_right t S0
      clear ih HH hd hs e1 e2 one up r0 b d
      grind
    | none =>
      by_cases hx : look s.ro x = none
      case neg =>
        rw [XL_held l ow hx]
        have := ih s g k c Ψ H (by omega) (fun u hu => hs u (List.mem_cons_of_mem _ hu)) fun u hu => (hd u hu).elim
          (fun m => (List.mem_cons.1 m).elim (fun e => .inr (e ▸ ⟨fun _ => hx, fun ⟨y, hy, _⟩ => by rw [ow] at hy; cases hy⟩)) .inl) .inr
        exact ar_up (g := 1) (A := 0) (by rw [Rat.one_mul, Rat.add_zero]; exact this) zero_le_one' F1 one
          (by rw [Rat.add_zero]; exact up) (XL_nonneg _) r0 Rat.le_refl
      have a := U_record (k := k) H (FR_fn (zs := zs) (nk := nk) (cm := cm) (.ask q f) h Ψ)
        (F' := fun b => FR zs cd nk cm (.ask q f) h (cut (fun g => g x) b Ψ)) (fun b => FR_fn _ _ _) ow hx fun r hr => le_of_eq' (FR_cut _ hr)
      have b : (Skel.lsum (univ Big) fun b => U (record s x b) g k (FR zs cd nk cm (.ask q f) h (cut (fun g => g x) b Ψ))) ≤
          Skel.lsum (univ Big) fun b => (1 + e₁) ^ l.length * F * (XL zs cd nk cm q f h (cut (fun g => g x) b Ψ) l (record s x b) k +
            rest zs M (1 + e₁⁻¹) (L + l.length * cA N M) W (record s x b) (cut (fun g => g x) b Ψ)) :=
        lsum_le fun b _ => ih _ g k (c + 1) _ (Full_record H hx b) (by omega)
          (fun u hu => by rw [need_record]; exact hs u (List.mem_cons_of_mem _ hu)) fun u hu => by
            rw [need_record] at hu
            exact (hd u hu).elim (fun m => (List.mem_cons.1 m).elim (fun e => .inr (e ▸ done_record ow b)) .inl) fun m => .inr (m.record x b)
      rw [Skel.lsum_mul_left, Skel.lsum_add, ← XL_new l ow hx] at b
      have d := Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left (c := XL zs cd nk cm q f h Ψ (x :: l) s k).2
        (rest_record (M := M) (Ψ := Ψ) p0 L0 w0 hn ow)) (ge0 F1)
      have n0 : 0 ≤ Nf (univ Big) zs Ψ := Nf_nonneg _
      have pr := Rat.mul_le_mul_of_nonneg_right (probe_cA (N := N) H ho) n0
      refine ar_up (g := 1) (A := cA N M * Nf (univ Big) zs Ψ + 0 * Dn (univ Big) zs s.ro Ψ) ?_ zero_le_one' F1 one
        (by rw [rest_add, Rat.add_zero]; exact Rat.le_refl) (XL_nonneg _) r0 (by rw [Rat.zero_mul, Rat.add_zero]; exact mnn A0 n0)
      rw [Rat.one_mul, Rat.zero_mul, Rat.add_zero]
      exact Rat.le_trans a (add_le' (Rat.le_trans b d) pr)
end

end E2E.S2.Bx

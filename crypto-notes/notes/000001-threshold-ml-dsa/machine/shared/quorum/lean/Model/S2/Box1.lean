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

end E2E.S2.Bx

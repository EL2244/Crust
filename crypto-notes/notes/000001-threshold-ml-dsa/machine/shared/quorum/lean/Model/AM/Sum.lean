import Model.AM.Move
set_option linter.unusedSectionVars false
namespace E2E.AD.MP
open Lean.Grind MM Fields Classical
open MM.Packed MM.Packed.Lay MM.Index
open Par (upE)
open E2E.PE (mem_hon)
open E2E.PP

section Gen
variable {E ι : Type} [Field E] [DecidableEq ι] {P : Packed.Prog E} {Φ : Fold E} {ς γ γ1 : E} (o : P.Ok Φ) {pt : ι → E} {S D H : List ι}
include o
theorem folds_W (hS : Distinct pt S) (hD : D.Nodup) (hDS : D ⊆ S) (hH : H.Nodup) (hHS : H ⊆ S) {f : Nat} (lD : f + f + 1 ≤ D.length)
    {B B' : Nat → E → E} (pB : ∀ n, n < P.nW → IsPoly (f + 1) (B n)) (pB' : ∀ n, n < P.nW → IsPoly (f + 1) (B' n))
    (z : ∀ n, n < P.nW → B' n 0 = B n 0) (cr : ∀ j ∈ D, j ∉ H → ∀ n, n < P.nW → B' n (pt j) = B n (pt j))
    (a v v' : ι → Nat → E → E) (e : ∀ i ∈ H, i ∈ D → ∀ n, n < P.nW → v i n (pt i) = B n (pt i) ∧ v' i n (pt i) = B' n (pt i)) (j : Nat) :
    lsum H (fun i => term1 P Φ pt S D ς γ (a i) (v' i) j i) = lsum H (fun i => term1 P Φ pt S D ς γ (a i) (v i) j i) ∧
    lsum H (fun i => term2 P Φ pt S D ς γ γ1 (a i) (v' i) j i) = lsum H fun i => term2 P Φ pt S D ς γ γ1 (a i) (v i) j i := by
  let O : Nat → E → E := fun _ _ => 0
  have s1 : ∀ (w : ι → Nat → E → E) (W : Nat → E → E), (∀ i ∈ H, i ∈ D → ∀ n, n < P.nW → w i n (pt i) = W n (pt i)) →
      lsum H (fun i => term1 P Φ pt S D ς γ (a i) (w i) j i) =
        lsum H (fun i => P.Lsig pt S ς i * Prog.in1 Φ ((P.log (a i) O).first γ ς) (Φ.e1 j) (pt i)) +
        lsum H fun i => if i ∈ D then lag pt D i 0 *
          (fun y => Prog.in1 Φ ((P.log O W).second γ) (Φ.e1 j) y - (P.h1 j).fn W y) (pt i) else 0 := fun w W ew => by
    rw [← lsum_add]
    refine lsum_congr fun i hi => ?_
    unfold term1
    rw [in1_S (B := O) o fun _ _ => rfl]
    split
    · rw [in1_W (A := O) o (ew i hi ‹_›), Aff.congr (o.ru j).2.1 (ew i hi ‹_›)]
    · rfl
  have s2 : ∀ (w : ι → Nat → E → E) (W : Nat → E → E), (∀ i ∈ H, i ∈ D → ∀ n, n < P.nW → w i n (pt i) = W n (pt i)) →
      lsum H (fun i => term2 P Φ pt S D ς γ γ1 (a i) (w i) j i) =
        lsum H (fun i => P.Lsig pt S ς i * Prog.in2 Φ (P.x0.fn (a i)) (P.y0.fn (a i)) ((P.log (a i) O).first γ ς) γ1 (Φ.e2 j) (pt i)) +
        lsum H fun i => if i ∈ D then lag pt D i 0 *
          (fun y => Prog.in2 Φ (P.x0'.fn W) (P.y0'.fn W) ((P.log O W).second γ) γ1 (Φ.e2 j) y - (P.h2 j).fn W y) (pt i) else 0 :=
    fun w W ew => by
    rw [← lsum_add]
    refine lsum_congr fun i hi => ?_
    unfold term2
    rw [in2_S (B := O) o fun _ _ => rfl]
    split
    · rw [in2_W (A := O) o (ew i hi ‹_›), Aff.congr (o.ru j).2.2 (ew i hi ‹_›)]
    · rfl
  constructor
  · rw [s1 v' B' fun i hi d n hn => (e i hi d n hn).2, s1 v B fun i hi d n hn => (e i hi d n hn).1,
      Chk.hon_D hS hD hDS hH hHS
        ((Prog.in1_isPoly (Prog.second_isPoly o O pB _) _).sub ((Aff.isPoly (o.ru j).2.1 pB).mono (by omega)))
        ((Prog.in1_isPoly (Prog.second_isPoly o O pB' _) _).sub ((Aff.isPoly (o.ru j).2.1 pB').mono (by omega))) lD
        (fun i hi hn => by rw [in1_W (A := O) o (cr i hi hn), Aff.congr (o.ru j).2.1 (cr i hi hn)])
        (by rw [in1_W (A := O) o z, Aff.congr (o.ru j).2.1 z])]
  · rw [s2 v' B' fun i hi d n hn => (e i hi d n hn).2, s2 v B fun i hi d n hn => (e i hi d n hn).1,
      Chk.hon_D hS hD hDS hH hHS
        ((Prog.in2_isPoly (Prog.second_isPoly o O pB _) (Aff.isPoly o.r0'.1 pB) (Aff.isPoly o.r0'.2 pB) _ _).sub
          ((Aff.isPoly (o.ru j).2.2 pB).mono (by omega)))
        ((Prog.in2_isPoly (Prog.second_isPoly o O pB' _) (Aff.isPoly o.r0'.1 pB') (Aff.isPoly o.r0'.2 pB') _ _).sub
          ((Aff.isPoly (o.ru j).2.2 pB').mono (by omega))) lD
        (fun i hi hn => by rw [in2_W (A := O) o (cr i hi hn), Aff.congr (o.ru j).2.2 (cr i hi hn)])
        (by rw [in2_W (A := O) o z, Aff.congr (o.ru j).2.2 z])]
end Gen

attribute [local irreducible] Par.task Par.lay Task.M1 Task.M2 Task.M Par.opening
variable {R : Par} {i : Id} (x : Ctx R i) {t : RunSt} {c0 : List Common} (b : Nat → FP) (σ : Bool) {ω : Om}
  (cw : ∀ n, n < nW R.task + 12 → Cons ptP R.f (R.hon R.S) fun j => atW R ω t j n)
include x cw
theorem showU_sum (r n : Nat) : lsum (R.hon (grp R r)) (showU R t c0 b i σ ω r n) = 0 := by
  have h := x.h; have k := x.k
  have O := openSpec h k
  have o := P_ok h k c0
  have M := M_facts h k
  have hP := (lt_P_q (Nat.le_refl 256)).1
  have fW : ∀ m, m < nW R.task → IsPoly (R.f + 1) (PW R ω t m) ∧ ∀ j ∈ R.hon R.S, PW R ω t m (ptP j) = atW R ω t j m := fun m hm =>
    ⟨cons_poly (distH h k).2.1 (hon_sizes h k).2.2.1 (cw m (by omega)), fun _ hj => interp_pt (distH h k).2.1 _ hj⟩
  have dp : ∀ m, IsPoly (R.f + 1) fun y : FP => b m * mu R i σ y := fun m => (mu_poly x σ).smul _
  by_cases r5 : r = 5
  · unfold showU terms grp
    simp only [r5, if_true]
    by_cases c : n < 648 * R.task.K
    · have gt : ∀ G : Nat → FP, (tab (648 * R.task.K) G).getD n 0 = G n := fun G => by simp [tab, c]
      have ou := Layout.oS_lt (T := R.task)
      have bw := Layout.baseW_eq (T := R.task)
      have hu : oU R.task + n < nW R.task := by unfold oE at bw; omega
      have nD : (R.hon R.D).Nodup := (PE.D_nodup h).filter _
      have p1 := (O.upoly c0 n R.f (PW R ω t) fun y hy => (fW y hy).1).sub ((fW _ hu).1.mono (show R.f + 1 ≤ R.f + R.f + 1 by omega))
      have p2 := (O.upoly c0 n R.f (fun m y => PW R ω t m y + b m * mu R i σ y) fun y hy => (fW y hy).1.add (dp y)).sub
        (((fW _ hu).1.add (dp (oU R.task + n))).mono (show R.f + 1 ≤ R.f + R.f + 1 by omega))
      have e := Chk.hon_D ((sepP h k).party.subset (PE.D_nodup h) fun _ y => S_sub (D_subS k y)) (PE.D_nodup h) (fun _ y => y) nD
        hon_sub p1 p2 (by have := PE.D_len h; omega) (fun j hj hn => by
          have hc : j ∈ R.cOld := cor_of h k (S_sub (D_subS k hj)) fun y => hn (mem_hon.2 ⟨hj, (mem_hon.1 y).2⟩)
          simp only [mu_cor σ hc]
          rw [O.ucongr c0 n _ (PW R ω t · (ptP j)) fun _ _ => by grind]; grind) (by
          simp only [mu_zero σ hP]
          rw [O.ucongr c0 n _ (PW R ω t · 0) fun _ _ => by grind]; grind)
      simp only [gt]
      rw [lsum_sub, lsum_congr (l := R.hon R.D) fun j hj => by
          have hs := mem_hon.2 ⟨D_subS k (mem_hon.1 hj).1, (mem_hon.1 hj).2⟩
          rw [O.ucongr c0 n _ (PW R ω t · (ptP j)) fun y hy => ((fW y hy).2 j hs).symm, ← (fW _ hu).2 j hs],
        lsum_congr (l := R.hon R.D) (f := fun j => R.wt ptP j *
            ((R.lay c0).C.uval n (fun y _ => atW R ω t j y + b y * mu R i σ (ptP j)) 0 - _)) fun j hj => by
          have hs := mem_hon.2 ⟨D_subS k (mem_hon.1 hj).1, (mem_hon.1 hj).2⟩
          rw [O.ucongr c0 n _ (fun y => PW R ω t y (ptP j) + b y * mu R i σ (ptP j))
            fun y hy => by rw [(fW y hy).2 j hs], ← (fW _ hu).2 j hs]]
      have w : ∀ G : Id → FP, lsum (R.hon R.D) (fun j => R.wt ptP j * G j)
          = lsum (R.hon R.D) fun j => if j ∈ R.D then lag ptP R.D j 0 * G j else 0 := fun G =>
        lsum_congr fun j hj => by rw [Par.wt, if_pos (mem_hon.1 hj).1, if_pos (mem_hon.1 hj).1]
      rw [w, w, e]; grind
    · exact lsum_eq_zero fun _ _ => by simp [tab, c]; grind
  have up : ∀ {N d : Nat} {p : Nat → FP → FP}, (∀ n, n < N → IsPoly d (p n)) →
      ∃ G : Nat → EP → EP, ∀ n, n < N → IsPoly d (G n) ∧ ∀ x, G n (XP.emb x) = XP.emb (p n x) := fun {N d p} hp =>
    Classical.axiomOfChoice (r := fun n (G : EP → EP) => n < N → IsPoly d G ∧ ∀ x, G (XP.emb x) = XP.emb (p n x)) fun n =>
      if c : n < N then (XP.hom.isPoly (hp n c)).imp fun _ x _ => x else ⟨fun _ => 0, fun x => absurd x c⟩
  obtain ⟨B, hB⟩ := up fun m hm => (fW m hm).1
  obtain ⟨B', hB'⟩ := up (N := nW R.task) fun m hm => (fW m hm).1.add (dp m)
  have z0 : (0 : EP) = XP.emb 0 := XP.hom.zero.symm
  have F := folds_W (ς := (R.lay c0).ς) (γ := (R.lay c0).γ) (γ1 := (R.lay c0).γ1) o (sepE (sepP h k)).party (PE.D_nodup h)
    (fun _ y => S_sub (D_subS k y)) ((pl_nodup h k).filter _) hon_sub (f := R.f) (by have := PE.D_len h; omega)
    (fun m hm => (hB m hm).1) (fun m hm => (hB' m hm).1)
    (fun m hm => by rw [z0, (hB m hm).2, (hB' m hm).2, mu_zero σ hP]; congr 1; grind)
    (fun j hj hn m hm => by
      rw [(hB m hm).2, (hB' m hm).2, mu_cor σ (cor_of h k (S_sub (D_subS k hj)) hn)]; congr 1; grind)
    (fun j => upE (atS R ω t j)) (fun j => upE (atW R ω t j)) (fun j => upE fun m => atW R ω t j m + b m * mu R i σ (ptP j))
    (fun j hj d m hm => by
      have hs := mem_hon.2 ⟨D_subS k d, (mem_hon.1 hj).2⟩
      rw [(hB m hm).2, (hB' m hm).2, (fW m hm).2 j hs]; exact ⟨rfl, rfl⟩)
  rw [show grp R r = R.places from if_neg r5]
  unfold showU
  by_cases r11 : r = 11
  · simp only [r11, (terms_fold _ _ _ _).1]
    exact flat_sum XP _ _ (fun j _ => (F j).1) n
  by_cases r13 : r = 13
  · simp only [r13, (terms_fold _ _ _ _).2]
    exact flat_sum XP _ _ (fun j _ => (F j).2) n
  · exact lsum_eq_zero fun _ _ => by simp only [terms, r5, r11, r13, if_false, List.getD_nil]; grind

end E2E.AD.MP

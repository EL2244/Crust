import Model.PP.CoreGate
import Model.PP.CoreMove
set_option linter.unusedSectionVars false
namespace E2E.PP
open Lean.Grind MM Fields Classical
open MM.Packed MM.Packed.Lay MM.Index
open Par (upE)
open E2E.PE (Amt Sh Near mem_hon)
attribute [local irreducible] Par.task Par.lay Task.M1 Task.M2 Task.M Par.opening

section
variable {F E : Type} [Field F] [Field E] (X : Ext F E) (N : Nat) (γ : E)
noncomputable def cmb (v : Nat → F) : E := Packed.comb (fun _ => eltAt X v N) N (fun n _ => X.emb (v n)) γ 0
theorem cmb_congr {v v' : Nat → F} (e : ∀ n, n < N + X.dim → v n = v' n) : cmb X N γ v = cmb X N γ v' := by
  unfold cmb Packed.comb eltAt
  simp only
  rw [X.ofCoords_congr (c' := fun k => v' (N + k)) fun k hk => e _ (by omega),
    lsum_congr (g := fun k => γ ^ (k + 1) * X.emb (v' k)) fun k hk => by rw [e k (by have := List.mem_range.1 hk; omega)]]
theorem cmb_step {b b' : Nat → F} (e : cmb X N γ b' = cmb X N γ b) (v : Nat → F) (c : F) :
    cmb X N γ (fun n => v n + (b' n - b n) * c) = cmb X N γ v := by
  unfold cmb Packed.comb eltAt at e ⊢
  simp only at e ⊢
  rw [X.ofCoords_congr (c' := fun k => v (N + k) + c * (b' (N + k) - b (N + k))) fun k _ => by grind, X.ofCoords_add,
    X.ofCoords_smul, X.ofCoords_sub,
    lsum_congr (g := fun t => γ ^ (t + 1) * X.emb (v t) + (γ ^ (t + 1) * X.emb (b' t) - γ ^ (t + 1) * X.emb (b t)) * X.emb c)
      fun t _ => by rw [X.hom.add, X.hom.mul, X.hom.sub]; grind,
    lsum_add, lsum_mul_right, lsum_sub]
  grind
theorem cmb_steps {a a' : Nat → Nat → F} (w : Nat → F) (l : List Nat) (e : ∀ g ∈ l, cmb X N γ (a' · g) = cmb X N γ (a · g))
    (v : Nat → F) : cmb X N γ (fun n => v n + lsum l fun g => (a' n g - a n g) * w g) = cmb X N γ v := by
  induction l generalizing v with
  | nil => exact cmb_congr X N γ fun n _ => by rw [lsum_nil]; grind
  | cons g l ih =>
    rw [← cmb_step X N γ (e g List.mem_cons_self) v (w g),
      ← ih (fun y hy => e y (List.mem_cons_of_mem _ hy)) fun n => v n + (a' n g - a n g) * w g]
    exact cmb_congr X N γ fun n _ => by rw [lsum_cons]; grind
theorem flat_sum {α : Type} (H : List Id) (J : List α) {T T' : Id → α → E} (e : ∀ j ∈ J, lsum H (T' · j) = lsum H (T · j)) (n : Nat) :
    lsum H (fun i => (J.flatMap fun j => coords X (T i j)).getD n 0 - (J.flatMap fun j => coords X (T' i j)).getD n 0) = 0 := by
  induction J generalizing n with
  | nil => exact lsum_eq_zero fun _ _ => by simp only [List.flatMap_nil, List.getD_nil]; grind
  | cons j J ih =>
    have len : ∀ y : E, (coords X y).length = X.dim := fun y => by simp [coords, tab]
    by_cases c : n < X.dim
    · have g : ∀ (y : E) (l : List F), (coords X y ++ l).getD n 0 = X.coord y n := fun y l => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [len]; exact c)]; simp [coords, tab, c]
      have s : ∀ (l : List Id) (U : Id → E), lsum l (fun i => X.coord (U i) n) = X.coord (lsum l U) n := fun l U => by
        induction l with
        | nil => exact (X.coord_zero n c).symm
        | cons a l ih => rw [lsum_cons, lsum_cons, ih, X.coord_add _ _ _ c]
      simp only [List.flatMap_cons, g]
      rw [lsum_sub, s, s, e j List.mem_cons_self]; grind
    · have g : ∀ (y : E) (l : List F), (coords X y ++ l).getD n 0 = l.getD (n - X.dim) 0 := fun y l => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [len]; omega), len, List.getD_eq_getElem?_getD]
      simp only [List.flatMap_cons, g]
      exact ih (fun y hy => e y (List.mem_cons_of_mem _ hy)) _
end

variable {R : Par} (h : R.Ok) (k : R.pk) {t : RunSt} {c0 : List Common} {ω : Om} (g : Good R ω t c0)
include h k g
theorem exists_lift (a' : Nat → Nat → FP) (b' : Nat → FP) : ∃ A B A' B', Lift R (secS R ω t) (secW R ω t) A B ∧ Lift R a' b' A' B' ∧
    Mov (R.lay c0).P ptE R.cOld A B A' B' ∧
    (∀ j ∈ R.hon R.places, ∀ n, n < nS R.task → upE (atS R ω t j) n (ptE j) = A n (ptE j) ∧
      upE (mvS R (atS R ω t) (secS R ω t) a' j) n (ptE j) = A' n (ptE j)) ∧
    ∀ j ∈ R.hon R.S, ∀ n, n < nW R.task → upE (atW R ω t j) n (ptE j) = B n (ptE j) ∧
      upE (mvW R (atW R ω t) (secW R ω t) b' j) n (ptE j) = B' n (ptE j) := by
  have up : ∀ {N d : Nat} {p : Nat → FP → FP}, (∀ n, n < N → IsPoly d (p n)) →
      ∃ G : Nat → EP → EP, ∀ n, n < N → IsPoly d (G n) ∧ ∀ x, G n (XP.emb x) = XP.emb (p n x) := fun {N d p} hp =>
    Classical.axiomOfChoice (r := fun n (G : EP → EP) => n < N → IsPoly d G ∧ ∀ x, G (XP.emb x) = XP.emb (p n x)) fun n =>
      if c : n < N then (XP.hom.isPoly (hp n c)).imp fun _ x _ => x else ⟨fun _ => 0, fun x => absurd x c⟩
  have fS := fun n (hn : n < nS R.task) => PS_facts h k g (n := n) (by omega)
  have fW := fun n (hn : n < nW R.task) => PW_facts h k g (n := n) (by omega)
  have fb := fb_eq h k
  have cf := h.S_cor
  obtain ⟨A, hA⟩ := up fun n hn => (fS n hn).1
  obtain ⟨B, hB⟩ := up fun n hn => (fW n hn).1
  obtain ⟨U, hU⟩ := up (N := nS R.task) fun n _ => dS_low h k (secS R ω t) a' n
  obtain ⟨W, hW⟩ := up (N := nW R.task) (p := dV R ptP (secW R ω t) b') fun n _ => (ell_isPoly ptP R.cOld).smul _
  have z : (0 : EP) = XP.emb 0 := XP.hom.zero.symm
  refine ⟨A, B, fun n x => A n x + U n x, fun n x => B n x + W n x,
    ⟨fun n hn => (hA n hn).1, fun n hn => (hB n hn).1, fun n s hn hs => by rw [(hA n hn).2, (fS n hn).2.2 s hs],
      fun n hn => by rw [z, (hB n hn).2, (fW n hn).2.2]⟩,
    ⟨fun n hn => (hA n hn).1.add ((hU n hn).1.mono (by omega)), fun n hn => (hB n hn).1.add ((hW n hn).1.mono (by omega)),
      fun n s hn hs => ?_, fun n hn => ?_⟩,
    ⟨fun n hn => κ_eq h k c0 ▸ poly_cg (hU n hn).1 fun _ => by grind, fun n hn => poly_cg (hW n hn).1 fun _ => by grind,
      fun c hc n hn => ?_, fun c hc n hn => ?_⟩, fun j hj n hn => ⟨?_, ?_⟩, fun j hj n hn => ⟨?_, ?_⟩⟩
  · simp only [(hA n hn).2, (hU n hn).2, (fS n hn).2.2 s hs, dS_slot h k _ _ _ hs, XP.hom.sub]; grind
  · rw [z]; simp only [(hB n hn).2, (hW n hn).2, (fW n hn).2.2, dV_zero (lt_P_q (Nat.le_refl 256)).1, XP.hom.sub]; grind
  · simp only [(hU n hn).2, dS_cor h k _ _ _ hc, XP.hom.zero]; grind
  · simp only [(hW n hn).2, dV_cor ptP _ _ _ hc, XP.hom.zero]; grind
  · rw [(hA n hn).2, (fS n hn).2.1 j hj]; rfl
  · simp only [(hA n hn).2, (hU n hn).2, (fS n hn).2.1 j hj, upE, mvS, XP.hom.add]
  · rw [(hB n hn).2, (fW n hn).2.1 j hj]; rfl
  · simp only [(hB n hn).2, (hW n hn).2, (fW n hn).2.1 j hj, upE, mvW, XP.hom.add]

omit h k g in
theorem fold_hon (cs : List Common) (i : Id) (h1 h2 hh : EP) : R.foldTerm cs i h1 h2 hh = coords XP
    ((R.lay cs).P.Lsig ptE R.places (R.lay cs).ς i * h1 + if i ∈ R.D then lag ptE R.D i 0 * (h2 - hh) else 0) := by
  unfold Par.foldTerm Par.wt
  simp only
  split
  · rw [XP.hom.lag, XP.hom.zero]
  · rw [XP.hom.zero, show (0 : EP) * (h2 - hh) = 0 by grind]
omit h k g in
theorem terms_fold (cs : List Common) (i : Id) (a b : Nat → FP) :
    terms R cs 11 i a b = ((tab (2 * R.task.M1 - 2) (· + 1)).flatMap fun j => coords XP
      (term1 (R.lay cs).P (R.lay cs).Φ ptE R.places R.D (R.lay cs).ς (R.lay cs).γ (upE a) (upE b) j i)) ∧
    terms R cs 13 i a b = (0 :: tab (2 * R.task.M2 - 1) (· + 2)).flatMap fun j => coords XP
      (term2 (R.lay cs).P (R.lay cs).Φ ptE R.places R.D (R.lay cs).ς (R.lay cs).γ (R.lay cs).γ1 (upE a) (upE b) j i) := by
  unfold terms term1 term2
  simp only [fold_hon, Nat.reduceEqDiff, if_true, if_false, and_self]

variable (O : OpenSpec R) {a' : Nat → Nat → FP} {b' : Nat → FP} {c' : Nat → Fq}
  (T : Tg R c0 (secS R ω t) (secW R ω t) (secQ R ω t) a' b' c')
include O T
theorem padU_sum (r n : Nat) :
    lsum (R.hon (grp R r)) (padU R c0 (atS R ω t) (atW R ω t) (secS R ω t) a' (secW R ω t) b' r n) = 0 := by
  have o := P_ok h k c0
  have M := M_facts h k
  have hW : ∀ i ∈ R.hon R.places, i ∈ R.D → i ∈ R.hon R.S := fun i hi hd => mem_hon.2 ⟨D_subS k hd, (mem_hon.1 hi).2⟩
  obtain ⟨A, B, A', B', l, l', m, eS, eW⟩ := exists_lift h k g a' b'
  by_cases r5 : r = 5
  · unfold padU terms grp
    simp only [r5, if_true]
    by_cases c : n < 648 * R.task.K
    · have gt : ∀ G : Nat → FP, (tab (648 * R.task.K) G).getD n 0 = G n := fun G => by simp [tab, c]
      have ou := Layout.oS_lt (T := R.task)
      have bw := Layout.baseW_eq (T := R.task)
      have hu : oU R.task + n < nW R.task := by unfold oE at bw; omega
      have fW := fun x (hx : x < nW R.task) => PW_facts h k g (n := x) (by omega)
      have nD : (R.hon R.D).Nodup := (PE.D_nodup h).filter _
      have p1 := (O.upoly c0 n R.f (PW R ω t) fun x hx => (fW x hx).1).sub ((fW _ hu).1.mono (show R.f + 1 ≤ R.f + R.f + 1 by omega))
      have p2 := (O.upoly c0 n R.f (fun x y => PW R ω t x y + dV R ptP (secW R ω t) b' x y)
        fun x hx => (fW x hx).1.add (dV_poly h _ _ _ _)).sub
        (((fW _ hu).1.add (dV_poly h ptP (secW R ω t) b' (oU R.task + n))).mono (show R.f + 1 ≤ R.f + R.f + 1 by omega))
      have e := Chk.hon_D ((sepP h k).party.subset (PE.D_nodup h) fun _ x => S_sub (D_subS k x)) (PE.D_nodup h) (fun _ x => x) nD
        hon_sub p1 p2 (by have := PE.D_len h; omega) (fun j hj hn => by
          have hc : j ∈ R.cOld := cor_of h k (S_sub (D_subS k hj)) fun y => hn (mem_hon.2 ⟨hj, (mem_hon.1 y).2⟩)
          simp only [dV_cor ptP _ _ _ hc]
          rw [O.ucongr c0 n _ (PW R ω t · (ptP j)) fun _ _ => by grind]; grind) (by
          have z := dV_zero (R := R) (lt_P_q (Nat.le_refl 256)).1 (secW R ω t) b'
          rw [O.ucongr c0 n _ b' fun x hx => by rw [(fW x hx).2.2, z]; grind,
            O.ucongr c0 n (PW R ω t · 0) (secW R ω t) fun x hx => (fW x hx).2.2, (fW _ hu).2.2, z, O.uval c0 _ _ g.rel n c,
            ← O.uval c0 _ _ T.rel n c]
          grind)
      simp only [gt]
      rw [lsum_sub, lsum_congr (l := R.hon R.D) fun i hi => by
          have hs := mem_hon.2 ⟨D_subS k (mem_hon.1 hi).1, (mem_hon.1 hi).2⟩
          rw [O.ucongr c0 n _ (PW R ω t · (ptP i)) fun x hx => ((fW x hx).2.1 i hs).symm, ← (fW _ hu).2.1 i hs],
        lsum_congr (l := R.hon R.D) (f := fun i => R.wt ptP i * ((R.lay c0).C.uval n (fun x _ => mvW R _ _ _ i x) 0 - _)) fun i hi => by
          have hs := mem_hon.2 ⟨D_subS k (mem_hon.1 hi).1, (mem_hon.1 hi).2⟩
          rw [O.ucongr c0 n _ (fun x => PW R ω t x (ptP i) + dV R ptP (secW R ω t) b' x (ptP i))
            fun x hx => by rw [(fW x hx).2.1 i hs]; rfl, mvW, ← (fW _ hu).2.1 i hs]]
      have w : ∀ G : Id → FP, lsum (R.hon R.D) (fun i => R.wt ptP i * G i)
          = lsum (R.hon R.D) fun i => if i ∈ R.D then lag ptP R.D i 0 * G i else 0 := fun G =>
        lsum_congr fun i hi => by rw [Par.wt, if_pos (mem_hon.1 hi).1, if_pos (mem_hon.1 hi).1]
      rw [w, w, e]; grind
    · exact lsum_eq_zero fun _ _ => by simp [tab, c]; grind
  have fb := fb_eq h k
  have F := folds o m (lift_same h k T l l') (sepE (sepP h k)).party (PE.D_nodup h) (fun _ x => S_sub (D_subS k x))
    ((pl_nodup h k).filter _) hon_sub (fun _ => cor_of h k) (fb := R.task.fb) (f := R.f) (by omega) (by have := PE.D_len h; omega)
    (by rw [κ_eq h k]; omega) l.pA l'.pA l.pB l'.pB
  have c1 := fun i hi j => term_congr (S := R.places) (D := R.D) (ς := (R.lay c0).ς) (γ := (R.lay c0).γ) (γ1 := (R.lay c0).γ1) o
    (fun x hx => (eS i hi x hx).1) (fun d x hx => (eW i (hW i hi d) x hx).1) j
  have c2 := fun i hi j => term_congr (S := R.places) (D := R.D) (ς := (R.lay c0).ς) (γ := (R.lay c0).γ) (γ1 := (R.lay c0).γ1) o
    (fun x hx => (eS i hi x hx).2) (fun d x hx => (eW i (hW i hi d) x hx).2) j
  have Φ := Φ_eq h k c0
  rw [show grp R r = R.places from if_neg r5]
  unfold padU
  by_cases r11 : r = 11
  · simp only [r11, (terms_fold _ _ _ _).1]
    refine flat_sum XP _ _ (fun j hj => ?_) n
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hj
    have hy := List.mem_range.1 hy
    exact (lsum_congr fun i hi => (c2 i hi _).1).trans (((F _).1 (by omega) (by omega)).trans (lsum_congr fun i hi => (c1 i hi _).1.symm))
  by_cases r13 : r = 13
  · simp only [r13, (terms_fold _ _ _ _).2]
    refine flat_sum XP _ _ (fun j hj => ?_) n
    have hj : j ≠ 1 ∧ j < 2 * R.task.M2 + 1 := by
      simp only [tab, List.mem_cons, List.mem_map, List.mem_range] at hj
      rcases hj with rfl | ⟨y, _, rfl⟩ <;> omega
    exact (lsum_congr fun i hi => (c2 i hi _).2).trans (((F _).2 hj.1 (by omega)).trans (lsum_congr fun i hi => (c1 i hi _).2.symm))
  · exact lsum_eq_zero fun _ _ => by simp only [terms, r5, r11, r13, if_false, List.getD_nil]; grind

end E2E.PP

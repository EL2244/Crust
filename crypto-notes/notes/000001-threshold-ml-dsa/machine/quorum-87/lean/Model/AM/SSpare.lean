import Model.AM.SChain
import Model.PP.Main
import Model.PE.Main
set_option linter.unusedSectionVars false
/-! The static moves, made to keep the coordinates of the corrupted parties. -/
namespace E2E.AD
open Lean.Grind MM Fields Classical E2E.AD.UB
open E2E.PE (mem_hon)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] Pg.keygen Pg.keygenShape Par.step Par.conv Sig.sumTo
variable {R : Par} {Φ : Type} {ω ω' v v' : Om} {t : RunSt} {c0 : List Common} {C D : Id → Bool}

def Move (R : Par) (nw : PE.Nw Φ) : Prop := ∀ t c0, StructKB R t c0 → ∃ Ψ : Om × Φ → Om × Φ,
  (∀ y y', GoodKB R y.1 t c0 → GoodKB R y'.1 t c0 → Ψ y = Ψ y' → y = y') ∧
  ∀ y, GoodKB R y.1 t c0 → let a := secOf (R.hon R.S) (R.outAt (Ψ y).1 t c0); let d := nw (Ψ y).1 t c0 a (Ψ y).2
    FitS R.f (R.hon R.S) (R.outAt (Ψ y).1 t c0) a ∧ Link R t y.1 (Ψ y).1 ⟨c0, fun j => (d.1.sub a).at R.cOld j, d.2.1, d.2.2⟩ R.i0
def LtOk (R : Par) (nw : NwS Φ) : Prop := ∀ C v t c a φ l, Supp R c (nw C v t c a (φ, l)).1 ∧ (R.kind = .batch → (nw C v t c a (φ, l)).2.2 = l) ∧
  ∀ l', (nw C v t c a (φ, l)).1 = (nw C v t c a (φ, l')).1 ∧ (nw C v t c a (φ, l)).2.1 = (nw C v t c a (φ, l')).2.1
theorem alike_wipe (e : wipe R.C v' = wipe R.C v) {l : List Id} {j : Id} (hj : j ∈ R.hon l) : FB.Alike R v t v' t j :=
  ⟨view_of_wipe_eq e _ (mem_hon.1 hj).2, rfl⟩
theorem link_wipe {Dx lead lt lt' i0} (h : R.Ok) (e : wipe R.C ω' = wipe R.C ω) (e' : wipe R.C v' = wipe R.C v)
    (el : wipe R.C (shown R v' lt') = wipe R.C (shown R v lt)) (L : Link R t ω v ⟨c0, Dx, lead, lt⟩ i0) : Link R t ω' v' ⟨c0, Dx, lead, lt'⟩ i0 :=
  ⟨fun j hj r hr => by rw [(alike_wipe e hj).1, (alike_wipe e' hj).1]; exact L.send j hj r hr,
   fun j hj J => by rw [view_of_wipe_eq e J (mem_hon.1 hj).2, view_of_wipe_eq e' J (mem_hon.1 hj).2]; exact L.peek j hj J,
   fun j hj => by rw [(alike_wipe e hj).outAt, (alike_wipe e' hj).outAt]; exact L.out j hj,
   fun j hj => by
    rw [(alike_wipe e hj).1, ← L.priv j hj]
    exact (priv_shown h (mem_hon.1 hj).1 _ v' v' _ _).trans ((congrArg (R.priv · j) (alike_wipe el hj).1).trans
      (priv_shown h (mem_hon.1 hj).1 _ v v _ _).symm),
   fun j hj => by
    have := L.first j hj
    simp only [firstOf, (alike_wipe e hj).1, (alike_wipe e' hj).1, (alike_wipe e hj).outAt, (alike_wipe e' hj).outAt] at this ⊢
    exact this⟩
theorem wipe_ext (h1 : ∀ x : Ix, ¬ (D x.2.2.1 || D x.2.2.2.1) = true → v'.1 x = v.1 x ∧ v'.2.1 x = v.2.1 x)
    (h2 : ∀ b : Bx, ¬ D b.1 = true → v'.2.2 b = v.2.2 b) : wipe D v' = wipe D v := by
  refine Prod.ext (funext fun x => ?_) (Prod.ext (funext fun x => ?_) (funext fun x => ?_)) <;> simp only [wipe] <;> split
  · rfl
  · exact (h1 x ‹_›).1
  · rfl
  · exact (h1 x ‹_›).2
  · rfl
  · exact h2 x ‹_›
theorem merge_merge (a b c d : Om) : UB.merge D (UB.merge D a b) (UB.merge D c d) = UB.merge D a d := by
  refine Prod.ext (funext fun x => ?_) (Prod.ext (funext fun x => ?_) (funext fun x => ?_)) <;> simp only [UB.merge] <;> split <;> rfl
theorem merge_self (a : Om) : UB.merge D a a = a := by
  refine Prod.ext (funext fun x => ?_) (Prod.ext (funext fun x => ?_) (funext fun x => ?_)) <;> simp only [UB.merge, ite_self]
theorem supp_out (k : R.kind ≠ .reshare) (j : Id) : Supp R c0 (R.outAt v t c0 j) := by
  unfold Supp Par.outAt
  cases e : R.kind
  · refine (if_pos rfl).mpr ⟨fun n h => ?_, fun n h => if_neg (by omega)⟩
    refine (congrFun (PE.outK_p ..) n).trans ?_
    unfold PE.outKp
    repeat' split
    all_goals first | omega | rfl
  · refine (if_neg nofun).mpr ⟨fun n h z => ?_, fun n h => if_neg h⟩
    simp only [Par.outP, show ¬ n < 3840 by omega, if_false]
    split
    · rw [if_pos ‹_›] at z; exact if_neg z
    · rw [if_neg ‹_›] at z; split
      · rw [if_pos ‹_›] at z; exact if_pos z
      · rw [if_neg ‹_›] at z; rw [show R.candP c0 _ = none from z]
  · exact absurd e k

theorem zero_sub_interp {F : Type} [Field F] (pt : Id → F) (H : List Id) : (0 : F) - interp pt H (fun _ => 0) 0 = 0 := by
  unfold interp; rw [lsum_eq_zero fun _ _ => by grind]; grind
theorem spare_of {nw : NwS Φ} (k : R.kind ≠ .reshare) (mv : ∀ D, (withC R D).Ok → Move (withC R D) (nw D)) (rd : Reads R nw) (lt : LtOk R nw) :
    StSpare R nw := fun D t c0 C hs ok st => by
  obtain ⟨Ψ, inj, sp⟩ := mv D ok t c0 st
  let Z : Ix → Prop := fun x => R.kind = .batch ∧ (x.2.1 = .late ∧ x.2.2.1.val < 128 ∧ x.2.2.2.1.val < 128) ∧
    (D x.2.2.1 || D x.2.2.2.1) = true ∧ ¬ (C x.2.2.1 || C x.2.2.2.1) = true
  have wm : ∀ a b, wipe D (UB.merge D a b) = wipe D b := fun a b =>
    wipe_ext (fun x h => by simp only [UB.merge, h]; exact ⟨rfl, rfl⟩) fun x h => by simp only [UB.merge, h]; rfl
  have gd : ∀ {a} b, GoodKB (withC R D) a t c0 → GoodKB (withC R D) (UB.merge D b a) t c0 := fun b =>
    good_up (R := withC R D) (D := D) ok (fun _ z => z) fun j _ c => ⟨view_of_wipe_eq (wm _ _) _ c, rfl, rfl⟩
  refine ⟨fun y => let z := Ψ (UB.merge D y.2 y.1.1, y.1.2); let w := UB.merge D y.1.1 z.1
    (((fun x => if Z x then z.2.2 x else w.1 x, w.2), z.2.1, fun x => if Z x then w.1 x else z.2.2 x), UB.merge D z.1 y.2),
    fun y y' g g' e => ?_, fun y g => ?_⟩
  · simp only [Prod.mk.injEq] at e
    obtain ⟨⟨⟨e1, e2⟩, e3, e4⟩, e5⟩ := e
    generalize hz : Ψ (UB.merge D y.2 y.1.1, y.1.2) = z at *
    generalize hz' : Ψ (UB.merge D y'.2 y'.1.1, y'.1.2) = z' at *
    have a : ∀ x, (UB.merge D y.1.1 z.1).1 x = (UB.merge D y'.1.1 z'.1).1 x ∧ z.2.2 x = z'.2.2 x := fun x => by
      have a := congrFun e1 x; have b := congrFun e4 x
      by_cases c : Z x
      · simp only [if_pos c] at a b; exact ⟨b, a⟩
      · simp only [if_neg c] at a b; exact ⟨a, b⟩
    have w : UB.merge D y.1.1 z.1 = UB.merge D y'.1.1 z'.1 := Prod.ext (funext fun x => (a x).1) e2
    have z1 : z.1 = z'.1 := by
      rw [← merge_self (D := D) z.1, ← merge_merge z.1 y.2 y.1.1 z.1, e5, w, merge_merge, merge_self]
    have q := inj _ _ (gd y.2 g) (gd y'.2 g') (hz.trans ((Prod.ext z1 (Prod.ext e3 (funext fun x => (a x).2))).trans hz'.symm))
    have q1 : UB.merge D y.2 y.1.1 = UB.merge D y'.2 y'.1.1 := congrArg (·.1) q
    refine Prod.ext (Prod.ext ?_ (congrArg (·.2) q)) ?_
    · rw [← merge_self (D := D) y.1.1, ← merge_merge y.1.1 z.1 y.2 y.1.1, w, q1, merge_merge, merge_self]
    · rw [← merge_self (D := D) y.2, ← merge_merge y.2 y.1.1 z.1 y.2, e5, q1, merge_merge, merge_self]
  · obtain ⟨f, L⟩ := sp (UB.merge D y.2 y.1.1, y.1.2) (gd y.2 g)
    dsimp only at f L ⊢
    generalize Ψ (UB.merge D y.2 y.1.1, y.1.2) = z at *
    obtain ⟨u, φ, l⟩ := z
    generalize hw : ((fun x => if Z x then l x else (UB.merge D y.1.1 u).1 x, (UB.merge D y.1.1 u).2) : Om) = w
    generalize hl : (fun x => if Z x then (UB.merge D y.1.1 u).1 x else l x) = l'
    dsimp only at f L
    have nz : ∀ x : Ix, ¬ (D x.2.2.1 || D x.2.2.2.1) = true → ¬ Z x := fun x h z => h z.2.2.1
    have p1 : ∀ x : Ix, ¬ (D x.2.2.1 || D x.2.2.2.1) = true → w.1 x = u.1 x ∧ w.2.1 x = u.2.1 x := fun x h => by
      subst hw; simp only [UB.merge, h, nz x h]; exact ⟨rfl, rfl⟩
    have p2 : ∀ b : Bx, ¬ D b.1 = true → w.2.2 b = u.2.2 b := fun x h => by subst hw; simp only [UB.merge, h]; rfl
    have e : wipe (withC R D).C w = wipe (withC R D).C u := wipe_ext p1 p2
    have d0 : Data (withC R D) u t c0 _ _ _ _ := ⟨f, rfl, rfl, fun _ => rfl⟩
    have d1 : Data (withC R D) w t c0 _ _ _ _ := data_tab ok (fun j hj => (alike_wipe e hj).symm) d0
    have ea : secOf ((withC R D).hon R.S) ((withC R D).outAt w t c0) = secOf ((withC R D).hon (withC R D).S) ((withC R D).outAt u t c0) :=
      sec_of_fit ok d1.fit
    rw [ea, rd D D w u t t c0 _ _ _ _ (φ, l') d1 d0]
    obtain ⟨s1, s2, s3⟩ := lt D u t c0 (secOf ((withC R D).hon (withC R D).S) ((withC R D).outAt u t c0)) φ l'
    have so := fun j => supp_iff.1 (supp_wc.1 (supp_out (R := withC R D) (v := u) (t := t) (c0 := c0) k j))
    have on : ∀ x : Ix, (D x.2.2.1 || D x.2.2.2.1) = true → (¬ Z x → w.1 x = y.1.1.1 x) ∧ w.2.1 x = y.1.1.2.1 x ∧ (Z x → l' x = y.1.1.1 x) :=
      fun x h => by
        subst hw hl; simp only [UB.merge, h, if_true]
        exact ⟨fun z => if_neg z, trivial, fun z => if_pos z⟩
    have ob : ∀ b : Bx, D b.1 = true → w.2.2 b = y.1.1.2.2 b := fun x h => by subst hw; simp only [UB.merge, h, if_true]
    refine ⟨d1.fit, supp_iff.2 ⟨fun n o => ?_, fun n o => ?_⟩, ⟨fun x h => ?_, fun b h => ob b (hs _ h)⟩, fun i di ci => ?_, ?_⟩
    · simp only [Sec.sub, (supp_iff.1 s1).1 n o]; simp only [secOf, fun j => (so j).1 n o]; exact zero_sub_interp _ _
    · simp only [Sec.sub, (supp_iff.1 s1).2 n o]; simp only [secOf, fun j => (so j).2 n o]; exact zero_sub_interp _ _
    · have := on x (Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 h).imp (hs _) (hs _)))
      exact ⟨this.1 fun z => z.2.2.2 h, this.2.1⟩
    · have tc : ∀ x : Ix, touches C i x = true → (D x.2.2.1 || D x.2.2.2.1) = true ∧ ¬ (C x.2.2.1 || C x.2.2.2.1) = true := fun x h => by
        simp only [touches, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
        rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b, di, ci]
      unfold shown; split
      · rename_i b
        rw [s2 b]
        refine slice_congr (fun x h => ⟨?_, (on x (tc x h).1).2.1⟩) fun x h => ob x (h ▸ di)
        simp only [PE.setL, PE.swapL]; split
        · split
          · exact (on x (tc x h).1).2.2 ⟨b, ⟨‹_›, ‹_›⟩, tc x h⟩
          · rename_i n; exact (on x (tc x h).1).1 fun z => n z.2.1.2
        · rename_i n; exact (on x (tc x h).1).1 fun z => n z.2.1.1
      · rename_i b
        exact slice_congr (fun x h => ⟨(on x (tc x h).1).1 fun z => b z.1, (on x (tc x h).1).2.1⟩) fun x h => ob x (h ▸ di)
    · rw [(s3 l).1, (s3 l).2]
      refine link_wipe ok (wm _ _).symm e ?_ L
      unfold shown; split
      · rename_i b
        rw [s2 b, (lt D u t c0 _ φ l).2.1 b]
        exact wipe_ext (fun x h => ⟨by subst hl; simp only [PE.setL, PE.swapL, (p1 x h).1, if_neg (nz x h)], (p1 x h).2⟩) p2
      · exact e

noncomputable def nwSK (R : Par) : NwS PE.ΦK := fun C v t c a φ => PE.nwK (withC R C) v t c a φ.1
noncomputable def nwSB (R : Par) : NwS (PP.ΦB R.K R.f) := fun C => PP.nwB (withC R C)
theorem moveK (k : R.kind = .keygen) (h : (withC R D).Ok) : Move (withC R D) (nwSK R D) := fun t c0 st => by
  have k : (withC R D).kind = .keygen := k
  unfold nwSK
  generalize withC R D = R at *
  have k' : R.kind ≠ .reshare := by rw [k]; decide
  have nb : R.kind ≠ .batch := by rw [k]; decide
  have np := PE.npk_of nb
  have : PE.Plain R := ⟨nb⟩
  simp only [StructKB, GoodKB, if_neg np] at st ⊢
  obtain ⟨Ψ, m⟩ := PE.moveK R h k (PE.coreSpec h k') t c0 st
  refine ⟨fun y => ((Ψ (y.1, y.2.1)).1, (Ψ (y.1, y.2.1)).2, y.2.2), fun y y' g g' e => ?_, fun y g => ⟨m.fit (y.1, y.2.1) g, ?_⟩⟩
  · have := m.inj (y.1, y.2.1) (y'.1, y'.2.1) g g' (Prod.ext (congrArg (·.1) e) (congrArg (·.2.1) e))
    exact Prod.ext (congrArg (·.1) this) (Prod.ext (congrArg (·.2) this) (congrArg (·.2.2) e))
  · have o := fun j hj => RunOut.pass.inj (m.out (y.1, y.2.1) g j hj [])
    simp only [PE.priv_zero nb] at o
    exact ⟨fun j hj r hr => by rw [PE.send_eq k', PE.send_eq k']; exact m.send (y.1, y.2.1) g j (PE.places_eq h k' ▸ hj) r hr,
      fun j _ J => by rw [PE.send_eq k', PE.send_eq k']; exact m.peek (y.1, y.2.1) g j J, fun j hj => (o j hj).1,
      fun j _ => by simp only [Par.priv, if_neg nb], fun j hj => (o j hj).2.2⟩
theorem moveB (k : R.kind = .batch) (h : (withC R D).Ok) : Move (withC R D) (nwSB R D) := fun t c0 st => by
  have p : (withC R D).pk := ⟨k, (h.K_ok k).2⟩
  simp only [StructKB, GoodKB, if_pos p] at st ⊢
  obtain ⟨Ψ, m⟩ := PP.move h p (PP.coreSpec h p) (PP.valSpec h p) t c0 st
  exact ⟨Ψ, m.inj, fun y g => ⟨m.fit y g, fun j hj r hr => by rw [PP.send_eq p, PP.send_eq p]; exact m.send y g j hj r (by rwa [PP.k_eq p] at hr),
    fun j hj J => by
      rw [PP.send_eq p, PP.send_eq p]; simp only [Par.sendP, List.length_nil, if_true, m.peek y g j (mem_hon.1 hj).1 J],
    fun j hj => (m.out y g j hj).1, fun j hj => (m.out y g j hj).2.2,
    fun j _ => by simp only [firstOf, PP.conv_eq p, Vec.nil, List.zipIdx_nil, List.map_nil, ite_self]⟩⟩
theorem readsK (k : R.kind = .keygen) : Reads R (nwSK R) := fun _ _ _ _ _ _ _ _ _ _ _ _ a b => by
  simp only [nwSK, PE.nwK, a.wide k, b.wide k]
theorem readsB (k : R.kind = .batch) : Reads R (nwSB R) := fun C D v v' t t' cs a _ _ _ φ x y => by
  have ex := fun n => congrFun (x.xk.trans y.xk.symm) n
  have ey := fun n => congrFun (x.yk.trans y.yk.symm) n
  refine Prod.ext (secx (fun _ => rfl) fun n => ?_) (Eq.trans (b := (fun _ => 0, φ.2)) rfl rfl)
  refine ite_congr rfl (fun c => ?_) fun _ => rfl
  have c : n / 3840 < R.K := c
  have a1 := ex (3840 * (n / 3840) + n % 3840); have a2 := ey n
  unfold xkOf at a1; unfold ykOf at a2
  rw [if_pos ⟨k, show _ < 3840 * R.K by omega⟩, if_pos ⟨k, show _ < 3840 * R.K by omega⟩] at a1 a2
  simp only [lifted, Par.xkn, Par.ykn, a1, a2]
  rfl
theorem ltK (k : R.kind = .keygen) : LtOk R (nwSK R) := fun _ _ _ _ _ _ _ => ⟨(if_pos k).mpr ⟨fun n h => by
    simp only [nwSK, PE.nwK, newK]
    repeat' split
    all_goals first | omega | rfl, fun n h => if_neg (by omega)⟩, fun b => (by rw [k] at b; cases b), fun _ => ⟨rfl, rfl⟩⟩
theorem ltB (k : R.kind = .batch) : LtOk R (nwSB R) := fun C _ _ c _ _ _ => ⟨(if_neg (by rw [k]; decide)).mpr ⟨fun n h z => by
    simp only [nwSB, PP.nwB, PP.secB, newB, show ¬ n < 3840 by omega, if_false]
    split
    · rw [if_pos ‹_›] at z; exact if_neg z
    · rw [if_neg ‹_›] at z; split
      · rw [if_pos ‹_›] at z; exact if_pos z
      · rw [if_neg ‹_›] at z; rw [if_pos (by rw [wc_cand, z]; decide)], fun n h => if_neg h⟩, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

end E2E.AD

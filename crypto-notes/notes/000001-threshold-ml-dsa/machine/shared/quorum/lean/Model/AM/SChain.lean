import Model.AM.SAct
import Model.AM.SShape
import Model.AM.SPad
set_option linter.unusedSectionVars false
/-! The chain of moves after the first pass. -/
namespace E2E.AD
open Lean.Grind MM Fields Classical E2E.AD.UB
open E2E.PE (Inv Le mem_hon step_le)
attribute [local irreducible] Par.step actS BadNow
variable {R₀ R : Par} {ω v v' : Om} {t T : RunSt} {i : Id} {c0 : List Common} {C D : Id → Bool}

theorem real_act {y a u} (e : (realM R₀).step ω (R, t) (.inl y) = some (a, u)) :
    ¬ BadNow (R, ω, t) y ∧ a = .out (R.step ω t y).1 ∧ u = (R, (R.step ω t y).2) := by
  simp only [realM] at e; split at e
  · cases e
  · cases e; exact ⟨‹_›, rfl, rfl⟩
theorem real_corruption {a u} (e : (realM R₀).step ω (R, t) (.inr i) = some (a, u)) :
    Corruptible R i ∧ a = .opened (slice R.C i ω) ∧ u = (R.addC i, release R.C ω t i) := by
  simp only [realM] at e; split at e
  · cases e; exact ⟨‹_›, rfl, rfl⟩
  · cases e
section
variable {X : Explain} {Φ : Type} {nw : NwS Φ} (w : (Om × Φ × (Ix → FP)) × Raw)
theorem ideal_act {s : SS} {y r} (e : actS s y (fun t c0 a => fixS s.1 c0 a (nw s.1.C s.2.1 t c0 a w.1.2) w.2) = some r) :
    (idealM X R₀ nw).step w (some s) (.inl y) = some (.out r.1, some r.2) := by
  simp only [idealM, Option.getD_some, e, Option.map_some]
theorem ideal_corruption {s : SS} (f : Corruptible s.1 i) :
    (idealM X R₀ nw).step w (some s) (.inr i) = some (.opened (slice s.1.C i (corruptionS X s i).1), some (corruptionS X s i).2) := by
  simp only [idealM, Option.getD_some, if_pos f]
end
/-- The state after the corruptions of a path alone. -/
def finB : Par × RunSt → List (RQ × EA) → Par × RunSt
  | s, [] => s
  | s, (.inr i, .opened σ) :: m => finB (s.1.addC i, release s.1.C σ s.2 i) m
  | s, (.inl _, _) :: m => finB s m
  | s, (.inr i, .out _) :: m => finB (s.1.addC i, s.2) m
theorem finB_par (s : Par × RunSt) (m) : Sub s.1.C (finB s m).1.C ∧ (finB s m).1 = withC s.1 (finB s m).1.C := by
  fun_induction finB s m with
  | case1 => exact ⟨fun _ z => z, rfl⟩
  | case2 s i σ m ih => exact ⟨fun j z => ih.1 j (addC_sub _ _ j z), ih.2⟩
  | case3 _ _ _ _ ih => exact ih
  | case4 s i σ m ih => exact ⟨fun j z => ih.1 j (addC_sub _ _ j z), ih.2⟩
theorem release_eqs (H : Hon R t) (e : slice R.C i v = slice R.C i ω) : release R.C v t i = release R.C ω t i := by
  refine st_ext (funext fun j => ?_) rfl rfl rfl
  simp only [release]; split
  · rfl
  · cases z : t.join j with
    | none => rfl
    | some J => simp only [Option.map_some, freeze_of_slice_eq e J (H j J z)]
theorem slice_slice : slice C i (slice C i ω) = slice C i ω :=
  slice_congr (fun x h => by simp only [slice, h, if_true, and_self]) fun b h => by simp only [slice, h, if_true]
theorem slice_mono (hs : Sub C D) (e : slice C i v = slice C i ω) : slice D i v = slice D i ω :=
  slice_congr (fun x h => by
    have z : touches C i x = true := by
      simp only [touches, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
      exact h.imp (fun y => ⟨y.1, hs.false y.2⟩) fun y => ⟨y.1, hs.false y.2⟩
    have a := congrFun (congrArg (·.1) e) x; have b := congrFun (congrArg (·.2.1) e) x
    simp only [slice, z, if_true] at a b; exact ⟨a, b⟩) fun b h => by
    have a := congrFun (congrArg (·.2.2) e) b
    simpa only [slice, h, if_true] using a
theorem agree_shown (a : Agree D v v') (lt) : Agree D (shown R v lt) (shown R v' lt) := by
  unfold shown; split
  · exact ⟨fun x h => ⟨by simp only [PE.setL, PE.swapL, (a.1 x h).1], (a.1 x h).2⟩, a.2⟩
  · exact a
theorem agree_trans (hs : Sub C D) (a : Agree C v' v) (b : Agree D v' ω) : Agree C v ω :=
  ⟨fun x h => by
    have h' : (D x.2.2.1 || D x.2.2.2.1) = true := Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 h).imp (hs _) (hs _))
    exact ⟨(a.1 x h).1.symm.trans (b.1 x h').1, (a.1 x h).2.symm.trans (b.1 x h').2⟩, fun y h => (a.2 y h).symm.trans (b.2 y (hs _ h))⟩
theorem dropT_le (P : Id → Bool) (φ : Id → Join → Join) (le : Le T t) : Le (dropT P φ T) (dropT P φ t) :=
  ⟨fun j J e => by
    simp only [dropT] at e ⊢; split at e
    · cases e
    · rename_i c
      obtain ⟨J', a, b⟩ := Option.map_eq_some_iff.1 e
      rw [if_neg c, le.join j J' a, ← b]; rfl,
   fun j => by simp only [dropT]; split; exact List.prefix_rfl; exact le.tr j,
   fun j a b => by
    simp only [dropT] at a b ⊢
    cases c : P j
    · simp only [c, Bool.not_false, Bool.true_and, Bool.false_eq_true, if_false, Option.isSome_map] at a b ⊢; exact le.dead j a b
    · simp [c] at a,
   fun g hg => List.mem_filter.2 ⟨le.tags (List.mem_filter.1 hg).1, (List.mem_filter.1 hg).2⟩⟩

structure Iv (ω : Om) (c0 : List Common) (R : Par) (t T : RunSt) : Prop where
  ok : R.Ok
  k : R.kind ≠ .reshare
  inv : Inv R ω t
  le : Le T t
  st : StructKB R T c0
  gd : GoodKB R ω T c0
theorem Iv.hon (I : Iv ω c0 R t T) : Hon R T := fun j J e => (I.inv.hon j J (I.le.join j J e)).2
theorem Iv.act (I : Iv ω c0 R t T) (y : RunIn) : Iv ω c0 R (R.step ω t y).2 T :=
  ⟨I.ok, I.k, I.inv.step y, I.le.trans (step_le I.inv ω y), I.st, I.gd⟩
theorem Iv.seen (I : Iv ω c0 R t T) : Seen R (upd R.C i true) ω T ω (release R.C ω T i) := fun j hj c => by
    have m := addC_false.1 c
    obtain ⟨J, e⟩ := Option.isSome_iff_exists.1 ((I.st.facts I.ok I.k).2 j (mem_hon.2 ⟨hj, m.2⟩)).1
    have e' : (release R.C ω T i).join j = some (freeze R.C ω i j J) := by simp only [release, if_neg m.1, e, Option.map_some]
    exact ⟨by rw [PE.viewAt_eq e, PE.viewAt_eq e']; exact AD.view_freeze _ J m.2 m.1, upd_other _ _ m.1, by rw [e, e']; rfl⟩
theorem Iv.holds (I : Iv ω c0 R t T) {g : Kept} (H : Holds R T ω c0 g) : Holds (R.addC i) (release R.C ω T i) ω c0 g := fun j hj => by
  have s := I.seen (i := i) j (FB.S_places R (mem_hon.1 hj).1) (mem_hon.1 hj).2
  rw [addC_eq, (lk_reads (ω := ω) (by rw [s.1]; exact .rfl') s.2.1).1, s.1]
  exact H j (hon_addC_sub R i _ hj)
theorem Iv.corruption (I : Iv ω c0 R t T) (f : Corruptible R i) : Iv ω c0 (R.addC i) (release R.C ω t i) (release R.C ω T i) := by
  have s := I.seen (i := i)
  exact ⟨f.2, I.k, (hopRel R ω t i f.1 I.inv).1, by rw [release_eq, release_eq]; exact dropT_le _ _ I.le,
    struct_up (addC_sub R i) s I.st, good_up f.2 (addC_sub R i) s I.gd⟩
theorem Iv.fin {m z} (I : Iv ω c0 R t T) (e : runs ((realM R₀).step ω) (R, t) m = some z) :
    Iv ω c0 (finB (R, T) m).1 z.2 (finB (R, T) m).2 := by
  induction m generalizing R t T with
  | nil => cases e; exact I
  | cons q m ih =>
    obtain ⟨u, e1, e2⟩ := runs_cons e
    obtain ⟨y | j, a⟩ := q
    · obtain ⟨_, _, rfl⟩ := real_act e1; exact ih (I.act y) e2
    · obtain ⟨f, rfl, rfl⟩ := real_corruption e1
      simp only [finB, release_eqs I.hon slice_slice]; exact ih (I.corruption f) e2

theorem chain {X : Explain} (sp : Spec X) (qt : Quiet X) {Φ : Type} (nw : NwS Φ) {vE : Om} {mv a : Sec} {lead lt xk yk wd}
    (m : List (RQ × EA)) {Dx : Id → Sec} {z} (I : Iv ω c0 R t T) (e : runs ((realM R₀).step ω) (R, t) m = some z)
    (sh : Shape R ⟨c0, Dx, lead, lt⟩ mv) (full : (finB (R, T) m).1.cOld.length = R.f) (hs : Sub C R.C)
    (sl : ∀ i, (finB (R, T) m).1.C i = true → C i = false → slice C i (shown R vE lt) = slice C i ω)
    (L : Link (finB (R, T) m).1 (finB (R, T) m).2 ω vE ⟨c0, fun j => mv.at (finB (R, T) m).1.cOld j, lead, lt⟩ (finB (R, T) m).1.i0)
    (Dt : Data (finB (R, T) m).1 vE (finB (R, T) m).2 c0 a xk yk wd) :
    ∃ v, Link R T ω v ⟨c0, Dx, lead, lt⟩ R.i0 ∧ Data R v T c0 a xk yk wd ∧ Agree R.C v vE ∧
      ∀ w g, Holds R T ω c0 g →
        ∃ s, runs ((idealM X R₀ nw).step w) (some (R, v, t, some (⟨c0, Dx, lead, lt⟩, g))) m = some (some s) ∧ s.2.1 = vE := by
  induction m generalizing R t T Dx with
  | nil =>
    have d := (hopShape R _ mv I.ok I.k sh).2 full
    exact ⟨vE, ⟨L.send, L.peek, fun j hj => by
      rw [d j (mem_olds.2 (I.ok.S_old j (mem_hon.1 hj).1))]; exact L.out j hj, L.priv, L.first⟩, Dt,
      ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ _ => ⟨_, rfl, rfl⟩⟩
  | cons q m ih =>
    obtain ⟨u, e1, e2⟩ := runs_cons e
    obtain ⟨y | j, b⟩ := q
    · obtain ⟨_, rfl, rfl⟩ := real_act e1
      obtain ⟨v, l1, l2, l3, l4⟩ := ih (I.act y) e2 sh full hs sl L Dt
      exact ⟨v, l1, l2, l3, fun w g H => by
        rw [runs_step (ideal_act w (hopAct R t T ω v _ y I.ok I.k I.inv I.st I.le l1 g _ H))]; exact l4 w g H⟩
    · obtain ⟨f, rfl, rfl⟩ := real_corruption e1
      simp only [finB, release_eqs I.hon slice_slice] at full sl L Dt
      have I' := I.corruption f
      obtain ⟨v', l1, l2, l3, l4⟩ := ih I' e2 ((hopShape R _ mv I.ok I.k sh).1 j f) full (fun _ z => addC_sub R j _ (hs _ z)) sl L Dt
      have s1 : slice R.C j (shown R v' lt) = slice R.C j ω := (slice_agree (agree_shown l3 lt) (addC_self R j)).trans
        (slice_mono hs (sl j ((finB_par _ m).1 j (addC_self R j)) (hs.false f.1)))
      have st := I.st.le I.le
      obtain ⟨v, b1, b2, b3⟩ := hopBack X sp R j t ω v' ⟨c0, Dx, lead, lt⟩ mv a xk yk wd I.ok f I.k I.inv st
        (FB.consAll_congr (fun _ hj => I.st.alike I.ok I.k I.le ω hj) (I.gd.cons I.k)) sh s1
        ((link_le I'.ok I'.k I'.st I'.le).1 l1) ((data_le (x := ⟨c0, Dx, lead, lt⟩) I'.ok I'.k I'.st I'.le).1 l2)
      refine ⟨v, (link_le I.ok I.k I.st I.le).2 b2, (data_le (x := ⟨c0, Dx, lead, lt⟩) I.ok I.k I.st I.le).2 b3,
        agree_trans (addC_sub R j) (by
          rw [← b1]; split
          · exact qt R _ _ j _ v I.ok f ‹_› I.k (struct_blank st)
          · exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩) l3, fun w u H => ?_⟩
      have g := ideal_corruption (X := X) (nw := nw) (R₀ := R₀) w (s := (R, v, t, some (⟨c0, Dx, lead, lt⟩, u))) f
      simp only [corruptionS, b1, s1, release_eqs (hon_of_inv I.inv) s1] at g
      rw [runs_step g]; exact l4 w u (I.holds H)

end E2E.AD

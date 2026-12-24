import Model.PE.KeygenMove
set_option linter.unusedSectionVars false
namespace E2E.PE
open Lean.Grind MM MM.Pg Fields Classical
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] keygen keygenShape Sig.sumTo tab

def setBlk (i : Id) (φ : ΦK) (ω : Om) : Om :=
  (ω.1, ω.2.1, fun x => if h : x.1 = i ∧ x.2.1 = 0 ∧ x.2.2.1.val + 2048 * (x.2.2.2.val / 10) < 2097 then
    φ.2.2 ⟨_, h.2.2⟩ ⟨x.2.2.2.val % 10, Nat.mod_lt _ (by decide)⟩ else ω.2.2 x)
theorem setBlk_at (i : Id) (φ : ΦK) (ω : Om) (n : Fin 2097) (k : Fin 10) (h1 h2) :
    (setBlk i φ ω).2.2 (i, 0, ⟨n.val % 2048, h1⟩, ⟨k.val + 10 * (n.val / 2048), h2⟩) = φ.2.2 n k := by
  have a : n.val % 2048 + 2048 * ((k.val + 10 * (n.val / 2048)) / 10) = n.val := by omega
  have b : (k.val + 10 * (n.val / 2048)) % 10 = k.val := by omega
  refine (dif_pos ⟨rfl, rfl, by show n.val % 2048 + 2048 * ((k.val + 10 * (n.val / 2048)) / 10) < 2097; omega⟩).trans ?_
  exact congr (congrArg φ.2.2 (Fin.ext a)) (Fin.ext b)
def idxK (n : Nat) : Nat := if n < 2048 then n else 5518 + (n - 2048)

section Defs
variable {R : Par} {t : RunSt} {c0 : List Common} (C : CoreSpec R t c0)
noncomputable def dP (x : Om × ΦK) (n : Nat) : FP :=
  (outOn R c0 (secP R x.1 t) (secQ R x.1 t)).p (idxK n) - (outOn R c0 (aNew C x) (bNew C x)).p (idxK n)
noncomputable def dQ (x : Om × ΦK) (n : Nat) : Fq :=
  - ((outOn R c0 (secP R x.1 t) (secQ R x.1 t)).q n - (outOn R c0 (aNew C x) (bNew C x)).q n)
noncomputable def omK (x : Om × ΦK) : Om :=
  tr ⟨lateAmt R (dP C x), lateAmt R (dQ C x)⟩ (setBlk R.i0 x.2 (C.core (aNew C x) (bNew C x) x.1))
noncomputable def ΨK (x : Om × ΦK) : Om × ΦK := (omK C x, freeK R t c0 x.1)

theorem near_om (x : Om × ΦK) : Near (omK C x) (C.core (aNew C x) (bNew C x) x.1) := fun y _ hl => by
  simp only [omK, tr, trF, setBlk, lateAmt, hl, false_and, if_false]
  exact ⟨Semiring.add_zero _, Semiring.add_zero _⟩
theorem blk_om (x : Om × ΦK) : (omK C x).2.2 = (setBlk R.i0 x.2 x.1).2.2 := by
  show (setBlk R.i0 x.2 (C.core (aNew C x) (bNew C x) x.1)).2.2 = _
  unfold setBlk; simp only [(C.core_far _ _ _).2]
theorem wOf_om (x : Om × ΦK) {n : Nat} (hn : n < 2097) : wOf R t (omK C x) n = (drawK x.2).w n :=
  wide_eq _ _ _ _ _ hn fun k => by rw [blk_om]; exact setBlk_at _ _ _ ⟨n, hn⟩ k _ _
theorem wide_om (x : Om × ΦK) {i : Id} (hi : i ≠ R.i0) : Par.wide (R.viewAt (omK C x) t i) = Par.wide (R.viewAt x.1 t i) := by
  have : (R.viewAt (omK C x) t i).blk = (R.viewAt x.1 t i).blk := by
    funext c n k
    show dite _ _ _ = dite _ _ _
    split
    · rw [blk_om]; exact congrArg Fin.val (dif_neg fun e => hi e.1)
    · rfl
  funext n; unfold Par.wide; rw [this]
end Defs

theorem pad_far {F : Type} [Field F] {u u' : Ix → F} (e : ∀ y : Ix, y.2.1 = .late → u y = u' y) (Cr link : Id → Bool) {alt : Id → Alt} (i : Id)
    (kn : Amt F) (G : List Id) (n : Nat) : padAt (mix Cr link alt i u kn) .late G i n = padAt (mix Cr link alt i u' kn) .late G i n := by
  have : ∀ k a b, rdS u k .late a b n = rdS u' k .late a b n := fun k a b => by
    unfold rdS; split
    · exact e _ rfl
    · rfl
  unfold padAt mix; simp only [this]

theorem send_rest {R : Par} (hk : R.kind = .keygen) (v : View) (i : Id) (tr : List Reply) :
    (R.sendKB v i tr).tell = .nil ∧ (R.sendKB v i tr).seeds = [] := by
  have : ¬ R.kind = .batch := by rw [hk]; decide
  unfold Par.sendKB
  simp only [this, false_and, if_false]
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

section
variable {R : Par} {t : RunSt} {c0 : List Common} (h : R.Ok) (hk : R.kind = .keygen) (st : Struct R t c0) (C : CoreSpec R t c0)
include h in
theorem pad_om (x : Om × ΦK) {i : Id} (hi : i ∈ R.hon R.S) {n : Nat} (hn : n < 2097) :
    padAt (R.viewAt (omK C x) t i).s.p .late R.S i n = padAt (R.viewAt x.1 t i).s.p .late R.S i n + lateU R (dP C x n) i ∧
    padAt (R.viewAt (omK C x) t i).s.q .late R.S i n = padAt (R.viewAt x.1 t i).s.q .late R.S i n + lateU R (dQ C x n) i := by
  have v := view_tr (d := ⟨lateAmt R (dP C x), lateAmt R (dQ C x)⟩) (lateAmt_quiet _) (lateAmt_quiet _)
    (setBlk R.i0 x.2 (C.core (aNew C x) (bNew C x) x.1)) i
    ((t.join i).getD ⟨fun _ => false, ⟨fun _ _ _ _ => 0, fun _ _ _ _ => 0⟩, .nil⟩)
  have f := (C.core_far (aNew C x) (bNew C x) x.1).1
  exact ⟨(late_pad h (lt_P_q (Nat.le_refl 256)).1 v.1 hi hn).trans
      (congrArg (· + _) (pad_far (fun y e => (f y (.inr e)).1) _ _ _ _ _ _)),
    (late_pad h (lt_P_q (Nat.le_refl 256)).2 v.2.1 hi hn).trans
      (congrArg (· + _) (pad_far (fun y e => (f y (.inr e)).2) _ _ _ _ _ _))⟩
include hk st
theorem good_om {x : Om × ΦK} (g : Good R x.1 t c0) :
    Good R (omK C x) t c0 ∧ secP R (omK C x) t = aNew C x ∧ secQ R (omK C x) t = bNew C x :=
  C.core_good _ _ _ _ g (target_x hk st C g) (near_om C x)
theorem sec_om {x : Om × ΦK} (g : Good R x.1 t c0) :
    secOf (R.hon R.S) (R.outAt (omK C x) t c0) = outOn R c0 (aNew C x) (bNew C x) := by
  obtain ⟨g', e1, e2⟩ := good_om hk st C g
  rw [(C.out_fit _ g').2, e1, e2]

theorem inj_K {x y : Om × ΦK} (gx : Good R x.1 t c0) (gy : Good R y.1 t c0) (e : ΨK C x = ΨK C y) : x = y := by
  have eo : omK C x = omK C y := (Prod.mk.inj e).1
  have ef : freeK R t c0 x.1 = freeK R t c0 y.1 := (Prod.mk.inj e).2
  have ea : aNew C x = aNew C y := by rw [← (good_om hk st C gx).2.1, eo, (good_om hk st C gy).2.1]
  have eb : bNew C x = bNew C y := by rw [← (good_om hk st C gx).2.2, eo, (good_om hk st C gy).2.2]
  have blk : (setBlk R.i0 x.2 x.1).2.2 = (setBlk R.i0 y.2 y.1).2.2 := by rw [← blk_om C x, eo, blk_om]
  obtain ⟨p1, p2, _⟩ := phi_eq hk st C gx gy ea
  have p4 : x.2.2.2 = y.2.2.2 := funext fun n => funext fun k =>
    (setBlk_at R.i0 x.2 x.1 n k (by omega) (by omega)).symm.trans ((congrFun blk _).trans (setBlk_at R.i0 y.2 y.1 n k _ _))
  have hφ : x.2 = y.2 := Prod.ext p1 (Prod.ext p2 p4)
  obtain ⟨s1, s2⟩ := sec_eq hk st C gx gy ea eb hφ ef
  have nr : Near x.1 y.1 := C.core_inj (aNew C x) (bNew C x) _ _ s1 s2 fun z a b => by
    have u := near_om C x z a b; have v := near_om C y z a b
    rw [← eo, ← ea, ← eb] at v
    exact ⟨u.1.symm.trans v.1, u.2.symm.trans v.2⟩
  have ed : dP C x = dP C y ∧ dQ C x = dQ C y := by unfold dP dQ; rw [s1, s2, ea, eb]; exact ⟨rfl, rfl⟩
  have far : ∀ z : Ix, z.2.1 = .round ∨ z.2.1 = .late → x.1.1 z = y.1.1 z ∧ x.1.2.1 z = y.1.2.1 z := fun z hz => by
    have u := (C.core_far (aNew C x) (bNew C x) x.1).1 z hz; have v := (C.core_far (aNew C y) (bNew C y) y.1).1 z hz
    have a := congrFun (congrArg (fun w : Om => w.1) eo) z; have b := congrFun (congrArg (fun w : Om => w.2.1) eo) z
    simp only [omK, tr, trF, setBlk, ed.1, ed.2, u.1, u.2, v.1, v.2] at a b
    constructor <;> grind
  have all : ∀ z : Ix, x.1.1 z = y.1.1 z ∧ x.1.2.1 z = y.1.2.1 z := fun z => by
    by_cases c : z.2.1 = .round ∨ z.2.1 = .late
    · exact far z c
    · exact nr z (fun e => c (.inl e)) fun e => c (.inr e)
  refine Prod.ext (Prod.ext (funext fun z => (all z).1) (Prod.ext (funext fun z => (all z).2) (funext fun z => ?_))) hφ
  obtain ⟨i, c, n, k⟩ := z
  by_cases d : i = R.i0 ∧ c = 0 ∧ n.val + 2048 * (k.val / 10) < 2097
  · obtain ⟨rfl, rfl, d1⟩ := d
    have := congrFun (congrFun (congrArg (fun φ : ΦK => φ.2.2) ef) (⟨_, d1⟩ : Fin 2097)) (⟨k.val % 10, by omega⟩ : Fin 10)
    have a : (n.val + 2048 * (k.val / 10)) % 2048 = n.val := by omega
    have b : k.val % 10 + 10 * ((n.val + 2048 * (k.val / 10)) / 2048) = k.val := by omega
    simp only [freeK, a, b] at this
    exact this
  · have := congrFun blk (i, c, n, k)
    simp only [setBlk, d, dite_false] at this
    exact this

theorem send_K {x : Om × ΦK} (g : Good R x.1 t c0) : SameSend R x.1 t (omK C x) := fun j hj r hr => by
  obtain ⟨a, b, c, d⟩ := C.core_send _ _ _ _ g (target_x hk st C g) (near_om C x) j hj r hr
  have e := send_rest hk (R.viewAt (omK C x) t j) j ((t.tr j).take r)
  have e' := send_rest hk (R.viewAt x.1 t j) j ((t.tr j).take r)
  have gv := (sendKB_give R (R.viewAt (omK C x) t j) j ((t.tr j).take r)).trans (sendKB_give R (R.viewAt x.1 t j) j ((t.tr j).take r)).symm
  have lk : ∀ v, (R.sendKB v j ((t.tr j).take r)).encResps = [] := fun v => by
    unfold Par.sendKB Par.dealMsg; simp only [apply_ite Msg.encResps, ite_self]
  have lk := (lk (R.viewAt (omK C x) t j)).trans (lk (R.viewAt x.1 t j)).symm
  generalize R.sendKB (R.viewAt (omK C x) t j) j ((t.tr j).take r) = m' at *
  generalize R.sendKB (R.viewAt x.1 t j) j ((t.tr j).take r) = m at *
  obtain ⟨_, _, _, _, _, _, _, _⟩ := m; obtain ⟨_, _, _, _, _, _, _, _⟩ := m'
  simp only at a b c d e e' gv lk
  rw [a, b, c, d, e.1, e.2, e'.1, e'.2, gv, lk]

include h in
theorem out_K {x : Om × ΦK} (g : Good R x.1 t c0) {i : Id} (hi : i ∈ R.hon R.S) (cs : List Common) :
    let a := secOf (R.hon R.S) (R.outAt (omK C x) t c0); let d := nwK R (omK C x) t c0 a (freeK R t c0 x.1)
    R.moved (omK C x) t ⟨c0, d.1.sub a, d.2.1, d.2.2⟩ i cs (R.conv (R.viewAt (omK C x) t i) i (R.outAt (omK C x) t c0 i))
      = .pass ((R.outAt x.1 t c0 i).add (R.priv (R.viewAt x.1 t i) i)) cs (R.conv (R.viewAt x.1 t i) i (R.outAt x.1 t c0 i)) := by
  intro a d
  have B := outOn_blind (c0 := c0) hk (secP R x.1 t) (secQ R x.1 t)
  have B' := outOn_blind (c0 := c0) hk (aNew C x) (bNew C x)
  have hp : ∀ n, n < 49 → (outOn R c0 (aNew C x) (bNew C x)).p (5518 + n) = secP R x.1 t (.inr n) +
      ((wOf R t (omK C x) (2048 + n) - wOf R t x.1 (2048 + n) : Int) : FP) := fun n hn => by
    rw [B'.1 n hn, aNew_aux hk C x (by omega), wOf_om C x (by omega)]; exact if_pos hn
  have hq : ∀ n, n < 2097 → (outOn R c0 (aNew C x) (bNew C x)).q n = secQ R x.1 t (.inr n) +
      ((wOf R t (omK C x) n - wOf R t x.1 n : Int) : Fq) := fun n hn => by
    rw [B'.2 n hn, bNew_aux hk C x hn, wOf_om C x hn]; rfl
  have nf := newK_free hk st g _ _ hp hq
  have ha : a = outOn R c0 (aNew C x) (bNew C x) := sec_om hk st C g
  have hd1 : d.1 = outOn R c0 (secP R x.1 t) (secQ R x.1 t) := by rw [← nf, ← ha]; rfl
  have hd2 : d.2.1 = leadK (outOn R c0 (aNew C x) (bNew C x)) (wOf R t (omK C x)) (drawK (freeK R t c0 x.1)) := by rw [← ha]; rfl
  have mv := C.out_move _ _ _ _ (near_om C x) i hi
  have hs : ∀ n, n < 2048 → (outOn R c0 (secP R x.1 t) (secQ R x.1 t)).p n = (((drawK (freeK R t c0 x.1)).s n : Int) : FP) :=
    fun n hn => by rw [← nf]; exact if_pos hn
  have pd := fun n (hn : n < 2097) => pad_om h C x hi hn
  have wf := fun n (hn : n < 2097) => wOf_free (R := R) (t := t) (c0 := c0) x.1 hn
  have wi := fun (e : i ≠ R.i0) => wide_om C x e
  clear_value a d
  subst ha
  unfold Par.moved
  simp only [hd1, hd2, ← mv, priv_zero (show R.kind ≠ .batch by rw [hk]; decide)]
  congr 1
  have mp : ∀ m, (R.outAt x.1 t c0 i).p m = (R.outAt (omK C x) t c0 i).p m + ((outOn R c0 (secP R x.1 t) (secQ R x.1 t)).p m -
      (outOn R c0 (aNew C x) (bNew C x)).p m) * ell ptP R.cOld (ptP i) := fun m => by rw [mv]; rfl
  have mq : ∀ m, (R.outAt x.1 t c0 i).q m = (R.outAt (omK C x) t c0 i).q m + ((outOn R c0 (secP R x.1 t) (secQ R x.1 t)).q m -
      (outOn R c0 (aNew C x) (bNew C x)).q m) * ell ptQ R.cOld (ptQ i) := fun m => by rw [mv]; rfl
  unfold Par.conv
  simp only [hk, if_true, addPad_tab, zipIdx_tab]
  have Q : (tab 2097 fun n => (Par.wide (R.viewAt (omK C x) t i) n : Fq) - R.wt ptQ i * (R.outAt (omK C x) t c0 i).q n +
      padAt (R.viewAt (omK C x) t i).s.q .late R.S i n) = tab 2097 fun n => (Par.wide (R.viewAt x.1 t i) n : Fq) -
      R.wt ptQ i * (R.outAt x.1 t c0 i).q n + padAt (R.viewAt x.1 t i).s.q .late R.S i n := tab_congr fun n hn => by
    rw [(pd n hn).2, mq, lateU, dQ, hq n hn, B.2 n hn, Ring.intCast_sub]
    by_cases e : i = R.i0
    · rw [if_pos e, e]; unfold wOf; grind
    · rw [if_neg e, wi e]; grind
  rw [Q]
  by_cases e : i = R.i0
  · rw [if_pos e]
    refine congrArg (Vec.mk · _) (tab_congr fun n hn => ?_)
    rw [(pd n hn).1, mp, lateU, if_pos e, dP, idxK, leadK]
    by_cases c : n < 2048
    · simp only [if_pos c]
      rw [hs n c, ← wf n hn, Ring.intCast_sub, e]; unfold wOf; grind
    · simp only [if_neg c]
      rw [hp _ (by omega), B.1 _ (by omega), show 2048 + (n - 2048) = n by omega, Ring.intCast_sub, e]; unfold wOf; grind
  · rw [if_neg e]
    refine congrArg (Vec.mk · _) (tab_congr fun n hn => ?_)
    rw [(pd n hn).1, mp, lateU, if_neg e, dP, idxK, wi e]; grind
end

theorem moveK : StMoveK := fun R h hk core t c0 st => by
  obtain ⟨C⟩ := core t c0 st
  refine ⟨ΨK C, fun x y gx gy e => inj_K hk st C gx gy e, fun x g => send_K hk st C g, fun x g => ?_,
    fun x g i hi cs => out_K h hk st C g hi cs, fun x _ => C.core_peek _ _ _ _ (near_om C x)⟩
  have f := C.out_fit _ (good_om hk st C g).1
  show FitS _ _ (R.outAt (omK C x) t c0) (secOf _ (R.outAt (omK C x) t c0))
  rw [f.2]; exact f.1

end E2E.PE

import Model.PP.CoreTg
import Model.PP.Shift
set_option linter.unusedSectionVars false
namespace E2E.PP
open Lean.Grind MM Fields Classical
open MM.Packed MM.Packed.Lay MM.Index
open Par (upE)
open E2E.PE (Amt Sh Quiet Near Far IsDeal mem_hon padAmt tr trF)
attribute [local irreducible] Par.task Par.lay Task.M1 Task.M2 Task.M Par.opening

section
variable (R : Par)
noncomputable def dS (a a' : Nat → Nat → FP) (n : Nat) (x : FP) : FP :=
  lsum (List.range R.kap) fun g => (a' n g - a n g) * ellS R g x
def dV {F : Type} [Field F] (pt : Id → F) (b b' : Nat → F) (n : Nat) (x : F) : F := (b' n - b n) * ell pt R.cOld x
def ixS (m : Nat) : Nat := if m < Lay.base R.task then m else nS R.task + (m - Lay.base R.task)
def ixW (m : Nat) : Nat := if m < baseW R.task then m else nW R.task + (m - baseW R.task)
/-- The terms of the Sum that place i forms on r replies, before its pad; grp is the set of the pad. -/
noncomputable def terms (cs : List Common) (r : Nat) (i : Id) (a b : Nat → FP) : List FP :=
  let L := R.lay cs; let T := R.task; let x := XP.emb (ptP i); let lg := L.P.log (upE a) (upE b)
  if r = 5 then tab (648 * T.K) fun t => R.wt ptP i * (L.C.uval t (fun n _ => b n) 0 - b (oU T + t))
  else if r = 11 then (tab (2 * T.M1 - 2) (· + 1)).flatMap fun j =>
    R.foldTerm cs i (Packed.Prog.in1 L.Φ (lg.first L.γ L.ς) (L.Φ.e1 j) x) (Packed.Prog.in1 L.Φ (lg.second L.γ) (L.Φ.e1 j) x)
      ((L.P.h1 j).fn (upE b) x)
  else if r = 13 then (0 :: tab (2 * T.M2 - 1) (· + 2)).flatMap fun j =>
    R.foldTerm cs i (Packed.Prog.in2 L.Φ (L.P.x0.fn (upE a)) (L.P.y0.fn (upE a)) (lg.first L.γ L.ς) L.γ1 (L.Φ.e2 j) x)
      (Packed.Prog.in2 L.Φ (L.P.x0'.fn (upE b)) (L.P.y0'.fn (upE b)) (lg.second L.γ) L.γ1 (L.Φ.e2 j) x) ((L.P.h2 j).fn (upE b) x)
  else []
def grp (r : Nat) : List Id := if r = 5 then R.D else R.places

variable (c0 : List Common) (sS sW : Id → Nat → FP) (a a' : Nat → Nat → FP) (b b' : Nat → FP)
noncomputable def mvS (j : Id) (n : Nat) : FP := sS j n + dS R a a' n (ptP j)
def mvW (j : Id) (n : Nat) : FP := sW j n + dV R ptP b b' n (ptP j)
def Opens (n : Nat) (p : Nat × Nat) : Prop := p.2 < R.task.cnt p.1 ∧ R.task.maskNo (R.live c0) p.1 p.2 = n
noncomputable def dZ (n : Nat) (j : Id) : FP :=
  if h : ∃ p, Opens R c0 n p then
    R.opening (choose h).1 (choose h).2 (mvS R sS a a' j) - R.opening (choose h).1 (choose h).2 (sS j)
  else (R.lay []).X.fill (R.hon R.places) (fun g => (R.lay []).X.T (D0 R.task (n / R.task.wd)) g fun x =>
    toA R (fun m => dS R a a' (ixS R m)) (fun m => dV R ptP b b' (ixW R m)) x (n % R.task.wd)) j
noncomputable def padU (r n : Nat) (i : Id) : FP :=
  (terms R c0 r i (sS i) (sW i)).getD n 0 - (terms R c0 r i (mvS R sS a a' i) (mvW R sW b b' i)).getD n 0
noncomputable def padD (x : Fin 34) (i j : Id) (n : Nat) : FP :=
  if x.val < 32 then padAmt (grp R (x.val - 2)) (R.hon (grp R (x.val - 2))) (padU R c0 sS sW a a' b b' (x.val - 2) n) i j else 0
noncomputable def amtOf (c c' : Nat → Fq) : Strm :=
  ⟨amtP R (fun m => dS R a a' (ixS R m)) (fun m => dV R ptP b b' (ixW R m)) (dZ R c0 sS a a' b b') (padD R c0 sS sW a a' b b'),
   amtQ R (dV R ptQ c c')⟩
end
noncomputable def amt (R : Par) (t : RunSt) (c0 : List Common) (a' : Nat → Nat → FP) (b' : Nat → FP) (c' : Nat → Fq) (ω : Om) : Strm :=
  amtOf R c0 (atS R ω t) (atW R ω t) (secS R ω t) a' (secW R ω t) b' (secQ R ω t) c'
noncomputable def core (R : Par) (t : RunSt) (c0 : List Common) (a' : Nat → Nat → FP) (b' : Nat → FP) (c' : Nat → Fq) (ω : Om) : Om :=
  tr (amt R t c0 a' b' c' ω) ω

def Mid (l : Lab) : Prop := l ≠ .round ∧ l ≠ .late
theorem deal_mid {l : Lab} (x : IsDeal l) : Mid l := by obtain ⟨y, rfl⟩ := x; exact ⟨nofun, nofun⟩
theorem mix_congr {F : Type} [Field F] {C link : Id → Bool} {alt : Id → Alt} {i : Id} {t t' : Ix → F} {kn : Amt F} {l : Lab}
    (e : ∀ x : Ix, x.2.1 = l → t x = t' x) : E2E.mix C link alt i t kn l = E2E.mix C link alt i t' kn l := by
  funext a b n; unfold E2E.mix rdS
  by_cases c : n < 2 ^ 22
  · simp only [dif_pos c, e (_, l, a, b, ⟨n, c⟩) rfl]
  · simp only [dif_neg c]

variable {R : Par} {t : RunSt} {c0 : List Common}
theorem core_far (a' b' c' ω) : Far (core R t c0 a' b' c' ω) ω := by
  refine ⟨fun x hx => ?_, rfl⟩
  have p : (amt R t c0 a' b' c' ω).p x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.val = 0 := by
    rcases hx with hx | hx <;> simp only [amt, amtOf, amtP, hx, Lab.round, Lab.late, padD] <;> split <;>
      first | rfl | exact if_neg (by decide)
  have q : (amt R t c0 a' b' c' ω).q x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.val = 0 := by
    rcases hx with hx | hx <;> simp only [amt, amtOf, amtQ, hx] <;> exact if_neg fun y => nomatch y.2
  simp only [core, tr, trF, p, q]; exact ⟨by grind, by grind⟩
theorem at_congr {ω ω' : Om} (e : ∀ x : Ix, (∃ y, x.2.1 = .point y) → ω.1 x = ω'.1 x) :
    atS R ω t = atS R ω' t ∧ atW R ω t = atW R ω' t := by
  have : ∀ j y, (R.viewAt ω t j).s.p (.point y) = (R.viewAt ω' t j).s.p (.point y) := fun j y =>
    mix_congr fun x hx => e x ⟨y, hx⟩
  constructor <;> funext j n
  · unfold atS Par.onS; simp only [this]
  · unfold atW Par.onW; simp only [this]
theorem core_inj (a' b' c') (ω₁ ω₂ : Om) (e1 : secS R ω₁ t = secS R ω₂ t) (e2 : secW R ω₁ t = secW R ω₂ t)
    (e3 : secQ R ω₁ t = secQ R ω₂ t) (N : Near (core R t c0 a' b' c' ω₁) (core R t c0 a' b' c' ω₂)) : Near ω₁ ω₂ := by
  have d := at_congr (R := R) (t := t) (ω := ω₁) (ω' := ω₂) fun x ⟨y, hy⟩ => by
    have := (N x (by rw [hy]; exact nofun) (by rw [hy]; exact nofun)).1
    have z : (amt R t c0 a' b' c' ω₁).p x.2.1 = (amt R t c0 a' b' c' ω₂).p x.2.1 := by
      funext u v n; cases y <;> simp only [amt, amtOf, amtP, hy, Lab.point, e1, e2]
    simp only [core, tr, trF, z] at this; grind
  intro x h1 h2
  have := N x h1 h2
  have z : amt R t c0 a' b' c' ω₁ = amt R t c0 a' b' c' ω₂ := by unfold amt; rw [e1, e2, e3, d.1, d.2]
  simp only [core, tr, trF, z] at this
  exact ⟨by grind, by grind⟩
theorem ret_same (ω₁ ω₂ : Om) : SameRet R (secS R ω₁ t) (secS R ω₂ t) (secW R ω₁ t) (secW R ω₂ t) := by
  refine ⟨fun n hn => funext fun g => ?_, fun n hn => ?_⟩
  · have e : Layout.srcN R.task n = none := by unfold Layout.srcN; rw [if_neg (Nat.not_lt.2 hn.1), if_pos hn.2]
    unfold secS atS Par.onS; simp only [e]
  · have e : Layout.srcWN R.task n = none := by unfold Layout.srcWN; rw [if_neg (Nat.not_lt.2 hn.1), if_pos hn.2]
    unfold secW atW Par.onW; simp only [e]

noncomputable def PS (R : Par) (ω : Om) (t : RunSt) (n : Nat) : FP → FP := interp ptP (R.hon R.places) fun j => atS R ω t j n
noncomputable def PW (R : Par) (ω : Om) (t : RunSt) (n : Nat) : FP → FP := interp ptP (R.hon R.S) fun j => atW R ω t j n
theorem cons_poly {F : Type} [Field F] {pt : Id → F} {H : List Id} (hH : Distinct pt H) {d : Nat} (hl : d + 1 ≤ H.length)
    {s : Id → F} (x : Cons pt d H s) : IsPoly (d + 1) (interp pt H s) := by
  obtain ⟨g, h1, h2⟩ := x
  have : interp pt H s = g := funext fun y => by rw [interp_congr h2, interp_poly hH h1 hl]
  exact this ▸ h1

variable (h : R.Ok) (k : R.pk)
include h k
theorem distH : Distinct ptP (R.hon R.places) ∧ Distinct ptP (R.hon R.S) ∧ Distinct ptQ (R.hon R.S) :=
  ⟨(sepP h k).party.filter _, ((sepP h k).party.subset (PE.S_nodup h) S_sub).filter _,
    ((distQ h k).subset (PE.S_nodup h) S_sub).filter _⟩
theorem dS_low (a a' n) : IsPoly (R.cOld.length + R.kap) (dS R a a' n) :=
  IsPoly.lsum (g := fun g x => (a' n g - a n g) * ellS R g x) fun _ _ => (pk_isPoly cOld_facts.1 _ _ _).smul _
theorem dS_poly (a a' n) : IsPoly (R.task.fb + 1) (dS R a a' n) :=
  (dS_low h k a a' n).mono (by have := fb_eq h k; have := h.S_cor; omega)
theorem dS_cor (a a' n) {c : Id} (hc : c ∈ R.cOld) : dS R a a' n (ptP c) = 0 :=
  lsum_eq_zero fun g _ => by rw [ellS_cor h k g hc]; grind
theorem dS_slot (a a' n) {g : Nat} (hg : g < R.kap) : dS R a a' n (slP g) = a' n g - a n g := by
  unfold dS
  rw [lsum_single List.nodup_range (List.mem_range.2 hg) fun y _ hy => by rw [ellS_slot h k y hg, if_neg (Ne.symm hy)]; grind,
    ellS_slot h k g hg, if_pos rfl]; grind
omit h k in
theorem dS_zero {a a' : Nat → Nat → FP} {n : Nat} (e : a' n = a n) (x) : dS R a a' n x = 0 :=
  lsum_eq_zero fun g _ => by rw [e]; grind
omit k in
theorem dV_poly {F : Type} [Field F] (pt : Id → F) (b b' n) : IsPoly (R.f + 1) (dV R pt b b' n) :=
  ((ell_isPoly _ _).smul _).mono (by have := h.S_cor; omega)
omit h k in
theorem dV_cor {F : Type} [Field F] (pt : Id → F) (b b' n) {c : Id} (hc : c ∈ R.cOld) : dV R pt b b' n (pt c) = 0 := by
  unfold dV; rw [ell_pt _ hc]; grind
omit h k in
theorem dV_zero {p : Nat} [FermatPrime p] (hp : 256 < p) (b b' : Nat → Zp p) (n) : dV R placePt b b' n 0 = b' n - b n := by
  unfold dV; rw [ell_zero fun c _ => placePt_ne hp c]; grind

variable {ω : Om} (g : Good R ω t c0)
include g
theorem PS_facts {n : Nat} (hn : n < nS R.task + 12) : IsPoly (R.task.fb + 1) (PS R ω t n) ∧
    (∀ j ∈ R.hon R.places, PS R ω t n (ptP j) = atS R ω t j n) ∧ ∀ y, y < R.kap → PS R ω t n (slP y) = secS R ω t n y :=
  ⟨cons_poly (distH h k).1 (hon_sizes h k).2.1 (g.consS n hn), fun _ hj => interp_pt (distH h k).1 _ hj,
    fun _ hy => (if_pos ⟨hn, hy⟩).symm⟩
theorem PW_facts {n : Nat} (hn : n < nW R.task + 12) : IsPoly (R.f + 1) (PW R ω t n) ∧
    (∀ j ∈ R.hon R.S, PW R ω t n (ptP j) = atW R ω t j n) ∧ PW R ω t n 0 = secW R ω t n :=
  ⟨cons_poly (distH h k).2.1 (hon_sizes h k).2.2.1 (g.consW n hn), fun _ hj => interp_pt (distH h k).2.1 _ hj, (if_pos hn).symm⟩

variable (O : OpenSpec R) {a' : Nat → Nat → FP} {b' : Nat → FP} {c' : Nat → Fq}
  (T : Tg R c0 (secS R ω t) (secW R ω t) (secQ R ω t) a' b' c')
include O T
theorem core_adm : AdmP R (fun m => dS R (secS R ω t) a' (ixS R m)) (fun m => dV R ptP (secW R ω t) b' (ixW R m))
    (dZ R c0 (atS R ω t) (secS R ω t) a' (secW R ω t) b') := by
  have fb := fb_eq h k
  have nH : (R.hon R.places).Nodup := (pl_nodup h k).filter _
  refine ⟨fun _ => dS_poly h k _ _ _, fun _ => dV_poly h _ _ _ _, fun _ j hj hc => dS_cor h k _ _ _ (mem_cOld' h k hj hc),
    fun _ j hj hc => dV_cor _ _ _ _ (mem_cOld' h k (S_sub hj) hc), fun d y hy s hs => ?_⟩
  have e1 : (R.task.wd * d + y) / R.task.wd = d := divmod_div _ hy
  have e2 : (R.task.wd * d + y) % R.task.wd = y := divmod_mod _ hy
  by_cases c : ∃ p, Opens R c0 (R.task.wd * d + y) p
  · have p := choose_spec c
    have e := O.tgt c0 _ _ _ _ (toA R (fun m => dS R (secS R ω t) a' (ixS R m)) fun m => dV R ptP (secW R ω t) b' (ixW R m))
      g.rel T.rel T.ret (fun x y s _ hs hb => by simp only [toA, ixS, if_pos hb]; exact dS_slot h k _ _ _ hs)
      (fun x y _ hb => by simp only [toA, ixW, if_pos hb]; exact dV_zero (lt_P_q (Nat.le_refl 256)).1 _ _ _) _ _ s p.1 hs
    rw [p.2, e1, e2, Layout.D0_self] at e
    rw [← e]
    have A := fun m (hm : m < nS R.task) => PS_facts h k g (n := m) (by omega)
    have G := (O.poly _ _ R.task.fb (fun m x => PS R ω t m x + dS R (secS R ω t) a' m x) p.1
      fun m hm => (A m hm).1.add (dS_poly h k _ _ _)).sub (O.poly _ _ R.task.fb (PS R ω t) p.1 fun m hm => (A m hm).1)
    have I := interp_poly (sepP h k).party G (by omega) (slP s)
    rw [O.congr _ _ _ (a' · s) p.1 fun m hm => by rw [(A m hm).2.2 s hs, dS_slot h k _ _ _ hs]; grind,
      O.congr _ _ (PS R ω t · (slP s)) (secS R ω t · s) p.1 fun m hm => (A m hm).2.2 s hs] at I
    rw [← I, slotSum_eq]
    unfold interp
    rw [lsum_subset (pl_nodup h k) nH hon_sub fun j hj hn => by
      have hc : j ∈ R.cOld := by
        cases z : R.C j
        · exact absurd (mem_hon.2 ⟨hj, z⟩) hn
        · exact mem_cOld' h k hj z
      dsimp only
      rw [O.congr _ _ _ (PS R ω t · (ptP j)) p.1 fun m _ => by rw [dS_cor h k _ _ _ hc]; grind]; grind]
    refine lsum_congr fun j hj => ?_
    dsimp only
    unfold dZ; rw [dif_pos c, O.congr _ _ (mvS R _ _ _ j) (fun m => PS R ω t m (ptP j) + dS R (secS R ω t) a' m (ptP j)) p.1
      fun m hm => by rw [(A m hm).2.1 j hj]; rfl, O.congr _ _ (atS R ω t j) (PS R ω t · (ptP j)) p.1 fun m hm => ((A m hm).2.1 j hj).symm]
  · have : dZ R c0 (atS R ω t) (secS R ω t) a' (secW R ω t) b' (R.task.wd * d + y) = (R.lay []).X.fill (R.hon R.places) fun s =>
        (R.lay []).X.T d s fun x => toA R (fun m => dS R (secS R ω t) a' (ixS R m)) (fun m => dV R ptP (secW R ω t) b' (ixW R m)) x y := by
      funext j; unfold dZ; rw [dif_neg c, e1, e2, Layout.D0_self]
    rw [this]
    exact slot_fill h k _ hs

variable {ω' : Om} (N : Near ω' (core R t c0 a' b' c' ω))
include N
theorem view_coreJ (j : Id) (J : Join) : Sh Mid j (amt R t c0 a' b' c' ω).p (view R.C ω j J).s.p (view R.C ω' j J).s.p ∧
    Sh Mid j (amt R t c0 a' b' c' ω).q (view R.C ω j J).s.q (view R.C ω' j J).s.q := by
  obtain ⟨x, y, -⟩ := PE.view_tr (C := R.C) (d := amt R t c0 a' b' c' ω)
    (amtP_quiet h k (core_adm h k g O T) fun x u v n z => by
      unfold padD; split
      · exact PE.padAmt_zero _ _ _ fun w => by
          have := (mem_hon.1 w.1).2; have := (mem_hon.1 w.2).2
          rcases z with z | z <;> simp_all
      · rfl)
    (amtQ_quiet h k fun _ u hu hc => dV_cor _ _ _ _ (mem_cOld' h k (S_sub hu) hc)) ω j J
  refine ⟨fun l hl a b n => Eq.trans ?_ (x l trivial a b n), fun l hl a b n => Eq.trans ?_ (y l trivial a b n)⟩
  · exact congrFun (congrFun (congrFun (mix_congr fun z hz => (N z (hz ▸ hl.1) (hz ▸ hl.2)).1) a) b) n
  · exact congrFun (congrFun (congrFun (mix_congr fun z hz => (N z (hz ▸ hl.1) (hz ▸ hl.2)).2) a) b) n
theorem view_core (j : Id) : Sh Mid j (amt R t c0 a' b' c' ω).p (R.viewAt ω t j).s.p (R.viewAt ω' t j).s.p ∧
    Sh Mid j (amt R t c0 a' b' c' ω).q (R.viewAt ω t j).s.q (R.viewAt ω' t j).s.q := view_coreJ h k g O T N j _
theorem sh_S {j : Id} (hj : j ∈ R.places) {n : Nat} (hn : n < nS R.task + 12) :
    atS R ω' t j n = mvS R (atS R ω t) (secS R ω t) a' j n := by
  have e := onS_sh h k (core_adm h k g O T) (fun l hl => (view_core h k g O T N j).1 l (deal_mid hl)) hj (t.tr j) hn
  refine e.trans (congrArg (atS R ω t j n + ·) ?_)
  unfold Layout.srcN
  by_cases c1 : n < Lay.base R.task
  · simp only [if_pos c1, ixS]
  · by_cases c2 : n < nS R.task
    · simp only [if_neg c1, if_pos c2]; exact (dS_zero (T.ret.1 n ⟨Nat.not_lt.1 c1, c2⟩) _).symm
    · simp only [if_neg c1, if_neg c2, ixS, if_neg (Nat.not_lt.2 (Nat.le_add_right _ _)), Nat.add_sub_cancel_left,
        show nS R.task + (n - nS R.task) = n by omega]
theorem sh_W {j : Id} (hj : j ∈ R.S) {n : Nat} (hn : n < nW R.task + 12) :
    atW R ω' t j n = mvW R (atW R ω t) (secW R ω t) b' j n := by
  have e := onW_sh h k (core_adm h k g O T) (fun l hl => (view_core h k g O T N j).1 l (deal_mid hl)) hj (t.tr j) hn
  refine e.trans (congrArg (atW R ω t j n + ·) ?_)
  unfold Layout.srcWN
  by_cases c1 : n < baseW R.task
  · simp only [if_pos c1, ixW]
  · by_cases c2 : n < nW R.task
    · simp only [if_neg c1, if_pos c2, dV, T.ret.2 n ⟨Nat.not_lt.1 c1, c2⟩]; grind
    · simp only [if_neg c1, if_neg c2, ixW, if_neg (Nat.not_lt.2 (Nat.le_add_right _ _)), Nat.add_sub_cancel_left,
        show nW R.task + (n - nW R.task) = n by omega]
theorem sh_Q {j : Id} (hj : j ∈ R.S) {n : Nat} (hn : n < R.task.n2) :
    atQ R ω' t j n = atQ R ω t j n + dV R ptQ (secQ R ω t) c' n (ptQ j) :=
  onQ_sh h k (fun _ => dV_poly h _ _ _ _) (fun l hl => (view_core h k g O T N j).2 l (deal_mid hl)) hj (t.tr j) hn

theorem core_good : Good R ω' t c0 ∧ secS R ω' t = a' ∧ secW R ω' t = b' ∧ secQ R ω' t = c' := by
  have D := distH h k
  have z := hon_sizes h k
  have n2 : R.task.n2 = 3840 * R.task.Kc + 64 := by unfold Task.n2; omega
  have pS : ∀ n, n < nS R.task + 12 → ∀ j ∈ R.hon R.places,
      atS R ω' t j n = (fun x => PS R ω t n x + dS R (secS R ω t) a' n x) (ptP j) := fun n hn j hj => by
    rw [sh_S h k g O T N (hon_sub hj) hn]; simp only [(PS_facts h k g hn).2.1 j hj]; rfl
  have pW : ∀ n, n < nW R.task + 12 → ∀ j ∈ R.hon R.S,
      atW R ω' t j n = (fun x => PW R ω t n x + dV R ptP (secW R ω t) b' n x) (ptP j) := fun n hn j hj => by
    rw [sh_W h k g O T N (hon_sub hj) hn]; simp only [(PW_facts h k g hn).2.1 j hj]; rfl
  have eS : secS R ω' t = a' := funext fun n => funext fun s => by
    unfold secS; split
    · rename_i c
      rw [interp_congr (pS n c.1), interp_poly D.1 ((PS_facts h k g c.1).1.add (dS_poly h k _ _ _)) z.2.1,
        (PS_facts h k g c.1).2.2 s c.2, dS_slot h k _ _ _ c.2]; grind
    · rename_i c; exact if r : RetS R n then ((congrFun (T.ret.1 n r) s).trans (if_neg c)).symm else (T.zS n s r c).symm
  have eW : secW R ω' t = b' := funext fun n => by
    unfold secW; split
    · rename_i c
      rw [interp_congr (pW n c), interp_poly D.2.1 ((PW_facts h k g c).1.add (dV_poly h _ _ _ _)) z.2.2.1,
        (PW_facts h k g c).2.2, dV_zero (lt_P_q (Nat.le_refl 256)).1]; grind
    · exact (T.zW n ‹_›).symm
  have eQ : secQ R ω' t = c' := funext fun n => by
    have e0 : n < R.task.n2 → secQ R ω t n = interp ptQ (R.hon R.S) (fun j => atQ R ω t j n) 0 := fun c => if_pos c
    unfold secQ; split
    · rename_i c
      rw [interp_congr fun j hj => sh_Q h k g O T N (hon_sub hj) c, interp_add, ← e0 c,
        interp_poly D.2.2 (dV_poly h _ _ _ _) z.2.2.1, dV_zero (lt_P_q (Nat.le_refl 256)).2]; grind
    · exact (T.zQ n ‹_›).symm
  refine ⟨⟨fun n hn => ⟨_, (PS_facts h k g hn).1.add (dS_poly h k _ _ _), pS n hn⟩,
    fun n hn => ⟨_, (PW_facts h k g hn).1.add (dV_poly h _ _ _ _), pW n hn⟩, fun n hn => ?_, eS ▸ eW ▸ T.rel⟩, eS, eW, eQ⟩
  obtain ⟨p, p1, p2⟩ := g.consQ n hn
  exact ⟨_, p1.add (dV_poly h ptQ (secQ R ω t) c' n), fun j hj =>
    (sh_Q h k g O T N (hon_sub hj) (n := n) (by omega)).trans (congrArg (· + _) (p2 j hj))⟩

end E2E.PP

import MoulinProg.PFirst1
/-! The packed batch: the first stages of round 2. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

/-- The setting of round 2. -/
structure Cx (o : Ops) (R : Par) (i : Place) (rid : Y) (s : Strm) (key : E2E.Vec) (hd ks z : Vec) (N : Nat) : Prop where
  hp : R.pk
  hR : R.Ok
  hh : Params R i hd
  hk : Keys o R i rid s key hd ks
  D : Dims R.task (eOf R) (R.places.idxOf i) z
  big : top R.task (eOf R) + mx R.task + 420000 ≤ N
  small : N < 2 ^ 40
noncomputable def cs0 (R : Par) (s : Strm) (i : Place) : List FP := corrs (ptZ Fields.P) R.places R.task.fb R.task.wd R.task.n0 (s.p (.point false)) i
noncomputable def cs1 (R : Par) (s : Strm) (i : Place) : List FP := corrs (ptZ Fields.P) R.S R.f R.task.wd R.task.n1 (s.p (.point true)) i
/-- The arrays below the room of the deal. -/
structure Low (R : Par) (s : Strm) (i : Place) (N : Nat) (cq : Prop) (uq : Nat → Fq) (uz : Nat → FP) (sx : Vec) : Prop where
  size : sx.size = N
  bnd : Bnd sx 256
  a : Wd 8 sx (eOf R) (nS R.task + 12) (R.onS (vw s) i [])
  b : i ∈ R.S → Wd 8 sx (xB R.task (eOf R)) (nW R.task + 12) (R.onW (vw s) i [])
  q : cq → Wd 4 sx (xQ R.task (eOf R)) (R.task.n2 + 0) uq
  z : Wd 8 sx (xZ R.task (eOf R)) (R.task.wd * nD R.task + 0) uz
def T0 (R : Par) (s : Strm) (i : Place) (sx : Vec) : Prop := Wd 8 sx (xT R.task (eOf R)) (R.task.κ * R.task.nmx) fun x =>
  dpoly R.places R.task.fb (s.p (.point false)) i (x / R.task.κ) (nat (Index.sl (x % R.task.κ)))
def Flat (R : Par) (l : List FP) (sx : Vec) : Prop := Wd 8 sx (xF R.task (eOf R)) l.length (l.getD · 0)
structure S1 (R : Par) (s : Strm) (i : Place) (N : Nat) (sx : Vec) : Prop where
  size : sx.size = N
  bnd : Bnd sx 256
  a : Wd 8 sx (eOf R) (nS R.task + 12) (R.onS (vw s) i [])
  zero : ∀ n, xB R.task (eOf R) ≤ n → n < xX R.task (eOf R) → rd sx n = 0
  f : Flat R (cs0 R s i) sx
  le : (cs0 R s i).length ≤ Index.cdiv R.task.n0 R.task.wd * (R.places.length - R.task.fb - 1)
  t : T0 R s i sx
structure S2 (R : Par) (s : Strm) (i : Place) (N : Nat) (sx : Vec) : Prop where
  low : Low R s i N True (fun _ => 0) (fun _ => 0) sx
  f : Flat R (cs0 R s i ++ cs1 R s i) sx
  le : (cs0 R s i ++ cs1 R s i).length ≤
    Index.cdiv R.task.n0 R.task.wd * (R.places.length - R.task.fb - 1) + Index.cdiv R.task.n1 R.task.wd * (R.task.w - R.task.f - 1)
variable {o : Ops} (hO : Tied O o) {R : Par} {i : Place} {rid : Y} {s : Strm} {key : E2E.Vec} {hd ks z sx : Vec} {N : Nat}
  (C : Cx o R i rid s key hd ks z N)
include C
theorem Cx.le : 1 ≤ R.task.κ ∧ R.task.κ ≤ 63 ∧ 2 ≤ R.task.wd ∧ R.task.wd ≤ 127 ∧ R.task.c ≤ 256 ∧ R.task.fb ≤ 63 ∧ R.task.fb + 1 = R.task.f + R.task.κ ∧
    2 * R.task.fb + 1 ≤ R.places.length ∧ R.task.wd + R.task.f = R.places.length ∧ 2 * R.task.f + 1 ≤ R.task.w ∧ R.task.w ≤ R.places.length ∧ 1 ≤ R.task.f ∧
    R.task.nmx ≤ Index.cdiv R.task.n0 R.task.wd ∧ R.task.κ * R.task.nun ≤ Index.cdiv R.task.n1 R.task.wd ∧ R.task.nmx + R.task.nun ≤ nD R.task := by
  obtain ⟨k1, k2, k3, k4, -, k5, -, -, -, -, -, -, -, -, -, -, k6, k7, k8, k9, k10, k11, k12, -, -, -, -, -, -, -, -, -, -, -, k13, k14, k15, -⟩ := C.D.le
  rw [(task_eq C.hp C.hR).1] at k8 k9 k11
  exact ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15⟩
theorem Cx.sP (l : E2E.Lab) (hl : l ∈ laneLabels) (j : Place) (hj : j ∈ R.places) (e : j ≠ i) :
    Src o (rkAt ks j) (.strm l i j (decide (Fields.P = 8380417))) (s.p l i j) ∧ Src o (rkAt ks j) (.strm l j i (decide (Fields.P = 8380417))) (s.p l j i) := by
  rw [show decide (Fields.P = 8380417) = false by decide]; exact C.hk.srcP ((pos_iff C.hp C.hR C.hh.me).2.2.2.2 j hj e) hl
theorem Cx.sQ (j : Place) (hj : j ∈ R.places) (e : j ≠ i) : Src o (rkAt ks j) (.strm (.point true) i j (decide (Fields.q = 8380417))) (s.q (.point true) i j) ∧
    Src o (rkAt ks j) (.strm (.point true) j i (decide (Fields.q = 8380417))) (s.q (.point true) j i) := by
  rw [show decide (Fields.q = 8380417) = true by decide]
  exact C.hk.srcQ ((pos_iff C.hp C.hR C.hh.me).2.2.2.2 j hj e) (by simp [laneLabels])
theorem Low.keep {cq uq uz sx'} {r : Nat → Prop} (h : Low R s i N cq uq uz sx) (b : But r sx sx') (e : ∀ x, r x → xX R.task (eOf R) ≤ x) :
    Low R s i N cq uq uz sx' := by
  obtain ⟨l1, l2, l3, l4, -, -, -, -, -, -, l11, -⟩ := lay_first C.D
  obtain ⟨-, -, v1, -, -, -, -, -, v2, -⟩ := C.D.vals
  exact ⟨b.size.trans h.size, b.bnd, wd_but h.a b fun x _ _ c => by have := e x c; omega, fun hi => wd_but (h.b hi) b fun x _ _ c => by have := e x c; omega,
    fun hi => wd_but (h.q hi) b fun x _ _ c => by have := e x c; omega, wd_but h.z b fun x _ _ c => by have := e x c; omega⟩
include hO
theorem stage1 (sz : sx.size = N) (bs : Bnd sx 256) (hz : ∀ n, n < top R.task (eOf R) → rd sx n = 0) :
    j_pdeal.Does O [0, R.places.length, R.task.fb, Index.cdiv R.task.n0 R.task.wd, R.task.n0, xT R.task (eOf R), R.task.κ, R.task.nmx, xF R.task (eOf R), eOf R, base R.task,
      nS R.task - base R.task, 8, Fields.P] [sx, hd, ks, z] fun r out => r = (cs0 R s i).length ∧ S1 R s i N (out 0) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay_first C.D
  obtain ⟨tm, tf, -, -, -, hl, -, tS, -, -, hn, h128, -⟩ := task_eq C.hp C.hR
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15⟩ := C.le
  rw [tm] at l7 l8 l12 hl
  have big := C.big
  have small := C.small
  obtain ⟨-, -, v1, -⟩ := C.D.vals
  have pm := (pos_iff C.hp C.hR C.hh.me).2.2.1
  have zA : Wd 8 sx (eOf R) (R.task.n0 + (nS R.task - base R.task)) fun _ => (0 : FP) := Wd.zeros (fun k a b => hz k (by omega)) (by omega)
  refine (pdeal_spec O Md.P hO C.hh hn hl h128 bs (by omega) C.hk.size C.hk.bnd (v := xV R.task (eOf R)) (ow := xX R.task (eOf R)) C.D.size (by simp only [C.D.places]) (by simp only [C.D.places]) (by simp only [C.D.get]) (by simp only [C.D.get, tm]) (by simp only [C.D.get]) (C.sP (.point false) (by simp [laneLabels]))
    (n := R.places.length) (dg := R.task.fb) (tg := xT R.task (eOf R)) (ne := R.task.κ) (lim := R.task.nmx) (f := xF R.task (eOf R)) (Nat.le_refl _) (by omega) k6
    l10.1 k13 (by omega) k2 l5.1 (by omega) l7.1 (by omega) (.inl rfl) (by omega) (by omega) l11.1 l11.2.2.2.2.1 zA (by omega)).mono
    fun r out ⟨c0, d0, b1, f0, t0, a0'⟩ => ?_
  obtain ⟨nA, wA, gA, dA⟩ := a0' (tm ▸ pm)
  rw [List.take_length] at c0 f0 t0 dA
  subst c0
  refine ⟨rfl, b1.size.trans sz, b1.bnd, ?_, fun n a b => (b1.same n (by simp only [Ico]; omega)).trans (hz n (by omega)), f0, d0, t0⟩
  have := wA.congr (g := R.onS (vw s) i []) (spot_fill l11.2.2.2.2.1
    (fun x a b => (gA x a b).trans (onS_zero C.hp C.hR s (tr := []) a (by omega) (Nat.zero_le _)).symm)
    fun k hk => (dA k hk).trans (onS_dealt C.hp C.hR s [] hk).symm)
  rwa [show R.task.n0 + (nS R.task - base R.task) = nS R.task + 12 by omega] at this
theorem stage2 (h : S1 R s i N sx) : j_pdeal.Does O [1, R.task.w, R.task.f, Index.cdiv R.task.n1 R.task.wd, R.task.n1, xT R.task (eOf R) + 8 * (R.task.κ * R.task.nmx), 1,
      R.task.κ * R.task.nun, xF R.task (eOf R) + 8 * (cs0 R s i).length, xB R.task (eOf R), baseW R.task, nW R.task - baseW R.task, 8, Fields.P] [sx, hd, ks, z] fun r out =>
      r = (cs1 R s i).length ∧ S2 R s i N (out 0) ∧ T0 R s i (out 0) ∧ Wd 8 (out 0) (xT R.task (eOf R) + 8 * (R.task.κ * R.task.nmx)) (R.task.κ * R.task.nun)
        fun x => dpoly R.S R.f (s.p (.point true)) i x 0 := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay_first C.D
  obtain ⟨tm, tf, -, -, -, hl, -, tS, -, -, hn, h128, -⟩ := task_eq C.hp C.hR
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15⟩ := C.le
  rw [tm] at l7 l8 l12 hl
  have big := C.big
  have small := C.small
  obtain ⟨-, -, v1, -, -, -, -, -, v2, -⟩ := C.D.vals
  have sz := h.size
  have d0 := h.le
  have zB : Wd 8 sx (xB R.task (eOf R)) (R.task.n1 + (nW R.task - baseW R.task)) fun _ => (0 : FP) := Wd.zeros (fun k a b => h.zero k a (by omega)) (by omega)
  have zQ : Wd 4 sx (xQ R.task (eOf R)) (R.task.n2 + 0) fun _ => (0 : Fq) := Wd.zeros (fun k a b => h.zero k (by omega) (by omega)) (by omega)
  have zZ : Wd 8 sx (xZ R.task (eOf R)) (R.task.wd * nD R.task + 0) fun _ => (0 : FP) := Wd.zeros (fun k a b => h.zero k (by omega) (by omega)) (by omega)
  refine (pdeal_spec O Md.P hO C.hh hn hl h128 h.bnd (by omega) C.hk.size C.hk.bnd (v := xV R.task (eOf R)) (ow := xX R.task (eOf R)) C.D.size (by simp only [C.D.places]) (by simp only [C.D.places]) (by simp only [C.D.get]) (by simp only [C.D.get, tm]) (by simp only [C.D.get]) (C.sP (.point true) (by simp [laneLabels]))
    (n := R.task.w) (dg := R.task.f) (tg := xT R.task (eOf R) + 8 * (R.task.κ * R.task.nmx)) (ne := 1) (lim := R.task.κ * R.task.nun)
    (f := xF R.task (eOf R) + 8 * (cs0 R s i).length) k11 (by omega) (by omega) l10.2.1 k14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (.inl rfl) (by omega) (by omega) l11.2.1 l11.2.2.2.2.2.1 zB (by omega)).mono fun r out ⟨c1, d1, b2, f1, t1, a1'⟩ => ?_
  rw [tS] at c1 f1 t1 a1'
  rw [tf] at c1 f1 t1 a1'
  have c1 : r = (cs1 R s i).length := c1
  refine ⟨c1, ⟨⟨b2.size.trans sz, b2.bnd, wd_but h.a b2 fun x a b => by simp only [Ico]; omega, fun hi => ?_, fun _ => wd_but zQ b2 fun x a b => by simp only [Ico]; omega, wd_but zZ b2 fun x a b => by simp only [Ico]; omega⟩,
    wd_app (wd_but h.f b2 fun x a b => by simp only [Ico]; omega) (c1 ▸ f1), by rw [List.length_append]; omega⟩, wd_but h.t b2 fun x a b => by simp only [Ico]; omega, ?_⟩
  · obtain ⟨nB, wB, gB, dB⟩ := a1' ((pos_iff C.hp C.hR C.hh.me).1.1 hi)
    have := wB.congr (g := R.onW (vw s) i []) (spot_fill l11.2.2.2.2.2.1
      (fun x a b => (gB x a b).trans (onW_zero C.hp C.hR s (tr := []) a (by omega) (Nat.zero_le _)).symm)
      fun k hk => (dB k hk).trans (onW_dealt C.hp C.hR s [] hk).symm)
    rwa [show R.task.n1 + (nW R.task - baseW R.task) = nW R.task + 12 by omega] at this
  · rw [Nat.one_mul] at t1
    exact t1.congr fun x _ => by rw [Nat.div_one, Nat.mod_one]; rfl
omit hO in
theorem stage3 (h : S2 R s i N sx) (t0 : T0 R s i sx) (t1 : Wd 8 sx (xT R.task (eOf R) + 8 * (R.task.κ * R.task.nmx)) (R.task.κ * R.task.nun)
    fun x => dpoly R.S R.f (s.p (.point true)) i x 0) : j_pmix.Does O [xT R.task (eOf R), R.task.c, R.task.κ, R.task.nmx / R.task.c] [sx] fun _ out =>
      S2 R s i N (out 0) ∧ Wd 8 (out 0) (xT R.task (eOf R)) (R.task.κ * (R.task.nmx + R.task.nun)) (tgt R s i) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay_first C.D
  obtain ⟨tm, tf, -, -, -, hl, -, tS, -, -, hn, h128, -⟩ := task_eq C.hp C.hR
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15⟩ := C.le
  rw [tm] at l7 l8 l12 hl
  have big := C.big
  have small := C.small
  have sz := h.low.size
  have d := h.le
  have t0' : W8 sx (xT R.task (eOf R)) (R.task.κ * (R.task.c * (R.task.nmx / R.task.c))) fun x =>
      dpoly R.places R.task.fb (s.p (.point false)) i (x / R.task.κ) (nat (Index.sl (x % R.task.κ))) := by rw [l13]; exact t0
  refine (pmix_spec O h.low.bnd (by omega) (c := R.task.c) (k := R.task.κ) (nu := R.task.nmx / R.task.c) R.task.cover k2 k5
    (by have a := Nat.le_mul_of_pos_left R.task.nmx R.task.wd_pos; have c := C.D.le
        have b := Nat.mul_le_mul_right (R.task.nmx / R.task.c) (show 2 ≤ R.task.c by omega); rw [l13] at b; omega) t0').mono
    fun r out h' => ?_
  rw [l13] at h'
  obtain ⟨b3, t2⟩ := h'
  refine ⟨⟨h.low.keep C b3 fun x a => by simp only [Ico] at a; omega, wd_but h.f b3 fun x a b => by simp only [Ico]; omega, d⟩, ?_⟩
  rw [Nat.mul_add]
  refine Wd.join (Wd.congr (w8_iff.1 t2) fun x hx => ?_) ((wd_but t1 b3 fun x a b => by simp only [Ico]; omega).congr fun x _ => ?_)
  · unfold tgt
    rw [if_pos hx]
    refine mix_congr fun k hk => ?_
    have : k / R.task.c < R.task.κ := by
      rcases hk with hk | rfl
      · exact Index.div_lt_of_lt_mul' (by have := R.task.cover; rw [Nat.mul_comm]; omega)
      · rw [Index.divmod_div _ (Nat.mod_lt _ R.task.c_pos)]; exact Nat.mod_lt _ R.task.κ_pos
    rw [Index.divmod_div _ this, Index.divmod_mod _ this]; rfl
  · unfold tgt
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
/-- The streams of the masks, toward the other places or from them. -/
theorem fillZ (out : Bool) (sz : sx.size = N) (bs : Bnd sx 256) :
    j_pfill.Does O [xV R.task (eOf R), R.places.length, nD R.task, 2, out.toNat, Fields.P] [sx, hd, ks] fun _ r =>
      But (Ico (xV R.task (eOf R)) (xF R.task (eOf R))) sx (r 0) ∧ Wd 8 (r 0) (xV R.task (eOf R)) (nD R.task * R.places.length) fun x =>
        if R.places[x % R.places.length]! = i then 0 else s.p (.deal false) (if out then i else R.places[x % R.places.length]!)
          (if out then R.places[x % R.places.length]! else i) (x / R.places.length) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay_first C.D
  obtain ⟨tm, tf, -, -, -, hl, -, tS, -, -, hn, h128, -⟩ := task_eq C.hp C.hR
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15⟩ := C.le
  rw [tm] at l7 l8 l12 hl
  have big := C.big
  have small := C.small
  refine (pfill_spec O Md.P C.hh hn hl bs (by omega) hO (out := out) (st := fun j => s.p (.deal false) (if out then i else j) (if out then j else i))
    (v := xV R.task (eOf R)) (n := R.places.length) (nd := nD R.task) (l := .deal false) C.hk.size C.hk.bnd (Nat.le_refl _) l10.2.2.2 (by omega)
    fun j hj e => ?_).mono fun _ _ h => ⟨but_mono h.1 fun x a => by simp only [Ico] at a ⊢; omega, h.2⟩
  have := C.sP (.deal false) (by simp [laneLabels]) j (List.mem_of_mem_take hj) e
  cases out
  · exact this.2
  · exact this.1
end Threshold.JPf.Pk

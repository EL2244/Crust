import MoulinProg.PFirst2
/-! The packed batch: the last stages of round 2. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

structure S5 (R : Par) (s : Strm) (i : Place) (N : Nat) (cq : Prop) (uq : Nat → Fq) (uz : Nat → FP) (sx : Vec) : Prop where
  low : Low R s i N cq uq uz sx
  f : Flat R (R.pDeal (vw s) i).p sx
  le : xF R.task (eOf R) + 8 * (R.pDeal (vw s) i).p.length ≤ xG R.task (eOf R)
variable {o : Ops} (hO : Tied O o) {R : Par} {i : Place} {rid : Y} {s : Strm} {key : E2E.Vec} {hd ks z sx : Vec} {N : Nat}
  (C : Cx o R i rid s key hd ks z N)
include C
theorem stage5 {sx' : Vec} (h : S2 R s i N sx') (t : Wd 8 sx' (xT R.task (eOf R)) (R.task.κ * (R.task.nmx + R.task.nun)) (tgt R s i))
    (b : But (Ico (xV R.task (eOf R)) (xF R.task (eOf R))) sx' sx) (w : Wd 8 sx (xV R.task (eOf R)) (nD R.task * R.places.length) fun x =>
      if R.places[x % R.places.length]! = i then 0 else s.p (.deal false) i R.places[x % R.places.length]! (x / R.places.length)) :
    j_pmask.Does O [xV R.task (eOf R), xX R.task (eOf R), xT R.task (eOf R), xF R.task (eOf R) + 8 * (cs0 R s i ++ cs1 R s i).length, R.places.length, R.task.κ, nD R.task,
      R.task.nmx + R.task.nun] [sx, hd] fun _ out => S5 R s i N True (fun _ => 0) (fun _ => 0) (out 0) ∧
      (R.pDeal (vw s) i).p.length = (cs0 R s i ++ cs1 R s i).length + nD R.task * (R.task.κ - 1) ∧
      Wd 8 (out 0) (xX R.task (eOf R)) (nD R.task) fun d => zpoly R s i d (ptP i) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay_first C.D
  obtain ⟨tm, tf, -, -, -, hl, -, tS, -, -, hn, h128, -⟩ := task_eq C.hp C.hR
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15⟩ := C.le
  rw [tm] at l7 l8 l12 hl
  have big := C.big
  have small := C.small
  have sz := b.size.trans h.low.size
  have d := h.le
  have pd : (R.pDeal (vw s) i).p = cs0 R s i ++ cs1 R s i ++ _ := congrArg (·.p) (pDeal_eq C.hp C.hR s)
  have lp : (R.pDeal (vw s) i).p.length = (cs0 R s i ++ cs1 R s i).length + nD R.task * (R.task.κ - 1) := by
    rw [pd, List.length_append (bs := tab _ _)]; simp only [tab, List.length_map, List.length_range]
  refine (pmask_spec O b.bnd (by omega) C.hh hn hl h128 (ow := xX R.task (eOf R)) (f := xF R.task (eOf R) + 8 * (cs0 R s i ++ cs1 R s i).length)
    (st := s.p (.deal false) i) k1 k2 l10.2.2.2 k15 w (wd_but t b fun x a b => by simp only [Ico]; omega) l5.2.2.2 (by omega) (by omega) (by omega)).mono fun _ out ⟨b5, ow, f2⟩ => ?_
  refine ⟨⟨(h.low.keep C b fun x a => by simp only [Ico] at a; omega).keep C b5 fun x a => by simp only [Ico] at a; omega, ?_, by omega⟩, lp, ow⟩
  unfold Flat
  rw [pd]
  refine wd_app (wd_but (wd_but h.f b fun x a b => by simp only [Ico]; omega) b5 fun x a b => by simp only [Ico]; omega) ?_
  rw [show (tab _ _).length = nD R.task * (R.task.κ - 1) by simp [tab]]
  exact Wd.congr (w8_iff.1 f2) fun x hx => by rw [getD_tab _ _ hx]; rfl
theorem stage7 {sx' : Vec} (h : S5 R s i N True (fun _ => 0) (fun _ => 0) sx') (ow : Wd 8 sx' (xX R.task (eOf R)) (nD R.task) fun d => zpoly R s i d (ptP i))
    (b : But (Ico (xV R.task (eOf R)) (xF R.task (eOf R))) sx' sx) (w : Wd 8 sx (xV R.task (eOf R)) (nD R.task * R.places.length) fun x =>
      if R.places[x % R.places.length]! = i then 0 else s.p (.deal false) R.places[x % R.places.length]! i (x / R.places.length)) :
    j_pext.Does O [xV R.task (eOf R), xX R.task (eOf R), xZ R.task (eOf R), R.places.length, R.task.wd, nD R.task, R.task.wd * nD R.task, R.task.wd * nD R.task, 0, 8, Fields.P] [sx, hd]
      fun _ out => S5 R s i N True (fun _ => 0) (R.zAt (vw s) i) (out 0) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay_first C.D
  obtain ⟨tm, tf, -, -, -, hl, -, tS, -, -, hn, h128, -⟩ := task_eq C.hp C.hR
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15⟩ := C.le
  rw [tm] at l7 l8 l12 hl
  have big := C.big
  have small := C.small
  obtain ⟨-, -, v1, -, -, -, -, -, v2, -⟩ := C.D.vals
  have L := h.low.keep C b fun x a => by simp only [Ico] at a; omega
  have sz := L.size
  have d := h.le
  have cm := cdiv_mul (b := nD R.task) R.task.wd_pos
  refine args ((pext_spec O Md.P C.hh hn hl b.bnd (by omega) (wd := R.task.wd) (cnt := R.task.wd * nD R.task) (base := R.task.wd * nD R.task) (.inl rfl)
    (by omega) (by omega) l11.2.2.2.1 (Nat.le_refl _) h128 (cm.symm ▸ w) (cm.symm ▸ wd_but ow b fun x a b => by simp only [Ico]; omega) L.z l4 (by omega)).mono
    fun _ out ⟨b7, nZ, wZ, _, dZ⟩ => ?_) (by rw [cm])
  refine ⟨⟨b7.size.trans sz, b7.bnd, wd_but L.a b7 fun x a b => by simp only [Ico]; omega, fun hi => wd_but (L.b hi) b7 fun x a b => by simp only [Ico]; omega, fun hi => wd_but (L.q hi) b7 fun x a b => by simp only [Ico]; omega,
    wZ.congr fun n (hn' : n < R.task.wd * nD R.task) => ?_⟩, wd_but (wd_but h.f b fun x a b => by simp only [Ico]; omega) b7 fun x a b => by simp only [Ico]; omega, d⟩
  have := dZ n hn'
  rw [spot, if_pos hn'] at this
  rw [this, zAt_eq C.hp C.hR s C.hh.me hn']
  refine lsum_congr fun t ht => ?_
  have ht := List.mem_range.1 ht
  rw [Index.divmod_div _ ht, Index.divmod_mod _ ht]
  split <;> rfl
include hO in
theorem stage8 (h : S5 R s i N True (fun _ => 0) (R.zAt (vw s) i) sx) :
    j_pdeal.Does O [1, R.task.w, R.task.f, Index.cdiv R.task.n2 R.task.wd, R.task.n2, xT R.task (eOf R), 0, 0, xG R.task (eOf R), xQ R.task (eOf R), R.task.n2, 0, 4, Fields.q]
      [sx, hd, ks, z] fun r out => r = (R.pDeal (vw s) i).q.length ∧ S5 R s i N (i ∈ R.S) (R.onQ (vw s) i []) (R.zAt (vw s) i) (out 0) ∧
      Wd 8 (out 0) (xG R.task (eOf R)) r ((R.pDeal (vw s) i).q.getD · 0) ∧ xG R.task (eOf R) + 8 * r ≤ top R.task (eOf R) ∧
      6 * (R.pDeal (vw s) i).p.length + 3 * r ≤ mx R.task := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay_first C.D
  obtain ⟨tm, tf, -, -, -, hl, -, tS, -, -, hn, h128, -⟩ := task_eq C.hp C.hR
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15⟩ := C.le
  rw [tm] at l7 l8 l12 hl
  have big := C.big
  have small := C.small
  obtain ⟨-, -, v1, -, -, -, -, -, v2, -⟩ := C.D.vals
  have L := h.low
  have sz := L.size
  have d := h.le
  have pq : (R.pDeal (vw s) i).q = corrs (ptZ Fields.q) R.S R.f R.task.wd R.task.n2 (s.q (.point true)) i := rfl
  refine (pdeal_spec O Md.q hO C.hh hn hl h128 L.bnd (by omega) C.hk.size C.hk.bnd (v := xV R.task (eOf R)) (ow := xX R.task (eOf R)) C.D.size (by simp only [C.D.places]) (by simp only [C.D.places]) (by simp only [C.D.get]) (by simp only [C.D.get, tm]) (by simp only [C.D.get]) C.sQ
    (n := R.task.w) (dg := R.task.f) (tg := xT R.task (eOf R)) (ne := 0) (lim := 0) (f := xG R.task (eOf R)) (base := R.task.n2) k11
    (by omega) (by omega) l10.2.2.1 (Nat.zero_le _) (by omega) (by omega) l5.2.2.1 (by omega) (by omega) (by omega) (.inr ⟨rfl, rfl⟩) (by omega)
    (by omega) l11.2.2.1 (Nat.le_refl _) (L.q trivial) (by omega)).mono fun r out ⟨c2, d2, b8, g1, _, a2'⟩ => ?_
  rw [tS] at c2 g1 a2'
  rw [tf] at a2'
  rw [tf, ← pq] at c2 g1
  refine ⟨c2, ⟨⟨b8.size.trans sz, b8.bnd, wd_but L.a b8 fun x a b => by simp only [Ico]; omega, fun hi => wd_but (L.b hi) b8 fun x a b => by simp only [Ico]; omega, fun hi => ?_, wd_but L.z b8 fun x a b => by simp only [Ico]; omega⟩,
    wd_but h.f b8 fun x a b => by simp only [Ico]; omega, d⟩, g1, by omega, by omega⟩
  obtain ⟨nQ, wQ, -, dQ⟩ := a2' ((pos_iff C.hp C.hR C.hh.me).1.1 hi)
  exact wQ.congr fun k (hk : k < R.task.n2) => by have := dQ k hk; rwa [spot, if_pos hk] at this
theorem stage9 {cq uq uz} (h : S5 R s i N cq uq uz sx) {r x : Nat} {b : Vec} (g : Wd 8 sx (xG R.task (eOf R)) r ((R.pDeal (vw s) i).q.getD · 0))
    (d9 : xG R.task (eOf R) + 8 * r ≤ top R.task (eOf R)) (d10 : 6 * (R.pDeal (vw s) i).p.length + 3 * r ≤ mx R.task) (h1 : top R.task (eOf R) ≤ x)
    (h2 : x ≤ top R.task (eOf R) + 40000) (hb : b.toList = List.replicate 64 0 ∧ Bnd b 256) (sb : b.size = 64) :
    j_packw.Does O [x + 64, xF R.task (eOf R), (R.pDeal (vw s) i).p.length, Fields.P] [splice sx x b] fun _ out => Low R s i N cq uq uz (out 0) ∧
      Wd 8 (out 0) (xG R.task (eOf R)) r ((R.pDeal (vw s) i).q.getD · 0) ∧ Has (out 0) x (List.replicate 64 0) ∧ Has (out 0) (x + 64) (encP (R.pDeal (vw s) i).p) := by
  obtain ⟨-, -, -, -, l5, l6, l7, -⟩ := lay_first C.D
  have big := C.big
  have small := C.small
  have sz := h.low.size
  have d := h.le
  have lP := lenZ_P (R.pDeal (vw s) i).p.length
  have lP' : lenP (R.pDeal (vw s) i).p.length ≤ 6 * (R.pDeal (vw s) i).p.length := by unfold lenP; omega
  have b9 := but_splice (o := x) h.low.bnd hb.2 (by omega)
  have t9 : Has (splice sx x b) x (List.replicate 64 0) := hb.1 ▸ Has.splice (a := sx) (o := x) (b := b) (by omega)
  rw [sb] at b9
  have s9 := b9.size
  refine (packw_spec O Md.P (d := x + 64) (wd_but h.f b9 fun x a b => by simp only [Ico]; omega) b9.bnd (by omega) (by omega) (by omega)).mono fun _ out ⟨t10, k10, n10⟩ => ?_
  have b10 := but_keeps k10 n10
  rw [tab_getD, encZ_P] at t10
  refine ⟨(h.low.keep C b9 fun x a => by simp only [Ico] at a; omega).keep C b10 fun x a => by simp only [Ico] at a; omega,
    wd_but (wd_but g b9 fun x a b => by simp only [Ico]; omega) b10 fun x a b => by simp only [Ico]; omega, has_but t9 b10 ?_, t10⟩
  rw [List.length_replicate]; exact fun x a b => by simp only [Ico]; omega
theorem stage10 {cq uq uz} (L : Low R s i N cq uq uz sx) {x : Nat}
    (g : Wd 8 sx (xG R.task (eOf R)) (R.pDeal (vw s) i).q.length ((R.pDeal (vw s) i).q.getD · 0))
    (d9 : xG R.task (eOf R) + 8 * (R.pDeal (vw s) i).q.length ≤ top R.task (eOf R))
    (d10 : 6 * (R.pDeal (vw s) i).p.length + 3 * (R.pDeal (vw s) i).q.length ≤ mx R.task) (h1 : top R.task (eOf R) ≤ x)
    (h2 : x ≤ top R.task (eOf R) + 40000) (t9 : Has sx x (List.replicate 64 0)) (t10 : Has sx (x + 64) (encP (R.pDeal (vw s) i).p)) :
    j_packw.Does O [x + 64 + lenP (R.pDeal (vw s) i).p.length, xG R.task (eOf R), (R.pDeal (vw s) i).q.length, Fields.q] [sx] fun _ out =>
      Low R s i N cq uq uz (out 0) ∧ Has (out 0) x (plain (({ give := R.pDeal (vw s) i } : Msg), []) []) ∧
      (plain (({ give := R.pDeal (vw s) i } : Msg), []) []).length = 64 + lenP (R.pDeal (vw s) i).p.length + 3 * (R.pDeal (vw s) i).q.length ∧
      (plain (({ give := R.pDeal (vw s) i } : Msg), []) []).length ≤ mx R.task + 4096 := by
  obtain ⟨-, -, -, -, l5, l6, l7, l8, -⟩ := lay_first C.D
  have big := C.big
  have small := C.small
  have sz := L.size
  have lQ := lenZ_Q (R.pDeal (vw s) i).q.length
  have lP' : lenP (R.pDeal (vw s) i).p.length ≤ 6 * (R.pDeal (vw s) i).p.length := by unfold lenP; omega
  have n1 : (encP (R.pDeal (vw s) i).p).length = lenP (R.pDeal (vw s) i).p.length := by rw [← encZ_P, length_encZ, lenZ_P]
  have n2 : (encQ (R.pDeal (vw s) i).q).length = 3 * (R.pDeal (vw s) i).q.length := by rw [← encZ_Q, length_encZ, lQ]
  refine (packw_spec O Md.q (d := x + 64 + lenP (R.pDeal (vw s) i).p.length) g L.bnd (by omega) (by omega) (by omega)).mono
    fun _ out ⟨t11, k11, n11⟩ => ?_
  have b11 := but_keeps k11 n11
  rw [tab_getD, encZ_Q] at t11
  rw [plain_give, List.length_append, List.length_append, List.length_replicate, n1, n2]
  refine ⟨L.keep C b11 fun x a => by simp only [Ico] at a; omega,
    Has.append.2 ⟨has_but t9 b11 ?_, Has.append.2 ⟨has_but t10 b11 ?_, ?_⟩⟩, by omega, by omega⟩
  · rw [List.length_replicate]; exact fun x a b => by simp only [Ico]; omega
  · rw [n1, List.length_replicate]; exact fun x a b => by simp only [Ico]; omega
  · rw [n1, List.length_replicate]; exact t11
/-- The sums and products that round 2 forms stay in range. -/
theorem Cx.fit : rd z 24 ≤ rd z 25 ∧ rd z 26 ≤ rd z 27 ∧ rd z 49 + 8 * (rd z 2 * rd z 14) < 2 ^ 41 ∧ rd z 2 * rd z 15 < 2 ^ 41 ∧ 0 < rd z 7 ∧
    rd z 14 + rd z 15 < 2 ^ 41 ∧ 1 ≤ rd z 2 ∧ rd z 16 * (rd z 2 - 1) = nD R.task * (R.task.κ - 1) ∧ rd z 9 * rd z 16 < 2 ^ 41 ∧ rd z 51 < 2 ^ 41 ∧
    top R.task (eOf R) < 2 ^ 40 ∧ mx R.task < 2 ^ 40 ∧ xG R.task (eOf R) < 2 ^ 40 ∧
    Index.cdiv R.task.n0 R.task.wd * (R.places.length - R.task.fb - 1) + Index.cdiv R.task.n1 R.task.wd * (R.task.w - R.task.f - 1) < 2 ^ 40 := by
  obtain ⟨-, -, -, -, l5, l6, l7, l8, l9, l10, l11, -⟩ := lay_first C.D
  rw [(task_eq C.hp C.hR).1] at l8
  have k := C.le
  have k2 := R.task.c_pos
  have big := C.big
  have small := C.small
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [C.D.get, C.D.places]) <;> omega
end Threshold.JPf.Pk

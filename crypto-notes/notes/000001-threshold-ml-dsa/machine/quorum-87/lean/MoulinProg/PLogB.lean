import MoulinProg.PLogA
/-! The packed batch: the first relations of rounds 5 and 6. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
attribute [local irreducible] fX fY fL
variable (O : Oracle)

section
variable {T : Task} {eb me : Nat} {L : Packed.Layout FP EP Place T} {av : Nat → FP} {s0 z : Vec} (hz : Dims T eb me z) (hr : Room T eb s0)
  (ha : W8 s0 eb (nS T + 12) av)
include hz hr ha
theorem aux5 (hL : Logged T eb L av (xb T 5) (lb T 5) s0)
    (F : ∀ u r x, u < 480 → r < T.c → x = xb T 5 + 10 * (T.c * u + r) → (∀ k, k < 9 →
      fX T L av (x + k) = (wI (18 + if nsg u = 4 then k else 9 + k) : FP) * 4⁻¹ * av (isrc T (srcU T.c u r + T.c * if k < nsg u then k else 0)) ∧
      fY T L av (x + k) = av (iρb T (srcU T.c u r + T.c * if k < nsg u then k else 0))) ∧ fX T L av (x + 9) = res T av (T.c * u + r) ∧
      fY T L av (x + 9) = res T av (T.b + (T.c * u + r)) ∧ fL T L av (lb T 5 + (T.c * u + r)) = 0) :
    j_plog5.Does O [] [s0, z] fun _ out => But (Ico (xX T eb) (xM T eb)) s0 (out 0) ∧ Logged T eb L av (xb T 5 + 10 * T.b) (lb T 5 + T.b) (out 0) := by
  have sz := hz.size
  obtain ⟨-, -, -, -, -, -, -, g7, -, -, g10, -⟩ := hz.get
  obtain ⟨-, -, -, -, -, g40, -, -, -, -, -, -, g47, g48, -⟩ := hz.places
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := hz.log
  have x5 : xb T 5 = 14 * T.b + 356 * T.G ∧ lb T 5 = 3 * T.b + 356 * T.G := ⟨rfl, rfl⟩
  have G0 := LG.start hr ha (by omega) (by omega) hL
  vc_start
  vc_call (pxb_spec O hz (n := 5) (by omega))
  vc_call (plb_spec O hz (n := 5) (by omega))
  have e1 := h_j_pxb.1
  have e2 := h_j_plb.1
  vc_for LG T eb L av s0 (· < xb + 10 * (T.c * u)) (· < xb + 10 * (T.c * u)) (· < lb + T.c * u) sx
  · exact G0.mono (fun _ => by omega) (fun _ => by omega) fun _ => by omega
  · vc_for LG T eb L av s0 (· < xb + 10 * (T.c * u + r)) (· < xb + 10 * (T.c * u + r)) (· < lb + (T.c * u + r)) sx
    · exact inv
    · have hr' : r < T.c := by omega
      have pl := (lane_at hi_u hr').1
      vc_step 1
      rw [g7] at hp
      obtain ⟨f1, f2, f3, f4⟩ := F u r (xb + 10 * p) hi_u hr' (by omega)
      vc_call pnine_spec O hz inv _ u r 18 (by omega) hi_u hr' (by omega) f1
      vc_call (pres_spec O hz h_j_pnine.rm h_j_pnine.av)
      vc_call (putX O h_j_pnine _ _ _ ?_ ?_ (by rw [f2, ← hp]; exact h_j_pres))
      vc_call (pres_spec O hz h_j_pput.rm h_j_pput.av)
      vc_call (putY O h_j_pput _ _ _ ?_ ?_ (by rw [f3, ← hp, ← g10]; exact h_j_pres))
      vc_call (putL O h_j_pput _ _ _ ?_ ?_ (by rw [e2, hp, f4]; rfl))
      vc
      exact h_j_pput.mono (fun _ => by omega) (fun _ => by omega) fun _ => by omega
      all_goals omega
    · vc
      rw [g7] at inv
      rw [Nat.mul_add T.c, Nat.mul_one]
      exact inv
  · vc
    exact ⟨inv.but, inv.done (by omega) (by omega) (fun _ _ => by omega) fun _ _ => by omega⟩
  all_goals omega
omit hz hr ha in
theorem ev_mxA (p : Nat) : evA av (Packed.Layout.mxA T p) = av (T.mx p) + av (base T + 2 * T.R + 3 * T.b + 356 * T.G + p) := by
  simp only [evA, Packed.Aff.fn, Packed.Layout.mxA, lsum_cons, lsum_nil, iretM, Index.Task.zr, Nat.add_assoc]; grind
omit hz hr ha in
theorem w8_cut {s : Vec} {o N k n u : Nat} {f : Nat → FP} (h : W8 s o N f) (hk : k + n ≤ N) (hu : u = o + 8 * k) :
    Wd 8 (slice s u (8 * n)) 0 n fun i => f (k + i) := by
  have t := Wd.slice (u := u) (l := 8 * n) (Wd.sub (w8_iff.1 h) hk) (by omega) (by omega) (by have := h.1; omega)
  rwa [show o + 8 * k - u = 0 by omega] at t
end

/-- The places of one part: m = 7 + part polynomials of nonce v, from number 7 part on. -/
theorem mix_at (T : Task) {part v j : Nat} (hp : part ≤ 1) (hj : j < T.c * (7 + part)) :
    Packed.Real.part T (15 * T.c * v + T.c * (7 * part) + j) = (if part = 0 then Lighter.row87p.p1 else Lighter.row87p.p2) ∧
    T.nu (15 * T.c * v + T.c * (7 * part) + j) = 224 + 32 * part ∧
    T.uOf (15 * T.c * v + T.c * (7 * part) + j) = (T.c * (7 + part) * v + j) / T.c ∧
    ∀ y, T.mate (15 * T.c * v + T.c * (7 * part) + j) y = 15 * T.c * ((T.c * y + (T.c * (7 + part) * v + j) % T.c) / (T.c * (7 + part))) +
      T.c * (7 * part) + (T.c * y + (T.c * (7 + part) * v + j) % T.c) % (T.c * (7 + part)) := by
  have cp := T.c_pos
  have hr := Nat.mod_lt j cp
  have q : j / T.c < 7 + part := Index.div_lt_of_lt_mul' hj
  have e := Nat.div_add_mod j T.c
  generalize j / T.c = x at q e
  generalize j % T.c = r at hr e
  subst e
  rw [show 15 * T.c * v + T.c * (7 * part) + (T.c * x + r) = T.c * (15 * v + 7 * part + x) + r by grind,
    show T.c * (7 + part) * v + (T.c * x + r) = T.c * ((7 + part) * v + x) + r by grind, Index.divmod_div _ hr, Index.divmod_mod _ hr]
  have f := first_at (T := T) (u := 15 * v + 7 * part + x) hr
  have k : ∀ y, (T.c * y + r) / (T.c * (7 + part)) = y / (7 + part) ∧ (T.c * y + r) % (T.c * (7 + part)) = T.c * (y % (7 + part)) + r := fun y => by
    have l : T.c * (y % (7 + part)) + r < T.c * (7 + part) := Index.divmod_lt hr (Nat.mod_lt _ (by omega))
    have := Nat.div_add_mod y (7 + part)
    rw [show T.c * y + r = T.c * (7 + part) * (y / (7 + part)) + (T.c * (y % (7 + part)) + r) by rw [Nat.mul_assoc, ← Nat.add_assoc, ← Nat.mul_add, this]]
    exact ⟨Index.divmod_div _ l, Index.divmod_mod _ l⟩
  unfold Packed.Real.part Index.Task.nu Index.Task.uOf Index.Task.mate
  simp only [f, Index.divmod_div _ hr, Index.divmod_mod _ hr, k]
  obtain rfl | rfl : part = 0 ∨ part = 1 := by omega
  · have c : (15 * v + 7 * 0 + x) % 15 < 7 := by omega
    refine ⟨(if_pos c).trans (if_pos rfl).symm, (if_pos c).trans rfl, by rw [if_pos c]; omega, fun y => ?_⟩
    rw [if_pos c, show 7 + 0 = 7 from rfl]; generalize y / 7 = a; generalize y % 7 = b; grind
  · have c : ¬ (15 * v + 7 * 1 + x) % 15 < 7 := by omega
    refine ⟨(if_neg c).trans (if_neg (by omega)).symm, (if_neg c).trans rfl, by rw [if_neg c]; omega, fun y => ?_⟩
    rw [if_neg c, show 7 + 1 = 8 from rfl]; generalize y / 8 = a; generalize y % 8 = b; grind

section
variable {T : Task} {eb me : Nat} {L : Packed.Layout FP EP Place T} {av : Nat → FP} {s0 z : Vec} (hz : Dims T eb me z)
include hz
theorem pmixu_spec {s1 : Vec} {SX SY SL : Nat → Prop} {xb part : Nat} {mf : Nat → FP} (h : LG T eb L av s0 SX SY SL s1) (hp : part ≤ 1)
    (hx : xb + T.b ≤ Pk.xb T 12) (M : W8 s0 (xM T eb) T.b mf)
    (F : ∀ p, p < T.b → fY T L av (xb + p) = lsum (List.range (T.nu p)) fun y =>
      (((Packed.Real.part T p).mix (256 * T.uOf p) (256 * y) : Int) : FP) * mf (T.mate p y)) :
    j_pmixu.Does O [xb, part] [s1, z] fun _ out => LG T eb L av s0 SX (fun t => SY t ∨ ∃ v, v < 32 ∧
      xb + 15 * T.c * v + T.c * (7 * part) ≤ t ∧ t < xb + 15 * T.c * v + T.c * (7 * part) + T.c * (7 + part)) SL (out 0) := by
  have sz := hz.size
  have g7 : rd z 7 = T.c := hz.get.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, g41, -, -, -, -, -, -, g48, -⟩ := hz.places
  obtain ⟨c1, c2, c3, c4, -, -, -, -, -, -, c11, -⟩ := hz.log
  have ly := log_lay T eb
  have tp := h.rm.top
  have sm := h.rm.small
  have M1 : W8 s1 (xM T eb) T.b mf := wd_but M h.but fun y h1 _ c => by have := c.2; omega
  have bx := h.but.bnd
  have dd : T.c * (7 + part) = 7 * T.c + T.c * part ∧ T.c * (7 * part) = 7 * (T.c * part) ∧ T.c * part ≤ T.c := by
    refine ⟨by grind, by grind, ?_⟩
    obtain rfl | rfl : part = 0 ∨ part = 1 := by omega
    all_goals omega
  vc_start
  vc_step 2
  rw [g7] at hd ho
  have nv : ∀ v, v < 32 → 15 * T.c * v + 15 * T.c ≤ T.b ∧ d * v + d ≤ 32 * d := fun v hv => by
    have a1 := Nat.mul_le_mul_left (15 * T.c) (show v + 1 ≤ 32 from hv)
    have a2 := Nat.mul_le_mul_left d (show v + 1 ≤ 32 from hv)
    rw [Nat.mul_add, Nat.mul_one] at a1 a2; omega
  vc_for ∀ k, k < d * v → rd a k = (mf (15 * T.c * (k / d) + o + k % d)).val
  · exact nofun
  · have q := nv v hi_v
    rw [← g7] at q
    vc_call (ld_spec O Md.P (n := d) ?_ (w8_cut M1 (k := 15 * rd z 7 * v + o) (by omega) (by omega)) ?_ ?_)
    · vc
      intro k hk
      have sa := h_j_ld.size
      rw [Nat.mul_add, Nat.mul_one] at hk
      by_cases c : k < d * v
      · rw [rd_splice_out (by omega)]; exact inv k c
      · obtain ⟨j, rfl⟩ : ∃ j, k = d * v + j := ⟨k - d * v, by omega⟩
        have jd : j < d := by omega
        rw [rd_splice_in (by omega) (by omega) (by omega), Nat.add_sub_cancel_left, h_j_ld.get jd, Index.divmod_div _ jd, Index.divmod_mod _ jd, g7]
    all_goals first | omega | exact bx.slice | exact size_slice (by omega)
  · have e32 : 32 * d = T.c * (224 + 32 * part) := by rw [hd]; grind
    have ia : IsV (slice a 0 (32 * d)) (rd z 7 * (224 + 32 * part)) fun k => mf (15 * T.c * (k / d) + o + k % d) :=
      ⟨by rw [size_slice (by omega), g7, e32], fun k hk => by rw [rd_slice_lt (by rw [g7] at hk; omega), Nat.zero_add]; exact inv k (by rw [g7] at hk; omega)⟩
    vc_call (mixu_spec O (n := 224 + 32 * part) (by omega) ia (by rw [size_zeros, g7, e32]) (by omega))
    have iy := h_j_mixu.1
    vc_for LG T eb L av s0 SX (fun t => SY t ∨ ∃ u, u < v ∧ xb + 15 * T.c * u + o ≤ t ∧ t < xb + 15 * T.c * u + o + d) SL sx
    · exact h.mono (fun _ => id) (fun _ c => c.elim id fun ⟨_, c, _⟩ => by omega) fun _ => id
    · have q := nv v hi_v
      have q7 : 15 * rd z 7 * v = 15 * T.c * v := by rw [g7]
      have b1 := inv.but.bnd
      have t1 := inv.but.size
      have t2 := h.but.size
      have iv : IsV (slice y' (d * v) d) d fun j => fY T L av (xb + 15 * T.c * v + o + j) := by
        refine ⟨size_slice (by omega), fun j hj => ?_⟩
        have m := mix_at T (v := v) hp (hd ▸ hj)
        show _ = (fY T L av (xb + 15 * T.c * v + o + j)).val
        rw [rd_slice_lt hj, iy.get (by rw [g7]; omega), Nat.add_assoc xb, Nat.add_assoc xb, F _ (by omega), ho, m.1, m.2.1, m.2.2.1, g7, hd]
        exact congrArg _ (lsum_congr fun u _ => by rw [m.2.2.2])
      vc_call (st_spec O Md.P iv (size_slice (by omega)) (by omega))
      vc
      rw [g7]
      refine (inv.putY (u := xb + 15 * T.c * v + o) (n := d) (by omega) (sx' := splice sx (rd z 48 + 8 * (xb + 15 * T.c * v + o)) sx')
        (by have t := but_splice (o := rd z 48 + 8 * (xb + 15 * T.c * v + o)) b1 h_j_st.2.1 (by omega); rw [h_j_st.1] at t; rw [← g48]; exact t)
        (by have t := Wd.splice h_j_st.2.2 (a := sx) (u := rd z 48 + 8 * (xb + 15 * T.c * v + o)) (by omega); rw [← g48]; exact t)).mono
        (fun _ => id) (fun t c => ?_) fun _ => id
      rcases c with c | ⟨u, hu, c⟩
      · exact .inl (.inl c)
      · by_cases k : u < v
        · exact .inl (.inr ⟨u, k, c⟩)
        · obtain rfl : u = v := by omega
          exact .inr c
    · vc
      rw [ho, hd] at inv
      exact inv
  all_goals omega
variable (hr : Room T eb s0) (ha : W8 s0 eb (nS T + 12) av)
include hr ha
theorem aux6 (hL : Logged T eb L av (xb T 6) (lb T 6) s0)
    (F : ∀ p, p < T.b → fX T L av (xb T 6 + p) = res T av (2 * T.b + p) ∧
      fY T L av (xb T 6 + p) = lsum (List.range (T.nu p)) (fun y => (((Packed.Real.part T p).mix (256 * T.uOf p) (256 * y) : Int) : FP) *
        evA av (Packed.Layout.mxA T (T.mate p y))) ∧ fL T L av (lb T 6 + p) = 0) :
    j_plog6.Does O [] [s0, z] fun _ out => But (Ico (xX T eb) (xX' T eb)) s0 (out 0) ∧
      Logged T eb L av (xb T 6 + T.b) (lb T 6 + T.b) (out 0) ∧ W8 (out 0) (xM T eb) T.b fun p => evA av (Packed.Layout.mxA T p) := by
  have sz := hz.size
  obtain ⟨-, -, -, -, -, -, -, g7, g8, -, g10, g11, -, -, -, -, -, -, -, -, -, -, g24, -⟩ := hz.get
  obtain ⟨g35, -, -, -, -, g40, g41, -, -, -, -, -, g47, g48, -⟩ := hz.places
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := hz.log
  have x6 : xb T 6 = 24 * T.b + 515 * T.G ∧ lb T 6 = 4 * T.b + 515 * T.G := ⟨rfl, rfl⟩
  have ly := log_lay T eb
  have tp := hr.top
  have sm := hr.small
  vc_start
  vc_call (pxb_spec O hz (n := 6) (by omega))
  vc_call (plb_spec O hz (n := 6) (by omega))
  have e1 := h_j_pxb.1
  have e2 := h_j_plb.1
  vc_for But (Ico (xX T eb) (xX' T eb)) s0 sx ∧ LG T eb L av sx (· < xb + p) (· < xb) (· < lb + p) sx ∧
    W8 sx (xM T eb) p fun p => evA av (Packed.Layout.mxA T p)
  · exact ⟨but_refl hr.bnd, (LG.start hr ha (by omega) (by omega) hL).mono (fun _ => by omega) (fun _ => by omega) fun _ => by omega, by omega, nofun⟩
  · obtain ⟨B, G, M⟩ := inv
    obtain ⟨f1, -, f3⟩ := F p (by omega)
    have s := B.size
    vc_call (pmx_spec O hz)
    have m := h_j_pmx.2
    vc_call (getA O G)
    vc_call (getA O G)
    vc_call (addP O _ _ _ _ h_j_pw_0 h_j_pw)
    vc_call (put_spec O B.bnd (by omega) (evA av (Packed.Layout.mxA T p)) _ _ _ ?_ (by rw [h_j_add, ev_mxA, h_j_pmx.1, g24, g11, g10, g8]))
    rw [g41] at h_j_pput
    have P1 := h_j_pput
    have G1 := G.out (o := xM T eb + 8 * p) (by omega) P1.1
    vc_call (pres_spec O hz G1.rm G1.av)
    vc_call (putX O G1 _ _ _ ?_ ?_ (by rw [e1, f1, ← g10]; exact h_j_pres))
    vc_call (putL O h_j_pput _ _ _ ?_ ?_ (by rw [e2, f3]; rfl))
    vc
    exact ⟨but_trans (but_trans (q'' := Ico (xX T eb) (xX' T eb)) B P1.1 fun x c => by simp only [Ico] at *; omega) h_j_pput.but
        fun x c => by simp only [Ico] at *; omega,
      h_j_pput.base.mono (fun _ => by omega) (fun _ => id) fun _ => by omega,
      wd_but (wd_push (w8_iff.1 M) P1.1 (by omega) (P1.2.2 0 (by omega))) h_j_pput.but fun x h1 _ c => by have := c.2; omega⟩
    all_goals omega
  · rw [g10] at inv
    obtain ⟨B, G, M⟩ := inv
    vc_call (pmixu_spec O hz G (by omega) (by omega) M fun p hp => by rw [e1]; exact (F p hp).2.1)
    vc_call (pmixu_spec O hz h_j_pmixu (by omega) (by omega) M fun p hp => by rw [e1]; exact (F p hp).2.1)
    vc
    refine ⟨but_trans B h_j_pmixu.but fun x c => by simp only [Ico] at *; omega,
      h_j_pmixu.done (by omega) (by omega) (fun t ht => ⟨by omega, ?_⟩) fun _ _ => by omega, wd_but M h_j_pmixu.but fun x h1 _ c => by have := c.2; omega⟩
    by_cases k : t < xb
    · exact .inl (.inl k)
    · have d1 := Nat.div_add_mod (t - xb) (15 * T.c)
      have d2 := Nat.mod_lt (t - xb) (show 0 < 15 * T.c by omega)
      have d3 : (t - xb) / (15 * T.c) < 32 := Index.div_lt_of_lt_mul' (by omega)
      by_cases k2 : (t - xb) % (15 * T.c) < 7 * T.c
      · exact .inl (.inr ⟨_, d3, by omega, by omega⟩)
      · exact .inr ⟨_, d3, by omega, by omega⟩
  all_goals omega
end

variable {R : Par} (hp : R.pk) (hR : R.Ok) {e me : Nat} {z sx : Vec} (hz : Dims R.task e me z) (hr : Room R.task e sx) {cs : List Common}
  {a : Nat → FP} (ha : W8 sx e (nS R.task + 12) a)
include hp hR hz hr ha

theorem plog5_spec (hL : Logged R.task e (R.lay cs) a (xb R.task 5) (lb R.task 5) sx) : j_plog5.Does O [] [sx, z] fun _ out =>
    But (Ico (xX R.task e) (xM R.task e)) sx (out 0) ∧
    Logged R.task e (R.lay cs) a (xb R.task 5 + 10 * R.task.b) (lb R.task 5 + R.task.b) (out 0) := by
  refine aux5 O hz hr ha hL fun u r x hu h hx => ?_
  have q := round5 hp hR cs a (lane_at hu h).1 hx
  exact ⟨fun k hk => Prod.mk.inj (q.1 k _ (wsg_at h hk).2), q.2⟩
theorem plog6_spec (hL : Logged R.task e (R.lay cs) a (xb R.task 6) (lb R.task 6) sx) : j_plog6.Does O [] [sx, z] fun _ out =>
    But (Ico (xX R.task e) (xX' R.task e)) sx (out 0) ∧ Logged R.task e (R.lay cs) a (xb R.task 6 + R.task.b) (lb R.task 6 + R.task.b) (out 0) ∧
    W8 (out 0) (xM R.task e) R.task.b fun p => evA a (Packed.Layout.mxA R.task p) :=
  aux6 O hz hr ha hL fun _ h => round6 hp hR cs a h
end Threshold.JPf.Pk

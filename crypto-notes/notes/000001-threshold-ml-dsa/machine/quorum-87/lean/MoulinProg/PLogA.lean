import MoulinProg.PLogA1
import MoulinProg.PLogA2
/-! The packed batch: the relations of round 4. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
attribute [local irreducible] fX fY fL
variable (O : Oracle)

/-- Three runs of places, from 0, u and v on. -/
def S3 (u v a b c y : Nat) : Prop := y < a ∨ (u ≤ y ∧ y < u + b) ∨ (v ≤ y ∧ y < v + c)
theorem aux4 {T : Task} {eb me : Nat} {L : Packed.Layout FP EP Place T} {av : Nat → FP} {s0 z : Vec} (hz : Dims T eb me z) (hr : Room T eb s0)
    (ha : W8 s0 eb (nS T + 12) av)
    (F1 : ∀ u r k, u < 480 → r < T.c → k < 9 →
      fX T L av (9 * (T.c * u + r) + k) = (wI (0 + if nsg u = 4 then k else 9 + k) : FP) * 4⁻¹ * av (isrc T (srcU T.c u r + T.c * if k < nsg u then k else 0)) ∧
      fY T L av (9 * (T.c * u + r) + k) = av (iρb T (srcU T.c u r + T.c * if k < nsg u then k else 0)))
    (F2 : ∀ u r k, u < 480 → r < T.c → k < 4 →
      fX T L av (9 * T.b + 4 * (T.c * u + r) + k) = (wI 36 : FP) * 4⁻¹ * av (isrc T (srcU T.c u r + T.c * (nsg u + k))) ∧
      fY T L av (9 * T.b + 4 * (T.c * u + r) + k) = av (iρb T (srcU T.c u r + T.c * (nsg u + k))))
    (F3 : ∀ u r, u < 480 → r < T.c →
      fX T L av (13 * T.b + (T.c * u + r)) = (wI 36 : FP) * 4⁻¹ * av (isrc T (srcU T.c u r + T.c * (nsg u + 4))) ∧
      fY T L av (13 * T.b + (T.c * u + r)) = av (iρb T (srcU T.c u r + T.c * (nsg u + 4))))
    (F4 : ∀ j, j < 3 * T.b → fL T L av j = 0 - av (T.wd * T.nmx + T.R + j))
    (F5 : ∀ n, n < 356 * T.G → fX T L av (14 * T.b + n) = (wI 37 : FP) * 4⁻¹ * av (isrc T (5600 * T.c + n)) ∧
      fY T L av (14 * T.b + n) = av (iρb T (5600 * T.c + n)) ∧ fL T L av (3 * T.b + n) = 2⁻¹ - av (T.wd * T.nmx + T.R + 3 * T.b + n)) :
    j_plog4.Does O [] [s0, z] fun _ out => But (Ico (xX T eb) (xM T eb)) s0 (out 0) ∧ Logged T eb L av (xb T 5) (lb T 5) (out 0) := by
  have sz := hz.size
  have bz := hz.bnd
  obtain ⟨-, -, -, -, -, -, -, g7, g8, g9, g10, g11, -, -, g14, -⟩ := hz.get
  obtain ⟨g35, -, -, -, -, g40, -⟩ := hz.places
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := hz.log
  have p : rd z 9 * rd z 14 = T.wd * T.nmx := by rw [g9, g14]
  have G0 : LG T eb L av s0 (· < 0) (· < 0) (· < 0) s0 := ⟨hr, ha, but_refl hr.bnd, nofun, nofun, nofun⟩
  clear g9 g14
  vc_start
  vc_step 2
  rw [g10] at hb
  rw [p, g11] at hmb
  subst hb
  vc_for LG T eb L av s0 (S3 (9 * T.b) (13 * T.b) (9 * (T.c * u)) (4 * (T.c * u)) (T.c * u))
    (S3 (9 * T.b) (13 * T.b) (9 * (T.c * u)) (4 * (T.c * u)) (T.c * u)) (· < 0) sx
  · exact G0.mono (fun _ => by unfold S3; omega) (fun _ => by unfold S3; omega) fun _ => id
  · vc_step 1
    have e1 : n = nsg u := hn
    have n9 : n ≤ 9 := by rw [e1, nsg]; split <;> omega
    vc_for LG T eb L av s0 (S3 (9 * T.b) (13 * T.b) (9 * (T.c * u + r)) (4 * (T.c * u + r)) (T.c * u + r))
      (S3 (9 * T.b) (13 * T.b) (9 * (T.c * u + r)) (4 * (T.c * u + r)) (T.c * u + r)) (· < 0) sx
    · exact inv
    · have hr' : r < T.c := by omega
      have pl := (lane_at hi_u hr').1
      vc_step 1
      rw [g7] at hp
      vc_call psrc_spec O hz hi_u hr'
      vc_call pnine_spec O hz inv _ u r 0 (by omega) hi_u hr' (by omega) (by rw [hp]; exact fun k hk => F1 u r k hi_u hr' hk)
      vc_for LG T eb L av s0 (S3 (9 * T.b) (13 * T.b) (9 * p + 9) (4 * p + e) p) (S3 (9 * T.b) (13 * T.b) (9 * p + 9) (4 * p + e) p) (· < 0) sx
      · exact h_j_pnine.mono (fun _ => by unfold S3; omega) (fun _ => by unfold S3; omega) fun _ => id
      · have f := F2 u r e hi_u hr' hi_e
        have l := srcU_lt (c := T.c) (e := nsg u + e) hi_u hr' (by omega)
        rw [← e1, ← h_j_psrc, ← hp] at f
        rw [← e1, ← h_j_psrc] at l
        rw [← g7] at f l
        vc_call (psg_spec O hz inv _ _ _ (by omega) (by omega) (by omega) f.1 f.2)
        vc
        exact h_j_psg.mono (fun _ => by unfold S3; omega) (fun _ => by unfold S3; omega) fun _ => id
      · have f := F3 u r hi_u hr'
        have l := srcU_lt (c := T.c) (e := nsg u + 4) hi_u hr' (by omega)
        rw [← e1, ← h_j_psrc, ← hp] at f
        rw [← e1, ← h_j_psrc] at l
        rw [← g7] at f l
        vc_call (psg_spec O hz inv _ _ _ (by omega) (by omega) (by omega) f.1 f.2)
        vc
        exact h_j_psg.mono (fun _ => by unfold S3; omega) (fun _ => by unfold S3; omega) fun _ => id
    · vc
      rw [g7] at inv
      rw [Nat.mul_add, Nat.mul_one]
      exact inv
  · vc_for LG T eb L av s0 (· < 14 * T.b) (· < 14 * T.b) (· < j) sx
    · exact inv.mono (fun _ => by unfold S3; omega) (fun _ => by unfold S3; omega) fun _ => id
    · vc_call (getA O inv _ _ (by omega) (by omega))
      vc_call (subP O 0 (av (T.wd * T.nmx + T.R + j)) _ _ halves.2.symm (by rw [h_j_pw, hmb]))
      vc_call (putL O inv _ _ _ (by omega) (by omega) (by rw [F4 j hi_j]; exact h_j_sub))
      vc
      exact h_j_pput.mono (fun _ => id) (fun _ => id) fun _ => by omega
    · vc_for LG T eb L av s0 (· < 14 * T.b + n_2) (· < 14 * T.b + n_2) (· < 3 * T.b + n_2) sx
      · exact inv
      · have f := F5 n_2 (by omega)
        vc_call (psg_spec O hz inv _ _ _ (by omega) (by omega) (by omega) (by rw [g7]; exact f.1) (by rw [g7]; exact f.2.1))
        vc_call (getA O h_j_psg _ _ (by omega) (by omega))
        vc_call (subP O 2⁻¹ (av (T.wd * T.nmx + T.R + 3 * T.b + n_2)) _ _ halves.1.symm (by rw [h_j_pw, hmb]))
        vc_call (putL O h_j_psg _ _ _ (by omega) (by omega) (by rw [f.2.2]; exact h_j_sub))
        vc
        exact h_j_pput.mono (fun _ => by omega) (fun _ => by omega) fun _ => by omega
      · vc
        have : xb T 5 = 14 * T.b + 356 * T.G ∧ lb T 5 = 3 * T.b + 356 * T.G := ⟨rfl, rfl⟩
        exact ⟨inv.but, inv.done (by omega) (by omega) (fun _ _ => by omega) fun _ _ => by omega⟩
  all_goals omega

variable {R : Par} (hp : R.pk) (hR : R.Ok) {e me : Nat} {z sx : Vec} (hz : Dims R.task e me z) (hr : Room R.task e sx) {cs : List Common}
  {a : Nat → FP} (ha : W8 sx e (nS R.task + 12) a)
include hp hR hz hr ha

theorem plog4_spec (h0 : ∀ x, base R.task + rb R.task 4 ≤ x → x < nS R.task → a x = 0) : j_plog4.Does O [] [sx, z] fun _ out =>
    But (Ico (xX R.task e) (xM R.task e)) sx (out 0) ∧ Logged R.task e (R.lay cs) a (xb R.task 5) (lb R.task 5) (out 0) := by
  refine aux4 O hz hr ha (fun u r k hu h hk => ?_) (fun u r k hu h hk => ?_) (fun u r hu h => ?_) (fun j => lin4a hp hR cs a h0) fun n hn => ?_
  · have b := (lane_at hu h).1
    have q := prod4 hp hR cs a b (t := 0) (by omega) (wsg_at h hk).1
    rw [Nat.mul_zero, Nat.zero_add, ((pre_vals hp hR).1 _ (Nat.le_of_lt b)).1] at q
    exact Prod.mk.inj q
  · have b := (lane_at hu h).1
    have q := prod4 hp hR cs a b (t := 1) (k := k) (x := (1, srcU R.task.c u r + R.task.c * (nsg u + k))) (by omega) (by
      simp only [Packed.Real.sms, show ¬ (1 = 0) by omega, if_false, if_true, List.getElem?_map, List.getElem?_range hk, Option.map_some,
        nrun_at h, src_at h, Nat.add_sub_cancel])
    rw [Nat.mul_one, ((pre_vals hp hR).1 _ (Nat.le_of_lt b)).2] at q
    rw [wI_one.1]
    exact Prod.mk.inj q
  · have b := (lane_at hu h).1
    have q := prod4 hp hR cs a b (t := 2) (k := 0) (x := (1, srcU R.task.c u r + R.task.c * (nsg u + 4))) (by omega) (by
      simp only [Packed.Real.sms, show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega, if_false, nrun_at h, src_at h]; rfl)
    rw [Nat.mul_comm _ 2, (pre_vals hp hR).2.1, Nat.add_zero] at q
    rw [wI_one.1]
    exact Prod.mk.inj q
  · have q := bits4 hp hR cs a h0 hn
    rw [wI_one.2]
    exact ⟨(Prod.mk.inj q.1).1, (Prod.mk.inj q.1).2, q.2⟩
end Threshold.JPf.Pk

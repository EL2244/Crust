import MoulinProg.KStepGD
/-! Key generation: the tests and outputs of every holder, and the choice of the round. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

variable {R : Par} {i : Place} {hd px a d z g : Vec} {s : Val → FP} {u : Val → Fq} {cs : List Common} {r : Nat}
/-- The tests on the opened values. -/
def TestG (f : Nat → FP) (r : Nat) : Prop :=
  (r = 2 → (∀ e, e < 6500 → f (22628 + e) = 0 ∨ f (22628 + e) = 1 ∨ f (22628 + e) = 2) ∧ 3840 ≤ ((List.range 6500).filter fun e => f (22628 + e) = 0).length) ∧
  (r = 8 → (∀ e, e < 92 → f (38099 + e) = 0 ∨ f (38099 + e) = 1) ∧ 73 ≤ ((List.range 92).filter fun e => f (38099 + e) = 1).length)
/-- What every holder keeps. -/
structure HeldG (b : Nat) (R : Par) (s : Val → FP) (u : Val → Fq) (cs : List Common) (r : Nat) (px a : Vec) : Prop where
  pick : 9 ≤ r → r ≤ b → ∀ n, n < 73 → rd px (292896 + n) = pickK (R.zp cs) n
  key : 4 ≤ r → W8 a 8192 5504 (R.outK cs s u).p
  out : 15 ≤ r → OutAt R (R.outK cs s u) a
theorem HeldG.only {b rs} {a' : Vec} (hg : R.kind = .keygen) (h : HeldG b R s u cs r px a) (w : Only a a' rs) (e : ∀ x ∈ rs, 68728 ≤ x.1) :
    HeldG b R s u cs r px a' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hp, hq, -⟩ := placesG hg
  exact ⟨h.pick, fun k => w.w8 (h.key k) fun x hx => by have := e x hx; omega, fun k => by
    have g := h.out k
    rw [OutAt, if_neg (by rw [hg]; exact nofun)] at g ⊢
    exact ⟨w.w8 g.1 fun x hx => by have := e x hx; omega, Only.w w (w4_iff.1 g.2) fun x hx => by have := e x hx; omega⟩⟩
theorem HeldG.gam {b} (hg : R.kind = .keygen) (ok : R.Ok) (h : HeldG b R s u cs r px a) (h4 : 4 ≤ r) : W8 a 38912 128 (gamV s (R.zp cs)) :=
  ((h.key h4).part 3840 128 _ (by decide) (by decide)).cong fun n hn => by
    rw [outK_eq cs s hg ok, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
variable (hg : R.kind = .keygen) (hh : HdrK R i hd px a) (hd' : IsD R d)
include hg hh hd'
theorem keyHold_spec (h2 : 2 ≤ r) (h14 : r ≤ 14) (sg : g.size = 3840) (bg : Bnd g 92) (hz : OpenedG z (R.zp cs) (rel0 R r) (R.lens.getD (r - 1) 0))
    (hb : W8 a 575144 4277 fun n => s (.inr n)) (hq : W4 a 609488 3958 fun n => u (.inr n)) (hH : HeldG 13 R s u cs r px a) :
    j_keyHold.Does O [r] [px, a, g, z, d] fun v out => v ≤ 1 ∧ (v = 1 ↔ TestG (R.zp cs) r) ∧ Only px (out 0) [(292896, 292969)] ∧
      Only a (out 1) [(8192, 68728)] ∧ (out 2).size = 3840 ∧ (r = 2 → v = 1 → Is (out 2) 3840 (pairK (R.zp cs))) ∧
      (v = 1 → HeldG 14 R s u cs (r + 1) (out 0) (out 1)) := by
  obtain ⟨sd, d1, d3, d4, d5, d6, d11⟩ := dG hg hd'
  obtain ⟨hw, s1, s2, ba, p1, p2, bp⟩ := sizeG hg hh
  obtain ⟨-, hB, -, hX, hY, hZ, hN, -⟩ := placesG hg
  have ok := hh.ok
  obtain ⟨-, -, -, n1, n2, -⟩ := numG hg ok
  have sz := hz.1
  rw [n1 r (by omega), n2 _ (by omega)] at hz
  have op := Only.refl bp [(292896, 292969)]
  have oa := Only.refl ba [(8192, 68728)]
  vc_start
  vc_step
  rcases (show r = 2 ∨ r = 3 ∨ r = 8 ∨ r = 14 ∨ (r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 8 ∧ r ≠ 14) by omega) with rfl | rfl | rfl | rfl | hr
  · vc_split
    rotate_left
    · omega
    vc_call keyPick_spec O (w := 0) (hz.isP (m := 6500) (by decide)) sg (fun k => Nat.lt_trans (bg k) (by decide)) (by decide +kernel) (by decide) (by decide)
    iterate 3 (vc_split; (· omega); vc_step)
    vc
    obtain ⟨e1, g1, -, k1⟩ := h_j_keyPick
    exact ⟨e1 ▸ @bit_le _ (_), e1 ▸ (@bit_eq_one _ (_)).trans ⟨fun h => ⟨fun _ => ⟨fun e he => (kkVal2 _).1 (h.1 e he), h.2⟩, nofun⟩,
      fun h => ⟨fun e he => (kkVal2 _).2 ((h.1 rfl).1 e he), (h.1 rfl).2⟩⟩, op, oa, g1,
      fun _ h => ⟨g1, k1 h⟩, fun _ => ⟨nofun, nofun, nofun⟩⟩
  · vc_split
    · omega
    vc_step
    vc_split
    rotate_left
    · omega
    vc_call keyOut_spec O hg hh hd' (hz.isP (m := 4165) (by decide)) (by rw [hB]; exact hb)
    iterate 2 (vc_split; (· omega); vc_step)
    vc
    obtain ⟨o1, k1⟩ := h_j_keyOut
    refine ⟨Nat.le_refl _, ⟨fun _ => ⟨nofun, nofun⟩, fun _ => rfl⟩, op, oa.step o1 (by decide), sg, nofun,
      fun _ => ⟨nofun, fun _ => k1.cong fun n hn => ?_, nofun⟩⟩
    rw [outK_eq cs s hg ok, if_pos hn]
  · iterate 2 (vc_split; (· omega); vc_step)
    vc_split
    rotate_left
    · omega
    vc_call keyPick_spec O (m := 73) (w := 1) (hz.isP (m := 92) (by decide)) (size_slice (by omega)) bg.slice (by decide +kernel) (by decide) (by decide)
    obtain ⟨e1, g1, b1, k1⟩ := h_j_keyPick
    have rg : ∀ n, n < 73 → rd (splice g 0 g') n = rd g' n := fun n hn => by
      have := rd_splice_add (a := g) (o := 0) (b := g') (j := n) (by omega) (by omega)
      rwa [Nat.zero_add] at this
    vc_step
    vc_for Only px₀ px [(292896, 292969)] ∧ ∀ t, t < n → rd px (292896 + t) = rd g' t
    · exact ⟨op, nofun⟩
    · obtain ⟨i4, i5⟩ := inv
      have q1 := rg n hi_n
      have q2 := b1 n
      have s4 := i4.1
      vc
      refine ⟨⟨by rw [size_wr]; exact i4.1, i4.2.1.wr (by omega), fun u hu => ?_⟩, fun t ht => ?_⟩
      · have := hu _ (List.mem_singleton.2 rfl)
        rw [rd_wr_ne (by simp only at this; omega)]; exact i4.2.2 u hu
      · by_cases c : t = n
        · subst c; rw [rd_wr_same (by omega)]
        · rw [rd_wr_ne (by omega)]; exact i5 t (by omega)
    vc_split
    · omega
    vc
    exact ⟨e1 ▸ @bit_le _ (_), e1 ▸ (@bit_eq_one _ (_)).trans ⟨fun h => ⟨nofun, fun _ => ⟨fun e he => (kkVal _).2.1 (h.1 e he), h.2⟩⟩,
      fun h => ⟨fun e he => (kkVal _).2.2 ((h.2 rfl).1 e he), (h.2 rfl).2⟩⟩, inv.1, oa, size_splice.trans sg, nofun,
      fun h => ⟨fun _ _ n hn => (inv.2 n hn).trans (k1 h n hn), fun _ => hH.key (by decide), nofun⟩⟩
  · iterate 3 (vc_split; (· omega); vc_step)
    vc_split
    rotate_left
    · omega
    vc_call plus_spec O ba s2 (hz.isP (m := 2) (by decide)) (hb.part 4263 2 _ (by decide) (by omega)) (by omega) (by omega)
    obtain ⟨o1, v1⟩ := h_j_plus
    have e1 := o1.1
    vc_call kmove_spec O o1.2.1 (by omega) (by omega) (by omega) (by omega)
    obtain ⟨o2, m2⟩ := h_j_kmove
    have e2 := o2.1
    have v2 := ((o1.w8 hb (by decide)).part 86 12 _ (by decide) (by omega)).moved m2 (by decide) (by omega)
    vc_call kmove_spec O o2.2.1 (by omega) (by omega) (by omega) (by omega)
    obtain ⟨o3, m3⟩ := h_j_kmove
    have e3 := o3.1
    have O2 := (oa.step o1 (by decide)).step o2 (by decide)
    have v3 := ((O2.w8 hb (by decide)).part 0 86 _ (by decide) (by omega)).moved m3 (by decide) (by omega)
    vc_call kmove_spec O o3.2.1 (by omega) (by omega) (by omega) (by omega)
    obtain ⟨o4, m4⟩ := h_j_kmove
    have e4 := o4.1
    have O3 := O2.step o3 (by decide)
    have q3 := Wd.sub (k := 0) (m := 3926) (Only.w O3 (w4_iff.1 hq) (by decide)) (by decide)
    simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero] at q3
    have v4 := (w4_iff.2 q3).moved m4 (by decide) (by omega)
    vc
    have k0 := (((Only.refl ba [(52224, 68728)]).step o1 (by decide)).step o2 (by decide)).step o3 (by decide) |>.step o4 (by decide)
    have k1 := k0.w8 (hH.key (by decide)) (by decide)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hp, hq, -⟩ := placesG hg
    refine ⟨Nat.le_refl _, ⟨fun _ => ⟨nofun, nofun⟩, fun _ => rfl⟩, op, O3.step o4 (by decide), sg, nofun, fun _ => ⟨nofun, fun _ => k1, fun _ => ?_⟩⟩
    rw [OutAt, if_neg (by rw [hg]; exact nofun), hp, hq]
    refine ⟨((k1.glue (m := 2) ((o4.w8 (o3.w8 (o2.w8 v1 (by decide)) (by decide)) (by decide)).cong fun n hn => ?_) (by decide)).glue (m := 12)
      ((o4.w8 (o3.w8 v2 (by decide)) (by decide)).cong fun n hn => ?_) (by decide)).glue (m := 86) ((o4.w8 v3 (by decide)).cong fun n hn => ?_) (by decide),
      Wd.congr (w4_iff.1 v4) fun n hn => (if_pos hn).symm⟩
    · rw [outK_eq cs s hg ok, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), outK, Nat.add_sub_cancel_left, ← Nat.add_assoc]
    · rw [outK_eq cs s hg ok, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    · rw [outK_eq cs s hg ok, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        Nat.add_sub_cancel_left, Nat.zero_add]
  · iterate 4 (vc_split; (· omega); vc_step)
    vc
    exact ⟨Nat.le_refl _, ⟨fun _ => ⟨by omega, by omega⟩, fun _ => rfl⟩, op, oa, sg, by omega, fun _ =>
      ⟨fun _ _ => hH.pick (by omega) (by omega), fun _ => hH.key (by omega), by omega⟩⟩
theorem keyForm_spec (h2 : 2 ≤ r) (h13 : r ≤ 13) (hk : KeepG R cs s (pEnd R r) (rel0 R (r + 1)) a) (hr : RestG s (R.zp cs) r a)
    (hz : OpenedG z (R.zp cs) (rel0 R r) (R.lens.getD (r - 1) 0)) (sg : g.size = 3840) (hG : r = 2 → Is g 3840 (pairK (R.zp cs)))
    (hH : HeldG 14 R s u cs (r + 1) px a) :
    j_keyForm.Does O [r] [a, z, g, px, d] fun _ out => FormedG R cs s (r + 1) (pEnd R (r + 1)) (rel0 R (r + 1)) (rel0 R (r + 1 + 1))
      (maskK R (r + 1)).1 (maskK R (r + 1)).2.2 a (out 0) := by
  obtain ⟨-, -, -, n1, n2, n3, -⟩ := numG hg hh.ok
  have sz := hz.1
  rw [pEnd, n1 _ (by omega)] at hk
  rw [n1 r (by omega), n2 _ (by omega)] at hz
  rw [pEnd, n1 (r + 1) (by omega), n1 (r + 1 + 1) (by omega), n3 (r + 1) (by omega) (by omega)]
  rcases (show r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact form2 O hg hh hd' hk hr sz (hG rfl)
  · exact form3 O hg hh hd' hk hr sz sg (hH.gam hg hh.ok (by decide))
  · exact form6 O hg hh hd' (t := 1) (k := 1862) (T := 37455) (p := 17677) (L := 368) (by decide) hk hr sz sg
  · exact form6 O hg hh hd' (t := 2) (k := 2598) (T := 37823) (p := 18045) (L := 184) (by decide) hk hr sz sg
  · exact form6 O hg hh hd' (t := 3) (k := 2966) (T := 38007) (p := 18229) (L := 92) (by decide) hk hr sz sg
  · exact form7 O hg hh hd' sz sg hk hr
  · exact form8 O hg hh hd' sz sg hk hr (hH.gam hg hh.ok (by decide)) (hH.pick (by decide) (by decide))
  · exact form9 O hg hh hd' sz sg hk hr hz (hH.pick (by decide) (by decide))
  · exact form12 O hg hh hd' sz sg (t := 0) (k := 0) (T := 40600) (p := 20657) (L := 1168) (by decide) hk hr
  · exact form12 O hg hh hd' sz sg (t := 1) (k := 2336) (T := 41768) (p := 21825) (L := 584) (by decide) hk hr
  · exact form12 O hg hh hd' sz sg (t := 2) (k := 3504) (T := 42352) (p := 22409) (L := 292) (by decide) hk hr
  · exact form13 O hg hh hd' sz sg hk hr
end Threshold.JPf

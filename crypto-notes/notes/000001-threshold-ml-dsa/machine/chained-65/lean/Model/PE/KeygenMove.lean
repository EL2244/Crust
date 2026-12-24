import Model.PE.KeygenBits
import Model.PE.OutK
set_option linter.unusedSectionVars false
namespace E2E.PE
open Lean.Grind MM MM.Pg Fields Classical
open LK (bitOf srcOf trOf keyI newBits Vals FitsK Spare)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] keygen keygenShape Sig.sumTo

section Defs
variable (R : Par) (t : RunSt) (c0 : List Common)
noncomputable def sOf (ω : Om) : Pl → FP := fun p => secP R ω t (keygenPlace p)
noncomputable def bOf (ω : Om) : Nat → Bool := bitOf (R.zp c0) (sOf R t ω)
def wOf (ω : Om) : Nat → Int := Par.wide (R.viewAt ω t R.i0)
noncomputable def freeK (ω : Om) : ΦK :=
  (fun j => trOf (R.zp c0) (bOf R t c0 ω) j, fun n => secP R ω t (.inr (49 + n)),
   fun n k => ω.2.2 (R.i0, 0, ⟨n.val % 2816, by omega⟩, ⟨k.val + 10 * (n.val / 2816), by omega⟩))
noncomputable def bitsK (x : Om × ΦK) : Nat → Bool := newBits (R.zp c0) (bOf R t c0 x.1) (ofFin x.2.1 0)
noncomputable def srcK (x : Om × ΦK) : Pl → FP := srcOf (R.zp c0) (bitsK R t c0 x)
noncomputable def newS (x : Om × ΦK) : Pl → FP :=
  if h : ∃ s, (∀ n, s (.src n) = srcK R t c0 x (.src n) ∧ s (.inp n) = srcK R t c0 x (.inp n)) ∧
    AllTrue s ((keygen realC).log (R.zp c0)) (R.zp c0) 0 then choose h else fun _ => 0
noncomputable def auxP (x : Om × ΦK) : Val → FP
  | .inl n => secP R x.1 t (.inl n)
  | .inr n => if n < 49 then secP R x.1 t (.inr n) + (((drawK x.2).w (2816 + n) - wOf R t x.1 (2816 + n) : Int) : FP)
      else if n < 61 then ((drawK x.2).sd (n - 49) : FP) else secP R x.1 t (.inr n)
noncomputable def auxQ (x : Om × ΦK) : Val → Fq
  | .inl n => secQ R x.1 t (.inl n)
  | .inr n => secQ R x.1 t (.inr n) + (((drawK x.2).w n - wOf R t x.1 n : Int) : Fq)
variable {R t c0} (C : CoreSpec R t c0)
noncomputable def aNew (x : Om × ΦK) : Val → FP := C.fillP (secP R x.1 t) (liftV R c0 (newS R t c0 x) (auxP R t x))
noncomputable def bNew (x : Om × ΦK) : Val → Fq := C.fillQ (secQ R x.1 t) (auxQ R t x)
end Defs

theorem ofFin_lt {α : Type} {n : Nat} (v : Fin n → α) (z : α) {i : Nat} (h : i < n) : ofFin v z i = v ⟨i, h⟩ := dif_pos h
theorem wideOf_congr {G G' : Nat → Int} (h : ∀ k, k < 10 → G k = G' k) : wideOf G = wideOf G' := by
  unfold wideOf Sig.chainVal
  rw [Sig.sumTo_congr (n := 9) fun i hi => by rw [h i (by omega)], h 9 (by omega)]
theorem wide_eq (C : Id → Bool) (ω : Om) (i : Id) (J : Join) (φ : ΦK) {n : Nat} (hn : n < 2865)
    (h : ∀ k : Fin 10, ω.2.2 (i, 0, ⟨n % 2816, by omega⟩, ⟨k.val + 10 * (n / 2816), by omega⟩) = φ.2.2 ⟨n, hn⟩ k) :
    Par.wide (view C ω i J) n = (drawK φ).w n := by
  show _ = dite _ _ _
  rw [dif_pos hn]
  refine wideOf_congr fun k hk => ?_
  show Sig.gauss gaussM (dite _ _ _) = _
  rw [dif_pos ⟨by omega, by omega, by omega⟩, ofFin_lt _ _ hk, ← h ⟨k, hk⟩]; rfl
theorem drawK_s (φ : ΦK) : (drawK φ).s = keyI (ofFin φ.1 0) := rfl
theorem drawK_sd (φ : ΦK) (n : Fin 12) : (drawK φ).sd n = (φ.2.1 n).val := congrArg Fin.val (ofFin_lt _ _ n.2)
theorem Sec.ext' {a b : Sec} (e : ∀ n, a.p n = b.p n) (e' : ∀ n, a.q n = b.q n) : a = b := by
  obtain ⟨_, _⟩ := a; obtain ⟨_, _⟩ := b
  congr <;> funext n <;> first | exact e n | exact e' n
theorem newK_p {zp : Nat → FP} {o : KeyOut FP} {a : Val → FP} (V : Vals zp (fun x => a (keygenPlace x)) o) (O : Sec) (w : Nat → Int)
    (d : KeyDraw) (hs : d.s = keyI (trOf zp (bitOf zp fun x => a (keygenPlace x))))
    (hd : ∀ n, n < 12 → ((d.sd n : Nat) : FP) = a (.inr (49 + n)))
    (hp : ∀ n, n < 49 → O.p (4494 + n) = a (.inr n) + ((w (2816 + n) - d.w (2816 + n) : Int) : FP)) (n : Nat) :
    (newK O w d).p n = outKp o keygenPlace a n := by
  obtain ⟨ds, dsd, dw⟩ := d
  simp only at hs hd hp
  subst hs
  unfold newK outKp
  dsimp only
  by_cases c1 : n < 2816
  · rw [if_pos c1, if_pos c1]; exact (V.key n c1).symm
  rw [if_neg c1, if_neg c1]
  by_cases c2 : n < 2944
  · rw [if_pos c2, if_pos c2]; exact (V.gam _ (by omega)).symm
  rw [if_neg c2, if_neg c2]
  by_cases c3 : n < 4480
  · rw [if_pos c3, if_pos c3]
  rw [if_neg c3, if_neg c3]
  by_cases c4 : n < 4482
  · rw [if_pos c4, if_pos c4, ← testSum_eq]; exact (V.bit _ (by omega)).symm
  rw [if_neg c4, if_neg c4]
  by_cases c6 : n < 4494
  · rw [if_pos c6, if_pos c6]; exact hd _ (by omega)
  rw [if_neg c6, if_neg c6]
  by_cases c7 : n < 4543
  · have a := hp (n - 4494) (by omega)
    rw [show 4494 + (n - 4494) = n by omega] at a
    rw [if_pos c7, if_pos c7, a, Ring.intCast_sub, Ring.intCast_sub]; grind
  · rw [if_neg c7, if_neg c7]

section
variable {R : Par} {t : RunSt} {c0 : List Common} (hk : R.kind = .keygen) (st : Struct R t c0) (C : CoreSpec R t c0)
theorem wOf_free (ω : Om) {n : Nat} (hn : n < 2865) : wOf R t ω n = (drawK (freeK R t c0 ω)).w n :=
  wide_eq _ _ _ _ _ hn fun _ => rfl
include hk
theorem good_true {ω : Om} (g : Good R ω t c0) : AllTrue (sOf R t ω) ((keygen realC).log (R.zp c0)) (R.zp c0) 0 := by
  have := g.rel
  unfold TrueOn at this
  rwa [rounds_kg, plc_kg] at this
theorem low_cases {v : Val} (hv : LowP R v) : (∃ p, Used R p ∧ keygenPlace p = v) ∨ ∃ n, n < 61 ∧ v = .inr n := by
  have z := sizes_kg (R := R)
  rw [used_kg]
  cases v with
  | inl n => exact .inl (keygen_placed.2.1 n (by have : n < R.nsm := hv; omega))
  | inr n =>
    by_cases c : n < 61
    · exact .inr ⟨n, c, rfl⟩
    · exact .inl (keygen_placed.2.2.1 n (by omega) (by have : n < R.nP := hv; omega))
include st
theorem good_vals {ω : Om} (g : Good R ω t c0) : Vals (R.zp c0) (sOf R t ω) ((keygen realC).out (R.zp c0)) :=
  LK.vals (good_true hk g) (kt_of_struct hk st)
theorem fits_x {x : Om × ΦK} (g : Good R x.1 t c0) :
    FitsK (R.zp c0) (bitsK R t c0 x) :=
  LK.fits_new (kt_of_struct hk st) (good_vals hk st g).fits _
theorem newS_spec {x : Om × ΦK} (g : Good R x.1 t c0) :
    (∀ n, newS R t c0 x (.src n) = srcK R t c0 x (.src n) ∧ newS R t c0 x (.inp n) = srcK R t c0 x (.inp n)) ∧
    AllTrue (newS R t c0 x) ((keygen realC).log (R.zp c0)) (R.zp c0) 0 := by
  have e : ∃ s, (∀ n, s (.src n) = srcK R t c0 x (.src n) ∧ s (.inp n) = srcK R t c0 x (.inp n)) ∧
      AllTrue s ((keygen realC).log (R.zp c0)) (R.zp c0) 0 :=
    LK.exists_true (kt_of_struct hk st) (fits_x hk st g)
  unfold newS; rw [dif_pos e]; exact choose_spec e
theorem target_x {x : Om × ΦK} (g : Good R x.1 t c0) : Target R c0 (secP R x.1 t) (secQ R x.1 t) (aNew C x) (bNew C x) :=
  C.fill_target _ _ _ _ g.rel ((C.trueOn_congr _ _ fun p hp => C.liftV_plc _ _ p hp).2 (by
    rw [rounds_kg]; exact (newS_spec hk st g).2))
omit st
theorem aNew_used (x : Om × ΦK) {p : Pl} (hp : Used R p) : aNew C x (keygenPlace p) = newS R t c0 x p := by
  rw [← plc_kg c0]; exact (C.fillP_low _ _ _ (C.used_low p hp)).trans (C.liftV_plc _ _ p hp)
theorem aNew_aux (x : Om × ΦK) {n : Nat} (hn : n < 61) : aNew C x (.inr n) = auxP R t x (.inr n) := by
  have z := sizes_kg (R := R)
  refine (C.fillP_low _ _ (.inr n) (show n < R.nP by omega)).trans (dif_neg fun ⟨p, hp, e⟩ => ?_)
  rw [used_kg] at hp; rw [plc_kg] at e
  have := keygen_placed.2.2.2 p n hp e
  omega
theorem bNew_aux (x : Om × ΦK) {n : Nat} (hn : n < 2865) : bNew C x (.inr n) = auxQ R t x (.inr n) :=
  C.fillQ_low _ _ (.inr n) (show n < R.nq by have := sizes_kg (R := R); omega)
theorem outOn_kg (s : Val → FP) (u : Val → Fq) : outOn R c0 s u = R.outK c0 s u := by unfold outOn; rw [hk]
theorem outOn_blind (s : Val → FP) (u : Val → Fq) : (∀ n, n < 49 → (outOn R c0 s u).p (4494 + n) = s (.inr n)) ∧
    ∀ n, n < 2865 → (outOn R c0 s u).q n = u (.inr n) := by
  rw [outOn_kg hk]
  refine ⟨fun n hn => ?_, fun n hn => if_pos hn⟩
  rw [outK_p, outKp, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    Nat.add_sub_cancel_left]
include st
omit hk st in
theorem keyI_free (ω : Om) : keyI (ofFin (freeK R t c0 ω).1 0) = keyI (trOf (R.zp c0) (bOf R t c0 ω)) :=
  LK.keyI_congr fun j hj => by rw [ofFin_lt _ _ hj]; rfl
theorem newK_free {ω : Om} (g : Good R ω t c0) (O : Sec) (w : Nat → Int)
    (hp : ∀ n, n < 49 → O.p (4494 + n) = secP R ω t (.inr n) + ((w (2816 + n) - wOf R t ω (2816 + n) : Int) : FP))
    (hq : ∀ n, n < 2865 → O.q n = secQ R ω t (.inr n) + ((w n - wOf R t ω n : Int) : Fq)) :
    newK O w (drawK (freeK R t c0 ω)) = outOn R c0 (secP R ω t) (secQ R ω t) := by
  have B := (outOn_blind (c0 := c0) hk (secP R ω t) (secQ R ω t)).2
  refine Sec.ext' (fun n => ?_) fun n => ?_
  · rw [outOn_kg hk, outK_p, plc_kg]
    refine newK_p (good_vals hk st g) O w _ ((drawK_s _).trans (keyI_free ω)) (fun n hn => ?_)
      (fun n hn => by rw [hp n hn, wOf_free (c0 := c0) _ (show 2816 + n < 2865 by omega)]) n
    rw [drawK_sd _ ⟨n, hn⟩]; exact LK.natCast_val (secP R ω t (.inr (49 + n)))
  · by_cases c : n < 2865
    · rw [B n c]
      refine (if_pos c).trans ?_
      rw [hq n c, ← wOf_free _ c, Ring.intCast_sub, Ring.intCast_sub]; grind
    · rw [outOn_kg hk]; exact (if_neg c).trans (if_neg c).symm
theorem phi_eq {x y : Om × ΦK} (gx : Good R x.1 t c0) (gy : Good R y.1 t c0) (e : aNew C x = aNew C y) :
    x.2.1 = y.2.1 ∧ x.2.2.1 = y.2.2.1 ∧ ∀ n, n < 18728 → Spare (R.zp c0) n → bOf R t c0 x.1 n = bOf R t c0 y.1 n := by
  have u : ∀ p, Used R p → newS R t c0 x p = newS R t c0 y p := fun p hp => by
    rw [← aNew_used hk C x hp, ← aNew_used hk C y hp, e]
  rw [used_kg] at u
  have kt := kt_of_struct hk st
  have bits : ∀ n, n < 18728 → bitsK R t c0 x n = bitsK R t c0 y n := fun n hn => LK.srcOf_inj kt hn
    (((newS_spec hk st gx).1 n).1.symm.trans ((u (.src n) hn).trans ((newS_spec hk st gy).1 n).1))
  refine ⟨funext fun j => ?_, funext fun n => ?_, fun n h1 h2 => ?_⟩
  · have := (LK.trOf_new kt (bOf R t c0 x.1) (ofFin x.2.1 0) j.2).symm.trans
      ((congrFun (LK.trOf_congr bits) j).trans (LK.trOf_new kt (bOf R t c0 y.1) (ofFin y.2.1 0) j.2))
    rwa [ofFin_lt _ _ j.2, ofFin_lt _ _ j.2] at this
  · have a := (aNew_aux hk C x (n := 49 + n) (by omega)).symm.trans ((congrFun e _).trans (aNew_aux hk C y (by omega)))
    simp only [auxP, show ¬ 49 + n.val < 49 by omega, show 49 + n.val < 61 by omega, if_true, if_false,
      Nat.add_sub_cancel_left, drawK_sd] at a
    exact Fin.ext (LK.natCast_inj (Fin.isLt _) (Fin.isLt _) a)
  · exact (LK.newBits_spare _ _ h2).symm.trans ((bits n h1).trans (LK.newBits_spare _ _ h2))
theorem sec_eq {x y : Om × ΦK} (gx : Good R x.1 t c0) (gy : Good R y.1 t c0) (e : aNew C x = aNew C y) (e' : bNew C x = bNew C y)
    (hφ : x.2 = y.2) (hf : freeK R t c0 x.1 = freeK R t c0 y.1) : secP R x.1 t = secP R y.1 t ∧ secQ R x.1 t = secQ R y.1 t := by
  have Vx := good_vals hk st gx; have Vy := good_vals hk st gy
  have w : ∀ n, n < 2865 → wOf R t x.1 n = wOf R t y.1 n := fun n hn => by rw [wOf_free (c0 := c0) _ hn, wOf_free (c0 := c0) _ hn, hf]
  have tr : ∀ j, j < 5632 → trOf (R.zp c0) (bOf R t c0 x.1) j = trOf (R.zp c0) (bOf R t c0 y.1) j := fun j hj =>
    congrFun (congrArg (fun φ : ΦK => φ.1) hf) (⟨j, hj⟩ : Fin 5632)
  have bits := LK.fits_unique (kt_of_struct hk st) Vx.fits Vy.fits tr (phi_eq hk st C gx gy e).2.2
  have lg := (good_keygen realC).log (R.zp c0)
  have used := alltrue_unique lg.2.1 (good_true hk gx) (good_true hk gy) fun p hp => by
    cases p with
    | src n => rw [Vx.src n hp, Vy.src n hp]; simp only [srcOf, bits n hp]
    | inp j => exact absurd hp (Nat.not_lt_zero _)
    | msk k n => cases k <;> exact absurd hp (Nat.not_lt_zero _)
  rw [lg.1, keygen_counts.2.2.2, ← used_kg] at used
  refine C.target_unique _ _ _ _ gx gy (target_x hk st C gx) (e ▸ e' ▸ target_x hk st C gy) (fun v hv => ?_) fun v hv => ?_
  · rcases low_cases hk hv with ⟨p, hp, rfl⟩ | ⟨n, hn, rfl⟩
    · exact used p hp
    · by_cases c : n < 49
      · have a := (aNew_aux hk C x hn).symm.trans ((congrFun e _).trans (aNew_aux hk C y hn))
        simp only [auxP, c, if_true, hφ, w _ (show 2816 + n < 2865 by omega)] at a
        grind
      · have := congrFun (congrArg (fun φ : ΦK => φ.2.1) hf) (⟨n - 49, by omega⟩ : Fin 12)
        simp only [freeK, show 49 + (n - 49) = n by omega] at this
        exact this
  · cases v with
    | inl n => exact absurd hv id
    | inr n =>
      have hn : n < 2865 := by have := sizes_kg (R := R); have : n < R.nq := hv; omega
      have a := (bNew_aux hk C x hn).symm.trans ((congrFun e' _).trans (bNew_aux hk C y hn))
      simp only [auxQ, hφ, w _ hn] at a
      grind
end

end E2E.PE

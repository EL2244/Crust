import Model.AW.Share
import Model.PW.Alg
import Model.PB.Alg
import Model.PF.Prod
/-! The move at an adaptive corruption is valid. -/
namespace E2E.AW
open Lean.Grind MM Fields Classical Skel PF2 PW PB PB.Alg
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT tab
variable {N : Nat}

theorem cancel {F : Type} [Field F] {a b c : F} (h : a + c = b + c) : a = b := by grind
theorem pres_shift (y : Bool × Nat → Sec) (D : Bool × Nat → List Id) (i : Id) : Pres (unifT (Us N)) (shiftU y D i) := fun G =>
  PF.unifT_inj _ (fun a b e => funext fun x => funext fun r => by
    have := congrFun (congrFun e x) r
    exact Prod.ext (funext fun n => cancel (congrFun (congrArg Prod.fst this) n)) (funext fun n => cancel (congrFun (congrArg Prod.snd this) n))) G
section
variable {F : Type} [Field F] (pt : Id → F)
theorem sum_cut (D : List Id) (i : Id) (x : F) {n : Nat} (h : D.length < n) :
    MM.lsum (List.range n) (fun r => cutC pt D i r * x ^ r) = ell pt D x * (pt i)⁻¹ := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases c : D.length < n
    · rw [lsum_range_succ, ih c, cutC, if_neg (by omega)]; grind
    · rw [show n = D.length by omega, choose_spec (ell_isPoly pt D).exists_coeffs x, ← MM.lsum_mul_right]
      exact MM.lsum_congr fun r hr => by
        rw [cutC, if_pos (by have := List.mem_range.1 hr; omega), coef]; grind
theorem ar_ell {x p a b s y : F} (hp : p ≠ 0) : x * b * (s + y * (a * p⁻¹)) = x * b * s + (y * (a * b) - y * ((x - p) * (- p)⁻¹ * (a * b))) := by
  grind
theorem zero1_shift {f : Nat} {D C0 : List Id} {i : Id} (hi : pt i ≠ 0) (h : (D ++ C0).length < f) {c c' : Nat → F} {y : F}
    (e : ∀ r, r < f - C0.length → c' r = c r + y * cutC pt D i r) (x : F) :
    zero1 pt f C0 c' x = zero1 pt f C0 c x + (y * ell pt (D ++ C0) x - y * ell pt (i :: (D ++ C0)) x) := by
  rw [List.length_append] at h
  have a : MM.lsum (List.range (f - C0.length)) (fun r => c' r * x ^ r) =
      MM.lsum (List.range (f - C0.length)) (fun r => c r * x ^ r) + y * (ell pt D x * (pt i)⁻¹) := by
    rw [← sum_cut pt D i x (n := f - C0.length) (by omega), ← MM.lsum_mul_left, ← MM.lsum_add]
    exact MM.lsum_congr fun r hr => by rw [e r (List.mem_range.1 hr)]; grind
  unfold zero1
  rw [a]
  simp only [ell, lprod_cons, lprod_append]
  exact ar_ell hi
end
/-- y stands at places of m, inside the table. -/
def Inside (m : Msk) (y : Sec) : Prop := (∀ n, y.p n ≠ 0 → m.1 n = true ∧ n < 673664) ∧ ∀ n, y.q n ≠ 0 → m.2 n = true ∧ n < 122880
theorem ar_0 {F : Type} [Field F] {y : F} (a b c : F) (h : y = 0) : a + 0 = a + 0 + (y * b - y * c) := by grind
theorem ar_1 {F : Type} [Field F] {y : F} (b : F) (h : y = 0) : (0 : F) = 0 + y * b := by grind
theorem ar_2 {F : Type} [Field F] (a b c : F) : a + (b + c) = a + b + c := by grind
theorem vis_shift (F : Fam) (u : Us N) (y : Bool × Nat → Sec) (D : Bool × Nat → List Id) (i : Id) (x : Bool × Nat) (hx : x.2 < N)
    (hf : F.f ≤ 63) (h : (D x ++ F.C0).length < F.f) (hy : Inside F.msk (y x)) (j : Id) :
    F.vis (shiftU y D i u) x j = (F.vis u x j).add (drop (y x) (D x ++ F.C0) i j) := by
  refine sec_ext (fun n => ?_) fun n => ?_
  · simp only [Fam.vis, Sec.add, zeroAt, drop, Sec.sub, Sec.at]
    split
    · rw [zero1_shift ptP (c := fun r => (rawAt u x r).p n) (y := (y x).p n) (Al.pt_ne i) h fun r hr => by
        simp only [rawAt, dif_pos (And.intro hx (show r < 63 by omega)), ofFin, shiftU]
        split
        · rfl
        · next c => exact ar_1 _ (Classical.byContradiction fun z => c (hy.1 n z).2), ar_2]
    · next c => exact ar_0 _ _ _ (Classical.byContradiction fun z => c (hy.1 n z).1)
  · simp only [Fam.vis, Sec.add, zeroAt, drop, Sec.sub, Sec.at]
    split
    · rw [zero1_shift ptQ (c := fun r => (rawAt u x r).q n) (y := (y x).q n) (placePt_ne (by decide) i) h fun r hr => by
        simp only [rawAt, dif_pos (And.intro hx (show r < 63 by omega)), ofFin, shiftU]
        split
        · rfl
        · next c => exact ar_1 _ (Classical.byContradiction fun z => c (hy.2 n z).2), ar_2]
    · next c => exact ar_0 _ _ _ (Classical.byContradiction fun z => c (hy.2 n z).1)
theorem add_drop (o y : Sec) (C : List Id) (i j : Id) :
    o.add (drop y C i j) = lc o y (ell ptP C (ptP j) - ell ptP (i :: C) (ptP j)) (ell ptQ C (ptQ j) - ell ptQ (i :: C) (ptQ j)) :=
  sec_ext (fun n => by simp only [Sec.add, drop, Sec.sub, Sec.at, lc]; grind) fun n => by simp only [Sec.add, drop, Sec.sub, Sec.at, lc]; grind
theorem drop_old (o y : Sec) {C : List Id} (i : Id) {c : Id} (h : c ∈ C) : o.add (drop y C i c) = o := by
  rw [add_drop, ell_pt ptP h, ell_pt ptQ h, ell_pt ptP (List.mem_cons_of_mem _ h), ell_pt ptQ (List.mem_cons_of_mem _ h)]
  exact sec_ext (fun n => by simp only [lc]; grind) fun n => by simp only [lc]; grind
/-- The true share is the same before and after, and at the place of the party that is corrupted it is visible. -/
theorem rebase (v h g : Sec) (C : List Id) (i j : Id) :
    ((v.add (drop (h.sub g) C i j)).add (drop g C i j)).add (h.at (i :: C) j) = v.add (h.at C j) :=
  sec_ext (fun n => by simp only [Sec.add, drop, Sec.sub, Sec.at]; grind) fun n => by simp only [Sec.add, drop, Sec.sub, Sec.at]; grind
def Lin.Ok : Lin → Prop | .w x => x.flat | .bit L _ => ∀ x ∈ L, x.1 < 160 | .zed .. => True
theorem zip0 {F : Type} [Field F] (α : F) : ∀ {a b : List F}, a.length = b.length → (∀ t, b.getD t 0 = 0) → List.zipWith (fun x y => x + y * α) a b = a
  | [], [], _, _ => rfl
  | x :: a, y :: b, h, z => by
    have e : y = 0 := z 0
    rw [List.zipWith_cons_cons, zip0 α (Nat.succ.inj h) fun t => z (t + 1), e]; congr 1; grind
theorem ev_lc (E : Env) (o o' k k' : Sec) (α : FP) (β : Fq) (φ : Lin) (h : φ.Ok) :
    φ.ev E (lc o o' α β) (lc k k' α β) = vlc (φ.ev E o k) (φ.ev E o' k') α β := by
  cases φ with
  | w x => exact form_lc E o o' k k' α β x h
  | bit L j =>
    simp only [Lin.ev, vlc, List.zipWith_cons_cons, List.zipWith_nil_left]
    rw [List.map_congr_left fun x hx => bShare_lc' o (lc o o' α β) o' α (fun _ _ => rfl) x (h x hx)]
    unfold bOf; rw [getD_map_lc, getD_map_lc]; congr 2; grind
  | zed a c =>
    simp only [Lin.ev, vlc, List.zipWith_nil_left]
    rw [zShare_lc' o (lc o o' α β) o' k (lc k k' α β) k' β (fun _ => rfl) fun _ => rfl]
    refine vec_ext rfl ?_
    unfold zShare
    exact tab_zip 1792 fun m hm => by rw [tab_getD, tab_getD, if_pos hm, if_pos hm]
theorem ev_len (E : Env) (o k o' k' : Sec) (φ : Lin) (h : φ.Ok) :
    (φ.ev E o k).p.length = (φ.ev E o' k').p.length ∧ (φ.ev E o k).q.length = (φ.ev E o' k').q.length := by
  cases φ with
  | w x => have a := form_len E o k x (lin_ne h); have b := form_len E o' k' x (lin_ne h); exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩
  | bit L j => simp only [Lin.ev, List.length_cons, List.length_nil, and_self]
  | zed a c => simp only [Lin.ev, zShare, tab_len, and_self]
/-- A form with one value on (h, hk) and (g, gk) does not see a move by their difference. -/
theorem ev_kept (E : Env) (φ : Lin) (c : φ.Ok) {h g hk gk : Sec} (e : φ.ev E h hk = φ.ev E g gk) (o k : Sec) (α : FP) (β : Fq) :
    φ.ev E (lc o (h.sub g) α β) (lc k (hk.sub gk) α β) = φ.ev E o k := by
  have s : ∀ a b : Sec, a.sub b = lc a b (-1) (-1) := fun a b =>
    sec_ext (fun n => by simp only [Sec.sub, lc]; grind) fun n => by simp only [Sec.sub, lc]; grind
  have l := ev_len E o k (h.sub g) (hk.sub gk) φ c
  have z : φ.ev E (h.sub g) (hk.sub gk) = vlc (φ.ev E g gk) (φ.ev E g gk) (-1) (-1) := by rw [s, s, ev_lc _ _ _ _ _ _ _ _ c, e]
  rw [ev_lc _ _ _ _ _ _ _ _ c]
  unfold vlc
  rw [zip0 α l.1 fun t => by rw [z]; unfold vlc; rw [getD_zip _ 0 (by grind) rfl]; grind,
    zip0 β l.2 fun t => by rw [z]; unfold vlc; rw [getD_zip _ 0 (by grind) rfl]; grind]
theorem stored_lc (kd : Kind) (o y : Sec) (d : Vec) (α : FP) (β : Fq) {z : Sec} (hp : ∀ n, z.p n = if n < 3968 then y.p n else 0)
    (hq : ∀ n, z.q n = if n < 1792 then y.q n else 0) : (stored kd (lc o y α β) d).sec = lc (stored kd o d).sec z α β := by
  refine sec_ext (fun n => ?_) fun n => ?_ <;> unfold stored <;> split <;> simp only [Vec.sec, lc, tab_getD, hp, hq, conved] <;> split <;> grind

end E2E.AW

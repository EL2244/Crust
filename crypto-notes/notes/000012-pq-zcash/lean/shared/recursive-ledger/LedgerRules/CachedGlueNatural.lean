import LedgerRules.CachedHistory
import LedgerRules.CachedGlueRows
/-! The glue texts of hs, hv, up, val, bd are natural; on values, with their calls in D, they give the steps of the cached-history relations. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.CachedHistory
open CompiledCircuits List LedgerRules.RecursiveRows Safe
section
variable {W N B W' N' B' : Type} {f : Fn W N B W' N' B'} {A : Alg W N B} {A' : Alg W' N' B'} (h : Hom f A A') {P : Par} {E : Nat → W4} (v : Vars W N B)
include h
theorem cw_hom (k) : f.w (cw A E k) = cw A' E k := by simp only [cw, h.pk, h.cN]
theorem full_hom (g) : ∀ k i, f.w (fullA A g k i) = fullA A' (fun j => f.w (g j)) k i
  | 0, _ => rfl | k+1, i => by simp only [fullA, h.H, map_cons, map_nil, full_hom g k]
theorem pad_hom (t) : ∀ l, f.w (padA A E t l) = padA A' E (f.w t) l
  | 0 => rfl | l+1 => by simp only [padA, h.H, map_cons, map_nil, pad_hom t l, cw_hom h]
theorem cr_hom (o) : f.w (crA A v o) = crA A' (after f v) o := h.H _ [_, _, _]
theorem lf_hom (a) : ∀ n, lfA A' P (after f v) (f.w a) n = Prod.map (mapC f) f.w (lfA A P v a n)
  | 0 => rfl | n+1 => by simp only [lfA, lw, lf_hom a n, Prod.map, mapC, map_cons, Chk.map, h.climb, h.sel, ancOf_hom h, pth_hom]; rfl
theorem pws_hom : (pws A v).map f.w = pws A' (after f v) := by simp only [pws, map_flatMap, map_cons, map_nil, h.pk, h.bits]; rfl
theorem st_hom (k o s) : ∀ n, stA A' (after f v) (f.w k) o (Prod.map f.n f.w s) n = Prod.map f.n f.w (stA A v k o s n)
  | 0 => rfl | n+1 => by rw [stA, st_hom k o s n]; simp only [stA, Prod.map, h.sub, h.bits, h.sel, h.H, h.n, map_cons, map_nil]; rfl
theorem ln_hom (n) : ∀ i, lnA A' E (after f v) n i = Prod.map (Prod.map f.n f.w) (Prod.map f.n f.w) (lnA A E v n i)
  | 0 => by simp only [lnA, Prod.map_apply, ← st_hom h, cw_hom h]; rfl
  | i+1 => by rw [lnA, ln_hom n i]; simp only [lnA, Prod.map_apply, ← st_hom h, cw_hom h, h.sel, h.selN]; rfl
end
variable (P : Par) (E : Nat → W4)
theorem hs_nat (sv n) : (hsR P E sv n).Natural := fun {_ _ _ _ _ _ f _ _} h v => have l := lf_hom (P := P) h v (v.w 4) n
  ⟨by show _ :: (lfA _ P _ (f.w _) n).1 = mapC f _; simp only [hsR, hsA, mapC, map_cons, Chk.map, h.tt, ancOf_hom h, show (after f v).w 4 = f.w (v.w 4) from rfl, l]; rfl, rfl,
   by simp only [hsR, hsA, hsF, h.H, map_cons, map_nil, pad_hom h, full_hom h, ancOf_hom h, h.sel, h.z, h.n2, pws_hom h]; rfl⟩
theorem val_nat : (valR P).Natural := fun {_ _ _ _ _ _ f _ _} h v => have l := lf_hom (P := P) h v (v.w 5) 1
  ⟨by show _ = mapC f _; simp only [valR, poK, mapC, map_cons, map_nil, map_append, map_flatMap, Chk.map, h.tt, show (after f v).w 5 = f.w (v.w 5) from rfl, l, h.climb, h.H, h.n2, h.le, pth_hom]; rfl, rfl,
   by simp only [valR, h.H, map_cons, map_nil, cr_hom h, h.n, pws_hom h]; rfl⟩
theorem up_nat : (upR E).Natural := fun {_ _ _ _ _ _ f _ _} h v =>
  ⟨by show _ = mapC f _; simp only [upR, slK, slU, mapC, map_cons, map_nil, map_flatMap, Chk.map, h.tt, h.sel, h.climb, full_hom h, cw_hom h, pth_hom, h.Hb, h.n2, h.and, h.not, h.le]; rfl, rfl,
   by simp only [upR, slO, slU, h.H, map_cons, map_nil, h.sel, h.climb, full_hom h, cr_hom h, pth_hom, h.Hb, h.n2, h.or, h.selN, h.z]; rfl⟩
theorem bd_nat (n) : (bdR E n).Natural := fun {_ _ _ _ _ _ f _ _} h v =>
  ⟨by simp only [bdR, map_cons, map_map, Chk.map, h.tt]; exact congrArg _ (congrArg _ (map_congr_left fun i _ => by simp only [bdK, ln_hom h, Function.comp, h.climb, h.H, h.n2, map_cons, map_nil, pth_hom]; rfl)), rfl,
   by simp only [bdR, h.H, map_cons, map_nil, cr_hom h, pad_hom h, full_hom h]
      exact congrArg (fun g => [_root_.LedgerRules.ChainCircuits.Alg.H _ 1025 [_, _, padA _ E (fullA _ g 3 0) 5], _]) (funext fun i => by simp only [bdF, ln_hom h, h.sel, h.H, h.n2, h.z, map_cons, map_nil]; rfl)⟩
variable {W : Type} [DecidableEq W] (o : Ops W) (D : List (Call W)) (v : Vars W U Bool)
/-- the calls of a climb -/
def Ev : W → Path W Bool → Prop | _, [] => True | x, s :: p => st x s ∈ D ∧ Ev (hc o (st x s)) p
def prow (j : Nat) : Row W U Bool := ⟨[v.w (10 + 12 * j)], [v.n (10 + 12 * j)], [v.b (10 + 12 * j)], []⟩
/-- the lifts that are on, highest first -/
def lfL (a : W) : Nat → List (LWit W U Bool)
  | 0 => [] | n+1 => if v.b (130 + (P.lgE + 5) * n) then lw P v n (lfA (val o) P v a n).2 :: lfL a n else lfL a n
def stE (k : W) (p : Nat) (s : U × W) (n : Nat) : Prop := ∀ j < n, let w := (stA (val o) v k p s (j+1)).1; dg o (stA (val o) v k p s j).2 (finOf (val o) P true k w) w ∈ D
def lnE (n : Nat) : Nat → Prop
  | 0 => stE P o D v (v.w 20) 32 (v.n 20, cw (val o) E 9) n
  | i+1 => let y := lnA (val o) E v n i; let p := 20 + (n + 12) * (i+1); lnE n i ∧ stE P o D v (if v.b p then y.1.2 else v.w p) (p+12) (if v.b p then y.2.1 else v.n p, if v.b p then y.2.2 else cw (val o) E 9) n
def Inv (k0 : W) (t : U × W) (s : U × W) (m : Nat) : Prop := ∃ c ≤ m, s = (t.1 - .ofNat c, bch o P true k0 t.2 t.1 c) ∧
  ∀ i < c, dg o (bch o P true k0 t.2 t.1 i) (finOf (val o) P true t.2 (t.1 - .ofNat (i+1))) (t.1 - .ofNat (i+1)) ∈ D
variable {P E o D v} {d : Nat} {cv : Bool} (hP : P.Ok) (hE : ∀ k ≤ 8, cw (val o) E k = emp o k)
theorem Ev.up : ∀ {p x}, Ev o D x p → Up o D x p ((val o).climb 1026 x p)
  | [], _, _ => rfl | (b, s) :: p, x, e => ⟨e.1, by have := e.2.up; cases b <;> exact this⟩
theorem full_val (g) : ∀ k i, fullA (val o) g k i = full o g k i
  | 0, _ => rfl | k+1, i => by simp only [fullA, full, full_val g k]; rfl
theorem st_inv {k0 t p s m} (h : Inv P o D k0 t s m) : ∀ n, stE P o D v t.2 p s n → Inv P o D k0 t (stA (val o) v t.2 p s n) (m + n)
  | 0, _ => h
  | n+1, e => by
    obtain ⟨c, l, q, a⟩ := st_inv h n fun j z => e j (by omega)
    have e := e n (by omega)
    simp only [stA, q] at e ⊢
    cases b : v.b (p + n) <;> rw [b] at e
    · exact ⟨c, by omega, Prod.ext (UInt64.sub_zero _) rfl, a⟩
    · have u : (val o).sub (t.1 - .ofNat c) ((val o).bits [true]) = t.1 - .ofNat (c+1) := by show _ - _ - 1 = _; rw [UInt64.ofNat_add, UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.neg_add, UInt64.add_assoc, UInt64.sub_eq_add_neg]; rfl
      rw [u] at e ⊢
      exact ⟨c+1, by omega, rfl, fun i z => if y : i = c then y ▸ e else a i (by omega)⟩
theorem Inv.top {k0 t k m} : Inv P o D k0 (t, k) (t, k0) m := ⟨0, Nat.zero_le _, Prod.ext (UInt64.sub_zero _).symm rfl, nofun⟩
theorem ln_inv {n} : ∀ i, lnE P E o D v n i → Inv P o D (cw (val o) E 9) (lnA (val o) E v n i).1 (lnA (val o) E v n i).2 (n * (i+1))
  | 0, e => by have := st_inv (.top (m := 0)) n e; rw [Nat.zero_add] at this; rw [Nat.zero_add, Nat.mul_one]; exact this
  | i+1, e => by
    have ih := ln_inv i e.1; have e := e.2
    rw [lnA, Nat.mul_succ n]
    cases b : v.b (20 + (n + 12) * (i+1)) <;> rw [b] at e
    · exact st_inv .top n e
    · exact st_inv ih n e
theorem ln_le {n} : ∀ {j}, lnE P E o D v n j → ∀ i ≤ j, lnE P E o D v n i
  | 0, e, _, l => Nat.le_zero.1 l ▸ e | j+1, e, i, l => if y : i = j+1 then y ▸ e else ln_le e.1 i (by omega)
include hE in
theorem pad_val (t) : ∀ l ≤ 5, padA (val o) E t l = pad o t l
  | 0, _ => rfl | l+1, h => by simp only [padA, pad, pad_val t l (by omega), hE (3+l) (by omega)]; rfl
include hE in
theorem bd_step {n y q} (l : n < 2^20) (h : (bdR E n).Holds o v y q) (k : Der o P true d 5 D (crA (val o) v 4)) (c : cr (v.w 4) (v.w 5) (v.w 6) ∈ D) (e : lnE P E o D v n 7)
    (u : ∀ i < 8, let y := lnA (val o) E v n i; let s : Un W := ⟨y.2.1, y.1.1, y.2.2, true⟩; s.c o ∈ D ∧ Ev o D (hc o (s.c o)) (pth v (22 + (n + 12) * i) 8) ∧ Un.c o ⟨y.2.1, y.1.1, y.1.2, false⟩ ∈ D)
    (g : Page o 5 D (bdF (val o) E v n)) (r : cr (v.w 4) (v.w 5) (pad o (full o (bdF (val o) E v n) 3 0) 5) ∈ D) : ∃ r, q = [r, crA (val o) v 4] ∧ Der o P true d 5 D r := by
  refine ⟨_, h.2.2.symm, ?_⟩
  rw [full_val, pad_val hE _ _ (Nat.le_refl _), show v.w 7 = v.w 4 from eq_of_beq (h.1 _ (.head _)), show v.w 8 = v.w 5 from eq_of_beq (h.1 _ (.tail _ (.head _)))]
  refine .bd k c (fun i z => ?_) g r
  have a := h.1 _ (.tail _ (.tail _ (mem_map_of_mem (mem_range.2 z)))); obtain ⟨u1, u2, u3⟩ := u i z
  obtain ⟨c, lc, q, m⟩ := ln_inv i (ln_le e i (by omega))
  simp only [bdK, bdF, Chk.ok] at a ⊢
  cases b : v.b (21 + (n + 12) * i) <;> rw [b] at a
  · exact .inl rfl
  · rw [q] at a u1 u2 u3 ⊢
    exact .inr ⟨_, _, _, c, by have := Nat.mul_le_mul_left n (show i + 1 ≤ 8 by omega); omega, m, ⟨u1, _, by simp [pth], eq_of_beq (b := v.w 6) a ▸ u2.up⟩, u3, rfl⟩
include hE in
theorem up_step {y q} (h : (upR E).Holds o v y q) (k : Der o P cv d 5 D (crA (val o) v 1)) (k' : Der o P cv d 5 D (crA (val o) v 4)) (c : cr (v.w 1) (v.w 2) (v.w 3) ∈ D) (c' : cr (v.w 4) (v.w 5) (v.w 6) ∈ D)
    (u : ∀ i < 8, let p := 20 + 12 * i; let s := fun a b => Un.c o ⟨a, b, v.w (p+1), v.b (p+2)⟩
      s (v.n p) (v.n (p+1)) ∈ D ∧ s (v.n p) (if v.b (p+1) then v.n (p+3) else v.n (p+1)) ∈ D ∧ s (v.n (p+2)) (v.n (p+3)) ∈ D ∧ Ev o D (hc o (s (v.n (p+2)) (v.n (p+3)))) (pth v (p+4) 8))
    (f : Full o D (fun i => v.w (20 + 12 * i)) 3 0) (g : Full o D (slO (val o) v) 3 0) (e : Ev o D (full o (fun i => v.w (20 + 12 * i)) 3 0) (pth v 10 5)) (e' : Ev o D (full o (slO (val o) v) 3 0) (pth v 10 5))
    (r : cr (if v.b 1 then v.w 2 else v.w 4) (v.w 2) ((val o).climb 1026 (full o (slO (val o) v) 3 0) (pth v 10 5)) ∈ D) : ∃ r, q = [r, crA (val o) v 1, crA (val o) v 4] ∧ Der o P cv d 5 D r := by
  have a := forall_mem_cons.1 h.1; have b := forall_mem_cons.1 a.2; have t := eq_of_beq (b := (val o).sel (v.b 1) (cw (val o) E 8) (v.w 6)) b.1
  rw [full_val, hE 8 (Nat.le_refl _)] at t
  refine ⟨_, h.2.2.symm, ?_⟩
  rw [full_val]
  refine .up k k' c c' (eq_of_beq (b := v.w 5) a.1) (fun i z => ?_) f g (by simp [pth]) (show Up o D _ _ ((val o).sel (v.b 1) (emp o 8) (v.w 6)) from t ▸ e.up) e'.up r
  have s := forall_mem_flatMap.1 b.2 i (mem_range.2 z); obtain ⟨u1, u2, u3, u4⟩ := u i z
  simp only [slK, forall_mem_cons, Chk.ok] at s
  refine ⟨v.b (20 + 12 * i), v.b (20 + 12 * i + 1), ⟨_, _, _, _⟩, _, _, u1, u2, fun x => eq_of_beq (by have := s.1; rwa [x] at this), fun x => ⟨u3, pth v (20 + 12 * i + 4) 8, by simp [pth], ?_⟩, fun x y => ?_, fun x y => ?_, by rw [Bool.or_comm]; rfl⟩
  · have := s.2.1; rw [x] at this; exact eq_of_beq (b := v.w 3) this ▸ u4.up
  · have := s.2.2; rw [x, y] at this; exact ⟨by simpa [Alg.le, val] using this.1, by simpa [val] using this.2.1⟩
  · have := s.2.2.2.2.1; rw [x, y] at this; exact eq_of_beq this
include hP
theorem lf_ok (a) : ∀ n, Ok (lfA (val o) P v a n).1 → unlift o P (lfA (val o) P v a n).2 (lfL P o v a n) = some a
  | 0, _ => rfl
  | n+1, h => by
    simp only [Ok, lfA, lfL, forall_mem_cons, Chk.ok] at h ⊢
    cases b : v.b (130 + (P.lgE + 5) * n) <;> rw [b] at h
    · exact lf_ok a n h.2
    · exact ChainCircuits.unlift_cons.2 ⟨by simp [lw, pth], (lift_ok hP).2 ⟨rfl, eq_of_beq h.1⟩, lf_ok a n h.2⟩
theorem val_step {y q} (h : (valR P).Holds o v y q) (k : Der o P cv d 5 D (crA (val o) v 4)) (c : cr (v.w 4) (v.w 5) (v.w 6) ∈ D) (l : liftC o (lfL P o v (v.w 5) 1) ⊆ D)
    (u : ∀ j < 8, let s : Un W := ⟨v.n (10 + 12 * j + 3), v.n (10 + 12 * j + 4), v.w (10 + 12 * j), false⟩; s.c o ∈ D ∧ Ev o D (hc o (s.c o)) (pth v (10 + 12 * j + 4) 8)) :
    q = [o.H DomainTagNumber.it [v.w 1, v.w 2], crA (val o) v 4, o.H 1041 (v.w 1 :: v.w 2 :: (val o).n (v.n 1) :: pws (val o) v)] ∧ Val o P cv d 5 D (v.w 2) (v.n 1) ((range 8).map (prow v)) := by
  have a := forall_mem_append.1 h.1; have b := forall_mem_cons.1 a.1
  refine ⟨h.2.2.symm, _, _, _, k, c, ⟨_, l, eq_of_beq (b := v.w 2) b.1 ▸ lf_ok hP _ _ b.2⟩, fun r m t => ?_⟩
  obtain ⟨j, z, rfl⟩ := mem_map.1 m
  have a := forall_mem_flatMap.1 a.2 j z; obtain ⟨u1, u2⟩ := u j (mem_range.1 z)
  simp only [poK, forall_mem_cons, Chk.ok, show v.b (10 + 12 * j) = true from t] at a
  rw [← show v.n (10 + 12 * j + 4) = v.n 1 from eq_of_beq a.2.1]
  exact ⟨_, show _ ≤ v.n (10 + 12 * j) by simpa [Alg.le, val] using a.2.2.1, u1, _, by simp [pth], eq_of_beq (b := v.w 6) a.1 ▸ u2.up⟩
include hE
theorem hs_step {sv n y q} (h : (hsR P E sv n).Holds o v y q) (k : Kid o P cv d D (v.w 1) ((range 8).map (prow v)) sv) (c : ChainCircuits.ancC o (v.n 1) (v.w 2) (v.w 1) (v.w 3) ∈ D)
    (l : liftC o (lfL P o v (v.w 4) n) ⊆ D) (u : ∀ j < 8, (port o (v.n 1) sv (prow v j)).c o ∈ D) (g : Page o 5 D (hsF (val o) v sv))
    (r : cr (v.w 4) (hsA (val o) P v) (pad o (full o (hsF (val o) v sv) 3 0) 5) ∈ D) : ∃ r, q = [r, o.H (if sv then 1042 else 1040) (v.w 1 :: pws (val o) v)] ∧ Der o P cv d 5 D r := by
  have b := forall_mem_cons.1 h.1
  refine ⟨_, h.2.2.symm, ?_⟩
  rw [full_val, pad_val hE _ _ (Nat.le_refl _)]
  exact .hs k c ⟨_, l, show unlift o P (hsA (val o) P v) _ = _ from eq_of_beq (b := hsA (val o) P v) b.1 ▸ lf_ok hP _ _ b.2⟩ (fun j z => ⟨_, mem_map_of_mem (mem_range.2 z), u j z, rfl⟩) g r
end LedgerRules.ChainCircuits.CachedHistory
#print axioms LedgerRules.ChainCircuits.CachedHistory.hs_step
#print axioms LedgerRules.ChainCircuits.CachedHistory.val_step
#print axioms LedgerRules.ChainCircuits.CachedHistory.bd_step
#print axioms LedgerRules.ChainCircuits.CachedHistory.up_step

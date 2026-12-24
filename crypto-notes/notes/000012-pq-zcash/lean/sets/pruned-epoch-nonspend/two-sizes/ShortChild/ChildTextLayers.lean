import ShortChild.VerifierPureArithmetic
import ShortChild.CircuitArithmeticValues
import HiddenChildCommitment.FrontReplay
/-! The layers of the child's text have the values of KeccakLincheck.layer. -/
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
namespace CompiledCircuits.ShortChildVerifier
open TowerField SignatureRow SignatureCalls TowerProofs Finset IndexedVerifierText CellExtract
open KeccakLincheck (back cor tab_eq top_eq rc_eq iw i8 lag rcb chiT)
variable {E : Type} [Field E] [Fintype E] [CharP E 2]
/-- what is used of the value e of a term -/
structure Hm (e : F → E) (κ : T → E) (ι : K → E) (Y X : E) : Prop where
  add : ∀ a b, e (a + b) = e a + e b
  (zero : e 0 = 0) (one : e 1 = 1) (dfl : e default = 0)
  dt : ∀ a b c n, e (dt a b c n) = e c + ((a.zip b).map fun x => e x.1 * e x.2).sum
  sF : ∀ c x, e (sF c x) = κ c * e x
  y : ∀ x, e x.y = Y * e x
  sk : ∀ i < 64, ∀ x, e (sk (p2 i) x) = X ^ i * e x
  mat : ∀ x, e (mat x) = e x
  mul : ∀ a b, κ (fmul a b) = κ a * κ b
  co : ∀ a b c, κ ⟨a, b, c⟩ = ι a + Y * ι b + Y ^ 2 * ι c
  (i0 : ι 0 = 0) (i1 : ι 1 = 1)
def s8 (a : List F) : List F := a.zipIdx.map fun (a, i) => sF (fmul (IA (i.testBit 0)) (fmul (IA (i.testBit 1)) (IA (i.testBit 2)))) a
def eyT (x yh : F) : List F := R 5 fun y => let l := L3.getD (y % 3) (Y, Y, Y); let e := fun a b c => sF l.1 a + sF l.2.1 b + sF l.2.2 c; e yh (x * yh) (x * x * yh) + if y < 3 then e 1 x (x * x) else 0
def pT (ey : List F) : List F := ey.zipIdx.map fun (e, y) => sF (IA (3 ≤ y)) e
def pkT (l : List F) (g : Nat → Bool) : F := sumF (l.zipIdx.filterMap fun (a, j) => if g j then some a else none)
def TT (a : List F) (rc e0 : F) : List F := R 5 fun x => dt [a[(x + 1) % 5]!, if x = 0 then rc else 0] [a[(x + 2) % 5]!, e0] (a[x]! + a[(x + 2) % 5]!)
def alT (T p col : List F) : List F := let al := R 20 fun l => ml T[l % 5]! p[l / 5]! col[(l + 4) % 5]!; al ++ R 5 fun x => col[x]! + col[(x + 4) % 5]! + sumF (R 4 (al[x + 5 * ·]!))
def oneT (l : List F) : List F := (sumF l + 1) :: l
abbrev Lq := List F × Lf × F × List (F × F)
def lay (wl : List F) (k : Nat) (u z : List (List F × F)) (h : List F) (x : F) (a : List F) (c : F) (o : List F) (s : Lq) : Lq :=
  let zl := eq8 ((sl z 3 3).map (·.2)); let zh := eq8 ((z.take 3).reverse.map (·.2)); let ey := eyT x z[6]!.2; let p := pT ey
  let T := TT a (dt [pkT zl k.testBit, pkT zh fun j => j ≠ 0 && k.testBit (8 * j + 7)] [zh[0]!, zl[7]!]) ey[0]!; let col := T.map (· * sumF p)
  let A := u.map (fun (h, c) => (c, ml c h[1]! h[0]!)) ++ z.map (fun (h, c) => (c, ml c (ml c h[2]! h[1]!) h[0]!)) ++ [(x, h[0]!), (x * x, dt [x, x * x] [h[2]!, dt [x, x * x] (h.drop 4) h[3]!] h[1]!),
    (c, dt [c, c * c] [a[1]!, dt [c, c * c] (a.drop 3) a[2]!] a[0]!), (o[0]!, tab0 ⟨o[0]!, sl o 1 5, oneT (sl o 6 7), oneT (o.drop 13)⟩ (alT T p col) col (s8 zl) (s8 zh))]
  (u.map (·.2), Lf.mk c ey zl zh, s.2.2.1 + dt A.unzip.1 A.unzip.2 ((sumF (z.flatMap (·.1))).y + sumF h + h.foldr (fun a s => (a + s).y) 0),
    s.2.2.2 ++ s.1.zip (u.map (sumF ·.1)) ++ if s.2.2.2.isEmpty then [(dt (wl.map (· * p[0]!)) T, pw2 1 (s8 zl) * pw2 8 (s8 zh))] else [])
variable (e : F → E)
/-- the list l has the n values f -/
def Is (l : List F) (n : ℕ) (f : ℕ → E) : Prop := l.map e = (List.range n).map f
def ps (t : List (F × F)) : E := (t.map fun x => e x.1 * e x.2).sum
def Rr (dE : List K → ℕ → E) (n : ℕ) (a : List F × F) (b : Rv E) : Prop := Is e a.1 n (dE b.1) ∧ e a.2 = b.2
def Bk (f : Lf) (Φ : KeccakLincheck.St E → E) : Prop := ∃ y l h, Is e f.ey 5 y ∧ Is e f.zl 8 l ∧ Is e f.zh 8 h ∧ ∑ i ∈ range 8, l i = 1 ∧ ∑ i ∈ range 8, h i = 1 ∧ Φ = back (e f.c) y l h
/-- w = the weights of the first table -/
def Sv (X : E) (w : ℕ → E) (s : Lq) (a : List E × (KeccakLincheck.St E → E) × E) : Prop := s.1.map e = a.1 ∧ a.2.2 = e s.2.2.1 + ps e s.2.2.2 ∧ if s.2.2.2.isEmpty then a.2.1 = KeccakLincheck.dt fun j z => (if j < 4 then w j else 0) * X ^ z else Bk e s.2.1 a.2.1
variable {e} {κ : T → E} {ι : K → E} {Y X : E} {dE : List K → ℕ → E}
theorem Is.len {l n f} (h : Is e l n f) : l.length = n := by simpa using congrArg List.length h
theorem Is.get {l n f} (h : Is e l n f) (i) (u : i < n) : e l[i]! = f i := by
  have := congrArg (·[i]?) h; have v := h.len ▸ u; simpa [u, v] using this
theorem Is.of {l : List F} {n} {f : ℕ → E} (a : l.length = n) (b : ∀ i < n, e l[i]! = f i) : Is e l n f :=
  List.ext_getElem (by simpa using a) fun i u _ => by have v : i < l.length := by simpa using u
                                                      simpa [v] using b i (a ▸ v)
theorem Is.R {n} {g : ℕ → F} {f : ℕ → E} (b : ∀ i < n, e (g i) = f i) : Is e (R n g) n f := by unfold Is SignatureRow.R; rw [List.map_map]; exact List.map_congr_left fun i m => b i (List.mem_range.1 m)
theorem Is.idx {l n f} (h : Is e l n f) {g : F × ℕ → F} {k : ℕ → E} (b : ∀ a, ∀ i < n, e a = f i → e (g (a, i)) = k i) : Is e (l.zipIdx.map g) n k :=
  .of (by simpa using h.len) fun i u => by have v := h.len ▸ u; simpa [v] using b _ i u (h.get i u)
theorem lsum (n) (f : ℕ → E) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := rfl
variable (H : Hm e κ ι Y X)
include H
theorem e_ml (a b c) : e (ml a b c) = e c + e a * e b := by simp [ml, H.dt]
theorem e_mul (a b : F) : e (a * b) = e a * e b := (e_ml H a b 0).trans (by rw [H.zero, zero_add])
theorem e_sum (l) : e (sumF l) = (l.map e).sum := by
  have : ∀ (l : List F) a, e (l.foldl (· + ·) a) = e a + (l.map e).sum := fun l => by induction l <;> simp [*, H.add, add_assoc]
  rw [sumF, this, H.zero, zero_add]
theorem e_dt {a b n m f g} (x : Is e a n f) (y : Is e b m g) (c k) : e (dt a b c k) = e c + ∑ i ∈ range (min n m), f i * g i := by
  rw [H.dt, ← lsum]; congr 2
  refine List.ext_getElem (by simp [x.len, y.len]) fun i u v => ?_
  simp at u v; have := x.get i v.1; have := y.get i v.2; simp_all
theorem e_un (A : List (F × F)) (c) : e (dt A.unzip.1 A.unzip.2 c) = e c + ps e A := by rw [H.dt, List.zip_unzip]; rfl
theorem ia (b) : κ (IA b) = iw Y (b = false) := by cases b <;> simp [IA, iw, H.co, show ι 0#64 = 0 from H.i0, show ι 1#64 = 1 from H.i1]
theorem is_s8 {l f} (x : Is e l 8 f) : Is e (s8 l) 8 fun i => f i * i8 Y i := x.idx fun a i u v => by
  simp only [H.sF, H.mul, ia H, v, i8]; interval_cases i <;> simp [Nat.testBit] <;> ring
theorem is_eq8 (a b c) : Is e (eq8 [a, b, c]) 8 (eqT [e a, e b, e c]) ∧ ∑ i ∈ range 8, eqT [e a, e b, e c] i = 1 := by
  have := two0 (K := E)
  simp [Is, eq8, eqf, List.range_succ, eqT, sum_range_succ, H.add, H.dt, H.one, H.zero, e_mul H, e_sum H]; grind
theorem is_ey (s x yh) (u : e yh = s.getD 6 0) : Is e (eyT x yh) 5 (KeccakLincheck.ey Y s (e x)) := .R fun i v => by
  have := two0 (K := E)
  rw [KeccakLincheck.ey, ← u]; interval_cases i <;> simp [L3, lag, H.add, H.sF, H.co, H.one, H.zero, e_mul H, show ι 0#64 = 0 from H.i0, show ι 1#64 = 1 from H.i1] <;> grind
theorem e_pk {l f} (x : Is e l 8 f) (g) : e (pkT l g) = ∑ j ∈ range 8, (if g j then 1 else 0) * f j := by
  have : ∀ l : List (F × ℕ), ((l.filterMap fun (a, j) => if g j then some a else none).map e).sum = ((l.map fun (a, j) => if g j then a else 0).map e).sum := fun l => by
    induction l with | nil => rfl | cons y l ih => by_cases c : g y.2 <;> simp_all [H.zero]
  rw [pkT, e_sum H, this, x.idx (k := fun j => (if g j then 1 else 0) * f j) fun a i _ v => by dsimp only; split <;> simp [v, H.zero], lsum]
theorem e_pw {l f} (x : Is e l 8 f) {k} (u : k ≤ 8) : e (pw2 k l) = ∑ i ∈ range 8, f i * X ^ (k * i) := by
  rw [pw2, e_sum H, x.idx (k := fun i => f i * X ^ (k * i)) fun a i _ v => by rw [H.sk _ (by nlinarith), v, mul_comm], lsum]
theorem e_tab {f : Lf} {y l h al col ql qh q r} {w : ℕ → E} (a : Is e f.ey 5 y) (b : Is e f.zl 8 l) (c : Is e f.zh 8 h) (d : Is e ql 8 q) (g : Is e qh 8 r)
    (u : Is e col 5 fun x => ∑ y ∈ range 5, w (x + 5 * y)) (v : Is e al 25 fun j => w j + ∑ y ∈ range 5, w ((j + 4) % 5 + 5 * y)) :
    e f.c * e (tab0 f al col ql qh) = back (e f.c) y l h fun j z => w j * (q (z % 8) * r (z / 8)) := by
  have dr : ∀ {l f}, Is e l 8 f → ∀ o ≤ 8, Is e (l.drop o) (8 - o) fun i => f (o + i) := fun x o _ => .of (by simp [x.len]) fun i m => by rw [← x.get _ (by omega)]; simp
  have ro : ∀ o < 8, Is e (f.zh.rotateLeft o) 8 fun i => h ((i + o) % 8) := fun o m => by
    have n := c.len; generalize f.zh = z at c n
    match z, n with | [_, _, _, _, _, _, _, _], _ => simp [Is, List.range_succ] at c; interval_cases o <;> simp [Is, List.rotateLeft, List.range_succ, c]
  have rg : ∀ {α} [Inhabited α] n (g : ℕ → α) i, i < n → (R n g)[i]! = g i := fun n g i m => by simp [SignatureRow.R, m]
  have rh : ∀ j < 25, RHO[j]! = KeccakPerm.rho j ∧ KeccakPerm.rho j < 63 := by decide
  rw [tab_eq, tab0]
  generalize hc : List.toArray (R 64 _) = cr
  have k : ∀ o < 64, e cr[o]! = cor q r l h o := fun o m => by
    have := Nat.mod_lt o (show 0 < 8 by omega)
    rw [← hc, List.getElem!_toArray, rg _ _ _ m, rg _ _ _ this, rg _ _ _ (show o / 8 < 8 by omega), rg _ _ _ (Nat.mod_lt _ (by omega)), H.dt]
    simp only [List.zip_cons_cons, List.zip_nil_right, List.map, List.sum_cons, List.sum_nil, e_dt H d (dr b _ this.le), e_dt H (dr d _ (Nat.sub_le ..)) b, e_dt H g (ro _ (show o / 8 < 8 by omega)), e_dt H g (ro _ (Nat.mod_lt (o / 8 + 1) (by omega))),
      H.zero, zero_add, add_zero, cor, min_self, show min 8 (8 - o % 8) = 8 - o % 8 by omega, show min (8 - (8 - o % 8)) 8 = o % 8 by omega, Nat.add_mod_mod]
  generalize hg : (fun (y : ℕ) (g : F) => dt _ _) = st
  have s : ∀ j < 5, ∀ g, e (st j g) = e f.c * e g + ∑ x ∈ range 5, y ((2 * x + 3 * j) % 5) * ((w (x + 5 * j) + ∑ i ∈ range 5, w ((x + 5 * j + 4) % 5 + 5 * i)) * cor q r l h (KeccakPerm.rho (x + 5 * j)) + (∑ i ∈ range 5, w ((x + 5 * j + 1) % 5 + 5 * i)) * cor q r l h (KeccakPerm.rho (x + 5 * j) + 1)) := fun j m g => by
    subst hg; rw [H.dt, H.zero, zero_add, List.zip_cons_cons, List.map_cons, List.sum_cons, SignatureRow.R, SignatureRow.R, List.zip_map', List.map_map, lsum]
    refine congrArg _ (sum_congr rfl fun x n => ?_)
    have n := mem_range.1 n; have t := rh (x + 5 * j) (by omega)
    simp only [Function.comp, H.dt, H.zero, List.zip_cons_cons, List.zip_nil_right, List.map, List.sum_cons, List.sum_nil, zero_add, add_zero, t.1, a.get _ (Nat.mod_lt _ (by omega)), v.get _ (show x + 5 * j < 25 by omega), u.get _ (Nat.mod_lt _ (by omega)),
      k _ (show KeccakPerm.rho (x + 5 * j) < 64 by omega), Nat.mod_eq_of_lt (show KeccakPerm.rho (x + 5 * j) + 1 < 64 by omega), k _ (show KeccakPerm.rho (x + 5 * j) + 1 < 64 by omega), show (x + 5 * j + 1) % 5 = (x + 1) % 5 by omega]
  rw [sum_congr rfl fun j m => by rw [← sub_eq_of_eq_add' (s j (mem_range.1 m) 0)]]
  have s' : ∀ j < 5, ∀ g, e (st j g) = e f.c * e g + e (st j 0) := fun j m g => by rw [s j m, s j m, H.zero, mul_zero, zero_add]
  show _ * e (st 0 (st 1 (st 2 (st 3 (st 4 0))))) = _
  rw [s' 0 (by omega), s' 1 (by omega), s' 2 (by omega), s' 3 (by omega)]; simp only [sum_range_succ, sum_range_zero, H.zero]; ring
theorem rnd2 {u ρ} (x : List.Forall₂ (Rr e dE 2) u ρ) : ∀ (r : List F) (b p : List E) v, b.length = p.length → r.length = u.length → rV (fun rs v m x => v + ∑ i ∈ range 2, (x ^ (i + 1) + (p ++ r.map e).getD rs.length 0) * dE m i) ρ (b, v) =
    (b ++ (u.map (·.2)).map e, v + ps e (u.map fun (h, c) => (c, ml c h[1]! h[0]!)) + ps e (r.zip (u.map (sumF ·.1)))) := by
  induction x with
  | nil => simp [rV, ps]
  | @cons a _ _ _ y _ ih =>
    rintro (_ | ⟨t, r⟩) b p v n m; cases m
    have := fun v => ih r (b ++ [e a.2]) (p ++ [e t]) v (by simp [n]) (Nat.succ.inj m)
    rw [List.append_assoc] at this; rw [rV, List.foldl_cons, ← y.2]; refine (this _).trans ?_
    simp only [ps, List.map_cons, List.zip_cons_cons, List.sum_cons, e_ml H, e_sum H, show _ = _ from y.1, lsum, y.1.get 0 (by omega), y.1.get 1 (by omega), n, sum_range_succ]; simp; ring
theorem rnd3 {u ρ} (x : List.Forall₂ (Rr e dE 3) u ρ) : ∀ (b : List E) v, b.length + u.length ≤ 7 → rV (fun rs v m x => v + ∑ i ∈ range 3, (x ^ (i + 1) + (List.replicate 7 Y).getD rs.length 0) * dE m i) ρ (b, v) =
    (b ++ (u.map (·.2)).map e, v + ps e (u.map fun (h, c) => (c, ml c (ml c h[2]! h[1]!) h[0]!)) + Y * ((u.flatMap (·.1)).map e).sum) := by
  induction x with
  | nil => simp [rV, ps]
  | cons y _ ih =>
    intro b v n; rw [List.length_cons] at n
    rw [rV, List.foldl_cons, ← y.2]; refine (ih (b ++ [e _]) _ (by simp; omega)).trans ?_
    simp only [ps, List.map_cons, List.flatMap_cons, List.map_append, List.sum_append, List.sum_cons, e_ml H, show _ = _ from y.1, lsum, y.1.get 0 (by omega), y.1.get 1 (by omega), y.1.get 2 (by omega), sum_range_succ, List.getD_replicate _ (show b.length < 7 by omega)]; simp; ring
/-- the copies: the first is zero above the first layer, else they are the factors of the layer above -/
def Cp (e : F → E) (o : List F) (s : Lq) : Prop := if s.2.2.2.isEmpty then e o[0]! = 0 else o.map e = (s.2.1.c :: s.2.1.ey ++ s.2.1.zl.tail ++ s.2.1.zh.tail).map e
set_option maxHeartbeats 1600000 in
theorem lay_ok {wl w k u z h x a c o s b} {y : Ly E} (m : k ∈ KeccakPerm.RC) (hw : Is e wl 4 w) (y1 : List.Forall₂ (Rr e dE 2) u y.1) (y2 : List.Forall₂ (Rr e dE 3) z y.2.1) (y3 : Rr e dE 6 (h, x) y.2.2.1) (y4 : Rr e dE 5 (a, c) y.2.2.2)
    (n : s.1.length = u.length ∧ z.length = 7) (cp : Cp e o s) (sv : Sv e X w s b) : Sv e X w (lay wl k u z h x a c o s) (layV Y dE k y b) := by
  have t2 := two0 (K := E)
  obtain ⟨r, f, v, t⟩ := s; obtain ⟨_, Φ, _⟩ := b; obtain ⟨rfl, rfl, sv⟩ := sv; obtain ⟨ρ, σ, ⟨m3, _⟩, m4, _⟩ := y; obtain ⟨y3, rfl⟩ := y3; obtain ⟨y4, rfl⟩ := y4
  have r2 := rnd2 H y1 r [] [] (e v + ps e t) rfl n.1
  simp only [layV, rndV, Sv, Cp, List.nil_append] at r2 cp sv y3 y4 ⊢
  rw [r2, rnd3 H y2 [] _ (by simp [n.2]), List.nil_append]
  generalize hs : (z.map (·.2)).map e = S
  have ⟨⟨l1, l2⟩, ⟨h1, h2⟩, e1⟩ : (Is e (eq8 ((sl z 3 3).map (·.2))) 8 (KeccakLincheck.zl S) ∧ ∑ i ∈ range 8, KeccakLincheck.zl S i = 1) ∧ (Is e (eq8 ((z.take 3).reverse.map (·.2))) 8 (KeccakLincheck.zh S) ∧ ∑ i ∈ range 8, KeccakLincheck.zh S i = 1) ∧ Is e (eyT x z[6]!.2) 5 (KeccakLincheck.ey Y S (e x)) := by
    subst hs; match z, n.2 with | [_, _, _, _, _, _, _], _ => exact ⟨is_eq8 H .., is_eq8 H .., is_ey H _ _ _ rfl⟩
  unfold lay; dsimp only
  generalize eq8 (List.map _ (sl z 3 3)) = zl, eq8 (List.map _ (List.reverse _)) = zh, eyT x _ = ey, KeccakLincheck.zl S = l, KeccakLincheck.zh S = g, KeccakLincheck.ey Y S (e x) = q at *
  refine ⟨rfl, ?_, by rw [if_neg (by cases t <;> simp)]; exact ⟨_, _, _, e1, l1, h1, l2, h2, rfl⟩⟩
  have p1 : Is e (pT ey) 5 fun i => q i * iw Y (i < 3) := e1.idx fun a i _ v => by simp only [H.sF, ia H, v, mul_comm, decide_eq_false_iff_not, not_le]
  have rc : e (dt [pkT zl k.testBit, pkT zh fun j => j ≠ 0 && k.testBit (8 * j + 7)] [zh[0]!, zl[7]!]) = ∑ z ∈ range 64, rcb k z * (l (z % 8) * g (z / 8)) := by
    rw [rc_eq m, H.dt]; simp only [List.zip_cons_cons, List.zip_nil_right, List.map, List.sum_cons, e_pk H l1, e_pk H h1, l1.get 7 (by omega), h1.get 0 (by omega), H.zero, sum_range_succ' _ 7, rcb]; simp [add_comm 7]
  generalize dt [pkT zl _, _] _ = rt, ∑ z ∈ range 64, rcb k z * (l (z % 8) * g (z / 8)) = rv at rc ⊢
  have T1 : Is e (TT a rt ey[0]!) 5 (chiT (dE m4) (rv * q 0)) := .R fun i u => by
    simp only [H.dt, H.add, List.zip_cons_cons, List.zip_nil_right, List.map, List.sum_cons, List.sum_nil, y4.get _ (Nat.mod_lt _ (by omega)), y4.get i u, e1.get 0 (by omega), chiT, apply_ite e, rc, H.zero]; split <;> ring
  generalize TT a rt _ = T, chiT (dE m4) _ = τ, pT ey = p at *
  have c1 : Is e (T.map (· * sumF p)) 5 fun x => ∑ y ∈ range 5, τ ((x + 5 * y) % 5) * (q ((x + 5 * y) / 5) * iw Y ((x + 5 * y) / 5 < 3)) := .of (by simp [T1.len]) fun i u => by
    have := T1.get i u; have v := T1.len ▸ u
    simp only [getElem!_pos T i v] at this
    rw [getElem!_pos _ _ (by simpa using v), List.getElem_map, e_mul H, this, e_sum H, p1, lsum, mul_sum]
    exact sum_congr rfl fun j _ => by simp only [show (i + 5 * j) % 5 = i by omega, show (i + 5 * j) / 5 = j by omega]
  generalize T.map _ = col at *
  generalize hW : (fun j => τ (j % 5) * (q (j / 5) * iw Y (j / 5 < 3))) = W
  simp only [congrFun hW] at c1 ⊢
  have a0 : Is e (R 20 fun l => ml T[l % 5]! p[l / 5]! col[(l + 4) % 5]!) 20 fun j => W j + ∑ y ∈ range 5, W ((j + 4) % 5 + 5 * y) := .R fun i u => by
    rw [e_ml H, c1.get _ (Nat.mod_lt _ (by omega)), T1.get _ (Nat.mod_lt _ (by omega)), p1.get _ (by omega), ← hW, add_comm]
  have a1 : Is e (alT T p col) 25 fun j => W j + ∑ y ∈ range 5, W ((j + 4) % 5 + 5 * y) := by
    unfold alT Is; dsimp only; rw [List.map_append, a0, show 25 = 20 + 5 from rfl, List.range_add, List.map_append, List.map_map]
    refine congrArg _ (Is.R fun i u => ?_)
    rw [H.add, H.add, e_sum H, Is.R (f := fun j => W (i + 5 * j) + ∑ y ∈ range 5, W ((i + 4) % 5 + 5 * y)) fun j v => by rw [a0.get _ (by omega), show (i + 5 * j + 4) % 5 = (i + 4) % 5 by omega], lsum, c1.get i u, c1.get _ (Nat.mod_lt _ (by omega)),
      Function.comp, show (20 + i + 4) % 5 = (i + 4) % 5 by omega, show 20 + i = i + 5 * 4 by omega]
    generalize ∑ y ∈ range 5, W ((i + 4) % 5 + 5 * y) = C; simp only [sum_range_succ, sum_range_zero]; grind
  have key : e o[0]! * e (tab0 ⟨o[0]!, sl o 1 5, oneT (sl o 6 7), oneT (o.drop 13)⟩ (alT T p col) col (s8 zl) (s8 zh)) + ps e (if t.isEmpty then [(dt (wl.map (· * p[0]!)) T, pw2 1 (s8 zl) * pw2 8 (s8 zh))] else []) =
      Φ fun j z => W j * (l (z % 8) * i8 Y (z % 8) * (g (z / 8) * i8 Y (z / 8))) := by
    split_ifs at cp sv ⊢
    · have := top_eq X (fun j => if j < 4 then w j else 0) τ (fun i => q i * iw Y (i < 3)) (fun i => l i * i8 Y i) fun i => g i * i8 Y i
      rw [sv, ← hW, cp, zero_mul, zero_add]; refine Eq.trans ?_ this.symm
      have w1 : Is e (wl.map (· * p[0]!)) 4 fun i => w i * (q 0 * iw Y (0 < 3)) := by
        unfold Is; rw [List.map_map, show e ∘ (· * p[0]!) = (· * (q 0 * iw Y (0 < 3))) ∘ e from funext fun _ => by simp only [Function.comp, e_mul H, p1.get 0 (by omega)], ← List.map_map, hw, List.map_map]; rfl
      simp only [ps, List.map, List.sum_cons, List.sum_nil, add_zero, e_mul H, e_dt H w1 T1, e_pw H (is_s8 H l1) (show 1 ≤ 8 by omega), e_pw H (is_s8 H h1) le_rfl, H.zero, one_mul]
      congr 1; simp [sum_range_succ]
    · obtain ⟨y, l', g', b1, b2, b3, b4, b5, rfl⟩ := sv
      rw [List.map_append, List.map_append, List.map_cons, List.map_tail, List.map_tail, b1, b2, b3] at cp
      have on : ∀ {d : List F} {f}, ∑ i ∈ range 8, f i = 1 → d.map e = ((List.range 8).map f).tail → Is e (oneT d) 8 f := fun u v => by
        unfold Is oneT; rw [List.map_cons, H.add, e_sum H, v, H.one, ← u]; simp [List.range_succ, sum_range_succ]; grind
      have o0 : e o[0]! = e f.c := by cases o; cases cp; exact (List.cons.inj cp).1
      rw [ps, List.map_nil, List.sum_nil, add_zero, ← o0]
      exact e_tab H (f := ⟨o[0]!, _, _, _⟩) (by unfold Is sl; rw [List.map_take, List.map_drop, cp]; rfl) (on b4 (by unfold sl; rw [List.map_take, List.map_drop, cp]; rfl)) (on b5 (by rw [List.map_drop, cp]; rfl)) (is_s8 H l1) (is_s8 H h1) c1 a1
  rw [← key, H.add, e_un H]
  generalize tab0 _ _ _ _ _ = tb, (if t.isEmpty then _ else []) = tp
  have n3 := y3.len; have n4 := y4.len
  match h, a, n3, n4 with
  | [_, _, _, _, _, _], [_, _, _, _, _], _, _ =>
    simp [Is, List.range_succ] at y3 y4
    simp [ps, H.add, H.dt, H.y, H.zero, e_mul H, e_sum H, sum_range_succ, y3, y4]; ring
omit H in
def Ls.q (s : Ls) : Lq := (s.r, s.f, s.v, s.t)
omit H in
/-- the rounds and the 20 copies of a layer -/
def Rl (e : F → E) (dE : List K → ℕ → E) (n : ℕ) (a : List Rn × List F) (b : Ly E) : Prop := a.2.length = 20 ∧ a.1.length = n + 9 ∧ List.Forall₂ (Rr e dE 2) (a.1.take n) b.1 ∧ List.Forall₂ (Rr e dE 3) (sl a.1 n 7) b.2.1 ∧ Rr e dE 6 a.1[n + 7]! b.2.2.1 ∧ Rr e dE 5 a.1[n + 8]! b.2.2.2
theorem fold_ok {wl w n ly lv} {rc : ℕ → ℕ} (hw : Is e wl 4 w) (y : List.Forall₂ (Rl e dE n) ly lv) : ∀ (s : Ls) b, (∀ k < ly.length, rc k ∈ KeccakPerm.RC) → s.r.length = n → (s.t.isEmpty → s.f.c = 0) → Sv e X w s.q b →
    let u := (((List.range ly.length).reverse.map rc).zip ly).foldl (layT wl) s; (∀ x ∈ u.z, e x = 0) → Sv e X w u.q (laysV Y dE rc lv b) ∧ (ly ≠ [] → ¬ u.t.isEmpty) := by
  have mo : ∀ (l : List _) (s : Ls), s.z ⊆ (l.foldl (layT wl) s).z := fun l => by induction l with | nil => exact fun _ _ => id | cons _ _ ih => exact fun s _ m => ih _ (List.mem_append_left _ m)
  have zw : ∀ (o l : List F), o.length = l.length → (∀ x ∈ o.zipWith (· + ·) l, e x = 0) → o.map e = l.map e := fun o l n z => List.ext_getElem (by simpa using n) fun i u v => by
    simp at u v ⊢; exact CharTwo.add_eq_zero.mp ((H.add ..).symm.trans (z _ (List.mem_iff_getElem.2 ⟨i, by simp [u, v], by simp⟩)))
  induction y with
  | nil => exact fun _ _ _ _ _ v _ => ⟨v, nofun⟩
  | @cons a c ly lv y f ih =>
    intro s b m n0 t v; subst n0
    rw [List.length_cons, List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons, List.zip_cons_cons, List.foldl_cons, laysV, ← f.length_eq]
    intro u z; have z0 := fun x m => z x (mo _ _ (List.mem_append_right s.z m)); have ne : ¬ (layT wl s (rc ly.length, a)).t.isEmpty := by unfold layT; dsimp only; cases s.t <;> simp
    have := ih _ _ (fun k u => m k (by simp; omega)) (by simp [layT, coins, y.2.1]) (absurd · ne) (lay_ok H (m _ (by simp)) hw y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2 ⟨by simp [Ls.q, y.2.1], by simp [sl, y.2.1]⟩ (o := a.2) ?_ v) z
    · exact ⟨this.1, fun _ => by cases ly; exacts [ne, this.2 nofun]⟩
    have v3 := v.2.2; unfold Cp; split_ifs at v3 ⊢ with i
    · have l := y.1; dsimp only at z0; generalize a.2 = o at l z0; cases o; cases l
      have := z0 _ (.head _); rwa [H.add, t i, H.zero, add_zero] at this
    · obtain ⟨_, _, _, b1, b2, b3, -⟩ := v3
      exact zw _ _ (by simp [y.1, b1.len, b2.len, b3.len]) z0
/-- THE LAYERS -/
theorem layers_ok {t : Ti} {w ly lv} (hw : Is e t.wl 4 w) (y : List.Forall₂ (Rl e dE t.rI.length) ly lv) (n : ly.length = 12) (z : ∀ x ∈ (layersT t ly).z, e x = 0) :
    let b := laysV Y dE (fun k => KeccakPerm.RC.getD (24 - 12 + k) 0) lv (t.rI.map e, KeccakLincheck.dt fun j z => (if j < 4 then w j else 0) * X ^ z, e t.v)
    (layersT t ly).r.map e = b.1 ∧ e (layersT t ly).v = b.2.2 ∧ Bk e (layersT t ly).f b.2.1 := by
  have := fold_ok H (rc := fun k => KeccakPerm.RC.getD (24 - 12 + k) 0) hw y ⟨t.rI, ⟨0, [], [], []⟩, t.v, [], []⟩ (t.rI.map e, KeccakLincheck.dt fun j z => (if j < 4 then w j else 0) * X ^ z, e t.v) (by rw [n]; decide) rfl (fun _ => rfl) ⟨rfl, (add_zero (e t.v)).symm, (if_pos rfl).mpr rfl⟩
  rw [n, show List.map _ _ = RC by decide] at this
  obtain ⟨⟨a, b, c⟩, d⟩ := this z
  obtain ⟨_, _, _, c1, c2, c3, c⟩ := (if_neg (d (by rintro rfl; cases n))).mp c
  have ms : ∀ l, (mats l).map e = l.map e := fun l => by rw [mats, List.map_map]; exact List.map_congr_left fun x _ => by dsimp only [Function.comp]; split <;> simp only [H.mat]
  exact ⟨by rw [← a, layersT, List.map_map]; exact List.map_congr_left fun _ _ => H.mat _, (e_un H ..).trans b.symm, _, _, _, (ms _).trans c1, (ms _).trans c2, (ms _).trans c3, c⟩
/-- the same on split lists, with the factors read by index -/
theorem layers_ok' {t : Ti} {ly lv} (n : t.rI.length = 16 ∧ t.wl.length = 4 ∧ lv.length = 12) (y : List.Forall₂ (fun (y : List Rn × List F) (v : Ly E) => ∃ a b h m, y.1 = a ++ b ++ [h] ++ [m] ∧ List.Forall₂ (Rr e dE 2) a v.1 ∧ List.Forall₂ (Rr e dE 3) b v.2.1 ∧
      Rr e dE 6 h v.2.2.1 ∧ Rr e dE 5 m v.2.2.2 ∧ v.1.length = 16 ∧ v.2.1.length = 7 ∧ y.2.length = 20) ly lv) (z : ∀ x ∈ (layersT t ly).z, e x = 0) :
    let b := laysV Y dE (fun k => KeccakPerm.RC.getD (24 - 12 + k) 0) lv (t.rI.map e, KeccakLincheck.dt fun j z => (t.wl.map e).getD j 0 * X ^ z, e t.v); let s := layersT t ly
    s.r.map e = b.1 ∧ e s.v = b.2.2 ∧ b.2.1 = back (e s.f.c) (e s.f.ey[·]!) (e s.f.zl[·]!) (e s.f.zh[·]!) ∧ s.f.ey.length = 5 ∧ s.f.zl.length = 8 ∧ s.f.zh.length = 8 := by
  have := layers_ok H (dE := dE) (w := ((t.wl.map e).getD · 0)) (.of n.2.1 fun i u => by simp [n.2.1, u]) (y.imp ?_) (y.length_eq.trans n.2.2) z
  · simp only [show ∀ j, (if j < 4 then (t.wl.map e).getD j 0 else 0) = (t.wl.map e).getD j 0 from fun j => by split; rfl; exact (List.getD_eq_default _ _ (by simp; omega)).symm] at this
    obtain ⟨a, b, _, _, _, c1, c2, c3, -, -, c⟩ := this
    refine ⟨a, b, c.trans (funext fun G => ?_), c1.len, c2.len, c3.len⟩
    unfold back KeccakLincheck.dt; refine sum_congr rfl fun p m => ?_
    simp only [mem_product, mem_range] at m
    simp only [c1.get _ (show p.1 / 5 < 5 by omega), c2.get _ (show p.2 % 8 < 8 by omega), c3.get _ (show p.2 / 8 < 8 by omega)]
  · rintro ⟨_, o⟩ v ⟨a, b, h, m, rfl, y1, y2, y3, y4, l1, l2, l3⟩
    have u := y1.length_eq.trans l1; have w := y2.length_eq.trans l2
    rw [n.1, ← u]; unfold Rl sl; rw [show a.length + 8 = a.length + (7 + 1) from rfl, ← w]
    refine ⟨l3, by simp [w], ?_, ?_, ?_, ?_⟩ <;> simpa
omit H in
theorem hm_ev (ρ) : Hm (ev ρ) iF HiddenFolds.ek yF (HiddenFolds.ek 2) where
  add := ev_add
  zero := ev_0
  one := ev_1
  dfl := ev_dflt
  dt := ev_dt
  sF := ev_sF
  y := ev_y
  sk i u x := by
    have : ∀ i < 63, p2 (i + 1) = kmul (p2 i) 2 := by decide +kernel
    rw [ev_sk]; congr 1
    induction i with
    | zero => exact (RowChecker.iF_kT _).symm.trans RowChecker.iF_one
    | succ i ih => rw [this i (by omega), HiddenFolds.ek_mul, ih (by omega), pow_succ]
  mat := ev_mat
  mul := iF_mul
  co _ _ _ := by rw [iF_ek]; ring
  i0 := HiddenFolds.ek_0
  i1 := (RowChecker.iF_kT _).symm.trans RowChecker.iF_one
#print axioms layers_ok'
#print axioms e_tab
#print axioms hm_ev
end CompiledCircuits.ShortChildVerifier

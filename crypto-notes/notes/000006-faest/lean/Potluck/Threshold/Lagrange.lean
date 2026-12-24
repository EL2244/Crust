import Potluck.Spec.Protocol
import Faest.Proof.AvgReg
import Faest.Proof.GFField
import Faest.Proof.UPolyGF
/-! Inverses, Lagrange interpolation, and correctness and privacy of Shamir sharing. -/
namespace Faest
open GF (sumOver prodOver)
open UPoly
namespace Thr.Shamir
variable {m : Nat} {ι : Type}

def sumL (l : List ι) (f : ι → GF m) : GF m := l.foldr (fun i acc => f i + acc) 0
def prodL (l : List ι) (f : ι → GF m) : GF m := l.foldr (fun i acc => f i * acc) 1
theorem sumL_cons (a l) (f : ι → GF m) : sumL (a :: l) f = f a + sumL l f := rfl
theorem prodL_cons (a l) (f : ι → GF m) : prodL (a :: l) f = f a * prodL l f := rfl

theorem sumL_add (l : List ι) (f g : ι → GF m) : sumL l (fun i => f i + g i) = sumL l f + sumL l g := by
  induction l with
  | nil => exact (GF.add_zero _).symm
  | cons a l ih => simp only [sumL_cons, ih]; grind

theorem sumL_mul (l : List ι) (c : GF m) (f : ι → GF m) : sumL l (fun i => c * f i) = c * sumL l f := by
  induction l with
  | nil => exact (GF.mul_zero _).symm
  | cons a l ih => simp only [sumL_cons, ih, GF.mul_add]

theorem sumL_zero {l : List ι} {f : ι → GF m} (h : ∀ i ∈ l, f i = 0) : sumL l f = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [sumL_cons, h a (by simp), ih fun i hi => h i (by simp [hi]), GF.add_zero]

theorem sumL_single {l : List ι} (hl : l.Nodup) {p} (hp : p ∈ l) {f : ι → GF m} (h : ∀ i, i ≠ p → f i = 0) :
    sumL l f = f p := by
  induction l with
  | nil => cases hp
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hl
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [sumL_cons, sumL_zero fun i hi => h i fun e => h1 (e ▸ hi), GF.add_zero]
    · rw [sumL_cons, ih h2 hp, h a fun e => h1 (e ▸ hp), GF.zero_add]

theorem prodL_one {l : List ι} {f : ι → GF m} (h : ∀ i, f i = 1) : prodL l f = 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [prodL_cons, h, ih, GF.mul_one]

theorem prodL_zero {l : List ι} {f : ι → GF m} {p} (hp : p ∈ l) (h : f p = 0) : prodL l f = 0 := by
  induction l with
  | nil => cases hp
  | cons a l ih =>
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [prodL_cons, h, GF.zero_mul]
    · rw [prodL_cons, ih hp, GF.mul_zero]

theorem sumOver_add {k} (f g : Fin k → GF m) : sumOver (fun i => f i + g i) = sumOver f + sumOver g := sumL_add ..
theorem sumOver_mul {k} (c : GF m) (f : Fin k → GF m) : sumOver (fun i => c * f i) = c * sumOver f := sumL_mul ..
theorem sumOver_congr {k} {f g : Fin k → GF m} (h : ∀ i, f i = g i) : sumOver f = sumOver g := congrArg _ (funext h)

/-! ## Fermat's little theorem -/

theorem prodL_perm {l l' : List ι} (h : l.Perm l') (f : ι → GF m) : prodL l f = prodL l' f := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [prodL_cons, prodL_cons, ih]
  | swap a b l => simp only [prodL_cons]; grind
  | trans _ _ h1 h2 => exact h1.trans h2

theorem prodL_scale (a : GF m) (l : List (GF m)) : prodL (l.map (a * ·)) id = a ^ l.length * prodL l id := by
  induction l with
  | nil => exact (GF.mul_one _).symm
  | cons b l ih =>
    simp only [List.map_cons, prodL_cons, ih, List.length_cons, GF.pow_succ, id]
    generalize a ^ l.length = u
    grind

theorem fermat [hF : GF.IsField m] {a : GF m} (h : a ≠ 0) : a ^ (2 ^ m - 1) = 1 := by
  have hne : ∀ l : List (GF m), (∀ x ∈ l, x ≠ 0) → prodL l id ≠ 0 := fun l hl => by
    induction l with
    | nil => exact (GF.zero_ne_one_of_pos hF.pos).symm
    | cons b l ih => exact GF.mul_ne_zero (hl b (by simp)) (ih fun x hx => hl x (by simp [hx]))
  obtain ⟨l, hn, hm, hl⟩ : ∃ l : List (GF m), l.Nodup ∧ (∀ x, x ∈ l ↔ x ≠ 0) ∧ l.length = 2 ^ m - 1 :=
    ⟨Enum.elems.erase 0, Enum.nodup.erase _, fun x => by simp [Enum.nodup.mem_erase_iff, Enum.complete],
      by rw [List.length_erase_of_mem (Enum.complete _), ← card_gf]; rfl⟩
  have hp : (l.map (a * ·)).Perm l := by
    rw [List.perm_ext_iff_of_nodup (nodup_map_of_inj hn fun _ _ => GF.mul_left_cancel h) hn]
    intro x
    simp only [List.mem_map, hm]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact GF.mul_ne_zero h hy
    · intro hx
      obtain ⟨b, hb⟩ := GF.exists_inv h
      have e : a * (b * x) = x := by rw [← GF.mul_assoc, hb, GF.one_mul]
      exact ⟨b * x, fun h0 => hx (by rw [← e, h0, GF.mul_zero]), e⟩
  refine GF.mul_right_cancel (hne l fun x => (hm x).1) ?_
  rw [← hl, ← prodL_scale, prodL_perm hp, GF.one_mul]

theorem pow_add (a : GF m) (i j : Nat) : a ^ (i + j) = a ^ i * a ^ j := by
  induction j with
  | zero => exact (GF.mul_one _).symm
  | succ j ih => rw [← Nat.add_assoc, GF.pow_succ, GF.pow_succ, ih, GF.mul_assoc]

theorem repeat_eq (a : GF m) (k : Nat) :
    Nat.repeat (fun x => (x * a) * (x * a)) k 1 * a = a ^ (2 ^ (k + 1) - 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have : 2 ^ (k + 1 + 1) - 1 = (2 ^ (k + 1) - 1) + (2 ^ (k + 1) - 1) + 1 := by
      have := Nat.two_pow_pos (k + 1)
      rw [Nat.pow_succ 2 (k + 1)]; omega
    rw [this, GF.pow_succ, pow_add, ← ih]; rfl

theorem _root_.Faest.GF.mul_inverse [hF : GF.IsField m] {a : GF m} (h : a ≠ 0) : a * a.inverse = 1 := by
  rw [GF.mul_comm, GF.inverse, repeat_eq, Nat.sub_add_cancel hF.pos, fermat h]

/-! ## Polynomial functions -/

/-- `f` is a polynomial of degree less than `n`. -/
def Deg (n : Nat) (f : GF m → GF m) : Prop := ∃ p : List (GF m), p.length ≤ n ∧ ∀ x, f x = evalLow p x

section
variable {n : Nat} {f g : GF m → GF m}
theorem Deg.mono {n'} (h : Deg n f) (hn : n ≤ n') : Deg n' f := h.imp fun _ h => ⟨Nat.le_trans h.1 hn, h.2⟩
theorem Deg.congr (h : Deg n f) (e : ∀ x, f x = g x) : Deg n g := funext e ▸ h
theorem Deg.zero : Deg n fun _ : GF m => 0 := ⟨[], Nat.zero_le _, fun _ => rfl⟩
theorem Deg.const (c : GF m) : Deg 1 fun _ => c :=
  ⟨[c], Nat.le_refl _, fun x => by simp only [evalLow_cons, evalLow_nil]; grind⟩
theorem Deg.add (h : Deg n f) (h' : Deg n g) : Deg n fun x => f x + g x := by
  obtain ⟨p, hp, e⟩ := h
  obtain ⟨q, hq, e'⟩ := h'
  exact ⟨addCoeffs p q, by rw [length_addCoeffs]; omega, fun x => by rw [evalLow_addCoeffs, ← e, ← e']⟩
theorem Deg.smul (h : Deg n f) (c : GF m) : Deg n fun x => c * f x := by
  obtain ⟨p, hp, e⟩ := h
  exact ⟨p.map (c * ·), by simpa using hp, fun x => by rw [evalLow_map_mul, ← e]⟩
theorem Deg.mulX (h : Deg n f) : Deg (n + 1) fun x => x * f x := by
  obtain ⟨p, hp, e⟩ := h
  exact ⟨0 :: p, by simpa using hp, fun x => by rw [evalLow_cons, ← e]; exact (GF.zero_add _).symm⟩
theorem Deg.mulLin (h : Deg n f) (a b : GF m) : Deg (n + 1) fun x => (a + x * b) * f x :=
  (((h.smul a).mono (Nat.le_succ _)).add (h.smul b).mulX).congr fun x => by grind
theorem Deg.pow (k : Nat) : Deg (k + 1) fun x : GF m => x ^ k := by
  induction k with
  | zero => exact Deg.const 1
  | succ k ih => exact ih.mulX.congr fun x => GF.mul_comm _ _
theorem Deg.sum (l : List ι) {f : ι → GF m → GF m} (h : ∀ i, Deg n (f i)) : Deg n fun x => sumL l (f · x) := by
  induction l with
  | nil => exact Deg.zero
  | cons a l ih => exact (h a).add ih
theorem Deg.prod (l : List ι) (a b : ι → GF m) : Deg (l.length + 1) fun x => prodL l fun i => a i + x * b i := by
  induction l with
  | nil => exact Deg.const 1
  | cons i l ih => exact ih.mulLin _ _
theorem Deg.prod' {l : List ι} (a b : ι → GF m) {p} (hp : p ∈ l) (h : b p = 0) :
    Deg l.length fun x => prodL l fun i => a i + x * b i := by
  induction l with
  | nil => cases hp
  | cons i l ih =>
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ((Deg.prod l a b).smul (a p)).congr fun x => by rw [prodL_cons, h, GF.mul_zero, GF.add_zero]
    · exact (ih hp).mulLin _ _

theorem evalLow_eq_sum (x : GF m) (n : Nat) (p : List (GF m)) (h : p.length ≤ n) :
    x * evalLow p x = sumOver fun d : Fin n => p.getD d 0 * x ^ (d.val + 1) := by
  induction p generalizing n with
  | nil => exact (GF.mul_zero x).trans (sumL_zero fun _ _ => GF.zero_mul _).symm
  | cons a p ih =>
    cases n with
    | zero => cases h
    | succ n =>
      have e (f : Fin (n + 1) → GF m) : sumOver f = f 0 + sumOver fun i : Fin n => f i.succ := by
        simp only [sumOver, List.finRange_succ, List.foldr_cons, List.foldr_map]
      rw [e, evalLow_cons]
      show x * (a + x * evalLow p x) = a * (1 * x) + sumOver fun i : Fin n => p.getD i 0 * (x ^ (i.val + 1) * x)
      rw [GF.mul_add, ih n (by simpa using h), ← sumOver_mul, GF.one_mul, GF.mul_comm x a]
      exact congrArg _ (sumOver_congr fun i => by rw [GF.mul_comm, GF.mul_assoc])

theorem Deg.coeffs (h : Deg (n + 1) f) : ∃ z : Fin n → GF m, ∀ x, f x = f 0 + sumOver fun d => z d * x ^ (d.val + 1) := by
  obtain ⟨p, hp, e⟩ := h
  refine ⟨fun d => p.tail.getD d 0, fun x => ?_⟩
  rw [← evalLow_eq_sum x n p.tail (by simp; omega), e, e]
  cases p <;> simp only [List.tail, evalLow_cons, evalLow_nil] <;> grind

theorem nodup_finRange (n : Nat) : (List.finRange n).Nodup := List.nodup_finRange n

variable [GF.IsField m]

theorem Deg.vanish (h : Deg n f) {pt : Fin n → GF m} (hi : ∀ i j, pt i = pt j → i = j) (h0 : ∀ i, f (pt i) = 0) (x) :
    f x = 0 := by
  obtain ⟨p, hp, e⟩ := h
  rw [e]
  refine evalLow_of_all_zero (fun a ha => Classical.byContradiction fun hne => ?_) x
  have := GF.roots_lt ⟨a, ha, hne⟩ (nodup_map_of_inj (nodup_finRange n) hi) fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    rw [← e, h0]
  simp at this; omega

theorem Deg.lagrange (h : Deg n f) {pt : Fin n → GF m} (hi : ∀ i j, pt i = pt j → i = j) :
    (sumOver fun p => (prodOver fun o => if o = p then 1 else pt o * (pt o + pt p).inverse) * f (pt p)) = f 0 := by
  let L (p : Fin n) (x : GF m) := prodL (List.finRange n) fun o =>
    (if o = p then 1 else pt o * (pt o + pt p).inverse) + x * if o = p then 0 else (pt o + pt p).inverse
  have hL (p) : Deg n (L p) := (Deg.prod' _ _ (List.mem_finRange p) (ite_eq_left rfl)).mono (by simp)
  have h1 (p) : L p (pt p) = 1 := prodL_one fun o => by
    split
    · rw [GF.mul_zero, GF.add_zero]
    · next hne => rw [← GF.add_mul]; exact GF.mul_inverse fun e => hne (hi _ _ (GF.add_eq_zero_iff.1 e))
  have h0 (p o) (hne : p ≠ o) : L p (pt o) = 0 :=
    prodL_zero (List.mem_finRange o) (by simp only [ite_eq_right (Ne.symm hne), GF.add_self])
  have := ((Deg.sum (List.finRange n) fun p => (hL p).smul (f (pt p))).add h).vanish hi (fun o => by
    show sumL _ (fun p => f (pt p) * L p (pt o)) + _ = _
    rw [sumL_single (nodup_finRange n) (List.mem_finRange o) fun p hp => by rw [h0 p o hp, GF.mul_zero],
      h1, GF.mul_one, GF.add_self]) 0
  refine Eq.trans (sumOver_congr fun p => ?_) (GF.add_eq_zero_iff.1 this)
  rw [GF.mul_comm]
  simp only [L, GF.zero_mul, GF.add_zero]
  rfl
end

/-! ## Shamir sharing -/

def shift {a b : Nat} (e : Fin a → Fin b → GF m) (v : Vector (Vector (GF m) b) a) : Vector (Vector (GF m) b) a :=
  Vector.ofFn fun d => Vector.ofFn fun c => v[d][c] + e d c

theorem shift_get {a b : Nat} (e : Fin a → Fin b → GF m) (v) (d : Fin a) (c : Fin b) :
    (shift e v)[d][c] = v[d][c] + e d c := by simp [shift]

theorem reg_shift {a b : Nat} (e : Fin a → Fin b → GF m) : Reg (shift e) :=
  Reg.vecMap (f := fun d (u : Vector (GF m) b) => Vector.ofFn fun c => u[c] + e d c) fun d =>
    Reg.vecMap (f := fun c u => u + e d c) fun _ => Reg.gf_add_right _

theorem sum_shift {a : Nat} (x y : GF m) (u z p : Fin a → GF m) (h : (sumOver fun d => z d * p d) = 1) :
    (x + sumOver fun d => (u d + (x + y) * z d) * p d) = y + sumOver fun d => u d * p d := by
  generalize he : x + y = e
  simp only [GF.add_mul, GF.mul_assoc, sumOver_add, sumOver_mul, h]
  rw [GF.mul_one, GF.add_comm _ e, ← GF.add_assoc, ← he, ← GF.add_assoc, GF.add_self, GF.zero_add]

theorem prodL_filter (l : List ι) (p : ι → Bool) (f : ι → GF m) :
    prodL (l.filter p) f = prodL l fun i => if p i then f i else 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, prodL_cons, ih, GF.one_mul]

variable (G : Group)

theorem weight_eq {k} {v : Fin k → G.Party} (hv : ∀ i j, v i = v j → i = j) (p) :
    G.weight ((List.finRange k).map v) (v p) =
      prodOver fun o => if o = p then 1 else G.point (v o) * (G.point (v o) + G.point (v p)).inverse := by
  have hn := nodup_map_of_inj (List.nodup_finRange k) hv
  have key (l : List G.Party) (hl : l.Nodup) (i) :
      G.weight l i = prodL l fun j => if j = i then 1 else G.point j * (G.point j + G.point i).inverse := by
    have hp : ((List.finRange G.n).filter (· ∈ l)).Perm l :=
      (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) hl).2 (by simp)
    rw [← prodL_perm hp, prodL_filter]
    refine congrArg (prodL _) (funext fun j => ?_)
    by_cases h1 : j ∈ l <;> by_cases h2 : j = i <;> simp [h1, h2]
  rw [key _ hn, prodL, List.foldr_map]
  refine congrArg (prodL _) (funext fun o => ?_)
  by_cases h : o = p
  · rw [ite_eq_left h, ite_eq_left (congrArg v h)]
  · rw [ite_eq_right h, ite_eq_right fun e => h (hv _ _ e)]

abbrev Coeffs := Vector G.Triple (G.t - 1)

def triple (k ξ : G.K) : G.Triple := #v[k, ξ, ξ ^ 3 + ξ * k]

theorem deal_eq {S : Sig} (k : G.K) : (G.deal k : Prog S _) = GF.random.bind fun ξ =>
    (Prog.vec (Prog.vec GF.random 3) (G.t - 1)).bind fun co => .pure (G.shareOf (triple G k ξ) co) := rfl

variable {G} (hn : G.n < 2 ^ G.C.P.lam)
include hn

theorem point_toNat (i : G.Party) : (G.point i).val.toNat = i.val + 1 :=
  Nat.mod_eq_of_lt (by have := i.isLt; omega)

theorem point_inj {i j : G.Party} (h : G.point i = G.point j) : i = j := by
  have := point_toNat hn i
  rw [h, point_toNat hn] at this
  exact Fin.ext (by omega)

theorem point_ne_zero (i : G.Party) : G.point i ≠ 0 := fun h => by
  have := point_toNat hn i
  simp [h] at this

variable [GF.IsField G.C.P.lam]

theorem sumOver_weight {k m : Nat} (ht : 0 < G.t) (hk : G.t ≤ k) (x : Vector G.K m) (co) {v : Fin k → G.Party}
    (hv : ∀ i j, v i = v j → i = j) (c : Nat) (hc : c < m) :
    (sumOver fun p => G.weight ((List.finRange k).map v) (v p) * (G.shareOf x co (v p))[c]) = x[c] := by
  have hd : Deg G.t fun y => x[c] + sumOver fun d : Fin (G.t - 1) => co[d][c] * y ^ (d.val + 1) :=
    ((Deg.const _).mono ht).add (Deg.sum _ fun d : Fin (G.t - 1) => ((Deg.pow _).smul _).mono (by omega))
  have := (hd.mono hk).lagrange (pt := fun p => G.point (v p)) fun i j h => hv _ _ (point_inj hn h)
  simp only [weight_eq G hv, Group.shareOf, Fin.getElem_fin, Vector.getElem_ofFn]
  refine Eq.trans this ((congrArg _ (sumL_zero fun d _ => ?_)).trans (GF.add_zero _))
  rw [GF.pow_succ, GF.mul_zero, GF.mul_zero]

/-- The weighted shares of `t` or more distinct parties sum to the secret. -/
theorem sumL_weight {m : Nat} (ht : 0 < G.t) {l : List G.Party} (hl : l.Nodup) (hk : G.t ≤ l.length)
    (x : Vector G.K m) (co) (c : Nat) (hc : c < m) :
    (sumL l fun i => G.weight l i * (G.shareOf x co i)[c]) = x[c] := by
  obtain ⟨k, v, hv, rfl⟩ : ∃ (k : Nat) (v : Fin k → G.Party), (∀ i j, v i = v j → i = j) ∧ l = (List.finRange k).map v :=
    ⟨l.length, fun p => l[p.val], fun i j h => Fin.ext ((List.Nodup.getElem_inj hl).1 h),
      List.ext_getElem (by simp) fun _ _ _ => by simp⟩
  rw [sumL, List.foldr_map]
  exact sumOver_weight hn ht (by simpa using hk) x co hv c hc

/-- Any `t` shares determine the secret. -/
theorem interpolate_shareOf (ht : 0 < G.t) (x : G.Triple) (co : Coeffs G) {v : Vector G.Party G.t}
    (hv : v.toList.Nodup) : G.interpolate v (fun p => G.shareOf x co v[p]) = x := by
  refine Vector.ext fun c hc => ?_
  have e : (List.finRange G.t).map (fun p => v[p]) = v.toList := List.ext_getElem (by simp) fun _ _ _ => by simp
  have := sumOver_weight hn ht (Nat.le_refl _) x co (v := fun p => v[p])
    (fun i j h => Fin.ext ((List.Nodup.getElem_inj (hi := by simp) (hj := by simp) hv).1 (by simpa using h))) c hc
  rw [e] at this
  exact (Vector.getElem_ofFn hc).trans this

/-- `w` reads only the shares of the parties in `l`. -/
def Local {β : Type} (l : List G.Party) (w : (G.Party → G.Triple) → β) : Prop :=
  ∀ a b, (∀ i ∈ l, a i = b i) → w a = w b

theorem exists_shift {l : List G.Party} (hl : l.length < G.t) :
    ∃ z : Fin (G.t - 1) → G.K, ∀ i ∈ l, (sumOver fun d => z d * G.point i ^ (d.val + 1)) = 1 := by
  obtain ⟨z, hz⟩ := ((Deg.prod l (fun _ => 1) fun i => (G.point i).inverse).mono
    (n' := G.t - 1 + 1) (by omega)).coeffs
  refine ⟨z, fun i hi => ?_⟩
  have h0 : (prodL l fun j => 1 + G.point i * (G.point j).inverse) = 0 :=
    prodL_zero hi (by rw [GF.mul_inverse (point_ne_zero hn i), GF.add_self])
  have h1 : (prodL l fun j => 1 + 0 * (G.point j).inverse) = 1 := prodL_one fun _ => by rw [GF.zero_mul, GF.add_zero]
  have := hz (G.point i)
  rw [h0, h1] at this
  exact (GF.add_eq_zero_iff.1 this.symm).symm

/-- Fewer than `t` shares are independent of the secret. -/
theorem avg_shareOf {l : List G.Party} (hl : l.length < G.t) {w} (hw : Local l w) (x y : G.Triple) :
    (avg fun co => w (G.shareOf x co)) = avg fun co => w (G.shareOf y co) := by
  obtain ⟨z, hz⟩ := exists_shift hn hl
  refine (reg_shift (fun d (c : Fin 3) => (x[c] + y[c]) * z d) fun co => w (G.shareOf x co)).symm.trans ?_
  refine avg_congr fun co => hw _ _ fun i hi => congrArg Vector.ofFn (funext fun c => ?_)
  simp only [shift_get]
  exact sum_shift _ _ _ _ _ (hz i hi)

end Thr.Shamir
end Faest

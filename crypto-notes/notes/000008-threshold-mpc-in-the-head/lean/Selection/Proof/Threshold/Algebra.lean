import Selection.Proof.Threshold.Basic
import Potluck.Threshold.Lagrange
/-! Vectors, Shamir sharing, tickets and MACs. -/
namespace Selection.Thr
open Faest
open Faest.GF (sumOver prodOver)
open Faest.Thr.Shamir hiding weight_eq point_inj point_ne_zero sumOver_weight sumL_weight Local avg_shareOf exists_shift
open Protocol
set_option linter.unusedSectionVars false

theorem get_ofFn {α : Type} {k} (f : Fin k → α) (i : Fin k) : (Vector.ofFn f)[i] = f i := Vector.getElem_ofFn _
theorem vext {α : Type} {k} {v w : Vector α k} (h : ∀ i : Fin k, v[i] = w[i]) : v = w := Vector.ext fun i hi => h ⟨i, hi⟩
theorem map_get {α β : Type} {k} (v : Vector α k) (f : α → β) (c : Fin k) : (v.map f)[c] = f v[c] := Vector.getElem_map ..

section
variable {m k : Nat} {ι : Type}

/-- `v + e · D` -/
def addMul (v : Vector (GF m) k) (e : GF m) (D : Vector (GF m) k) : Vector (GF m) k := .ofFn fun j => v[j] + e * D[j]

section
variable (v w D : Vector (GF m) k) (e : GF m)
theorem plus_nat (i) (h : i < k) : (plus v w)[i] = v[i] + w[i] := Vector.getElem_zipWith _
theorem addMul_nat (i) (h : i < k) : (addMul v e D)[i] = v[i] + e * D[i] := Vector.getElem_ofFn _
theorem zeros_nat (i) (h : i < k) : (zeros : Vector (GF m) k)[i] = 0 := Vector.getElem_replicate _
theorem plus_get (i : Fin k) : (plus v w)[i] = v[i] + w[i] := plus_nat ..
theorem addMul_get (i : Fin k) : (addMul v e D)[i] = v[i] + e * D[i] := addMul_nat ..
theorem zeros_get (i : Fin k) : (zeros : Vector (GF m) k)[i] = 0 := zeros_nat ..
theorem plus_zeros : plus v zeros = v := vext fun _ => by rw [plus_get, zeros_get, GF.add_zero]
theorem plus_comm : plus v w = plus w v := vext fun _ => by rw [plus_get, plus_get, GF.add_comm]
theorem zeros_plus : plus zeros v = v := by rw [plus_comm, plus_zeros]
theorem plus_cancel : plus v (plus v w) = w := vext fun _ => by rw [plus_get, plus_get, ← GF.add_assoc, GF.add_self, GF.zero_add]
theorem addMul_zero : addMul v 0 D = v := vext fun _ => by rw [addMul_get, GF.zero_mul, GF.add_zero]
theorem cancel {a b c : GF m} (h : a + c = b + c) : a = b := by grind
variable {v w D e}
theorem addMul_inj (h : addMul v e D = addMul w e D) : v = w :=
  vext fun i => cancel (by rw [← addMul_get v D e, ← addMul_get, h])
theorem plus_inj (h : plus v D = plus w D) : v = w := vext fun i => cancel (by rw [← plus_get v D, ← plus_get, h])
end
theorem reg_right (a : Vector (GF m) k) : Reg (plus · a) := Reg.of_inj fun _ _ => plus_inj
theorem reg_left (a : Vector (GF m) k) : Reg (plus a) := (reg_right a).congr fun _ => plus_comm _ _

theorem foldr_get (l : List ι) (f : ι → Vector (GF m) k) (b) (c : Fin k) :
    ((l.map f).foldr plus b)[c] = sumL l (fun i => (f i)[c]) + b[c] := by
  induction l with
  | nil => exact (GF.zero_add _).symm
  | cons a l ih => rw [List.map_cons, List.foldr_cons, plus_get, ih, sumL_cons, GF.add_assoc]

theorem sumL_congr {l : List ι} {f g : ι → GF m} (h : ∀ i ∈ l, f i = g i) : sumL l f = sumL l g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [sumL_cons, sumL_cons, h a (by simp), ih fun i hi => h i (by simp [hi])]

theorem sumOver_zero : sumOver (fun _ : Fin k => (0 : GF m)) = 0 := sumL_zero fun _ _ => rfl
theorem sumOver_single (h : Fin k) (f : Fin k → GF m) : sumOver (fun i => if i = h then f i else 0) = f h :=
  (sumL_single (List.nodup_finRange k) (List.mem_finRange h) fun _ e => ite_eq_right e).trans (ite_eq_left rfl)
theorem sumOver_last (f : Fin (k + 1) → GF m) : sumOver f = (sumOver fun i : Fin k => f i.castSucc) + f (Fin.last k) := by
  have (l : List (Fin k)) : ((l.map Fin.castSucc ++ [Fin.last k]).foldr (fun i acc => f i + acc) 0) =
      l.foldr (fun i acc => f i.castSucc + acc) 0 + f (Fin.last k) := by
    induction l with
    | nil => exact (GF.add_zero _).trans (GF.zero_add _).symm
    | cons a l ih => simp only [List.map_cons, List.cons_append, List.foldr_cons, ih, GF.add_assoc]
  rw [sumOver, List.finRange_succ_last]; exact this _

theorem ip_plus (x y z : Vector (GF m) k) : ip (plus x y) z = ip x z + ip y z := by
  simp only [ip, plus_get, GF.add_mul, sumOver_add]
theorem ip_addMul (r x y : Vector (GF m) k) (e) : ip r (addMul x e y) = ip r x + e * ip r y := by
  have aux (r p x : GF m) : r * (p + e * x) = r * p + e * (r * x) := by grind
  simp only [ip, addMul_get, aux, sumOver_add, sumOver_mul]
theorem ip_unit (i : Fin k) (e) (z : Vector (GF m) k) : ip (.ofFn fun j => if j = i then e else 0) z = e * z[i] := by
  rw [← sumOver_single i fun j => e * z[j]]
  exact sumOver_congr fun j => by rw [get_ofFn]; split; rfl; exact GF.zero_mul _
theorem ip_two (x : Vector (GF m) (k + 2)) (a : Vector (GF m) k) (Y : Vector (GF m) 2) :
    ip x (a ++ Y) = (sumOver fun j : Fin k => x[j.val] * a[j]) + x[k] * Y[0] + x[k + 1] * Y[1] := by
  rw [ip, sumOver_last, sumOver_last]
  congr 2
  · exact sumOver_congr fun j => by simp
  · simp
  · simp

theorem sumL_filter (l : List ι) (p : ι → Bool) (f : ι → GF m) : sumL (l.filter p) f = sumL l fun i => if p i then f i else 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, sumL_cons, ih, GF.zero_add]

theorem sumL_sym (l : List ι) {e : ι → ι → GF m} (hs : ∀ i j, e i j = e j i) (hd : ∀ i, e i i = 0) :
    (sumL l fun i => sumL l (e i)) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sumL_cons, sumL_add, ih, hd, fun i => hs i a, GF.zero_add, GF.add_zero]; exact GF.add_self _

theorem sumL_pick [DecidableEq ι] {l : List ι} (hl : l.Nodup) {i} (hi : i ∈ l) (f : ι → GF m) :
    sumL l f = f i + sumL (l.filter (· ≠ i)) f := by
  have := sumL_single hl hi (f := fun j => if j = i then f j else 0) fun j h => ite_eq_right h
  rw [ite_eq_left rfl] at this
  rw [sumL_filter, ← this, ← sumL_add]
  refine congrArg _ (funext fun j => ?_)
  by_cases h : j = i <;> simp [h, GF.zero_add, GF.add_zero]

/-- Symmetric masks cancel, so the last answer is the total plus the others. -/
theorem last_answer [DecidableEq ι] {l : List ι} (hl : l.Nodup) {i} (hi : i ∈ l) (x : ι → GF m) {e : ι → ι → GF m}
    (hs : ∀ i j, e i j = e j i) : sumL (l.filter (· ≠ i)) (e i) + x i =
      (sumL (l.filter (· ≠ i)) fun j => sumL (l.filter (· ≠ j)) (e j) + x j) + sumL l x := by
  have h := sumL_pick hl hi fun j => sumL (l.filter (· ≠ j)) (e j) + x j
  have z : (sumL l fun j => sumL (l.filter (· ≠ j)) (e j)) = 0 := by
    simp only [sumL_filter]
    exact sumL_sym l (fun i j => by rw [hs i j]; by_cases h : i = j <;> simp [h, Ne.symm]) (by simp)
  rw [sumL_add, z, GF.zero_add] at h
  rw [h]; exact aux _ _
where aux (a b : GF m) : a = b + (a + b) := by rw [GF.add_comm a, ← GF.add_assoc, GF.add_self, GF.zero_add]
end

variable {G : Protocol} {k : Nat}

theorem members_nodup (Q : G.Quorum) : (G.members Q).Nodup := (List.nodup_finRange _).filter _
theorem mem_members {Q : G.Quorum} {i} : i ∈ G.members Q ↔ Q[i] = true := by simp [members]
theorem mem_peers {Q i j} : j ∈ G.peers Q i ↔ j ∈ G.members Q ∧ j ∉ G.corrupt ∧ j ≠ i := by simp [peers]
theorem quorum_iff {sid Q} : G.isQuorum sid Q = true ↔ G.t ≤ (G.members Q).length ∧ ∀ i ∈ G.members Q, i ∈ sid.signers := by
  simp [isQuorum]
theorem pair_eq {i j a b : G.Party} : G.pair i j = G.pair a b ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  simp only [pair, Fin.le_def]; split <;> split <;> simp only [Prod.mk.injEq, Fin.ext_iff] <;> omega
theorem pair_comm (i j : G.Party) : G.pair i j = G.pair j i := pair_eq.2 (.inr ⟨rfl, rfl⟩)

theorem phi_addMul (ch) (x y : G.S.Table) (e) :
    G.S.phi ch (addMul x e y) = List.zipWith (· + e * ·) (G.S.phi ch x) (G.S.phi ch y) := by
  cases ch with
  | none => rfl
  | some c =>
    simp only [Scheme.phi, Option.elim_some, List.zipWith_map, List.zipWith_self]
    exact List.map_congr_left fun r _ => ip_addMul r x y e

/-! ## Shamir sharing -/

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

theorem interpolate_get (l : List G.Party) (sh : G.Party → Vector G.K k) (c : Fin k) :
    (G.interpolate l sh)[c] = sumL l fun i => G.weight l i * (sh i)[c] := by
  simp only [interpolate, foldr_get, map_get, zeros_get, GF.add_zero]

theorem interpolate_congr {l : List G.Party} {a b : G.Party → Vector G.K k} (h : ∀ i ∈ l, a i = b i) :
    G.interpolate l a = G.interpolate l b := by
  unfold interpolate; rw [List.map_congr_left fun i hi => by rw [h i hi]]

theorem share_eq {T : Sig} (x : Vector G.K k) : (G.share x : Prog T _) =
    (Prog.vec (Prog.vec GF.random k) (G.t - 1)).bind fun r => .pure (G.shareOf x r) := rfl

/-- `z` are the higher coefficients of `vanishing`. -/
structure Van (z : Fin (G.t - 1) → G.K) : Prop where
  eq : ∀ i, G.vanishing i = 1 + sumOver fun d => z d * G.point i ^ (d.val + 1)
  zero : ∀ i ∈ G.corrupt, G.vanishing i = 0

def bump (z : Fin (G.t - 1) → G.K) (D : Vector G.K k) (r : Vector (Vector G.K k) (G.t - 1)) :=
  Vector.ofFn fun d : Fin (G.t - 1) => addMul r[d] (z d) D

theorem bump_inj {z} {D : Vector G.K k} {r r'} (h : bump z D r = bump z D r') : r = r' :=
  vext fun d => by
    have : (bump z D r)[d] = (bump z D r')[d] := by rw [h]
    rw [bump, bump, get_ofFn, get_ofFn] at this; exact addMul_inj this

theorem shareOf_bump {z} (hz : Van z) (x D : Vector G.K k) (r i) :
    G.shareOf (plus x D) (bump z D r) i = addMul (G.shareOf x r i) (G.vanishing i) D := by
  refine vext fun c => ?_
  have aux (r z D p : G.K) : (r + z * D) * p = r * p + D * (z * p) := by grind
  rw [addMul_get, shareOf, shareOf, get_ofFn, get_ofFn, hz.eq, plus_get]
  simp only [bump, get_ofFn, addMul_get, aux, sumOver_add, sumOver_mul]
  exact (by intros; grind : ∀ x D r z : G.K, x + D + (r + D * z) = x + r + (1 + z) * D) _ _ _ _

variable (hG : G.Valid)
include hG

theorem exists_van (hc : G.corrupt.length < G.t) : ∃ z : Fin (G.t - 1) → G.K, Van z := by
  have := hG.isField
  obtain ⟨z, hz⟩ := ((Deg.prod G.corrupt (fun _ => 1) fun i => (G.point i).inverse).mono (n' := G.t - 1 + 1) (by omega)).coeffs
  have h1 : (prodL G.corrupt fun j => 1 + 0 * (G.point j).inverse) = 1 := prodL_one fun _ => by rw [GF.zero_mul, GF.add_zero]
  rw [h1] at hz
  exact ⟨z, fun i => hz (G.point i), fun i hi => prodL_zero (f := fun j => 1 + G.point i * (G.point j).inverse) hi
    (by rw [GF.mul_inverse (hG.nonzero i), GF.add_self])⟩

theorem sumOver_weight {n : Nat} (ht : 0 < G.t) (hk : G.t ≤ n) (x : Vector G.K k) (co) {v : Fin n → G.Party}
    (hv : ∀ i j, v i = v j → i = j) (c : Fin k) :
    (sumOver fun p => G.weight ((List.finRange n).map v) (v p) * (G.shareOf x co (v p))[c]) = x[c] := by
  have := hG.isField
  have hd : Deg G.t fun y => x[c] + sumOver fun d : Fin (G.t - 1) => co[d][c] * y ^ (d.val + 1) :=
    ((Deg.const _).mono ht).add (Deg.sum _ fun d : Fin (G.t - 1) => ((Deg.pow _).smul _).mono (by omega))
  have := (hd.mono hk).lagrange (pt := fun p => G.point (v p)) fun i j h => hv _ _ (hG.distinct _ _ h)
  simp only [weight_eq hv, shareOf, get_ofFn]
  refine Eq.trans this ((congrArg _ (sumL_zero fun d _ => ?_)).trans (GF.add_zero _))
  rw [GF.pow_succ, GF.mul_zero, GF.mul_zero]

/-- The weighted shares of `t` or more distinct holders sum to the secret. -/
theorem sumL_weight (ht : 0 < G.t) {l : List G.Party} (hl : l.Nodup) (hk : G.t ≤ l.length) (x : Vector G.K k) (co) (c : Fin k) :
    (sumL l fun i => G.weight l i * (G.shareOf x co i)[c]) = x[c] := by
  obtain ⟨n, v, hv, rfl⟩ : ∃ (n : Nat) (v : Fin n → G.Party), (∀ i j, v i = v j → i = j) ∧ l = (List.finRange n).map v :=
    ⟨l.length, fun p => l[p.val], fun i j h => Fin.ext ((List.Nodup.getElem_inj hl).1 h),
      List.ext_getElem (by simp) fun _ _ _ => by simp⟩
  rw [sumL, List.foldr_map]
  exact sumOver_weight hG ht (by simpa using hk) x co hv c

theorem interpolate_shareOf (ht : 0 < G.t) {l : List G.Party} (hl : l.Nodup) (hk : G.t ≤ l.length) (x : Vector G.K k) (co) :
    G.interpolate l (G.shareOf x co) = x := vext fun c => by rw [interpolate_get, sumL_weight hG ht hl hk]

omit hG

/-! ## Tickets -/

theorem eval_ticket (a) (v : Vector (Coins G) G.n) (Y) : G.eval (G.ticket a v) Y = a ++ v.map (G.mac · a Y) := by
  refine Vector.ext fun i hi => ?_
  rw [eval, Vector.getElem_ofFn]
  dsimp only
  unfold ticket
  rw [Vector.getElem_append_left (show i < G.S.k + G.n + G.n by omega), Vector.getElem_append_left hi]
  split
  · rw [Vector.getElem_append_left ‹i < _›, Vector.getElem_append_left ‹i < _›, GF.add_zero]
  · simp only [Vector.getElem_append, ‹¬i < _›, show i + G.n < G.S.k + G.n + G.n by omega, show ¬i + G.n < G.S.k + G.n by omega,
      show ¬i + G.n + G.n < G.S.k + G.n + G.n by omega, dite_true, dite_false, Vector.getElem_map, Nat.add_sub_add_right]
    rw [mac, mac, ip_two, ip_two, zeros_nat, zeros_nat]
    exact (by intros; grind : ∀ β s a b u v : G.K, β + (s + a * 0 + b * 0) + (u * a + v * b) = β + (s + a * u + b * v)) _ _ _ _ _ _

theorem eval_lin (s D : G.Ticket) (e Y) : G.eval (addMul s e D) Y = addMul (G.eval s Y) e (G.eval D Y) := by
  refine vext fun c => ?_
  rw [addMul_get]
  unfold eval
  rw [get_ofFn, get_ofFn, get_ofFn]
  simp only [addMul_nat]
  split
  · simp only [GF.add_zero]
  · exact aux ..
where aux (s t r a b c u v e : G.K) :
    s + e * a + (u * (t + e * b) + v * (r + e * c)) = s + (u * t + v * r) + e * (a + (u * b + v * c)) := by grind

theorem ticket_congr (a) {b c : Vector (Coins G) G.n} (h : ∀ i : G.Party, b[i].δ = c[i].δ ∧ b[i].β = c[i].β) :
    G.ticket a b = G.ticket a c := by
  have e {β : Type} (f : Coins G → β) (hf : ∀ x y : Coins G, x.δ = y.δ → x.β = y.β → f x = f y) : b.map f = c.map f :=
    vext fun i => by rw [map_get, map_get]; exact hf _ _ (h i).1 (h i).2
  unfold ticket
  rw [e (G.mac · a zeros) fun x y p q => by simp only [mac, p, q], e (·.δ[G.S.k]) fun x y p _ => by simp only [p],
    e (·.δ[G.S.k + 1]) fun x y p _ => by simp only [p]]

end Selection.Thr

import IncrementalProofs.SyndromeDistance
import IncrementalProofs.SyndromeExtension
import IncrementalProofs.SumcheckChain
/-! B^(n lam) and K^(n lam) as n blocks; low-degree extensions of maps; LIN and SC on blocks. -/
open Classical Finset
set_option linter.unusedSectionVars false
namespace IncrementalProofs
open Frag

abbrev Blk (lam : ℕ) := Fin lam → Bool
def Pt (X : Type) (lam : ℕ) : ℕ → Type
  | 0 => Unit
  | n+1 => (Fin lam → X) × Pt X lam n
abbrev Row (lam n : ℕ) := Pt Bool lam n
noncomputable instance Pt.fin (X : Type) [Fintype X] (lam : ℕ) : ∀ n, Fintype (Pt X lam n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeProd _ _ _ (Pt.fin X lam n)
instance Pt.ne (K : Type) [Zero K] (lam : ℕ) : ∀ n, Nonempty (Pt K lam n)
  | 0 => ⟨()⟩
  | n+1 => (Pt.ne K lam n).elim fun p => ⟨(0, p)⟩

def bits (lam : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => lam + bits lam n
theorem bits_eq (lam : ℕ) : ∀ n, bits lam n = n * lam
  | 0 => by simp [bits]
  | n+1 => by rw [bits, bits_eq lam n]; ring

variable {X : Type} {lam : ℕ}
def toB : ∀ n, Pt X lam n → Fin (bits lam n) → X
  | 0, _ => Fin.elim0
  | n+1, p => Fin.append p.1 (toB n p.2)
def ofB : ∀ n, (Fin (bits lam n) → X) → Pt X lam n
  | 0, _ => ()
  | n+1, x => (fun i => x (Fin.castAdd _ i), ofB n fun i => x (Fin.natAdd lam i))
theorem of_to : ∀ n (p : Pt X lam n), ofB n (toB n p) = p
  | 0, _ => rfl
  | n+1, p => Prod.ext (funext fun i => Fin.append_left _ _ i) (by
      show ofB n (fun i => Fin.append p.1 (toB n p.2) (Fin.natAdd lam i)) = _
      simp only [Fin.append_right]; exact of_to n p.2)
theorem to_of : ∀ n (x : Fin (bits lam n) → X), toB n (ofB n x) = x
  | 0, x => funext fun i => i.elim0
  | n+1, x => by
      show Fin.append _ (toB n (ofB n _)) = _
      rw [to_of n]; exact Fin.append_castAdd_natAdd
def eB (X : Type) (lam n : ℕ) : Pt X lam n ≃ (Fin (bits lam n) → X) := ⟨toB n, ofB n, of_to n, to_of n⟩

variable {K : Type} [Field K] [Fintype K]
def eqn : ∀ n, Pt K lam n → Row lam n → K
  | 0, _, _ => 1
  | n+1, r, y => eqw r.1 y.1 * eqn n r.2 y.2
def bvn : ∀ n, Row lam n → Pt K lam n
  | 0, _ => ()
  | n+1, y => (bv y.1, bvn n y.2)
theorem eqn_toB : ∀ n (r : Pt K lam n) (y : Row lam n), eqn n r y = eqw (toB n r) (toB n y)
  | 0, _, _ => by
      show _ = ∏ i : Fin 0, _
      simp [eqn]
  | n+1, r, y => by
      show _ = ∏ i : Fin (lam + bits lam n), _
      rw [Fin.prod_univ_add, eqn, eqn_toB n]
      simp [toB, eqw]
theorem toB_bvn : ∀ n (y : Row lam n), toB n (bvn n y : Pt K lam n) = bv (toB n y)
  | 0, _ => funext fun i => i.elim0
  | n+1, y => by
      funext i
      refine Fin.addCases (m := lam) (n := bits lam n) (fun i => ?_) (fun i => ?_) i
      · simp [toB, bvn, bv]
      · simp [toB, bvn, bv, toB_bvn n]
theorem ofB_bv (n) (y : Row lam n) : (ofB n (bv (toB n y)) : Pt K lam n) = bvn n y := by
  rw [← toB_bvn, of_to]

variable {V : Type} [AddCommGroup V] [Module K V]
def ip {Y : Type} [Fintype Y] (W : Y → K) (u : Y → V) : V := ∑ y, W y • u y
theorem ip_eqn (n) (r : Pt K lam n) (u : Row lam n → V) :
    ip (eqn n r) u = ext (fun y => u (ofB n y)) (toB n r) := by
  unfold ip ext; rw [← (eB Bool lam n).sum_comp]
  exact sum_congr rfl fun y _ => by simp only [eB, Equiv.coe_fn_mk, of_to, eqn_toB]

/-- multilinear extension of a weight on the cube -/
noncomputable def mle {n : ℕ} (W : Row lam n → K) : Pt K lam n → K := fun p => ip (eqn n p) W
theorem mle_bvn {n : ℕ} (W : Row lam n → K) (y) : mle W (bvn n y) = W y := by
  rw [mle, ip_eqn, toB_bvn, ext_bv, of_to]
/-- total degree ≤ D -/
def Deg (D : ℕ) {n : ℕ} (W : Pt K lam n → K) : Prop := TDeg D fun x => W (ofB n x)
theorem deg_mle {n : ℕ} (W : Row lam n → K) : Deg (n * lam) (mle W) := by
  unfold Deg mle
  simp only [ip_eqn, to_of, ext, eqw, smul_eq_mul]
  refine TDeg.sum _ fun y _ => ?_
  refine (TDeg.mul (TDeg.prod _ (fun _ => 1) fun i _ => ?_) (TDeg.const (D := 0) _)).mono
    (by simp [bits_eq])
  split_ifs
  · exact TDeg.var i
  · simpa [sub_eq_add_neg] using (TDeg.const 1).add ((TDeg.var (K := K) i).cmul (-1))

/-- an extension of the row map f to K-points, every coordinate of degree ≤ d+1 -/
structure PM (K : Type) [Field K] (d : ℕ) {lam n' n : ℕ} (f : Row lam n' → Row lam n) where
  fx : Pt K lam n' → Pt K lam n
  agree : ∀ y, fx (bvn n' y) = bvn n (f y)
  deg : ∀ i, Deg (d+1) fun p => toB n (fx p) i

theorem Deg.comp {D d n' n : ℕ} {f : Row lam n' → Row lam n} {W : Pt K lam n → K} (h : Deg D W)
    (φ : PM K d f) : Deg (D * (d+1)) fun p => W (φ.fx p) := by
  have := TDeg.comp h φ.deg
  simp only [of_to] at this; exact this
theorem Deg.snd {D n : ℕ} {W : Pt K lam n → K} (h : Deg D W) :
    Deg D fun p : Pt K lam (n+1) => W p.2 := by
  have := TDeg.comp (κ := Fin (bits lam (n+1))) h (ph := fun x i => x (Fin.natAdd lam i))
    fun i => TDeg.var _
  rwa [mul_one] at this
theorem deg_fst {d n : ℕ} (i) : Deg (d+1) fun p : Pt K lam (n+1) => p.1 i :=
  (TDeg.var (ι := Fin (bits lam (n+1))) (Fin.castAdd _ i)).mono (by omega)
theorem deg_co {d n : ℕ} (i) : Deg (d+1) fun p : Pt K lam n => toB n p i := by
  unfold Deg; simp only [to_of]; exact (TDeg.var i).mono (by omega)
theorem deg_pair {D n' n : ℕ} {a : Pt K lam n' → Fin lam → K} {b : Pt K lam n' → Pt K lam n}
    (ha : ∀ i, Deg D fun p => a p i) (hb : ∀ i, Deg D fun p => toB n (b p) i) (i) :
    Deg D fun p => toB (n+1) (a p, b p) i := by
  refine Fin.addCases (m := lam) (n := bits lam n) (fun i => ?_) (fun i => ?_) i
  · simpa only [toB, Fin.append_left] using ha i
  · simpa only [toB, Fin.append_right] using hb i

/-- id x f -/
def PM.up {d n' n : ℕ} {f : Row lam n' → Row lam n} (φ : PM K d f) :
    PM K d (n' := n'+1) (n := n+1) fun p => (p.1, f p.2) where
  fx p := (p.1, φ.fx p.2)
  agree y := Prod.ext rfl (φ.agree y.2)
  deg := deg_pair deg_fst fun i => (φ.deg i).snd

/-- an extension of h : B^(n lam) → B^lam -/
structure PH (K : Type) [Field K] (d : ℕ) {lam n : ℕ} (h : Row lam n → Blk lam) where
  hx : Pt K lam n → Fin lam → K
  agree : ∀ y, hx (bvn n y) = bv (h y)
  deg : ∀ i, Deg (d+1) fun p => hx p i
/-- y ↦ (h(y),y) -/
def PH.graph {d n : ℕ} {h : Row lam n → Blk lam} (φ : PH K d h) :
    PM K d (n := n+1) fun y => (h y, y) where
  fx p := (φ.hx p, p)
  agree y := Prod.ext (φ.agree y) rfl
  deg := deg_pair φ.deg deg_co
/-- (d,y) ↦ (d+h(y),y) -/
def PH.shear [CharP K 2] {d n : ℕ} {h : Row lam n → Blk lam} (φ : PH K d h) :
    PM K d (n' := n+1) (n := n+1) fun p => (fun i => xor (p.1 i) (h p.2 i), p.2) where
  fx p := (fun i => p.1 i + φ.hx p.2 i, p.2)
  agree y := Prod.ext (funext fun i => by
    show bv y.1 i + φ.hx (bvn n y.2) i = bv (fun i => xor (y.1 i) (h y.2 i)) i
    rw [φ.agree]; simp only [bv]
    by_cases a : y.1 i = true <;> by_cases b : h y.2 i = true <;> simp [a, b, CharTwo.add_self_eq_zero]) rfl
  deg := deg_pair (fun i => TDeg.add (deg_fst i) (φ.deg i).snd) fun i => (deg_co i).snd

variable {ε : ℝ}
theorem dens_equiv {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (p : B → Prop) :
    dens (fun a => p (e a)) = dens p := by
  unfold dens
  rw [Fintype.card_congr e]; congr 2
  exact card_equiv e (by simp)
theorem sz_blk {n : ℕ} (h : ((n * lam : ℕ) : ℝ) / Fintype.card K ≤ ε) {u v : Row lam n → V} (huv : u ≠ v) :
    dens (fun r : Pt K lam n => ip (eqn n r) u = ip (eqn n r) v) ≤ ε := by
  simp only [ip_eqn]
  refine (dens_equiv (eB K lam n) fun r => ext (fun y => u (ofB n y)) r =
    ext (fun y => v (ofB n y)) r).trans_le ((dens_ext_eq fun e => huv ?_).trans (by rwa [bits_eq]))
  funext y; simpa [of_to] using congrFun e (toB n y)

/-- LIN on blocks -/
noncomputable def linR (D n : ℕ) (W : Pt K lam n → K) (z : V) : Frag (Pt K lam n × V) :=
  (lin D _ (fun x => W (ofB n x)) z).bind fun o => ret (ofB n o.1, o.2)
theorem linR_tight {D n : ℕ} (hε : ((D:ℝ)+1) / Fintype.card K ≤ ε) {W : Pt K lam n → K} (hW : Deg D W)
    (z : V) (u : Row lam n → V) : TightAt ε (linR D n W z) (ip (fun y => W (bvn n y)) u = z)
      (fun o => ip (eqn n o.1) u = o.2) := by
  refine TightAt.map _ ?_
  simp only [ip_eqn, to_of]
  convert lin_tight hε _ _ hW.indDeg z (fun y => u (ofB n y)) using 2
  unfold ip wsum; rw [← (eB Bool lam n).sum_comp]
  exact sum_congr rfl fun y _ => by simp only [eB, Equiv.coe_fn_mk, of_to, ofB_bv]
theorem fresh_coinDm (hε : 0 ≤ ε) (k : ℕ) : ∀ (a : ℕ) (h : k ≤ a) (Q : (Fin k → K) → Prop),
    Fresh ε k Q → CoinDm ε a fun x => Q fun i => x (Fin.castLE h i) := by
  induction k with
  | zero => exact fun a _ Q hQ => coinDm_true hε a _ fun x => by convert (show Q Fin.elim0 from hQ)
  | succ k ih =>
    intro a h Q hQ
    obtain ⟨a, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [CoinDm]; rw [Fresh] at hQ
    refine le_trans (dens_mono ?_) hQ
    intro r hr hf
    refine absurd ?_ hr
    have e : ∀ x : Fin a → K, (fun i => (Fin.cons r x : Fin (a+1) → K) (Fin.castLE h i)) =
        Fin.cons r fun i : Fin k => x (Fin.castLE (by omega) i) := fun x => by
      funext i; refine Fin.cases rfl (fun i => rfl) i
    simp only [e]
    exact ih a (by omega) _ hf
theorem linR_fresh (hε : 0 ≤ ε) (D n : ℕ) (W : Pt K lam (n+1) → K) (z : V) (Q) (h : Fresh ε lam Q) :
    Dm ε (fun o => Q o.1.1) (linR D (n+1) W z) :=
  Dm.bind (fun _ ho => ho) (lin_coins _ _ _ _ (fresh_coinDm hε lam _ (Nat.le_add_right _ _) Q h))

/-- SC(U,q,0,(1+rho_i,rho_i),0) on blocks -/
noncomputable def scR {V' : Type} [AddCommGroup V'] [Module K V'] (q : V → V') (n : ℕ) (ρ : Pt K lam n) :
    Frag (Pt K lam n × V) :=
  (sc0 q _ (fun i => ln (toB n ρ i)) 0).bind fun o => ret (ofB n o.1, o.2)
theorem scR_tight {V' : Type} [AddCommGroup V'] [Module K V'] {q : V → V'} (hq : Quad K q)
    (hε : (2:ℝ) / Fintype.card K ≤ ε) (n : ℕ) (ρ : Pt K lam n) (U : Row lam n → V) :
    TightAt ε (scR q n ρ) (ip (eqn n ρ) (fun t => q (U t)) = 0) (fun o => ip (eqn n o.1) U = o.2) := by
  refine TightAt.map _ ?_
  simp only [ip_eqn, to_of]
  exact sc0_tight hε hq _ _ 0 (fun y => U (ofB n y))

/-- the outputs are one point r and the values of the tables u i at r -/
def PostEq {K I M : Type} [Field K] [AddCommGroup M] [Module K M] {lam n : ℕ} (u : I → Row lam n → M)
    (o : I → Pt K lam n × M) : Prop :=
  ∃ r, o = fun i => (r, ip (eqn n r) (u i))
#print axioms linR_tight
#print axioms linR_fresh
#print axioms scR_tight
end IncrementalProofs

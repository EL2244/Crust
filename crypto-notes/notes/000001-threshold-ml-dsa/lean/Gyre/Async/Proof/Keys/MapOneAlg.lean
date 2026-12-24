import Gyre.Async.Proof.Keys.GoodFits
import Gyre.Async.Proof.Keys.MapDef
open Gyre.Async.Arith.Forms Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L]

theorem nth_map {S T : Type} [AddCommGroup S] [Module Fq S] [AddCommGroup T] [Module Fq T] (φ : S →ₗ[Fq] T) {n : ℕ}
    (v : Fin n → S) (i : ℕ) : nth (φ ∘ v) i = φ (nth v i) := by
  unfold nth; split_ifs <;> simp
theorem keyOf_map {S T : Type} [AddCommGroup S] [Module Fq S] [AddCommGroup T] [Module Fq T] (φ : S →ₗ[Fq] T)
    (a a2 : Fin 5640 → S) (cube : Fin 5640 → Fq) :
    (Forms.keyOf a a2 cube).map (fun y => (φ ∘ y.1, φ ∘ y.2)) = Forms.keyOf (φ ∘ a) (φ ∘ a2) cube := by
  unfold Forms.keyOf
  cases passing 5632 (cube · ≠ 0) with
  | none => rfl
  | some place =>
    simp only [Option.map_some]
    congr 1
    refine Prod.ext (funext fun c => ?_) (funext fun c => ?_) <;>
      simp only [Function.comp_apply, map_add, map_nsmul, map_smul, map_sub, nth_map]

variable (p : Game.Setup L)
def scal (x : Wire → V L) : Wire → Fin 3584 → Fq := fun w i => p.sc (x w i)
theorem lift_ev (φ : Sv) (x : Wire → V L) : (p.lift φ).ev x = algebraMap Fq (V L) (Sc.ev (scal p x) φ) := by
  show algebraMap Fq (V L) (φ.1 _) + algebraMap Fq (V L) φ.2 = _
  rw [← map_add]
  rfl
theorem spread_ev {n : ℕ} (v : Fin n → Sv) (x : Wire → V L) :
    (p.spread v).ev x = vec fun i => Sc.ev (scal p x) (v i) := by
  have hc : (p.spread v).cst = vec fun i => (v i).2 := rfl
  rw [Form.ev, spread_lin, hc, vec_eq_sum p, vec_eq_sum p, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_smul]
  congr 1
  have h1 : (p.lift (v i)).lin x = algebraMap Fq (V L) ((v i).1 (scal p x)) := rfl
  rw [h1, Pi.algebraMap_apply, sc_alg p.toSetup]
  rfl

variable {p} {s : Sd L} {η : Shape} {vals : List (Step × List (V L))}
def opened0 (p : Game.Setup L) (vals : List (Step × List (V L))) (i : Fin 5640) : Fq :=
  (p.scalars (valsAt vals (.pre 0))).getD i 0
def cubes (p : Game.Setup L) (vals : List (Step × List (V L))) (i : Fin 5640) : Fq :=
  (p.scalars (valsAt vals (.pre 1))).getD i 0
def at0 (η : Shape) (X : Wire → Fin 3584 → Fq) (u : ℕ) : Fq := X (ownWire η u) 0
def keyVals (p : Game.Setup L) (η : Shape) (vals : List (Step × List (V L))) (X : Wire → Fin 3584 → Fq) :
    Option (Vec 5 Fq × Vec 6 Fq) :=
  Forms.keyOf (fun i => at0 η X (2 * i)) (fun i => opened0 p vals i + at0 η X (2 * i + 1)) (cubes p vals)
def blankVals (η : Shape) (X : Wire → Fin 3584 → Fq) (y : Vec 5 Fq × Vec 6 Fq) : List Fq :=
  List.ofFn y.1 ++ List.ofFn y.2 ++ (List.range 12).map fun g => at0 η X (11280 + g)
theorem ev_own (X : Wire → Fin 3584 → Fq) (n : ℕ) : Sc.ev X (own η 0 n) = at0 η X n := by
  simp only [own, Sc.ev_coord, at0, ownWire, Nat.zero_mul, Nat.zero_add]
theorem ev_slotA (X : Wire → Fin 3584 → Fq) : Sc.ev X ∘ slotA η = fun i : Fin 5640 => at0 η X (2 * i) := by
  funext i; exact ev_own X _
theorem ev_slotSq (X : Wire → Fin 3584 → Fq) :
    Sc.ev X ∘ p.slotSq η vals = fun i : Fin 5640 => opened0 p vals i + at0 η X (2 * i + 1) := by
  funext i
  simp only [Function.comp_apply, Setup.slotSq, map_add, map_smul, Sc.ev_one, smul_eq_mul, mul_one, ev_own, opened0]
theorem trits_map (X : Wire → Fin 3584 → Fq) :
    (p.trits η vals).map (fun y => (Sc.ev X ∘ y.1, Sc.ev X ∘ y.2)) = keyVals p η vals X := by
  rw [Setup.trits, keyOf_map, ev_slotA, ev_slotSq]
  rfl
theorem blank_map (X : Wire → Fin 3584 → Fq) (y : Vec 5 Sv × Vec 6 Sv) :
    (blankForms η y).map (Sc.ev X) = blankVals η X (Sc.ev X ∘ y.1, Sc.ev X ∘ y.2) := by
  simp only [blankForms, blankVals, List.map_append, List.map_ofFn, List.map_map]
  congr 2
  funext g
  exact ev_own X _
theorem circ_secret (u : Public) (H : Bytes → Common.Out) : (p.circuit u H).secret = (p.whole u H).secret := by
  unfold Setup.circuit
  generalize p.whole u H = b
  rfl
theorem getD_ev (φ : Sv →ₗ[Fq] Fq) (l : List Sv) (n : ℕ) : φ (l.getD n 0) = (l.map φ).getD n 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[n]? <;> simp
theorem newVal_keygen {u : Public} {H : Bytes → Common.Out} {c : Ctx Fq (V L) ℕ} (hc : c.circ = p.circuit u H)
    (hk : s.hd.kind = .keygen) (x : Wire → V L) {y} (hy : keyVals p η vals (scal p (onFirst x)) = some y) (k : ℕ) :
    c.newVal s η vals x k = vec fun i : Fin 1280 => (blankVals η (scal p (onFirst x)) y).getD (1280 * k + i) 0 := by
  obtain ⟨y0, hy0, e⟩ := Option.map_eq_some_iff.1 ((trits_map (p := p) (η := η) (vals := vals) (scal p (onFirst x))).trans hy)
  have e2 := secret_eq p u H (s := s) (η := η) (vals := vals) k
  rw [hy0] at e2
  rw [Ctx.newVal, if_pos hk, hc, circ_secret, e2, ← e, ← blank_map]
  exact (spread_ev p _ _).trans (congrArg vec (funext fun i => getD_ev _ _ _))

theorem passing_lt {n m : ℕ} {P : Fin n → Prop} {place} (h : passing m P = some place) {i : ℕ} (hi : i < m) :
    ∃ hl : place i < n, P ⟨place i, hl⟩ := by
  unfold passing at h
  dsimp only at h
  split_ifs at h with hm
  obtain rfl := Option.some.inj h
  have hi' : i < ((List.filter (fun i => decide (P i)) (List.finRange n)).map Fin.val).length := by omega
  obtain ⟨z, hz, e⟩ := List.mem_map.1 (List.getElem_mem hi')
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some, ← e]
  exact ⟨z.2, by simpa using (List.mem_filter.1 hz).2⟩
theorem passing_inj {n m : ℕ} {P : Fin n → Prop} {place} (h : passing m P = some place) {i j : ℕ} (hi : i < m) (hj : j < m)
    (e : place i = place j) : i = j := by
  unfold passing at h
  dsimp only at h
  split_ifs at h with hm
  obtain rfl := Option.some.inj h
  have hn : ((List.filter (fun i => decide (P i)) (List.finRange n)).map Fin.val).Nodup :=
    ((List.nodup_finRange n).filter _).map Fin.val_injective
  generalize (List.filter (fun i => decide (P i)) (List.finRange n)).map Fin.val = l at hm hn e
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < l.length by omega),
    List.getElem?_eq_getElem (show j < l.length by omega), Option.getD_some] at e
  exact (List.Nodup.getElem_inj_iff hn).1 e
theorem keyOf_trits {a a2 cube : Fin 5640 → Fq} (h2 : ∀ i, a2 i = a i * a i) (h3 : ∀ i, cube i = a i * (a i * a i))
    {place} (hp : passing 5632 (cube · ≠ 0) = some place) : Forms.keyOf a a2 cube =
      some (fun c : Fin (5 * 256) => 3 * Key.tritOf (nth a (place (2 * c))) + Key.tritOf (nth a (place (2 * c + 1))),
        fun c : Fin (6 * 256) => 3 * Key.tritOf (nth a (place (2 * (1280 + c)))) + Key.tritOf (nth a (place (2 * (1280 + c) + 1)))) := by
  have e (j : ℕ) : (1898495 : Fq)⁻¹ • ((nth cube j ^ 1862315)⁻¹ • nth a j - (nth cube j ^ 1862315)⁻¹ ^ 2 • nth a2 j) =
      Key.tritOf (nth a j) := by
    have e3 : nth cube j = nth a j * (nth a j * nth a j) := by unfold nth; split_ifs <;> simp [h3]
    have e2 : nth a2 j = nth a j * nth a j := by unfold nth; split_ifs <;> simp [h2]
    rw [e2, e3]
    rfl
  unfold Forms.keyOf
  rw [hp, Option.map_some]
  simp only [e, nsmul_eq_mul, Nat.cast_ofNat]
theorem trit_range {x : Fq} (h : x * (x * x) ≠ 0) : ∃ t : Fin 3, Key.tritOf x = (t.val : Fq) - 1 := by
  obtain ⟨j, hj⟩ := Key.trit_moves x h
  exact ⟨j, by simpa using hj 0⟩
theorem digits (v : Fin 9) : 3 * (((v.val / 3 : ℕ) : Fq) - 1) + (((v.val % 3 : ℕ) : Fq) - 1) = (((v.val : ℤ) + -4 : ℤ) : Fq) := by
  have : (v.val : Fq) = 3 * ((v.val / 3 : ℕ) : Fq) + ((v.val % 3 : ℕ) : Fq) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → Fq) (Nat.div_add_mod v.val 3).symm
  push_cast
  rw [this]
  ring
theorem undigits (t t' : Fin 3) : let y : Fq := 3 * ((t.val : Fq) - 1) + ((t'.val : Fq) - 1)
    ((((Fin.ofNat 9 (y + 4).val).val : ℤ) + -4 : ℤ) : Fq) = y := by
  intro y
  have e : y + 4 = ((3 * t.val + t'.val : ℕ) : Fq) := by simp only [y]; push_cast; ring
  have h9 : 3 * t.val + t'.val < 9 := by omega
  rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (h9.trans (by decide)), Fin.val_ofNat, Nat.mod_eq_of_lt h9]
  push_cast
  simp only [y]
  ring
end Gyre.Async.Coupling

import Model.Bridge
import Model.LK.Base
/-! The circuit of key generation on values. -/
set_option linter.unusedSectionVars false
namespace LK
open Lean.Grind MM MM.Pg
open Sig (sumTo sumTo_congr sumTo_succ iv)
open Sig.Circ (Segs numR drop pairProd)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] forN forL sum sumTo List.range
variable {F : Type} [Field F] [DecidableEq F] (C : Consts F) (s : Pl → F)

def βV (sq : Nat → F) (n : Nat) : F := (1 + s (.src n) / C.root (sq n)) / 2
def candV (β : Nat → F) (c : Nat) : Nat → F := drop (19500 + 34 * c) β
def tV (β : Nat → F) (j : Nat) : F := β (3 * j) + 2 * β (3 * j + 1) + 4 * β (3 * j + 2) + -2
def sV (β z : Nat → F) (i : Nat) : F := tV β (pairNo z i)
def slotV (k : Nat) (p : Nat → F) : F := sumTo 256 fun i => C.ω ^ (k * i) * p i
def γV (v : Nat → F) (n : Nat) (w : Nat → F) (k : Nat) : F :=
  sumTo n fun b => w b * slotV C k (fun j => v (256 * b + j)) * slotV C ((648 - k) % 648) fun j => v (256 * b + j)
def lauV (γ : Nat → F) (m : Nat) : F := 648⁻¹ * sumTo 648 fun k => C.ω ^ (k * (648 - m)) * γ (min k (648 - k))
def gamV (γ : Nat → F) (m : Nat) : F := lauV C γ m + -1 * lauV C γ (m + 392)
def gam2V (γ : Nat → F) (j : Nat) : F := if j < 63 then gamV C γ (127 - j) else 0
def xV (γ : Nat → F) (j : Nat) : F := gamV C γ (j + 1) * gamV C γ (j + 1) + gam2V C γ j * gam2V C γ j
def yV (γ : Nat → F) : F := sumTo 127 fun j => gamV C γ (j + 1) * gamV C γ (j + 1)
def testedV (γ γ' : Nat → F) (n : Nat) : F :=
  if n = 0 then gamV C γ 0 else if n < 65 then xV C γ (n - 1)
  else if n < 70 then sumTo (if n < 69 then 15 else 4) fun j => xV C γ (15 * (n - 65) + j)
  else if n = 70 then sumTo 64 (xV C γ) else if n = 71 then gamV C γ' 0 else yV C γ'
def r16V (ρ : Nat → F) (o cp : Nat) : F :=
  let A := (Segs.init ρ (o + 1) 17).steps (fun _ => 0) 4
  let B := (Segs.init ρ (((o : Int) - cp) % primeP).toNat 17).steps (fun _ => 0) 4
  (A.eq 0 * A.lt 1 + -1 * B.eq 0 * B.lt 1) + (A.lt 0 + -1 * B.lt 0 + ind (o < cp))
def Cm6 (sq : Nat → F) (t : Nat) (sg : Nat → Sg F) : Prop :=
  ∀ c, c < 92 → SgR s (segs 17 t) (sg c) ((Segs.init (candV (βV C s sq) c) primeP 17).steps (fun _ => 0) t)
def Cm4 (sq g o : Nat → F) (t : Nat) (sg : Nat → Sg F) : Prop :=
  ∀ i, i < 146 → SgR s (segs 17 t) (sg i) ((Segs.init (candV (βV C s sq) (pick g (i / 2)))
    (if i % 2 = 0 then C.val (o (i / 2)) + 1 else (((C.val (o (i / 2)) : Int) - cap (i / 2)) % primeP).toNat) 17).steps
      (fun _ => 0) t)

structure KeySpec (o : KeyOut F) : Prop where
  sq : ∀ n, n < 22628 → s (.src n) * s (.src n) = o.sq n
  z : ∀ j, j < 6500 → o.z j = βV C s o.sq (3 * j + 2) * (βV C s o.sq (3 * j) + βV C s o.sq (3 * j + 1))
  good : ∀ c, c < 92 → o.good c = Sig.Circ.less (fun _ => 0) (candV (βV C s o.sq) c) primeP 17 5
  key : ∀ i, i < 3840 → (o.s i).eval s = sV (βV C s o.sq) o.z i
  γ : ∀ k, k < 325 → (o.γ k).eval s = γV C (sV (βV C s o.sq) o.z) 15 gHalf k
  opened : ∀ n, n < 73 → o.o n = testedV C (γV C (sV (βV C s o.sq) o.z) 15 gHalf) (γV C (sV (βV C s o.sq) o.z) 7 fun _ => 1) n +
    numR (candV (βV C s o.sq) (pick o.good n)) 34
  bit : ∀ h, h < 2 → (o.bit h).eval s = sumTo (37 - h) (fun j =>
    r16V (candV (βV C s o.sq) (pick o.good (37 * h + j))) (C.val (o.o (37 * h + j))) (cap (37 * h + j))) + -((36 - h : Nat) : F)

variable {C s} {sq : Nat → F}

theorem sem_cand {π : Nat → A F} (h : ∀ d, d < 1564 → (π d).eval s = pairProd (drop 19500 (βV C s sq)) d) {c : Nat}
    (hc : c < 92) (bd : Nat) : SgR s 17 (segInit (cand C sq c) (piC π c) bd 17) (Segs.init (candV (βV C s sq) c) bd 17) :=
  sem_segInit _ (by omega) (fun _ _ => (ev_bitW C sq _).2) fun d hd => by
    unfold piC
    rw [h _ (by omega)]
    simp only [pairProd, drop, candV]
    congr 2 <;> omega

theorem ev_sW (z : Nat → F) (i : Nat) : (sW C sq z i).eval s = sV (βV C s sq) z i := by
  have : ∀ j, (trit C sq j).eval s = tV (βV C s sq) j := fun j => by
    rw [trit, eval_add, eval_add, eval_add, eval_smul, eval_smul, eval_cst, (ev_bitW C sq _).2, (ev_bitW C sq _).2, (ev_bitW C sq _).2]; rfl
  rw [sW, this]; rfl

theorem ev_gam {γ : Nat → A F} {g : Nat → F} (h : ∀ k, k < 325 → (γ k).eval s = g k) (m : Nat) :
    (gam C γ m).eval s = gamV C g m := by
  have : ∀ m, (lau C γ m).eval s = lauV C g m := fun m => by
    rw [lau, eval_smul, lauV]
    exact congrArg _ (ev_sum fun k hk => by rw [eval_smul, h _ (by omega)])
  rw [gam, eval_add, eval_smul, this, this]; rfl

theorem sem_slotP (z : Nat → F) (n : Nat) (w : Nat → F) (kd : Kind) (k : Nat) :
    RSem s (mul kd (slotP C sq z n w k) (cst 0)) fun r => r.eval s = γV C (sV (βV C s sq) z) n w k :=
  (rsem_mul kd _ _).imp fun r e => by
    rw [e, slotP]
    refine lsum_map_range _ _ fun b _ => ?_
    dsimp only
    rw [eval_smul, ev_slot _ _ fun j _ => ev_sW (C := C) (s := s) (sq := sq) z (256 * b + j),
      ev_slot _ _ fun j _ => ev_sW (C := C) (s := s) (sq := sq) z (256 * b + j)]
    rfl

theorem sem_kg5 (z : Nat → F) {π : Nat → A F} (h : ∀ d, d < 1564 → (π d).eval s = pairProd (drop 19500 (βV C s sq)) d) :
    RSem s (kg5 C sq z π) fun r => (∀ i, i < 3840 → (r.1 i).eval s = sV (βV C s sq) z i) ∧
      (∀ k, k < 325 → (r.2.1 k).eval s = γV C (sV (βV C s sq) z) 15 gHalf k) ∧
      (∀ k, k < 325 → (r.2.2.1 k).eval s = γV C (sV (βV C s sq) z) 7 (fun _ => 1) k) ∧ Cm6 C s sq 1 r.2.2.2 := by
  have a1 := rsem_forN fun i (_ : i < 3840) => (rsem_mul (s := s) .O [] (sW C sq z i)).imp
    (Q' := fun w => w.eval s = sV (βV C s sq) z i) fun w e => by rw [e, lsum_nil, AddCommMonoid.zero_add, ev_sW]
  have a2 := rsem_forN fun k (_ : k < 325) => sem_slotP (C := C) (s := s) (sq := sq) z 15 gHalf .O k
  have a3 := rsem_forN fun k (_ : k < 325) => sem_slotP (C := C) (s := s) (sq := sq) z 7 (fun _ => 1) .W k
  exact a1.both (a2.both (a3.both (sem_lessAll (fun _ => 17) 0
    (σ := fun c => Segs.init (candV (βV C s sq) c) primeP 17) fun c hc => sem_cand h hc _)))

theorem sem_kg6 {γ γ' : Nat → A F} {g g' : Nat → F} (h : ∀ k, k < 325 → (γ k).eval s = g k)
    (h' : ∀ k, k < 325 → (γ' k).eval s = g' k) {sg : Nat → Sg F} (hs : Cm6 C s sq 1 sg) :
    RSem s (kg6 C γ γ' sg) fun r => (∀ j, j < 64 → (r.1 j).eval s = xV C g j) ∧ r.2.1.eval s = yV C g' ∧ Cm6 C s sq 2 r.2.2 := by
  have g2 : ∀ j, (gam2 C γ j).eval s = gam2V C g j := fun j => by
    unfold gam2 gam2V
    split
    · exact ev_gam h _
    · exact eval_cst s 0
  have a1 := rsem_forN fun j (_ : j < 64) => (rsem_mul (s := s) .W
    [(gam C γ (j + 1), gam C γ (j + 1)), (gam2 C γ j, gam2 C γ j)] (cst 0)).imp
    (Q' := fun w => w.eval s = xV C g j) fun w e => by
      rw [e, lsum_cons, lsum_cons, lsum_nil, eval_cst]
      dsimp only
      rw [ev_gam h, g2, xV]; grind
  have a2 := (rsem_mul (s := s) .W ((List.range 127).map fun j => (gam C γ' (j + 1), gam C γ' (j + 1))) (cst 0)).imp
    (Q' := fun w => w.eval s = yV C g') fun w e => by
      rw [e]; exact lsum_map_range _ _ fun j _ => by dsimp only; rw [ev_gam h']
  exact a1.both (a2.both (sem_lessAll (fun _ => 17) 1 hs))

theorem ev_tested {γ γ' x : Nat → A F} {y : A F} {g g' : Nat → F} (h : ∀ k, k < 325 → (γ k).eval s = g k)
    (h' : ∀ k, k < 325 → (γ' k).eval s = g' k) (hx : ∀ j, j < 64 → (x j).eval s = xV C g j) (hy : y.eval s = yV C g') (n : Nat) :
    (tested C γ γ' x y n).eval s = testedV C g g' n := by
  unfold tested testedV
  split
  · exact ev_gam h _
  split
  · exact hx _ (by omega)
  split
  · exact ev_sum fun j hj => hx _ (by split at hj <;> omega)
  split
  · exact ev_sum hx
  split
  · exact ev_gam h' _
  · exact hy

theorem lsum_flat {α : Type} (n : Nat) (g : Nat → List α) (f : α → F) :
    lsum ((List.range n).flatMap g) f = sumTo n fun j => lsum (g j) f := by
  induction n with
  | zero => rw [List.range_zero, Sig.sumTo_zero]; rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, lsum_append, ih, sumTo_succ, List.flatMap_singleton]

theorem sem_bit {g o : Nat → F} {sg : Nat → Sg F} (H : Cm4 C s sq g o 4 sg) {h : Nat} (hh : h < 2) :
    RSem s (mul .O (bitP sg h) (bitL C sg o h)) fun w => w.eval s = sumTo (37 - h) (fun j =>
      r16V (candV (βV C s sq) (pick g (37 * h + j))) (C.val (o (37 * h + j))) (cap (37 * h + j))) + -((36 - h : Nat) : F) :=
  (rsem_mul .O _ _).imp fun w e => by
    rw [e, bitP, lsum_flat, bitL, eval_add, eval_cst, eval_sum, lsum_range, ← Semiring.add_assoc, ← Sig.sumTo_add]
    refine congrArg (· + _) (sumTo_congr fun j hj => ?_)
    have a := (H (2 * (37 * h + j)) (by omega)).2
    have b := (H (2 * (37 * h + j) + 1) (by omega)).2
    rw [show 2 * (37 * h + j) / 2 = 37 * h + j by omega, if_pos (by omega)] at a
    rw [show (2 * (37 * h + j) + 1) / 2 = 37 * h + j by omega, if_neg (by omega)] at b
    simp only [lsum_cons, lsum_nil, eval_add, eval_smul, eval_cst, (a _).1, (a _).2, (b _).1, (b _).2, r16V]
    grind

theorem sem_keygen : Sem s (keygen C) (KeySpec C s) := by
  unfold keygen
  refine Sem.then (sem_squares _) fun sq h3 => ?_
  refine Sem.then ((rsem_forN fun j (_ : j < 6500) =>
      (rsem_reveal (s := s) [(bitW C sq (3 * j + 2), add (bitW C sq (3 * j)) (bitW C sq (3 * j + 1)))] (cst 0)).imp
      (Q' := fun z => z = βV C s sq (3 * j + 2) * (βV C s sq (3 * j) + βV C s sq (3 * j + 1))) fun z e => by
        rw [e, lsum_cons, lsum_nil, eval_cst]
        dsimp only
        rw [eval_add, (ev_bitW C sq _).2, (ev_bitW C sq _).2, (ev_bitW C sq _).2, βV, βV, βV]; grind).both
    (sem_pairProds (β := fun t => bitW C sq (19500 + t)) (b := drop 19500 (βV C s sq)) fun _ _ => (ev_bitW C sq _).2))
    fun r4 q4 => ?_
  refine Sem.then (sem_kg5 r4.1 q4.2) fun r5 q5 => ?_
  refine Sem.then (sem_kg6 q5.2.1 q5.2.2.1 q5.2.2.2) fun r6 q6 => ?_
  refine Sem.then (sem_lessAll (fun _ => 17) 2 q6.2.2) fun s7 q7 => Sem.then (sem_lessAll (fun _ => 17) 3 q7) fun s8 q8 =>
    Sem.then (sem_lessAll (fun _ => 17) 4 q8) fun s9 q9 => ?_
  refine Sem.then (rsem_forN fun c (hc : c < 92) => (rsem_reveal [] ((s9 c).lt 0)).imp
    (Q' := fun z => z = Sig.Circ.less (fun _ => 0) (candV (βV C s sq) c) primeP 17 5) fun z e => by
      rw [e, lsum_nil, AddCommMonoid.zero_add]; exact ((q9 c hc).2 0).1) fun g qg => ?_
  refine Sem.then (rsem_forN fun n (_ : n < 73) =>
    (rsem_reveal [] (add (tested C r5.2.1 r5.2.2.1 r6.1 r6.2.1 n) (num (cand C sq (pick g n)) 34))).imp
    (Q' := fun z => z = testedV C (γV C (sV (βV C s sq) r4.1) 15 gHalf) (γV C (sV (βV C s sq) r4.1) 7 fun _ => 1) n +
      numR (candV (βV C s sq) (pick g n)) 34) fun z e => by
      rw [e, lsum_nil, AddCommMonoid.zero_add, eval_add, ev_tested q5.2.1 q5.2.2.1 q6.1 q6.2.1,
        ev_num (β := cand C sq (pick g n)) (b := candV (βV C s sq) (pick g n)) fun _ _ => (ev_bitW C sq _).2]) fun o qo => ?_
  have c0 : Cm4 C s sq g o 0 (cmpT C sq r4.2 g o) := fun i _ => sem_cand q4.2 (pick_lt g _) _
  refine Sem.then (sem_lessAll (fun _ => 17) 0 c0) fun t12 q12 => Sem.then (sem_lessAll (fun _ => 17) 1 q12) fun t13 q13 =>
    Sem.then (sem_lessAll (fun _ => 17) 2 q13) fun t14 q14 => Sem.then (sem_lessAll (fun _ => 17) 3 q14) fun t15 q15 =>
    Sem.then (((sem_bit q15 (h := 0) (by omega)).both (sem_bit q15 (h := 1) (by omega))).map
      (R := fun b : Nat → A F => ∀ h, h < 2 → (b h).eval s = sumTo (37 - h) (fun j =>
        r16V (candV (βV C s sq) (pick g (37 * h + j))) (C.val (o (37 * h + j))) (cap (37 * h + j))) + -((36 - h : Nat) : F))
      fun x hx h hh => by
        have : h = 0 ∨ h = 1 := by omega
        rcases this with rfl | rfl
        · exact hx.1
        · exact hx.2) fun b qb => ?_
  exact ⟨h3, q4.1, qg, q5.1, q5.2.1, qo, qb⟩
end LK

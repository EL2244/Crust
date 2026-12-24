import Frm.InvPrime
import Standards.Field.Lemmas
import Standards.Sp800186
import Standards.Rfc8032
/-! Multiples of points in a form that the kernel evaluates quickly, with the proofs that they are those of note 000014. -/
namespace Frm.Vec
open Arith Standards Lean.Grind
attribute [local instance] Semiring.natCast

/-- f x, with x evaluated first. -/
def now {α : Type} (x : Nat) (f : Nat → α) : α := Nat.casesOn x (f 0) fun n => f n.succ
theorem now_eq {α : Type} (x : Nat) (f : Nat → α) : now x f = f x := by cases x <;> rfl
def inv (q x : Nat) : Nat := Arith.powMod (x % q) (q - 2) q

theorem iterate_rel {α β : Type} {op : α → α → α} {op' : β → β → β} {e x e' x'} (R : α → β → Prop) (h0 : R e e') (h1 : R x x')
    (hop : ∀ a a' b b', R a a' → R b b' → R (op a b) (op' a' b')) (k : Nat) : R (iterate op e x k) (iterate op' e' x' k) := by
  induction k using Nat.strongRecOn with | _ k ih => ?_
  rw [iterate.eq_1 op, iterate.eq_1 op']; split
  · exact h0
  · have := ih (k / 2) (by omega)
    dsimp only; split
    · exact hop _ _ _ _ this this
    · exact hop _ _ _ _ (hop _ _ _ _ this this) h1

/-- The affine law on (x / z, y / z) with the slope n / d, where q − 1 stands for −1. -/
def addP (q a : Nat) : Option (Nat × Nat × Nat) → Option (Nat × Nat × Nat) → Option (Nat × Nat × Nat)
  | none, P => P
  | P, none => P
  | some (x, y, z), some (x', y', z') =>
    now ((x' * z + (q - 1) * (x * z')) % q) fun v =>
    if v = 0 ∧ (y * z' + y' * z) % q = 0 then none else
    now (2 * y * z % q) fun t =>
    now (if v = 0 then if t = 0 then 0 else (3 * x * x + a * z * z) % q else (y' * z + (q - 1) * (y * z')) % q) fun n =>
    now (if v = 0 then if t = 0 then 1 else t else v) fun d =>
    now ((n * n * (z * z') + (q - 1) * (d * d * (x * z' + x' * z))) % q) fun s =>
    now (s * d % q) fun x'' =>
    now ((n * (x * z' * (d * d) + (q - 1) * s) + (q - 1) * (y * z' * (d * d * d))) % q) fun y'' =>
    now (d * d * d * (z * z') % q) fun z'' => some (x'', y'', z'')

section
variable {F : Type} [Field F] {q : Nat} [IsCharP F q]
def Stands (P : Option (Nat × Nat × Nat)) (R : Option (F × F)) : Prop :=
  (∀ c ∈ P, (c.2.2 : F) ≠ 0) ∧ R = P.map fun c => ((c.1 : F) / c.2.2, (c.2.1 : F) / c.2.2)
theorem slope {x y z x' z' n d l : F} (hz : z ≠ 0) (hz' : z' ≠ 0) (hd : d ≠ 0) (hl : l = n / d) :
    let s := n * n * (z * z') + -1 * (d * d * (x * z' + x' * z))
    d * d * d * (z * z') ≠ 0 ∧ l * l - x / z - x' / z' = s * d / (d * d * d * (z * z')) ∧
      l * (x / z - (l * l - x / z - x' / z')) - y / z =
        (n * (x * z' * (d * d) + -1 * s) + -1 * (y * z' * (d * d * d))) / (d * d * d * (z * z')) := by
  obtain ⟨x, rfl⟩ : ∃ u, x = u * z := ⟨x / z, by grind⟩
  obtain ⟨y, rfl⟩ : ∃ u, y = u * z := ⟨y / z, by grind⟩
  obtain ⟨x', rfl⟩ : ∃ u, x' = u * z' := ⟨x' / z', by grind⟩
  obtain rfl : n = l * d := by grind
  have w : d * d * d * (z * z') ≠ 0 := by grind
  have c : ∀ a b w : F, w ≠ 0 → a * w = b → a = b / w := fun a b w _ _ => by grind
  have e : ∀ a w : F, w ≠ 0 → a * w / w = a := fun a w _ => by grind
  simp only [e _ _ hz, e _ _ hz']
  exact ⟨w, c _ _ _ w (by grind), c _ _ _ w (by grind)⟩
theorem quot {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) : a / b = c / d := by grind
theorem tangent {x y z a : F} (hz : z ≠ 0) : (2 * y * z = 0 → (3 * (x / z * (x / z)) + a) / (2 * (y / z)) = 0 / 1) ∧
    (2 * y * z ≠ 0 → (3 * (x / z * (x / z)) + a) / (2 * (y / z)) = (3 * x * x + a * z * z) / (2 * y * z)) := by
  obtain ⟨x, rfl⟩ : ∃ u, x = u * z := ⟨x / z, by grind⟩
  obtain ⟨y, rfl⟩ : ∃ u, y = u * z := ⟨y / z, by grind⟩
  have e : ∀ a : F, a * z / z = a := fun a => by grind
  have t : 2 * (y * z) * z = 2 * y * (z * z) := by grind
  simp only [e, t]; generalize hu : 2 * y = u
  exact ⟨fun h => by rw [show u = 0 by grind]; grind, fun h => quot (by grind) h (by grind)⟩
theorem chord {x y z x' y' z' : F} (hz : z ≠ 0) (hz' : z' ≠ 0) (h : x' * z + -1 * (x * z') ≠ 0) :
    (y' / z' - y / z) / (x' / z' - x / z) = (y' * z + -1 * (y * z')) / (x' * z + -1 * (x * z')) :=
  quot (by grind) h (by grind)
theorem addP_stands [DecidableEq F] [Pow F Nat] (sq : ∀ x : F, @HPow.hPow _ _ _ instHPow x 2 = x * x) (hq : q ≠ 0) (W : Weierstrass F) {a : Nat} (ha : W.a = a) (P R P' R') (h : Stands P R) (h' : Stands P' R') :
    Stands (addP q a P P') (W.add R R') := by
  have m : ((q - 1 : Nat) : F) = -1 := by
    have := Semiring.natCast_add (α := F) (q - 1) 1
    rw [show q - 1 + 1 = q by omega, (IsCharP.natCast_eq_zero_iff q q).2 (Nat.mod_self q), Semiring.natCast_one] at this; grind
  have z0 : ∀ x : Nat, x % q = 0 ↔ (x : F) = 0 := fun x => (IsCharP.natCast_eq_zero_iff q x).symm
  have two : ((2 : Nat) : F) = 2 := Semiring.natCast_eq_ofNat 2
  have three : ((3 : Nat) : F) = 3 := Semiring.natCast_eq_ofNat 3
  obtain ⟨g, rfl⟩ := h; obtain ⟨g', rfl⟩ := h'
  match P, P' with
  | none, _ => exact ⟨g', rfl⟩
  | some _, none => exact ⟨g, rfl⟩
  | some (x, y, z), some (x', y', z') =>
    have hz : (z : F) ≠ 0 := g _ rfl
    have hz' : (z' : F) ≠ 0 := g' _ rfl
    have ex : (x : F) / z = x' / z' ↔ (x' : F) * z + -1 * (x * z') = 0 := by grind
    have ey : (y : F) / z = -(y' / z') ↔ (y : F) * z' + y' * z = 0 := by grind
    simp only [addP, now_eq, Option.map, Weierstrass.add, Stands, sq, z0, ex, ey, Semiring.natCast_add, Semiring.natCast_mul, m, two]
    split
    · exact ⟨nofun, rfl⟩
    · simp only [Option.mem_def, Option.some.injEq, forall_eq', Prod.mk.injEq, IsCharP.natCast_emod, Semiring.natCast_add,
        Semiring.natCast_mul, m]
      refine slope hz hz' ?_ ?_ <;> split <;> try split
      all_goals simp only [IsCharP.natCast_emod, Semiring.natCast_add, Semiring.natCast_mul, m, two, three, ha,
        Semiring.natCast_zero, Semiring.natCast_one]
      · exact Field.zero_ne_one.symm
      · assumption
      · assumption
      · exact (tangent hz).1 ‹_›
      · exact (tangent hz).2 ‹_›
      · exact chord hz hz' ‹_›
end

theorem ofNat_inv {p : Nat} [NeZero p] (z : Nat) : (GF.ofNat p z)⁻¹ = .ofNat p (inv p z) :=
  GF.ext ((GF.val_pow _ _).trans (by rw [GF.val_ofNat, GF.val_ofNat, inv, Arith.powMod_eq, Nat.mod_mod]))
def mulP {p : Nat} [NeZero p] (E : Curve (.prime p)) (k : Nat) (P : Point (.prime p)) : Point (.prime p) :=
  (iterate (addP p (GF.val E.a)) none (P.map fun c => (GF.val c.1, GF.val c.2, 1)) k).map fun c =>
    now (inv p c.2.2) fun i => (.ofNat p (c.1 * i), .ofNat p (c.2.1 * i))
theorem mul_eq {p : Nat} [i : NeZero p] [FermatPrime p] (E : Curve (.prime p)) : E.mul = mulP E := funext fun k => funext fun P => by
  have c : ∀ x : GF p, ((GF.val x : Nat) : Zp p) = x := GF.ofNat_val
  have n : (inferInstance : Neg (GF p)) = (inferInstance : Neg (Zp p)) :=
    congrArg Neg.mk (funext fun x : Zp p => show (0 : Zp p) - x = -x by grind)
  have d : (inferInstance : Div (GF p)) = (inferInstance : Div (Zp p)) :=
    congrArg Div.mk (funext fun x => funext fun y => congrArg (x * ·) (GF.ext ((GF.val_pow y _).trans (Fp.val_pow _ _).symm)))
  have := iterate_rel (op := addP p (GF.val E.a)) (op' := E.add) (e := none) (e' := none) (x := P.map fun c => (GF.val c.1, GF.val c.2, 1)) (x' := P)
    (Stands (F := Zp p)) ⟨nofun, rfl⟩ ⟨?_, ?_⟩ (fun a a' b b' h h' => ?_) k
  · refine this.2.trans (congrArg (Option.map · _) (funext fun c => ?_))
    have e : ∀ x z : Nat, (x : Zp p) / (z : Zp p) = GF.ofNat p (x * inv p z) := fun x z =>
      (congrArg (·.div (.ofNat p x) (.ofNat p z)) d).symm.trans
        ((congrArg (GF.ofNat p x * ·) (ofNat_inv z)).trans (Semiring.natCast_mul (α := Zp p) _ _).symm)
    rw [now_eq, e, e]; rfl
  · cases P <;> simp [Semiring.natCast_one, Field.zero_ne_one.symm]
  · have : ∀ x : Zp p, x / 1 = x := by grind
    cases P <;> simp [c, Semiring.natCast_one]
    · rfl
    · exact congrArg some (Prod.ext (this _).symm (this _).symm)
  · have := @addP_stands (Zp p) _ p _ _ (inferInstance : Pow (GF p) Nat)
      (fun x => GF.ext ((GF.val_pow x 2).trans (by rw [Nat.pow_two]; exact (GF.val_mul x x).symm))) i.ne ⟨E.a, E.b⟩ _ (c _).symm _ _ _ _ h h'
    have e := congr (congrArg (fun d n => @Weierstrass.add (GF p) _ _ _ d n _ _ _ _ ⟨E.a, E.b⟩ a' b') d) n
    exact (show E.add a' b' = _ from e) ▸ this

theorem prime_p256 : Prime Sp800186.P256.p := chain_prime (l := [(Sp800186.P256.p, [835945042244614951780389953367877943453916927241]),
    (835945042244614951780389953367877943453916927241, [774023187263532362759620327192479577272145303]),
    (774023187263532362759620327192479577272145303, [11290956913871, 34282281433]),
    (11290956913871, [66417393611]), (66417393611, [197, 173, 53]), (34282281433, [204061199]), (204061199, [3769, 23]),
    (3769, [157])]) (by decide +kernel) _ List.mem_cons_self
theorem prime_k256 : Prime Sp800186.secp256k1.p := chain_prime (l := [
    (Sp800186.secp256k1.p, [205115282021455665897114700593932402728804164701536103180137503955397371]),
    (205115282021455665897114700593932402728804164701536103180137503955397371, [255515944373312847190720520512484175977]),
    (255515944373312847190720520512484175977, [107590001, 7240687, 1627, 11, 7]),
    (107590001, [53, 29, 7]), (7240687, [1206781]), (1206781, [20113]), (20113, [419])]) (by decide +kernel) _ List.mem_cons_self
theorem p256_mul : Sp800186.P256.mul = mulP Sp800186.P256.toCurve := @mul_eq _ _ (prime_p256.fermatPrime (by decide)) _
theorem k256_mul : Sp800186.secp256k1.mul = mulP Sp800186.secp256k1.toCurve := @mul_eq _ _ (prime_k256.fermatPrime (by decide)) _

/-- The addition of RFC 8032, 5.1.4, on numbers. -/
def edAddP : Extended Nat → Extended Nat → Extended Nat
  | ⟨x, y, z, t⟩, ⟨x', y', z', t'⟩ =>
    let q := Rfc7748.p25519
    now ((y + (q - 1) * x) * (y' + (q - 1) * x') % q) fun a => now ((y + x) * (y' + x') % q) fun b =>
    now (t * 2 * GF.val Rfc8032.Ed25519.d * t' % q) fun c => now (z * 2 * z' % q) fun d =>
    now ((b + (q - 1) * a) * (d + (q - 1) * c) % q) fun x => now ((d + c) * (b + a) % q) fun y =>
    now ((d + (q - 1) * c) * (d + c) % q) fun z => now ((b + (q - 1) * a) * (b + a) % q) fun t => ⟨x, y, z, t⟩
def edMulP (k : Nat) (P : Rfc7748.F25519 × Rfc7748.F25519) : Rfc7748.F25519 × Rfc7748.F25519 :=
  match iterate edAddP ⟨0, 1, 1, 0⟩ ⟨P.1.val, P.2.val, 1, (P.1 * P.2).val⟩ k with
  | ⟨x, y, z, _⟩ => now (inv Rfc7748.p25519 z) fun i => (.ofNat _ x * .ofNat _ i, .ofNat _ y * .ofNat _ i)
theorem ed_mul : Rfc8032.Ed25519.mul = edMulP := funext fun k => funext fun P => by
  have := iterate_rel (op := edAddP) (op' := Rfc8032.Ed25519.add) (e := ⟨0, 1, 1, 0⟩) (e' := .ofAffine (0, 1))
    (x := ⟨P.1.val, P.2.val, 1, (P.1 * P.2).val⟩) (x' := .ofAffine P)
    (fun a b => b = ⟨.ofNat _ a.x, .ofNat _ a.y, .ofNat _ a.z, .ofNat _ a.t⟩) (by decide +kernel)
    (by simp only [GF.ofNat_val]; rfl) (fun ⟨x, y, z, t⟩ _ ⟨x', y', z', t'⟩ _ h h' => ?_) k
  · rw [Rfc8032.Ed25519.mul, this, edMulP]; simp only [now_eq, ← ofNat_inv]; rfl
  · have a : ∀ x y, GF.ofNat Rfc7748.p25519 (x + y) = .ofNat _ x + .ofNat _ y := Semiring.natCast_add (α := Zp _)
    have m : ∀ x y, GF.ofNat Rfc7748.p25519 (x * y) = .ofNat _ x * .ofNat _ y := Semiring.natCast_mul (α := Zp _)
    have r : ∀ x, GF.ofNat Rfc7748.p25519 (x % Rfc7748.p25519) = .ofNat _ x := fun x => GF.ext (Nat.mod_mod _ _)
    have s : ∀ x y, GF.ofNat Rfc7748.p25519 (x + (Rfc7748.p25519 - 1) * y) = .ofNat _ x - .ofNat _ y := fun x y => by
      have : ∀ x y u : Zp Rfc7748.p25519, u + 1 = 0 → x + u * y = x - y := by grind
      rw [a, m]; exact this _ _ _ (by decide +kernel)
    simp only [h, h', edAddP, now_eq, r, s, m, a, GF.ofNat_val]; rfl

end Frm.Vec

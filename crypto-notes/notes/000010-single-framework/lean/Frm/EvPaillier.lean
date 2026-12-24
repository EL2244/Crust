import Frm.EvRsa
namespace Frm.Ev
open Skel Comp Frm.Std
open Frm.Mod (smul)
variable {Pt Nm HX HY : Type}

/-- The record (x, n, λ, μ) of a Paillier key: λ μ ≡ 1 and x ≡ 1 modulo n, and x ≡ 0 modulo λ. -/
def PaiKey (k : Int × Int × Int × Int) : Prop := ∃ x n l μ : Nat, k = ((x : Int), (n : Int), (l : Int), (μ : Int)) ∧
  1 < n ∧ Kills n l ∧ l * μ % n = 1 ∧ x % n = 1 ∧ l ∣ x
/-- Encryption of m with the coin r, and decryption L(C^λ mod n²) μ mod n for L(u) = (u − 1) / n. -/
def paiEnc (n m r : Nat) : Nat := (1 + n) ^ m * r ^ n % (n * n)
def paiDec (n l μ c : Nat) : Nat := (c ^ l % (n * n) - 1) / n * μ % n
/-- Paillier decryption of a unit C. The program opens C^x among the units modulo n², which is 1 + m n for the plaintext m.
Key generation draws the modulus. -/
noncomputable def paillier (gen : Dist (Int × Int × Int × Int)) : Fev (Int × Int × Int × Int) Nat Nat Nat Units Nat HX HY where
  gen := gen
  pub k := k.2.1.toNat
  test n c := .ret (if Nat.gcd c n = 1 then some c else none)
  ev k c := paiDec k.2.1.toNat k.2.2.1.toNat k.2.2.2.toNat c
  opn n c k := smul k.1 (unitAt (n * n) c)
  back n _ m := unitAt (n * n) (1 + m * n)

theorem one_add_pow (n t y : Nat) : (1 + t * n) ^ y % (n * n) = (1 + y * t * n) % (n * n) := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, ← Nat.mul_mod,
      show (1 + y * t * n) * (1 + t * n) = 1 + (y + 1) * t * n + n * n * (y * t * t) by grind, Nat.add_mul_mod_self_left]
theorem one_add_mod {n : Nat} (h : 1 < n) (t : Nat) : (1 + t * n) % (n * n) = 1 + t % n * n := by
  have a := Nat.mod_add_div t n
  have b : t % n + 1 ≤ n := Nat.mod_lt t (by omega)
  have c := Nat.mul_le_mul_right n b
  rw [show 1 + t * n = 1 + t % n * n + n * n * (t / n) by generalize t % n = r at *; generalize t / n = q at *; subst a; grind,
    Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by rw [Nat.add_mul] at c; omega)
theorem dec_of {n l μ c t : Nat} (h : 1 < n) (e : c ^ l % (n * n) = (1 + t * n) % (n * n)) : paiDec n l μ c = t * μ % n := by
  unfold paiDec
  rw [e, one_add_mod h, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (by omega), Nat.mod_mul_mod]
theorem Kills.form {n l c : Nat} (k : Kills n l) (g : Nat.gcd c n = 1) : ∃ t, c ^ l = 1 + t * n :=
  ⟨c ^ l / n, by have := Nat.mod_add_div (c ^ l) n; rw [k c g, Nat.mul_comm] at this; omega⟩
/-- C^x = 1 + m n modulo n², for the plaintext m of the unit C. -/
theorem pai_value {x n l μ c : Nat} (h : 1 < n) (k : Kills n l) (h1 : l * μ % n = 1) (h2 : x % n = 1) (h3 : l ∣ x)
    (g : Nat.gcd c n = 1) : c ^ x % (n * n) = 1 + paiDec n l μ c * n := by
  obtain ⟨y, rfl⟩ := h3
  obtain ⟨t, e⟩ := k.form g
  rw [dec_of (t := t) h (by rw [e]), Nat.pow_mul, e, one_add_pow, one_add_mod h]
  congr 2
  calc y * t % n = y * t * (l * μ % n) % n := by rw [h1, Nat.mul_one]
    _ = t * μ * (l * y % n) % n := by rw [Nat.mul_mod_mod, Nat.mul_mod_mod]; congr 1; grind
    _ = _ := by rw [h2, Nat.mul_one]

variable {gen : Dist (Int × Int × Int × Int)}
theorem pai_back (hg : ∀ k, gen.Supp k → PaiKey k) : (paillier (HX := HX) (HY := HY) gen).Back := fun k hk c t e => by
  obtain ⟨x, n, l, μ, rfl, h, kl, h1, h2, h3⟩ := hg k hk
  have e : (if Nat.gcd c n = 1 then some c else none) = some t := e
  split at e
  · next g =>
    cases e
    exact ((unit_pow (Nat.mul_pos (by omega) (by omega)) (Nat.Coprime.mul_right g g) x).trans
      (congrArg (unitAt (n * n)) (pai_value h kl h1 h2 h3 g))).symm
  · cases e

theorem enc_pow {n l r : Nat} (kl : Kills n l) (hr : Nat.gcd r n = 1) (m : Nat) :
    paiEnc n m r ^ l % (n * n) = (1 + m * l * n) % (n * n) := by
  obtain ⟨t, e⟩ := kl.form hr
  have a := one_add_pow n 1 (m * l)
  have b := one_add_pow n t n
  rw [Nat.one_mul, Nat.mul_one] at a
  rw [show 1 + n * t * n = 1 + n * n * t by grind, Nat.add_mul_mod_self_left, ← e, ← Nat.pow_mul, Nat.mul_comm l n] at b
  unfold paiEnc
  rw [← Nat.pow_mod, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_mod, a, b, ← Nat.mul_mod, Nat.mul_one]
/-- **Correctness**: the algorithm decrypts (1 + n)^m r^n to m, for m < n and a unit r. -/
theorem pai_correct {k} (hk : PaiKey k) {m r : Nat} (hm : m < k.2.1.toNat) (hr : Nat.gcd r k.2.1.toNat = 1) :
    (paillier (HX := HX) (HY := HY) gen).alg.eval k (paiEnc k.2.1.toNat m r) = .ret (some m) := by
  obtain ⟨x, n, l, μ, rfl, h, kl, h1, -⟩ := hk
  have hm : m < n := hm
  have hr : Nat.gcd r n = 1 := hr
  have u : Nat.gcd (paiEnc n m r) n = 1 := by
    unfold paiEnc
    rw [Nat.gcd_comm, Nat.gcd_rec, Nat.mod_mul_right_mod, ← Nat.gcd_rec, Nat.gcd_comm]
    exact Nat.Coprime.mul_left (Nat.Coprime.pow_left m (by unfold Nat.Coprime; rw [Nat.gcd_comm, Nat.gcd_rec, Nat.add_mod_right,
      Nat.mod_eq_of_lt h, Nat.gcd_one_left])) (Nat.Coprime.pow_left n hr)
  have d : paiDec n l μ (paiEnc n m r) = m := by
    rw [dec_of h (enc_pow kl hr m), Nat.mul_assoc, ← Nat.mul_mod_mod, h1, Nat.mul_one, Nat.mod_eq_of_lt hm]
  simp only [paillier, Fev.alg, Int.toNat_natCast, if_pos u, HP.prog, Prog.map, Prog.bind, Option.map, d]

/-- **The ideal execution is the decryption oracle of Paillier on approved units**, with error 0. -/
theorem pai_realizes (hg : ∀ k, gen.Supp k → PaiKey k) (once : Bool) (P : Pol Pt) (mk : List Pt → Nat) {uY : List HY} (hY : uY ≠ []) :
    Realizes 0 (ideal ((paillier gen).prg (Nm := Nm) (HX := HX) once 0) P (0, 0, 0, 0) uY
        (stdSrc gen (paillier (HX := HX) (HY := HY) gen).pub (fun _ => .pure (0, 0, 0, 0)) mk 0))
      (simStd ((paillier gen).prg once 0) P mk (fun _ => none) 0 (paillier gen).sim) ((paillier gen).alg.res P once uY) :=
  (paillier gen).realizes (pai_back hg) once 0 P _ _ mk hY

/-- Why the exponent is x and not λ: C^λ for an encryption C of 1 reveals λ modulo n. -/
theorem pai_leak {n l r : Nat} (h : 1 < n) (kl : Kills n l) (hr : Nat.gcd r n = 1) : (paiEnc n 1 r ^ l % (n * n) - 1) / n = l % n := by
  rw [enc_pow kl hr, one_add_mod h, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (by omega), Nat.one_mul]

end Frm.Ev

import Frm.EvJoin
namespace Frm.Ev
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Std Lean.Grind
open Frm.Mod (smul)

/-- The units of a commutative ring. -/
abbrev Un (R : Type) [CommRing R] := {a : R // ∃ b, a * b = 1}
section
variable {R : Type} [CommRing R]
noncomputable def Un.inv (u : Un R) : R := choose u.2
theorem Un.mul_inv (u : Un R) : u.1 * u.inv = 1 := choose_spec u.2
theorem pow_mul' (a : R) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => simp only [Nat.mul_zero, Semiring.pow_zero]
  | succ n ih => rw [Nat.mul_succ, Semiring.pow_add, ih, Semiring.pow_succ]
/-- a^z, for b the inverse of a. -/
def pw (a b : R) (z : Int) : R := a ^ z.toNat * b ^ (-z).toNat
theorem pw_sub {a b : R} (h : a * b = 1) (m n : Nat) : pw a b (m - n) = a ^ m * b ^ n := by
  have c : ∀ k : Nat, a ^ k * b ^ k = 1 := fun k => by rw [← CommSemiring.mul_pow, h, Semiring.one_pow]
  unfold pw
  rcases Nat.le_total m n with l | l
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
    rw [show ((m : Int) - (m + k : Nat)).toNat = 0 by omega, show (-((m : Int) - (m + k : Nat))).toNat = k by omega,
      Semiring.pow_add, Semiring.pow_zero]
    have := c m; grind
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
    rw [show (((n + k : Nat) : Int) - n).toNat = k by omega, show (-(((n + k : Nat) : Int) - n)).toNat = 0 by omega,
      Semiring.pow_add, Semiring.pow_zero]
    have := c n; grind
theorem pw_inv {a b : R} (h : a * b = 1) (z : Int) : pw a b z * pw b a z = 1 := by
  have c : ∀ k : Nat, a ^ k * b ^ k = 1 := fun k => by rw [← CommSemiring.mul_pow, h, Semiring.one_pow]
  have := c z.toNat; have := c (-z).toNat
  unfold pw; grind
theorem inv_eq (u : Un R) {b : R} (h : u.1 * b = 1) : u.inv = b := by have := u.mul_inv; grind
theorem as_sub (z : Int) : ∃ m n : Nat, z = m - n := ⟨z.toNat, (-z).toNat, by omega⟩

/-- The units as a module over the integers: addition is the product, and z · u is the power u^z. -/
noncomputable instance unMod : Mod Int (Un R) where
  add a b := ⟨a.1 * b.1, a.inv * b.inv, by have := a.mul_inv; have := b.mul_inv; grind⟩
  zero := ⟨1, 1, by grind⟩
  smul z a := ⟨pw a.1 a.inv z, _, pw_inv a.mul_inv z⟩
  add_comm a b := Subtype.ext (by show a.1 * b.1 = b.1 * a.1; grind)
  add_assoc a b c := Subtype.ext (by show a.1 * b.1 * c.1 = a.1 * (b.1 * c.1); grind)
  zero_add a := Subtype.ext (by show 1 * a.1 = a.1; grind)
  smul_add z a b := Subtype.ext (by
    show pw (a.1 * b.1) (Un.inv _) z = pw a.1 a.inv z * pw b.1 b.inv z
    rw [inv_eq _ (b := a.inv * b.inv) (by show a.1 * b.1 * _ = _; have := a.mul_inv; have := b.mul_inv; grind)]
    unfold pw; rw [CommSemiring.mul_pow, CommSemiring.mul_pow]; grind)
  add_smul r s a := Subtype.ext (by
    show pw a.1 a.inv (r + s) = pw a.1 a.inv r * pw a.1 a.inv s
    obtain ⟨m, n, rfl⟩ := as_sub r; obtain ⟨m', n', rfl⟩ := as_sub s
    rw [show (m : Int) - n + (m' - n') = (m + m' : Nat) - (n + n' : Nat) by omega, pw_sub a.mul_inv, pw_sub a.mul_inv,
      pw_sub a.mul_inv, Semiring.pow_add, Semiring.pow_add]; grind)
  mul_smul r s a := Subtype.ext (by
    show pw a.1 a.inv (r * s) = pw (pw a.1 a.inv s) (Un.inv _) r
    have ba : a.inv * a.1 = 1 := by have := a.mul_inv; grind
    rw [inv_eq ⟨pw a.1 a.inv s, _, pw_inv a.mul_inv s⟩ (pw_inv a.mul_inv s)]
    obtain ⟨m, n, rfl⟩ := as_sub r; obtain ⟨m', n', rfl⟩ := as_sub s
    rw [pw_sub (pw_inv a.mul_inv _), show ((m : Int) - n) * (m' - n') = (m' * m + n' * n : Nat) - (n' * m + m' * n : Nat) by
      simp only [Int.natCast_add, Int.natCast_mul]; grind, pw_sub a.mul_inv, pw_sub a.mul_inv, pw_sub ba]
    simp only [Semiring.pow_add, CommSemiring.mul_pow, pow_mul']; grind)
  one_smul a := Subtype.ext (by
    show a.1 ^ 1 * a.inv ^ 0 = a.1
    rw [Semiring.pow_zero, Semiring.pow_one]; grind)
  zero_smul a := Subtype.ext (by
    show a.1 ^ 0 * a.inv ^ 0 = 1
    simp only [Semiring.pow_zero]; grind)
theorem smul_nat (n : Nat) (u : Un R) : (smul (n : Int) u).1 = u.1 ^ n := by
  show pw _ _ _ = _
  have := pw_sub u.mul_inv n 0
  rw [Semiring.pow_zero] at this
  simp only [Int.natCast_zero, Int.sub_zero] at this; grind
end

/-- Residues modulo N, for N ≥ 1. -/
abbrev Zn (N : Nat) := Fin (N - 1 + 1)
def Zn.of (N a : Nat) : Zn N := Fin.ofNat _ a
theorem Zn.of_val {N : Nat} (h : 0 < N) (a : Nat) : (Zn.of N a).val = a % N := by
  show a % (N - 1 + 1) = _; rw [Nat.sub_add_cancel h]
theorem Zn.of_mod {N : Nat} (h : 0 < N) (a : Nat) : Zn.of N (a % N) = Zn.of N a :=
  Fin.ext (by rw [of_val h, of_val h, Nat.mod_mod])
theorem Zn.of_pow (N a n : Nat) : Zn.of N (a ^ n) = Zn.of N a ^ n :=
  Fin.ext (by rw [Arith.Fp.val_pow]; exact Nat.pow_mod _ _ _)
theorem bezout (a n : Nat) : ∃ x y : Int, a * x + n * y = Nat.gcd a n := by
  induction a, n using Nat.gcd.induction with
  | H0 n => exact ⟨0, 1, by simp⟩
  | H1 a n _ ih =>
    obtain ⟨x, y, e⟩ := ih
    refine ⟨y - (n / a : Nat) * x, x, ?_⟩
    rw [Nat.gcd_rec a n, ← e]
    have : (n : Int) = (n % a : Nat) + a * (n / a : Nat) := by exact_mod_cast (Nat.mod_add_div n a).symm
    generalize ((n % a : Nat) : Int) = r at *; generalize ((n / a : Nat) : Int) = q at *; grind
theorem unit_of_gcd {N a : Nat} (h : Nat.gcd a (N - 1 + 1) = 1) : ∃ b, Zn.of N a * b = 1 := by
  obtain ⟨x, y, e⟩ := bezout a (N - 1 + 1)
  rw [h] at e
  obtain ⟨M, hM⟩ : ∃ M, N - 1 + 1 = M := ⟨_, rfl⟩
  rw [hM] at e
  have p : (0 : Int) < M := by omega
  refine ⟨Zn.of N (x % M).toNat, Fin.ext ?_⟩
  show a % (N - 1 + 1) * ((x % M).toNat % (N - 1 + 1)) % (N - 1 + 1) = 1 % (N - 1 + 1)
  rw [hM, ← Nat.mul_mod]
  have n := Int.emod_nonneg x (Int.ne_of_gt p)
  apply Int.ofNat_inj.1
  simp only [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg n]
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← e, Int.add_mul_emod_self_left]

/-- One unit for each modulus: the target of the openings, in which the modulus is a part of the public key. -/
def Units := (N : Nat) → Un (Zn N)
noncomputable instance unitsMod : Mod Int Units where
  add a b N := a N + b N
  zero _ := 0
  smul z a N := smul z (a N)
  add_comm _ _ := funext fun _ => Mod.add_comm (K := Int) _ _
  add_assoc _ _ _ := funext fun _ => Mod.add_assoc (K := Int) _ _ _
  zero_add _ := funext fun _ => Mod.zero_add (K := Int) _
  smul_add _ _ _ := funext fun _ => Mod.smul_add _ _ _
  add_smul _ _ _ := funext fun _ => Mod.add_smul _ _ _
  mul_smul _ _ _ := funext fun _ => Mod.mul_smul _ _ _
  one_smul _ := funext fun _ => Mod.one_smul _
  zero_smul _ := funext fun _ => Mod.zero_smul _
/-- The residue of a modulo N if it is a unit, and 1 otherwise. -/
noncomputable def unitAt (N a : Nat) : Units := fun M =>
  if h : M = N ∧ Nat.gcd a (M - 1 + 1) = 1 then ⟨Zn.of M a, unit_of_gcd h.2⟩ else 0
/-- Powers in the module are powers modulo N. -/
theorem unit_pow {N a : Nat} (h : 0 < N) (g : Nat.gcd a N = 1) (n : Nat) : smul (n : Int) (unitAt N a) = unitAt N (a ^ n % N) := by
  funext M
  show smul (n : Int) (unitAt N a M) = _
  have g' : Nat.gcd (a ^ n % N) N = 1 := by rw [← Nat.gcd_rec, Nat.gcd_comm]; exact Nat.Coprime.pow_left n g
  unfold unitAt
  by_cases c : M = N
  · subst c
    rw [dif_pos ⟨rfl, by rwa [Nat.sub_add_cancel h]⟩, dif_pos ⟨rfl, by rwa [Nat.sub_add_cancel h]⟩]
    exact Subtype.ext ((smul_nat n _).trans ((Zn.of_pow M a n).symm.trans (Zn.of_mod h _).symm))
  · rw [dif_neg fun z => c z.1, dif_neg fun z => c z.1]; exact Lss.smul_zero _

/-- l is a multiple of the exponent of the group of units modulo N. -/
def Kills (N l : Nat) : Prop := ∀ a, Nat.gcd a N = 1 → a ^ l % N = 1
theorem Kills.pow {N l a : Nat} (h : Kills N l) (g : Nat.gcd a N = 1) (t : Nat) : a ^ (1 + l * t) % N = a % N := by
  rw [Nat.pow_add, Nat.pow_one, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (a ^ l), h a g, Nat.one_pow, ← Nat.mul_mod, Nat.mul_one]
/-- For N = p q with distinct odd primes, each common multiple of p − 1 and q − 1 serves. -/
theorem kills_primes {p q l : Nat} [hp : Arith.PrimeMod p] [hq : Arith.PrimeMod q] (c : Nat.Coprime p q) (h1 : p - 1 ∣ l)
    (h2 : q - 1 ∣ l) : Kills (p * q) l := fun a g => by
  have one : ∀ r [hr : Arith.PrimeMod r], r - 1 ∣ l → Nat.gcd a r = 1 → r ∣ a ^ l - 1 ∧ 1 ≤ a ^ l := fun r hr ⟨k, e⟩ g => by
    have := hr.three_le
    have z : a % r ≠ 0 := fun z => by rw [Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero z)] at g; omega
    have m : a ^ l % r = 1 := by rw [e, Nat.pow_mul, Nat.pow_mod, hr.fermat a z, Nat.one_pow]; exact Nat.mod_eq_of_lt (by omega)
    have := Nat.mod_add_div (a ^ l) r
    exact ⟨⟨a ^ l / r, by omega⟩, by omega⟩
  obtain ⟨g1, g2⟩ := Nat.coprime_mul_iff_right.1 g
  obtain ⟨t, e⟩ := c.mul_dvd_of_dvd_of_dvd (one p h1 g1).1 (one q h2 g2).1
  have := (one p h1 g1).2
  have := Nat.mul_le_mul hp.three_le hq.three_le
  rw [show a ^ l = 1 + p * q * t by omega, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (by omega)

variable {Pt Pb In Nm X T O Out HX HY : Type}
/-- An algorithm ev that runs after a public test. opn is the map that the program opens, and back recovers its value. -/
structure Fev (X Pb In T O Out HX HY : Type) where
  gen : Dist X
  pub : X → Pb
  test : Pb → In → HP HX HY (Option T)
  ev : X → T → Out
  opn : Pb → T → X → O
  back : Pb → In → Out → O
variable (L : Fev X Pb In T O Out HX HY)
/-- For keys of key generation and inputs that pass the test, the opened value follows from the public key, the input and the output. -/
def Fev.Back : Prop := ∀ k, L.gen.Supp k → ∀ m,
  All (fun o => ∀ t, o = some t → L.back (L.pub k) m (L.ev k t) = L.opn (L.pub k) t k) (L.test (L.pub k) m)
def Fev.alg : Alg X Pb In (Option Out) HX HY := ⟨L.gen, L.pub, fun k m => (L.test (L.pub k) m).prog.map fun o => o.map (L.ev k)⟩
def Fev.prg (once : Bool) (o0 : O) : Prg Pt Pb In (Nm × List Pt) X O HX HY where
  once := once
  G _ := [0]
  W a _ := some a.2
  next _ p m vs := match vs, p with
    | [], [q] => hbind (L.test q m) fun o => .ret (o.map fun t v => L.opn q t (v 0))
    | _, _ => .ret none
  o0 := o0
def Fev.sim (_ : Nm × List Pt) (p : List Pb) (m : In) (o : Option Out) : Prog HX HY (List O) :=
  .ret (match p, o with | q :: _, some y => [L.back q m y] | _, _ => [])

theorem Fev.maps {q : ((Nat → X) → O) → Prop} (h : ∀ p t, q fun v => L.opn p t (v 0)) (once : Bool) (o0 : O) (a : Nm × List Pt) (p m vs) :
    All (fun o => ∀ φ, o = some φ → q φ) ((L.prg once o0).next a p m vs) := by
  rcases vs with _ | ⟨v, l⟩
  · rcases p with _ | ⟨y, _ | ⟨y', p⟩⟩
    · exact fun _ h => nomatch h
    · refine all_bind (all_true _) fun o _ φ e => ?_
      cases o with
      | none => cases e
      | some t => cases e; exact h y t
    · exact fun _ h => nomatch h
  · exact fun _ h => nomatch h
theorem Fev.shape (once : Bool) (o0 : O) : Shape (L.prg (Pt := Pt) (Nm := Nm) once o0) (fun _ => none) 1 where
  groups _ := rfl
  fresh _ _ h := nomatch h
  depth _ p _ vs h := by cases vs with | nil => cases h | cons v l => rfl
  reads := L.maps (q := fun φ => ∀ v v', (∀ g ∈ [0], v g = v' g) → φ v = φ v') (fun p t v v' e => congrArg (L.opn p t) (e 0 (List.mem_singleton.2 rfl))) once o0
theorem Fev.outSim (h : L.Back) (once : Bool) (o0 : O) (D : X → Dist X) (mk : List Pt → Pb) (uY : List HY) :
    OutSim (L.prg (Nm := Nm) once o0) L.alg D mk (fun _ => none) 1 uY L.sim 0 where
  key k a m τ hk _ := Close.of_eqv fun G => by
    simp only [trace, Fev.prg, Fev.alg, prog_hbind, E_run_bind, E_run_map, HP.prog, E_ret]
    refine E_congr_supp fun r hr => ?_
    have b := ev_all (h k hk m) (ev_supp _ hr)
    rcases r with ⟨_ | t, τ'⟩
    · simp only [Option.map, HP.prog, Fev.sim, E_ret]
    · simp only [Option.map, HP.prog, Fev.sim, E_ret, b t rfl, two, List.nil_append]
  slot _ _ _ _ _ _ _ h := nomatch h
/-- **The evaluation class for an algorithm that does not compute its output from the opened value**: error 0. -/
theorem Fev.realizes (h : L.Back) (once : Bool) (o0 : O) (P : Pol Pt) (x0 : X) (D : X → Dist X) (mk : List Pt → Pb) {uY : List HY}
    (hY : uY ≠ []) : Realizes 0 (ideal (L.prg (Nm := Nm) once o0) P x0 uY (stdSrc L.gen L.pub D mk 0))
      (simStd (L.prg once o0) P mk (fun _ => none) 0 L.sim) (L.alg.res P once uY) :=
  (sim_realizes P x0 0 hY Rat.le_refl (L.shape once o0) (L.outSim h once o0 D mk uY)).mono (by simp)

end Frm.Ev

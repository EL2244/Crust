import Frm.EvUnit
import Frm.LssInst
namespace Frm.Ev
open Skel Skel.Dist Comp Classical Frm.Std
open Frm.Mod (smul)
variable {Pt Nm In HX A C : Type}

/-- The record (d, N, e) of an RSA key: e d ≡ 1 modulo a multiple l of the exponent of the units modulo N. -/
def RsaKey (k : Int × Int × Int) : Prop := ∃ d N e l t : Nat, k = ((d : Int), (N : Int), (e : Int)) ∧ 0 < N ∧ Kills N l ∧ e * d = 1 + l * t
/-- The program for RSA-FDH with public key (N, e): it opens H(m)^d among the units modulo N, and stops if H(m) is not a unit.
Key generation draws the modulus. -/
noncomputable def rsa (gen : Dist (Int × Int × Int)) (enc : Nat × Nat → In → HX) :
    Fev (Int × Int × Int) (Nat × Nat) In Nat Units Nat HX Nat where
  gen := gen
  pub k := (k.2.1.toNat, k.2.2.toNat)
  test p m := .ask (enc p m) fun h => .ret (if Nat.gcd h p.1 = 1 then some h else none)
  ev k h := h ^ k.1.toNat % k.2.1.toNat
  opn p h k := smul k.1 (unitAt p.1 h)
  back p _ σ := unitAt p.1 σ
/-- **The single-party signer** answers H(m)^d mod N on all inputs. The verifier tests σ < N and σ^e ≡ H(m) modulo N. -/
def fdh (gen : Dist (Int × Int × Int)) (enc : Nat × Nat → In → HX) : Alg (Int × Int × Int) (Nat × Nat) In Nat HX Nat where
  gen := gen
  pub k := (k.2.1.toNat, k.2.2.toNat)
  eval k m := .ask (enc (k.2.1.toNat, k.2.2.toNat) m) fun h => .ret (h ^ k.1.toNat % k.2.1.toNat)
def rsaVf (enc : Nat × Nat → In → HX) (p : Nat × Nat) (m : In) (σ : Nat) : Prog HX Nat Bool :=
  .ask (enc p m) fun h => .ret (decide (σ < p.1 ∧ σ ^ p.2 % p.1 = h % p.1))
/-- The simulator repeats the test on H(m) and returns the signature. -/
noncomputable def rsaSim (enc : Nat × Nat → In → HX) (_ : Nm × List Pt) (p : List (Nat × Nat)) (m : In) (σ : Nat) : Prog HX Nat (List Units) :=
  match p with
  | q :: _ => .ask (enc q m) fun h => .ret (if Nat.gcd h q.1 = 1 then [unitAt q.1 σ] else [])
  | [] => .ret []

variable {gen : Dist (Int × Int × Int)} (enc : Nat × Nat → In → HX)
theorem rsa_sim (hg : ∀ k, gen.Supp k → RsaKey k) (once : Bool) (D) (mk : List Pt → Nat × Nat) (uY : List Nat) :
    OutSim ((rsa gen enc).prg (Nm := Nm) once 0) (fdh gen enc) D mk (fun _ => none) 1 uY (rsaSim enc) 0 where
  key k a m τ hk _ := Close.of_eqv fun G => by
    obtain ⟨d, N, e, l, s, rfl, p, -⟩ := hg k hk
    simp only [trace, Fev.prg, rsa, fdh, rsaSim, hbind, HP.prog, Prog.bind, E_ask, Int.toNat_natCast]
    refine E_congr_supp fun r hr => ?_
    rw [E_lazy_some (Run.lazy_ext hr).1]
    by_cases g : Nat.gcd r.1 N = 1
    · have g' : Nat.Coprime r.1 N := g
      simp only [g, g', if_true, Option.map, HP.prog, E_ret, two, List.nil_append, unit_pow p g d]
    · have g' : ¬ Nat.Coprime r.1 N := g
      simp only [g, g', if_false, Option.map, HP.prog, E_ret]
  slot _ _ _ _ _ _ _ h := nomatch h

/-- For a unit h, the verifier's equation has exactly one solution, the answer of the signer. -/
theorem rsa_unique {d N e l t h σ : Nat} (p : 0 < N) (k : Kills N l) (ed : e * d = 1 + l * t) (he : 0 < e) (g : Nat.gcd h N = 1) :
    (σ < N ∧ σ ^ e % N = h % N) ↔ σ = h ^ d % N := by
  refine ⟨fun ⟨a, b⟩ => ?_, fun a => ⟨a ▸ Nat.mod_lt _ p, by rw [a, ← Nat.pow_mod, ← Nat.pow_mul, Nat.mul_comm, ed, k.pow g]⟩⟩
  have u : Nat.Coprime (σ ^ e) N := by
    unfold Nat.Coprime; rw [Nat.gcd_comm, Nat.gcd_rec, b, ← Nat.gcd_rec, Nat.gcd_comm, g]
  have u' : Nat.gcd σ N = 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    exact (Nat.coprime_mul_iff_left.1 (Nat.pow_succ .. ▸ u)).2
  rw [Nat.pow_mod h, ← b, ← Nat.pow_mod, ← Nat.pow_mul, ed, k.pow u', Nat.mod_eq_of_lt a]
/-- **Correctness**: the signature passes the verifier if H(m) is a unit. -/
theorem rsa_correct {k} (hk : RsaKey k) (uY : List Nat) (m : In) (τ) {σ τ'} (h : (((fdh gen enc).eval k m).run (lazy uY) τ).Supp (σ, τ')) :
    ∃ y, look τ' (enc ((fdh gen enc).pub k) m) = some y ∧ (Nat.gcd y k.2.1.toNat = 1 →
      ∀ G, ((rsaVf enc ((fdh gen enc).pub k) m σ).run (lazy uY) τ').E G = G (true, τ')) := by
  obtain ⟨d, N, e, l, t, rfl, p, kl, ed⟩ := hk
  obtain ⟨r, hr, h⟩ := supp_bind h
  have lk := (Run.lazy_ext hr).1
  cases supp_pure h
  refine ⟨r.1, lk, fun g G => ?_⟩
  have he : 0 < e := Nat.pos_of_ne_zero fun z => by rw [z] at ed; omega
  show ((rsaVf enc (N, e) m (r.1 ^ d % N)).run _ _).E G = _
  simp only [rsaVf, E_ask, E_ret]
  rw [E_lazy_some (show look r.2 (enc (N, e) m) = _ from lk), decide_eq_true ((rsa_unique p kl ed he g).2 rfl)]

variable (hg : ∀ k, gen.Supp k → RsaKey k) (once : Bool) (P : Pol Pt) (mk : List Pt → Nat × Nat) {uY : List Nat} (hY : uY ≠ [])
include hg hY
/-- **A forgery against the parties on any MPC layer is a forgery against RSA-FDH**, up to the error of the layer. -/
theorem rsa_cma (B : BoxPar Pt (Int × Int × Int) Units) (hc : B.cor = P.cor) (hB : B.Reads) {δ : Rat}
    {R : Res (BH Pt (Lab (Nm × List Pt) In) (Int × Int × Int) Units) (BB (Nat × Nat) Units) A C} {σ}
    (hR : Realizes δ R σ ((box B).on (stdSrc gen (fdh gen enc).pub (fun _ => .pure (0, 0, 0)) mk 0))) (T) :
    forge P once (rsaVf enc) (scheme ((rsa gen enc).prg once 0) P uY R) T ≤ cma (fdh gen enc) (rsaVf enc) uY (toCma
      (((((σ.left HX Nat).right _ _).comp (simRun ((rsa gen enc).prg once 0) P B _ _)).comp
        (simStd ((rsa gen enc).prg once 0) P mk (fun _ => none) 0 (rsaSim enc))).absorb T)) + δ := by
  have := engine_cma (F := fdh gen enc) P B hc hB 0 hY Rat.le_refl ((rsa gen enc).shape once 0) (rsa_sim enc hg once _ mk uY) hR (rsaVf enc) T
  rwa [Rat.mul_zero, Rat.add_zero] at this
omit hg hY

theorem kills_small {N l : Nat} (p : 0 < N) (h : ∀ a, a < N → Nat.gcd a N = 1 → a ^ l % N = 1) : Kills N l := fun a g => by
  rw [Nat.pow_mod]; exact h _ (Nat.mod_lt _ p) (by rw [← Nat.gcd_rec, Nat.gcd_comm, g])
/-- Standard keys: N = p q and e d ≡ 1 modulo lcm(p − 1, q − 1). -/
theorem rsaKey_primes {p q d e : Nat} [hp : Arith.PrimeMod p] [hq : Arith.PrimeMod q] (c : Nat.Coprime p q)
    (ed : e * d % Nat.lcm (p - 1) (q - 1) = 1) : RsaKey (d, (p * q : Nat), e) :=
  ⟨d, p * q, e, _, e * d / Nat.lcm (p - 1) (q - 1), rfl, Nat.mul_pos (by have := hp.three_le; omega) (by have := hq.three_le; omega),
    kills_primes c (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _), by have := Nat.mod_add_div (e * d) (Nat.lcm (p - 1) (q - 1)); omega⟩
/-- Replicated shares over the integers among three parties, of which the last is corrupt. -/
noncomputable def rep3 : Lss.Par (Fin 3) Nat Int := Lss.replicated Int (fun _ => 0) (fun _ => 3) (fun _ t => [Fin.ofNat 3 t]) fun _ => 2
def pol3 : Pol (Fin 3) := ⟨(· = 2), (· = [0, 1, 2])⟩
theorem rep3_ok : rep3.Hides pol3.cor ∧ rep3.Quorum pol3.cor pol3.ok :=
  ⟨Lss.replicated_hides (fun _ => by decide) (by decide),
   Lss.replicated_quorum (fun _ => by decide) fun W hW => ⟨0, fun _ _ => rfl, by subst hW; decide⟩⟩

end Frm.Ev

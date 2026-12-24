import Frm.AbbInst
namespace Frm.Inv
open Skel Skel.Prog Skel.Dist Comp Lean.Grind Classical
variable {Pt Ky Pk In X O HX HY α : Type}

abbrev MQ (Pt In HX : Type) := SH Pt In HX ⊕ (EA Pt In Nat ⊕ (SA Pt ⊕ HX))
abbrev MA (Pt Pk In O HY : Type) := SB (Pub Pt Pk Unit) HY ⊕ (EC Pt (Pub Pt Pk Unit) In O ⊕ (SC Pk Unit ⊕ HY))
/-- The program of the class on slots that may serve many inputs. -/
def Cls.many (C : Cls Ky Pk Unit In X O HX HY) : Prg Pt (Pub Pt Pk Unit) In Nat X O HX HY := { C.prg with once := false }
def opened (m : In) (k : O → Prog (MQ Pt In HX) (MA Pt Pk In O HY) α) : Prog (MQ Pt In HX) (MA Pt Pk In O HY) α :=
  .ask (.inr (.inl (.opn 0 m))) fun a => match a with | .inr (.inl (.val (some v))) => k v | _ => Prog.fail
def hashed (x : HX) (k : HY → Prog (MQ Pt In HX) (MA Pt Pk In O HY) α) : Prog (MQ Pt In HX) (MA Pt Pk In O HY) α :=
  .ask (.inr (.inr (.inr x))) fun a => match a with | .inr (.inr (.inr h)) => k h | _ => Prog.fail
/-- Party i approves m₀ and m₁, and both are bound to slot 0. The continuation gets the public key that i outputs. -/
def both (i : Pt) (m₀ m₁ : In) (k : Pk → Prog (MQ Pt In HX) (MA Pt Pk In O HY) α) : Prog (MQ Pt In HX) (MA Pt Pk In O HY) α :=
  .ask (.inl (.approve (i, m₀, none))) fun _ => .ask (.inl (.approve (i, m₁, none))) fun _ =>
  .ask (.inr (.inr (.inl (.give i)))) fun _ => .ask (.inr (.inr (.inl (.new 0 [i])))) fun _ =>
  .ask (.inr (.inr (.inl (.hand 0 i)))) fun _ => .ask (.inr (.inl (.hold i 1))) fun _ => .ask (.inr (.inl (.hold i 0))) fun _ =>
  .ask (.inr (.inl (.bind 0 m₀))) fun _ => .ask (.inr (.inl (.bind 0 m₁))) fun _ =>
  .ask (.inl (.key i)) fun a => match a with | .inl (.key (some (.key y))) => k y | _ => Prog.fail

variable {K G G₂ : Type} [Field K] [Mod K G] [Mod K G₂] {u : List K} (hu : All u) (P : Pol Pt) {i : Pt} {W' : List Pt}
  (hi : P.cor i = false) (hW : P.ok W') (hiW : i ∈ W') {m₀ m₁ : In} {uY : List HY} (hY : uY ≠ [])
/-- From ω (x + m₀) and ω (x + m₁), find ω and then x. The output is the public key and this value. -/
def bbSolve (sc : In → K) (i : Pt) (m₀ m₁ : In) : Prog (MQ Pt In HX) (MA Pt G₂ In (W K G) HY) (G₂ × K) :=
  both i m₀ m₁ fun y => opened m₀ fun a => opened m₁ fun b => .ret (y, a.1 * ((a.1 - b.1) * (sc m₀ - sc m₁)⁻¹)⁻¹ - sc m₀)
/-- From two signatures on one nonce, find k and then x. -/
def ecdsaSolve (conv : G → K) (pt : In → HX) (hs : HY → K) (i : Pt) (m₀ m₁ : In) : Prog (MQ Pt In HX) (MA Pt G In (W K G) HY) (G × K) :=
  both i m₀ m₁ fun y => opened m₀ fun R => opened m₀ fun a => opened m₁ fun _ => opened m₁ fun b =>
  hashed (pt m₀) fun h₀ => hashed (pt m₁) fun h₁ => .ret (y, (a.1 * ((hs h₀ - hs h₁) * (a.1 - b.1)⁻¹) - hs h₀) * (conv R.2.2)⁻¹)

include hu hi hW hiW hY
/-- **A mask must serve one input**: the adversary finds the key of the Boneh-Boyen signature unless ω = 0. -/
theorem bb_many_broken (g₂ : G₂) (g : G) (pt : In → HX) (sc : In → K) (h01 : sc m₀ ≠ sc m₁) :
    (unif u).Pr (fun ω => decide (ω ≠ 0)) ≤ ((bbSolve (G := G) sc i m₀ m₁).out (ideal (bbCls u g₂ pt g fun m (_ : HY) => sc m).many P z4 uY
      ((bbCls u g₂ pt g fun m (_ : HY) => sc m).src 1)).sys).Pr fun o => decide (o.2 •• g₂ = o.1) := by
  have ne : m₀ ≠ m₁ := fun e => h01 (by rw [e])
  have s0 : P.Signed false [(i, m₁, none), (i, m₀, none)] m₀ := ⟨W', hW, i, hiW, hi, .inl (by simp)⟩
  have s1 : P.Signed false [(i, m₁, none), (i, m₀, none)] m₁ := ⟨W', hW, i, hiW, hi, .inl (by simp)⟩
  have m := mass_unif hY
  have fin : (unif u).E (fun ω => ind !decide (ω = 0)) ≤ (unif u).E fun x => (unif u).E fun ω => ind (decide
      (((sc m₀ * ω + 1 * (ω * x) + 0 * 0 + 0 * 0) * ((sc m₀ * ω + 1 * (ω * x) + 0 * 0 + 0 * 0 - (sc m₁ * ω + 1 * (ω * x) + 0 * 0 + 0 * 0)) *
        (sc m₀ - sc m₁)⁻¹)⁻¹ - sc m₀) •• g₂ = x •• g₂)) := by
    rw [← E_one (List.ne_nil_of_mem (hu.mem 0)) ((unif u).E _)]
    refine E_mono _ fun x => E_mono _ fun ω => ?_
    by_cases c : ω = 0
    · simp [c, ind_nonneg]
    · rw [show (sc m₀ * ω + 1 * (ω * x) + 0 * 0 + 0 * 0 - (sc m₁ * ω + 1 * (ω * x) + 0 * 0 + 0 * 0)) * (sc m₀ - sc m₁)⁻¹ = ω by grind,
        show (sc m₀ * ω + 1 * (ω * x) + 0 * 0 + 0 * 0) * ω⁻¹ - sc m₀ = x by grind]
      simp [ind_le_one]
  by_cases e : pt m₀ = pt m₁ <;>
  simp [bbSolve, both, opened, Pr, Prog.out, ideal, Res.sys, Proto.on, Res.par, oracle, exec, wrap, Prog.run, Prog.map, Prog.bind,
    Cls.many, Cls.prg, Cls.slots, ans, bbCls, prodF, List.range_succ, setAt, inL, inR, HP.prog, read1, Prg.name, put, Cache.keep, Cache.val, pubs,
    ESt.Ready, lazy, look, s0, s1, hi, ne, ne.symm, e, form, dot, E_const, m, mass_pure] <;>
  exact fin
omit hY in
/-- **A nonce of ECDSA must serve one input**: the adversary finds the key unless r = 0 or the two hash values agree. -/
theorem ecdsa_many_broken (g : G) (conv : G → K) (pt : In → HX) (hs : HY → K) (h01 : pt m₀ ≠ pt m₁) :
    (unif (nz u)).E (fun k => (unif uY).E fun h => (unif uY).Pr fun h' => decide (conv (k •• g) ≠ 0 ∧ hs h ≠ hs h')) ≤
      ((ecdsaSolve conv pt hs i m₀ m₁).out (ideal (ecdsaLate u g conv pt hs).many P z4 uY
        ((ecdsaLate u g conv pt hs).src 1)).sys).Pr fun o => decide (o.2 •• g = o.1) := by
  have ne : m₀ ≠ m₁ := fun e => h01 (by rw [e])
  have s0 : P.Signed false [(i, m₁, none), (i, m₀, none)] m₀ := ⟨W', hW, i, hiW, hi, .inl (by simp)⟩
  have s1 : P.Signed false [(i, m₁, none), (i, m₀, none)] m₁ := ⟨W', hW, i, hiW, hi, .inl (by simp)⟩
  simp [ecdsaSolve, both, opened, hashed, Pr, Prog.out, ideal, Res.sys, Proto.on, Res.par, oracle, exec, wrap, Prog.run, Prog.map, Prog.bind,
    Cls.many, Cls.prg, Cls.slots, ans, ecdsaLate, sMap, prodF, List.range_succ, setAt, inL, inR, HP.prog, read1, Prg.name, put, Cache.keep,
    Cache.val, pubs, ESt.Ready, lazy, look, s0, s1, hi, ne, ne.symm, h01, h01.symm, form, dot]
  rw [← E_one (nz_ne hu) ((unif (nz u)).E _)]
  refine E_mono _ fun x => E_mono_supp fun k hk => E_mono _ fun h => E_mono _ fun h' => ?_
  have k0 := supp_nz hk
  rw [show 1 * k + 0 * k⁻¹ + 0 * (k⁻¹ * x) + 0 * 0 = k by grind]
  generalize conv (k •• g) = r
  by_cases c : r = 0
  · simp [c, ind_nonneg]
  by_cases d : hs h = hs h'
  · simp [d, ind_nonneg]
  · rw [show (hs h - hs h') * (0 * k + hs h * k⁻¹ + r * (k⁻¹ * x) + 0 * 0 - (0 * k + hs h' * k⁻¹ + r * (k⁻¹ * x) + 0 * 0))⁻¹ = k by
      rw [show 0 * k + hs h * k⁻¹ + r * (k⁻¹ * x) + 0 * 0 - (0 * k + hs h' * k⁻¹ + r * (k⁻¹ * x) + 0 * 0) = (hs h - hs h') * k⁻¹ by grind]
      have : hs h - hs h' ≠ 0 := by grind
      grind, show ((0 * k + hs h * k⁻¹ + r * (k⁻¹ * x) + 0 * 0) * k - hs h) * r⁻¹ = x by grind]
    simp [ind_le_one]
end Frm.Inv

import Frm.SigFit
import Frm.SigPre
namespace Frm.Sig
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
open Frm.Mod (smul)
variable {K X Y In HX HY Pt : Type}

/-- Two responses on one nonce give the key if c − c' has an inverse d. -/
theorem reuse_key [CommRing K] [Mod K X] (x k : X) {c c' d : K} (h : d * (c - c') = 1) :
    smul d (k + smul c x + smul (-1 : K) (k + smul c' x)) = x := by
  rw [reuse, ← Mod.mul_smul, h, Mod.one_smul]

section
variable [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
/-- Responses of any number of sessions (ρ, k, c) with public commitments combine: the sum passes the verifier's test for the
challenge Σ ρ c. -/
theorem combine_all (x : X) (l : List (K × X × K)) :
    S.φ (Lss.msum K l fun s => smul s.1 (s.2.1 + smul s.2.2 x)) =
      Lss.msum K l (fun s => smul s.1 (S.φ s.2.1)) + smul (Lss.ksum l fun s => s.1 * s.2.2) (S.φ x) := by
  rw [Lss.ksum_smul, ← Lss.msum_add]
  induction l with
  | nil => exact phi_zero S
  | cons s l ih =>
    have := S.lin 0 (s.2.1 + smul s.2.2 x) s.1
    rw [Mod.zero_add (K := K), phi_zero, Mod.zero_add (K := K)] at this
    rw [Lss.msum_cons, Lss.msum_cons, phi_add, ih, this, S.lin, Mod.smul_add, Mod.mul_smul]
end

variable [Field K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
/-- The program late on slots that may serve many inputs. -/
def lateMany : PG Pt X Y In HX HY := { late S with once := false }
variable {α : Type}

theorem solved (hg : S.gen.mass = 1) (hX : S.uX ≠ []) {uY : List HY} (hY : uY ≠ []) :
    ((unif uY).E fun h => (unif uY).E fun h' => ind !decide (S.chal h = S.chal h')) ≤ S.gen.E fun x => (unif S.uX).E fun k =>
      (unif uY).E fun h₀ => (unif uY).E fun h₁ => (unif uY).E fun h => ind (decide (S.φ (smul (S.chal h) (smul (S.chal h₀ - S.chal h₁)⁻¹
        (k + smul (S.chal h₀) x + smul (-1 : K) (k + smul (S.chal h₁) x)))) = 0 + smul (S.chal h) (S.φ x))) := by
  have one : ∀ {β : Type} {d : Dist β} (_ : d.mass = 1) (c : Rat), c ≤ d.E fun _ => c := fun h c => by
    rw [E_const, h, Rat.one_mul]; exact Rat.le_refl
  refine Rat.le_trans (one hg _) (E_mono _ fun x => Rat.le_trans (one (mass_unif hX) _) (E_mono _ fun k => E_mono _ fun h₀ =>
    E_mono _ fun h₁ => Rat.le_trans (one (mass_unif hY) _) (E_mono _ fun h => ?_)))
  by_cases c : S.chal h₀ = S.chal h₁
  · simp [c, ind_nonneg]
  · have := S.lin 0 x (S.chal h)
    rw [Mod.zero_add (K := K), phi_zero] at this
    rw [reuse_key x k (by grind), this]; simp [ind_le_one]

/-- The program early with no echo. -/
def earlyBare : PG Pt X Y In HX HY := { early S with once := false }
abbrev BQ (Pt X Y In HX : Type) := SH Pt In HX ⊕ ((Pt × Act Nat In) ⊕ ((BN Pt (Lab Nat In) X (Y × X) ⊕ Std.SA Pt) ⊕ HX))
abbrev BA (Pt X Y In HY : Type) := SB (Pub Pt Y) HY ⊕ (Unit ⊕ ((BD Pt (Lab Nat In) X (Y × X) ⊕ Pre.SC (Pub Pt Y) Y) ⊕ HY))
def toSrc (q : Std.SA Pt) (k : Prog (BQ Pt X Y In HX) (BA Pt X Y In HY) α) : Prog (BQ Pt X Y In HX) (BA Pt X Y In HY) α :=
  .ask (.inr (.inr (.inl (.inr q)))) fun _ => k
/-- A call of the source that returns the public key or a commitment. -/
def point (q : Std.SA Pt) (k : Y → Prog (BQ Pt X Y In HX) (BA Pt X Y In HY) α) : Prog (BQ Pt X Y In HX) (BA Pt X Y In HY) α :=
  .ask (.inr (.inr (.inl (.inr q)))) fun a => match a with
    | .inr (.inr (.inl (.inr (.pub (.key y))))) => k y | .inr (.inr (.inl (.inr (.part (some r))))) => k r | _ => Prog.fail
/-- The first two values that the resource for openings has revealed. -/
def twoOpened (k : X → X → Prog (BQ Pt X Y In HX) (BA Pt X Y In HY) α) : Prog (BQ Pt X Y In HX) (BA Pt X Y In HY) α :=
  .ask (.inr (.inr (.inl (.inl .log)))) fun a => match a with
    | .inr (.inr (.inl (.inl (.log [b, a])))) => k a.2.2.2 b.2.2.2 | _ => Prog.fail
def toH (x : HX) (k : HY → Prog (BQ Pt X Y In HX) (BA Pt X Y In HY) α) : Prog (BQ Pt X Y In HX) (BA Pt X Y In HY) α :=
  .ask (.inr (.inr (.inr x))) fun a => match a with | .inr (.inr (.inr h)) => k h | _ => Prog.fail
/-- Party i approves m₀ and party j approves m₁. Each begins slot 0 once, and the two requests give the key. -/
def splitSlot (W : List Pt) (i j : Pt) (m₀ m₁ m₂ : In) : Prog (BQ Pt X Y In HX) (BA Pt X Y In HY) (Pt × In × Y × X) :=
  .ask (.inl (.approve (i, m₀, none))) fun _ => .ask (.inl (.approve (j, m₁, none))) fun _ =>
  toSrc (.give i) <| toSrc (.give j) <| point .pub fun y => point (.new 0 W) fun r => toSrc (.hand 0 i) <| toSrc (.hand 0 j) <|
  .ask (.inr (.inl (i, .begin 0 m₀))) fun _ => .ask (.inr (.inl (j, .begin 0 m₁))) fun _ => twoOpened fun z₀ z₁ =>
  toH (S.enc y r m₀) fun h₀ => toH (S.enc y r m₁) fun h₁ => toH (S.enc y 0 m₂) fun h =>
  .ret (i, m₂, 0, smul (S.chal h) (smul (S.chal h₀ - S.chal h₁)⁻¹ (z₀ + smul (-1 : K) z₁)))

/-- **The echo is needed.** Without it the parties' protocol over openings is broken, although each party uses the slot once. -/
theorem echo_needed (P : Pol Pt) (once : Bool) (B : BoxPar Pt X (Y × X)) (hc : B.cor = P.cor) (hB : ∀ G φ, Lin K G φ → B.adm G φ)
    {i j : Pt} {W : List Pt} (hij : i ≠ j) (hi : P.cor i = false) (hj : P.cor j = false) (hW : P.ok W) (hQ : B.Q W) (hiW : i ∈ W) (hjW : j ∈ W)
    (hP : ∀ V, P.ok V → ∃ l ∈ V, P.cor l = false) {m₀ m₁ m₂ : In}
    (h01 : m₀ ≠ m₁) (h02 : m₀ ≠ m₂) (h12 : m₁ ≠ m₂) (he : ∀ y r r' m m', S.enc y r m = S.enc y r' m' → m = m')
    (hg : S.gen.mass = 1) (hX : S.uX ≠ []) {uY : List HY} (hY : uY ≠ []) (n : Nat) :
    (unif uY).E (fun h => (unif uY).Pr fun h' => decide (S.chal h ≠ S.chal h')) ≤ forge P once S.vf
      (scheme (earlyBare S) P uY ((box B).on (Pre.preSrc S.shown (fun W r => .slot W (some r)) (n + 1)))) (splitSlot S W i j m₀ m₁ m₂) := by
  have s2 : ¬ P.Signed once [(j, m₁, none), (i, m₀, none)] m₂ := fun ⟨V, o, g⟩ => by
    cases once
    · obtain ⟨l, -, -, a⟩ := g; simp [Approved] at a; grind
    · obtain ⟨l, a, b⟩ := hP V o; have := g l a b; simp [Approved] at this; grind
  have ad : ∀ c : K, B.adm [0, 1] fun v => ((0 : Y), v 1 + smul c (v 0)) := fun c => hB _ _ (lin_resp 0 c)
  have e01 : ∀ y r r', S.enc y r m₀ ≠ S.enc y r' m₁ := fun _ _ _ e => h01 (he _ _ _ _ _ e)
  have e10 : ∀ y r r', S.enc y r m₁ ≠ S.enc y r' m₀ := fun _ _ _ e => h01 (he _ _ _ _ _ e).symm
  have e02 : ∀ y r r', S.enc y r m₀ ≠ S.enc y r' m₂ := fun _ _ _ e => h02 (he _ _ _ _ _ e)
  have e12 : ∀ y r r', S.enc y r m₁ ≠ S.enc y r' m₂ := fun _ _ _ e => h12 (he _ _ _ _ _ e)
  simp [forge, game, splitSlot, toSrc, point, twoOpened, toH, note, via, Pr, Prog.out, scheme, Res.sys, Proto.on, Res.par, oracle, run, party, box, wrap, Prog.run,
    Prog.map, Prog.bind, Pre.preSrc, earlyBare, early, inL, inR, HP.prog, read1, readAll, infos, opn, advance, Prg.name, put, Cache.keep,
    Cache.val, Sigma.shown, Approved, lazy, look, s2, hc, hi, hj, hij, hij.symm, hW, hQ, hiW, hjW, ad, e01, e10, e02, e12, viaHash, Sigma.vf, call]
  exact solved S hg hX hY
end Frm.Sig

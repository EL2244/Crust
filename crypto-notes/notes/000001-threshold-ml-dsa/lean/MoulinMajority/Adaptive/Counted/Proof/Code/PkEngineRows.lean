-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.PkEngineRows`.
import MoulinMajority.Adaptive.Counted.Proof.Code.PkEngineAt
import MoulinMajority.Adaptive.Counted.Proof.Code.RunFastEq
import MoulinMajority.Adaptive.Static.Proof.Packed.ProgSolveAll
import MoulinMajority.Adaptive.Static.Proof.Packed.SizeBounds
import MoulinMajority.Adaptive.Static.Proof.Packed.StopChainAll
import MoulinMajority.Counted.Proof.Programs.AlgQuad
open Cost Moulin Moulin.Proof.Nonce MoulinMajority.Adaptive.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Engine
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
open MoulinMajority.Adaptive.Code.Early MoulinMajority.Adaptive.Code.PkDeal MoulinMajority.Run MoulinMajority.Adaptive.Run
variable {G : Setup} {E : Library} {v w : Val} {c c' c'' d g c₁ c₂ c₃ c₄ : Code} {a b j k m m' m'' n s N m₁ m₂ m₃ m₄ β : ℕ}
variable {x : Ctx G} {y : Bool} {l : ℕ → ℕ} {r : Broadcast G} {p : ℕ}

theorem seekTo (E : Library) (v : Val) (n N : ℕ) [h : Up E v n k c m] [l : Le k N] : Ev E v n (upto N) c m :=
  h.ev.as fun _ u => ⟨u.1, u.2.trans l.out⟩
abbrev Line := List (Fp × Fp) × Fp
abbrev pairsAs : _root_.Cost.Rep (List (Fp × Fp)) := many (_root_.Cost.both fp fp) 127
abbrev line : _root_.Cost.Rep Line := _root_.Cost.both pairsAs fp
def lineOf (a : Affine → Fp) (z : List (Affine × Affine) × Affine) : Line := (z.1.map fun p => (a p.1, a p.2), a z.2)
def valueOf (z : Line) : Fp := (z.1.map fun p => p.1 * p.2).sum + z.2
theorem value_line (a : Affine → Fp) (z) : valueOf (lineOf a z) = onPoints a z := by
  simp [valueOf, lineOf, onPoints, Function.comp_def]

def vSign (x : Ctx G) (w : Fp) (n : ℕ) : Fp × Fp := (w * vA x n, vG x false 3 (roots x.t + n))
def vSigns (x : Ctx G) (W : List (Fp × ℕ)) (p : ℕ) : List (Fp × Fp) := W.map fun z => vSign x z.1 (inBlock x.t 22 z.2 p)
abbrev scales : _root_.Cost.Rep (List (Fp × ℕ)) := many (_root_.Cost.both fp (sized 8)) 14
theorem vSign_made : Made 1000 fun g => ∀ (G : Setup) E (x : Ctx G) (w : Fp) (n : ℕ) u₁ u₂ u₃, Has pk x u₁ → Has fp w u₂ → Has (sized 96) n u₃ →
    Ev E (pair (pair u₁ u₂) u₃) (vSign x w n) (_root_.Cost.both fp fp) g 11000 :=
  ⟨_, fun _ E x w n _ _ _ _ _ _ => by unfold vSign; exact (seekAs E _ _ _).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
scoped instance {w : Fp} [h₁ : Ev E v x pk c₁ m₁] [h₂ : Ev E v w (sized a) c₂ m₂] [h₃ : Ev E v n (sized b) c₃ m₃] [e : Le b 96] :
    Ev E v (vSign x w n) (_root_.Cost.both fp fp) (.comp vSign_made.code (.pair (.pair c₁ c₂) c₃)) (m₁ + m₂ + m₃ + 11000 + 3) :=
  use3 h₁ h₂ h₃ fun _ _ _ p₁ p₂ p₃ => vSign_made.spec G E x w n _ _ _ ⟨p₁⟩ ⟨Sub.out _ _ p₂⟩ ⟨sized_le e.out p₃⟩
theorem vSigns_made : Made 2500 fun g => ∀ (G : Setup) E (x : Ctx G) W (p : ℕ) u₁ u₂ u₃, Has pk x u₁ → Has scales W u₂ → Has (sized 48) p u₃ →
    Ev E (pair (pair u₁ u₂) u₃) (vSigns x W p) (many (_root_.Cost.both fp fp) 14) g (2 ^ 18) :=
  ⟨_, fun _ E x W p _ _ _ _ _ _ => by unfold vSigns; exact (seekAs E _ _ _).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
scoped instance {W} [h₁ : Ev E v x pk c₁ m₁] [h₂ : Ev E v W scales c₂ m₂] [h₃ : Ev E v p (sized b) c₃ m₃] [e : Le b 48] :
    Ev E v (vSigns x W p) (many (_root_.Cost.both fp fp) 14) (.comp vSigns_made.code (.pair (.pair c₁ c₂) c₃)) (m₁ + m₂ + m₃ + 2 ^ 18 + 3) :=
  use3 h₁ h₂ h₃ fun _ _ _ p₁ p₂ p₃ => vSigns_made.spec G E x W p _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨sized_le e.out p₃⟩
def halves (w : Fin 14 → ℤ) : List (Fp × ℕ) := List.ofFn fun e => ((w e : Fp) * halfP, e)
def counting : List (Fp × ℕ) := (List.range' 14 7).map fun e => (halfP, e)
def scaleAt (e : ℕ) : List (Fp × ℕ) := if e = 0 then halves V else if e = 1 then counting else if e = 2 then [(1, 21)] else halves M
theorem scale_made (e : ℕ) (h : e < 4) : Made 1000 fun g => ∀ E v, Ev E v (scaleAt e) scales g 1000 :=
  have k : ∀ e < 4, (code (scaleAt e)).size ≤ 1000 ∧ (scaleAt e).length ≤ 14 ∧ ∀ z ∈ scaleAt e, (code z.2).size ≤ 8 := by decide +kernel
  ⟨quote (code (scaleAt e)), fun E v => (ev_lit (r := _root_.Cost.both fp (sized 8)) fun z g => show _root_.Cost.both fp (sized 8) z (pair (code z.1) (code z.2)) from ⟨⟨rfl, size_fp _⟩, rfl, (k e h).2.2 z g⟩).mono
    (fun _ u => u.le (k e h).2.1) (k e h).1, (size_quote _).trans_le (k e h).1⟩
scoped instance : Ev E v (scaleAt 0) scales (scale_made 0 (by omega)).code 1000 := (scale_made 0 (by omega)).spec E v
scoped instance : Ev E v (scaleAt 1) scales (scale_made 1 (by omega)).code 1000 := (scale_made 1 (by omega)).spec E v
scoped instance : Ev E v (scaleAt 2) scales (scale_made 2 (by omega)).code 1000 := (scale_made 2 (by omega)).spec E v
scoped instance : Ev E v (scaleAt 3) scales (scale_made 3 (by omega)).code 1000 := (scale_made 3 (by omega)).spec E v
theorem hv_signs (w : Fin 14 → ℤ) : (signs x.t w p).map (fun z => (hv x z.1, hv x z.2)) = vSigns x (halves w) p := by
  simp only [signs, vSigns, halves, List.map_ofFn, div_eq_mul_inv, half_eq]; rfl

def fourAt (x : Ctx G) (j : ℕ) : Line := if 3 * polysPerVector x.t ≤ j then ([vSign x (lit halfP) (19 * polysPerVector x.t + j)], lit halfP) else
  (vSigns x (if j / (44 * polysPerUnit x.t) % 3 = 0 then scaleAt 0 else if j / (44 * polysPerUnit x.t) % 3 = 1 then scaleAt 1 else scaleAt 2)
    (inBlock x.t 1 (j / (44 * polysPerUnit x.t) / 3) (j % (44 * polysPerUnit x.t))),
    if j / (44 * polysPerUnit x.t) % 3 = 1 then lit (7 * halfP) else 0)
def claimsV (x : Ctx G) (n : ℕ) : List Line := (claimsAt x.t n).map fun z => lineOf (hv x) (z.pairs, z.v)
theorem claims_four : claimsV x 4 = (List.range (zeroed x.t 4)).map (fourAt x) := by
  simp only [claimsV, claimsAt, Nat.sub_self, prog, program, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_def, fourAt, lit]
  split_ifs
  · exact Prod.ext (by simp only [lineOf, half_eq]; rfl) (by simp only [lineOf, half_eq]; exact mul_one _)
  · omega
  · exact Prod.ext (hv_signs _) rfl
  · exact Prod.ext (by simp only [lineOf, half_eq, scaleAt, counting, vSigns, List.map_map]; rfl)
      (by simp only [lineOf, div_eq_mul_inv, half_eq]; exact mul_one _)
  · rfl
theorem four_made : Made 8000 fun g => ∀ (G : Setup) E (x : Ctx G) u, Has pk x u → Ev E u (claimsV x 4) (many line (2 ^ 18)) g (9 * 2 ^ 33) := by
  apply Exists.intro; refine ⟨fun G E x u h => ?_, ?_⟩
  · have F := h.out.ok.facts
    have hz : zeroed x.t 4 ≤ 2 ^ 18 := by have := F.B_le; have := F.T_le; simp; omega
    have h0 := (seek E u (zeroed x.t 4)).as (r' := upto (2 ^ 18)) fun _ p => ⟨p.1, hz⟩
    have h1 := fun i : Held (upto (2 ^ 18)) =>
      (by unfold fourAt; exact seekAs E _ _ line : Ev E (pair u i.w) (fourAt x i.a) line _ _)
    rw [claims_four]
    exact (ev_turn (ev_down h0 fun i _ => h1 i)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

def paley (a b : ℕ) : Fp := if a = b ∨ a = 0 then 1 else if b = 0 then -1 else if ∃ k, k < 43 ∧ k * k % 43 = (b + 43 - a) % 43 then 1 else -1
theorem paley_eq (a b : ℕ) : (Pal a b : Fp) = paley a b := by
  simp only [Pal, sq43, paley, List.any_eq_true, List.mem_range, beq_iff_eq]
  split_ifs <;> simp
theorem paley_made : Made 2000 fun c => ∀ E (z : Held (_root_.Cost.both (sized 24) (sized 24))), Ev E z.w (paley z.a.1 z.a.2) fp c (2 ^ 16) :=
  ⟨_, fun E z => by unfold paley; exact (seekAs E _ _ fp).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
scoped instance [h₁ : Ev E v a (sized k) c₁ m₁] [Le k 24] [h₂ : Ev E v b (sized s) c₂ m₂] [Le s 24] :
    Ev E v (paley a b) fp (.comp paley_made.code (.pair c₁ c₂)) (m₁ + m₂ + 1 + 2 ^ 16 + 1) := call2 (paley_made.spec E) h₁ h₂
def leadAt (x : Ctx G) (n p : ℕ) : Line := (if n = 5 then
    vSigns x (scaleAt 3) p ++ [(vOut x 4 (inBlock x.t 3 0 p), vOut x 4 (inBlock x.t 3 1 p))]
  else [(vOut x 4 (inBlock x.t 3 2 p), ∑ e ∈ range 44, paley (p / polysPerUnit x.t % 44) e *
    vMixed x (polysPerUnit x.t * (p / polysPerUnit x.t - p / polysPerUnit x.t % 44 + e) + p % polysPerUnit x.t))], 0)
theorem lead_eq : (leading x.t r n).map (fun z => lineOf (hv x) (z.pairs, z.l)) = (List.range (ahead x.t n)).map (leadAt x n) := by
  simp only [leading, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_def, leadAt]
  split_ifs
  · have e : scaleAt 3 = halves M := rfl
    simp only [lineOf, List.map_append, hv_signs, List.map_cons, List.map_nil, hv_out, e]; exact Prod.ext rfl rfl
  · have (S : Finset ℕ) (f : ℕ → Affine) : hv x (∑ e ∈ S, f e) = ∑ e ∈ S, hv x (f e) := map_sum (hvL x) f S
    have g (w : Fp) (y : Affine) : hv x (w • y) = w * hv x y := rfl
    simp only [lineOf, List.map_cons, List.map_nil, this, ← paley_eq, g, hv_mixed, hv_out]; exact Prod.ext rfl rfl
theorem lead_made : Made 24000 fun g => ∀ (G : Setup) E (x : Ctx G) (n : ℕ) u₁ u₂, Has pk x u₁ → Has (upto 11) n u₂ →
    Ev E (pair u₁ u₂) ((List.range (ahead x.t n)).map (leadAt x n)).reverse (many line 45056) g (10 * 2 ^ 34) :=
  ⟨_, fun G E x n u₁ u₂ _ _ => (ev_down (seekTo E (pair u₁ u₂) (ahead x.t n) 45056) fun i _ => by
    unfold leadAt; exact seekAs E _ _ line).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.Code.Engine

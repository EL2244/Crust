import MoulinMajority.Counted.Proof.Forgery.KeyUse
import MoulinMajority.Counted.Proof.Programs.KeyNext
open Cost Moulin.Proof.Box
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1200
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Forgery.Lattice
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Moulin.Proof.Chain Cost.Val Common MoulinMajority.Counted.Programs MoulinMajority.Counted.Programs.Box MoulinMajority.Counted.Programs.Key
open Cost.Data (code)
open Moulin.Proof.Box (Stage Caps)
open Shared.Gauss.Numbers (coin gaussAt)
variable {Q α : Type} {R : Q → Type} {J : Port Q R} {E : Library} {δ : ENNReal} {v : Val} {c c' ct ch : Code} {b m m' n B f : ℕ} {j : At}

def digest64 (hash : Bytes → Prog Q R Out) (k : PK) (y : Bytes) : Prog Q R Bytes := do
  pure (last64 (← hash (take 64 (← hash k.encode) ++ y)))
theorem digest64_eq (hash : Bytes → Prog Q R Out) (k y) : digest hash k y = digest64 hash k y := rfl
theorem digest64_made : Made (2 ^ 14) fun c => ∀ E δ B f b (x : PK × Bytes) w, b + 2 ^ 14 ≤ B → _root_.Cost.both pkey (sized b) x w →
    _root_.Cost.Ex E δ (hashPort B f) w (digest64 call x.1 x.2) full c (2 ^ 29 + 2 ^ 6 * b + 2 * f) :=
  ⟨_, fun E δ B f b x w e p => by
    have : Has _ x w := ⟨p⟩; have := le_short (B := B) (by omega); have : Le' (8 * 64 + 2 + b) B := ⟨by omega⟩
    refine Ex.mono (by unfold digest64; infer_instance) (fun _ _ => id) ?_
    simp only [wds]; ring_nf; omega, Sized.out.trans (by decide +kernel)⟩
instance exDigest64 {hash : Bytes → Prog Q R Out} [H : Via E δ J v hash (hashPort B f) ct ch n] {pk : PK} {y : Bytes} {ρ}
    [h : Ev E v pk ρ c m] [s : _root_.Cost.Sub ρ pkey] [h' : Ev E v y (sized b) c' m'] [l : Le' (b + 2 ^ 14) B] :
    _root_.Cost.Ex E δ J v (digest64 hash pk y) full (viaCode (.comp digest64_made.code (.pair c c')) ct ch)
                  (m + m' + 1 + (2 ^ 29 + 2 ^ 6 * b + 2 * f) + 1 + n + 6) :=
  (show (digest64 call pk y).via hash = digest64 hash pk y from Box.via_digest hash pk y) ▸
  hashed (h.two h') fun _ ⟨_, _, e, p, p'⟩ => digest64_made.spec E δ B f b (pk, y) _ l.out (e ▸ ⟨s.out _ _ p, p'⟩)
abbrev drawnBy (r : _root_.Cost.Rep Bytes) : _root_.Cost.Rep Key.Drawn := _root_.Cost.both r (_root_.Cost.both (table out256') (_root_.Cost.both (table ball') (_root_.Cost.both (pairOf' 64) (vec 6))))
abbrev partsBy (r : _root_.Cost.Rep Bytes) (j : At) : _root_.Cost.Rep Key.Parts :=
  _root_.Cost.both (_root_.Cost.both mat (_root_.Cost.both keyTries (pre j))) (_root_.Cost.both (_root_.Cost.both (sized 320) (_root_.Cost.both (sized 4) keyTry)) (drawnBy r))
theorem opened_made : Made (2 ^ 16) fun c => ∀ E j (x : Key.Parts × Digits × (Fin 16 → Fin 8192)) w, x.1.1.2.1.mus.length < 2 ^ 260 →
    x.1.2.2.1.length = 64 → _root_.Cost.both (partsBy (sized 514) j) (_root_.Cost.both (pad 14) shifts) x w →
    Ev E w (Key.opened x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2.1.1 x.1.2.1.2.1 x.1.2.1.2.2 x.1.2.2 x.2.1 x.2.2) (result j vecQ) c (2 ^ 36) := by
  apply Exists.intro; refine ⟨fun E j x w l l' h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩; have := Fact.mk l; have := Fact.mk l'
    exact Ev.le (by unfold Key.opened; infer_instance) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem closing_made : Made (2 ^ 17) fun c => ∀ E j (x : Row × Vec 6 Fq × Key.Parts) w, x.2.2.1.2.1.mus.length < 2 ^ 260 →
    _root_.Cost.both row (_root_.Cost.both (vec 6) (partsBy full j)) x w → Ev E w (closing x.1 x.2.1 x.2.2) (result j vecQ) c (2 ^ 41 + 2 ^ 37) := by
  apply Exists.intro; refine ⟨fun E j x w l h => ?_, ?_⟩
  · have : Has _ x w := ⟨(inferInstance : _root_.Cost.Sub _ (_root_.Cost.both row (_root_.Cost.both (vec 6) (partsBy (sized 514) j)))).out _ _ h⟩
    have H : Ev E w (x.2.2, enc' 14 (x.2.2.2.2.2.2.2.2 + x.2.1), least x.1 x.2.2.1.1 (enc' 14 (x.2.2.2.2.2.2.2.2 + x.2.1)))
      (_root_.Cost.both (partsBy (sized 514) j) (_root_.Cost.both (pad 14) shifts)) _ _ := Ev.into' inferInstance
    exact (H.comp fun u => opened_made.spec E j _ u l h.2.2.2.2.1.2).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance (priority := 1100) evClosing {r W A} {t : Attempts} {set : Cover} {x ρ₁ ρ₂ ρ₃ ρ₄ ρ₅} [l : Fact (t.mus.length < 2 ^ 260)]
    [h : Ev E v (r, W, (A, t, set), x) (_root_.Cost.both ρ₁ (_root_.Cost.both ρ₂ (_root_.Cost.both (_root_.Cost.both ρ₃ (_root_.Cost.both ρ₄ (pre j))) ρ₅))) c m]
    [s : _root_.Cost.Sub (_root_.Cost.both ρ₁ (_root_.Cost.both ρ₂ (_root_.Cost.both (_root_.Cost.both ρ₃ (_root_.Cost.both ρ₄ (pre j))) ρ₅))) (_root_.Cost.both row (_root_.Cost.both (vec 6) (partsBy full j)))] :
    Ev E v (closing r W ((A, t, set), x)) (result j vecQ) (.comp closing_made.code c) (m + (2 ^ 41 + 2 ^ 37) + 1) :=
  h.useAs' s fun w => closing_made.spec E j (r, W, (A, t, set), x) w l.out
variable (C : Box.Caps)
theorem next1_key : Made (2 ^ 18) fun c => ∀ [Capped C] (E : Library) [Dice E] [Flips E] δ b π [Gauss E δ π],
    Acts C (_root_.Cost.both (sized 320) (_root_.Cost.both (sized 4) (_root_.Cost.both (sized b) vecQ))) (fun x => .commit x.1 x.2.1 x.2.2.1 x.2.2.2) b π
      (fun f => 2 ^ 42 + 2 ^ 7 * b + 2816 * π + 18 * f) c E δ := by
  apply Exists.intro; refine ⟨fun E _ _ δ b π _ f j y w h => ?_, ?_⟩
  · have : Has _ y w := ⟨h⟩
    simp only [next1_eq, digest64_eq, useValue]
    exact (Ex.caseOption (fun o : Option Attempt => o.elim (pure none) _) inferInstance refuse fun z => Ex.when
      (inferInstance : Ev E _ (isMade z.a.stage ∧ y.1.2.2.2.1.mus.length < cap C.opens) _ _ _)
      (fun p => have := Fact.mk (p.2.trans_le Capped.opens); inferInstance) refuse).mono (fun _ _ => id)
      (by norm_num only [wd_eq, size_log', Nat.mul_add, if_false]; omega)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Forgery.Lattice

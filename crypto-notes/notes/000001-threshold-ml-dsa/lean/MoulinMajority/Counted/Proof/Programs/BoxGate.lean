import Moulin.Counted.BlocksPad
import MoulinMajority.Counted.Proof.Programs.BoxNonce
import MoulinMajority.Counted.Proof.Programs.BoxPoly
open Cost Shared.Gauss Moulin Moulin.Proof
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Programs.Box
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Cost.Val Common
open Cost.Data (code)
open Moulin.Proof.Box (Ora Output X Stage Run Caps forges Finds)
open scoped ENNReal
variable {Q α β : Type} {R : Q → Type} {E : Library} {δ : ℝ≥0∞} {J : Port Q R} {v : Val} {c c' c'' ct ch : Code}
  {a b m m' m'' n B f : ℕ}

abbrev secret : _root_.Cost.Rep Pair := pairOf' 24
abbrev digits : _root_.Cost.Rep Signs := _root_.Cost.both (table (sized (wd 9))) (table (sized (wd 9)))
theorem keyOf_made : Made (2 ^ 11) fun c => ∀ E (x : Signs) w, digits x w → Ev E w (keyOf x) secret c (2 ^ 26) :=
  ⟨_, fun E x w p => by
    have h := (ev_id (E := E) p).once (f := fun z : Signs =>
      (fun i : Fin (5 * 256) => ((z.1 i).val : ℤ) - 4, fun i : Fin (6 * 256) => ((z.2 i).val : ℤ) - 4))
      (r' := _root_.Cost.both (table (sized _)) (table (sized _))) fun _ => inferInstance
    exact h.mono (fun _ g => ⟨fun i => sized_le (by decide +kernel) (g.1 i), fun i => sized_le (by decide +kernel) (g.2 i)⟩)
      (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem keyLaw_made : Made (2 ^ 12) fun c => ∀ (E : Library) [Dice E] δ (Q : Type) (R : Q → Type) (J : Port Q R) w,
    _root_.Cost.Ex E δ J w (sample keyLaw) secret c (2 ^ 27) :=
  ⟨_, fun E _ δ Q R J w => ((Ex.map (f := keyOf) (s := fun _ => secret) (h := (inferInstance : _root_.Cost.Ex E δ J w (sample (unif Signs)) digits _ _))
    (h' := fun z => (ev_snd z.ok).comp (keyOf_made.spec E z.a))).alike (alike_map _ _)).mono (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩

theorem paired_made : Made (2 ^ 12) fun c => ∀ E (x : (ℤ × ℤ) × Pair × Pair) w,
    _root_.Cost.both (_root_.Cost.both (sized 20) (sized 20)) (_root_.Cost.both (pairOf' 96) secret) x w →
    Ev E w (Proof.paired x.1.1 x.1.2 x.2.1 x.2.2) (table (sized 170)) c (2 ^ 33) :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    have h := Ev.once (E := E) (v := w) (x := (x.1, fun j => Shared.Gauss.times (part x.2.1.1 j) (conj (part x.2.2.1 j)),
      fun j => Shared.Gauss.times (part x.2.1.2 j) (conj (part x.2.2.2 j))))
      (f := fun z k => z.1.1 * ∑ j, z.2.1 j k + z.1.2 * ∑ j, z.2.2 j k)
      (r := _root_.Cost.both _ (_root_.Cost.both (table (table (sized _))) (table (table (sized _))))) (r' := table (sized _)) inferInstance fun _ => inferInstance
    exact h.mono (fun _ g i => sized_le (by decide +kernel) (g i)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance evPaired {a b x s ρ} [h : Ev E v ((a, b), x, s) ρ c m] [t : _root_.Cost.Sub ρ (_root_.Cost.both (_root_.Cost.both (sized 20) (sized 20)) (_root_.Cost.both (pairOf' 96) secret))] :
    Ev E v (Proof.paired a b x s) (table (sized 170)) (.comp paired_made.code c) (m + 2 ^ 33 + 1) := h.useAs' t (paired_made.spec E ((a, b), x, s))
theorem gram_made : Made (2 ^ 12 + 2 ^ 8) fun c => ∀ E (x : Row × Pair) w, _root_.Cost.both row secret x w →
    Ev E w (Proof.gram x.1 x.2) (table (sized 170)) c (2 ^ 33 + 2 ^ 12) :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    exact Ev.le (by unfold Proof.gram; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance evGram {r s ρ} [h : Ev E v (r, s) ρ c m] [t : _root_.Cost.Sub ρ (_root_.Cost.both row secret)] :
    Ev E v (Proof.gram r s) (table (sized 170)) (.comp gram_made.code c) (m + (2 ^ 33 + 2 ^ 12) + 1) := h.useAs' t (gram_made.spec E (r, s))
theorem bits_made : Made (2 ^ 13) fun c => ∀ E (x : Row × Pair) w, _root_.Cost.both row secret x w →
    Ev E w (bits x.1 x.2) (_root_.Cost.both (sized 2) (sized 2)) c (2 ^ 34) :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    have h := Ev.once (E := E) (v := w) (x := (x.1, Proof.gram x.1 x.2)) (f := fun z => (z.1, fun k => z.2 k / z.1.sc1 ^ 2))
      (r := _root_.Cost.both row (table (sized 170))) (r' := _root_.Cost.both row (table (sized _))) inferInstance fun _ => inferInstance
    have h' := h.once (f := fun z => (decide ((z.2 0 : Fp).val ≤ z.1.cap0), decide ((Proof.sides (z.2 · ^ 2) : Fp).val ≤ z.1.cap1)))
      (r' := _root_.Cost.both (sized 2) (sized 2)) fun _ => inferInstance
    exact h'.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem tilt_made : Made (2 ^ 14) fun c => ∀ E (x : (Row × Pair) × Pair × Chal) w, _root_.Cost.both (_root_.Cost.both row secret) (_root_.Cost.both (pairOf' 96) ball') x w →
    Ev E w (logRatio x.1.1 x.2.1 x.1.2 x.2.2) (sized 256) c (2 ^ 35) :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    have h := Ev.once (E := E) (v := w)
      (x := ((x.2.2, Shared.Gauss.times x.2.2 (conj x.2.2)), Proof.paired x.1.1.sc1 x.1.1.sc2 x.2.1 x.1.2, Proof.gram x.1.1 x.1.2))
      (f := fun z => -12 * (∑ i, z.1.1 i * z.2.1 i + z.1.2 0 * z.2.2 0 + 2 * Proof.sides fun i => z.1.2 i * z.2.2 i))
      (r := _root_.Cost.both (_root_.Cost.both ball' (table (sized _))) (_root_.Cost.both (table (sized 170)) (table (sized 170)))) (r' := sized _) inferInstance fun _ => inferInstance
    exact h.mono (fun _ => sized_le (by decide +kernel)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance evTilt {r x s k ρ} [h : Ev E v ((r, s), x, k) ρ c m] [t : _root_.Cost.Sub ρ (_root_.Cost.both (_root_.Cost.both row secret) (_root_.Cost.both (pairOf' 96) ball'))] :
    Ev E v (logRatio r x s k) (sized 256) (.comp tilt_made.code c) (m + 2 ^ 35 + 1) := h.useAs' t (tilt_made.spec E ((r, s), x, k))

theorem accepts_made : Made (2 ^ 11) fun c => ∀ E (x : Row × Fp × Fp) w, _root_.Cost.both row (_root_.Cost.both fp fp) x w →
    Ev E w (Accepts x.1 x.2.1 x.2.2) (sized 2) c (2 ^ 18) :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    exact Ev.le (by unfold Accepts Admitted; dsimp only; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance evAccepts {r x y ρ} [h : Ev E v (r, x, y) ρ c m] [t : _root_.Cost.Sub ρ (_root_.Cost.both row (_root_.Cost.both fp fp))] :
    Ev E v (Accepts r x y) (sized 2) (.comp accepts_made.code c) (m + 2 ^ 18 + 1) := h.useAs' t (accepts_made.spec E (r, x, y))
theorem th_made : Made 868 fun c => ∀ E v, Ev E v th (table (sized 48)) c 2768 := const_made _ 48 (by decide +kernel) (by decide)
abbrev coins : _root_.Cost.Rep Coin := _root_.Cost.both (table (sized (wd (2 ^ 46)))) flags
theorem gn_made : Made (2 ^ 11) fun c => ∀ E (x : Coin) w, coins x w → Ev E w x.gn (sized 64) c (2 ^ 18) :=
  ⟨_, fun E x w p => by
    have h₀ : Ev E w (th, x) (_root_.Cost.both (table (sized 48)) coins) _ _ :=
      ((th_made.spec E w).two (ev_id p)).as fun _ ⟨_, _, e, g, g'⟩ => e ▸ ⟨g, g'⟩
    have h := h₀.once (f := fun z => ∑ i : Fin 11, 2 ^ (31 + i.val) *
        (if (z.2.1 (i.castLE (by decide))).val < z.1 (i.castLE (by decide)) then 1 else 0) +
      2 ^ 42 * ((if (z.2.1 11).val < z.1 11 then 1 else 0) + if (z.2.1 11).val < z.1 12 then 1 else 0) +
      ∑ j, 2 ^ (Fin.ofNat 31 j.val).val * (z.2.2 j).toNat) (r' := sized _) fun _ => inferInstance
    exact h.mono (fun _ => sized_le (by decide +kernel)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance evGn {x : Coin} {ρ} [h : Ev E v x ρ c m] [t : _root_.Cost.Sub ρ coins] :
    Ev E v x.gn (sized 64) (.comp gn_made.code c) (m + 2 ^ 18 + 1) := h.useAs' t (gn_made.spec E x)
end MoulinMajority.Counted.Programs.Box

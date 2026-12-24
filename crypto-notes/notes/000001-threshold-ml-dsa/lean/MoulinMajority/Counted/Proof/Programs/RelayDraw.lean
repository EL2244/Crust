import Cost.Proof.StepPick
import MoulinMajority.Counted.Proof.Programs.RelayRep
import MoulinMajority.Counted.Proof.Programs.SafeBase
open Cost Moulin MoulinMajority.Counted.Programs.Simulator
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace MoulinMajority.Counted.Programs.Relay
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Safe
open Moulin.Engine (nth)
open scoped ENNReal
variable {α Q : Type} {R : Q → Type} {E : Library} {δ : ℝ≥0∞} {J : Port Q R} {v w : Val} {c c' c'' c₃ : Code}
  {a b j n m m' m'' m₃ : ℕ}

theorem streams_made (n : ℕ) (l : n ≤ 8) : Made 300 fun g => ∀ (E : Library) [Flips E] δ (Q : Type) (R : Q → Type) (J : Port Q R) v,
    Cost.Ex E δ J v (sample (unif (Fin n → Stream))) (table stream) g (2 ^ 34 + 2 ^ 10) := by
  have s : n.size ≤ 4 := Nat.size_le.2 (by omega)
  refine ⟨times (.num n) (.num 0) (eachBody Back.unif_made.code), fun E _ δ Q R J v => ?_, ?_⟩
  · have : Up E v n n (.num n) (wd n) := ⟨_, _, rfl, ⟨rfl, le_rfl⟩, (wd_eq n).ge⟩
    have H : Cost.Ex E δ J v (each n fun _ => sample (unif Stream)) (table stream) _ _ :=
      Ex.each (s := fun _ => stream) (h := fun i => (Back.unif_made.spec E δ Q R J _).mono Back.thin_stream le_rfl)
    refine exLe (inferInstance : Cost.Ex E δ J v (sample (unif (Fin n → Stream))) (table stream) _ _) ?_
    have := Nat.mul_le_mul l (show 2 ^ 31 - 2 ^ 10 + 4 * n.size + 28 ≤ 2 ^ 31 by omega)
    rw [wd_eq]; omega
  · have := (inferInstance : Sized Back.unif_made.code _).out
    simp only [Code.size, Nat.size_one, Nat.size_zero]; omega
def under (h : Bool) : Cost.Rep Drawn := fun d w => drawn d w ∧ ∀ i, d i < modulus h
theorem column_made (p : ℕ) [NeZero p] (l : p < 2 ^ 44) : Made 300 fun g => ∀ (E : Library) [Dice E] δ (Q : Type) (R : Q → Type) (J : Port Q R) v
    {_ : Fintype (Fin (2 ^ 21) → ZMod p)} {_ : Nonempty (Fin (2 ^ 21) → ZMod p)},
    Cost.Ex E δ J v (sample ((unif (Fin (2 ^ 21) → ZMod p)).map fun d i => (d i).val)) (fun d w => drawn d w ∧ ∀ i, d i < p) g (2 ^ 30) := by
  have s : p.size ≤ 44 := Nat.size_le.2 l
  refine ⟨.comp (.comp (refitCode (2 ^ 21)) .snd) (.pair .id (times (.num (2 ^ 21)) (.num 0) (eachBody (belowCode (.num p))))),
    fun E _ δ Q R J v _ _ => ?_, Sized.out.trans ?_⟩
  · have (u : Val) : Up E u p p (.num p) (wd p) := ⟨_, _, rfl, ⟨rfl, le_rfl⟩, (wd_eq p).ge⟩
    have D : Cost.Ex E δ J v (sample (unif (Fin (2 ^ 21) → ZMod p))) (table (sized (wd p))) _ _ := inferInstance
    refine exLe (Back.Ex.mapLaw D fun d u g => evAfter (k := 1) ((ev_refit (s := 45) g fun _ _ e => e.2.trans (by rw [wd_eq]; omega)).as
      fun x e => ⟨⟨fun i => ⟨(e.fin.1 i).1, (e.fin.1 i).2.trans (by rw [wd_eq]; omega)⟩, e.1.trans (by decide +kernel)⟩,
        fun i => ZMod.val_lt _⟩) rfl) ?_
    simp only [wd_eq, Nat.size_pow]; omega
  · norm_num [wd_eq, size_lit]; omega
theorem flat_made : Made 700 fun g => ∀ (E : Library) [Dice E] δ (Q : Type) (R : Q → Type) (J : Port Q R) (h : Bool),
    Cost.Ex E δ J (code h) (sample (HiddenStore.flat h)) (under h) g (2 ^ 30 + 32) :=
  ⟨Cost.pick .id [(column_made Moulin.P (by decide +kernel)).code, (column_made q (by decide +kernel)).code] 0, fun E _ δ Q R J h => by
    cases h
    · exact exLe (Ex.pick (k := 0) rfl rfl ((column_made Moulin.P (by decide +kernel)).spec E δ Q R J _)) (by decide +kernel)
    · exact exLe (Ex.pick (k := 1) rfl rfl ((column_made q (by decide +kernel)).spec E δ Q R J _)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem ex_flat [Dice E] {h : Bool} (g : Ev E v h (sized b) c m) :
    Cost.Ex E δ J v (sample (HiddenStore.flat h)) (under h) (.comp flat_made.code c) (m + (2 ^ 30 + 32) + 1) :=
  Ex.from g fun _ e => e.1 ▸ flat_made.spec E δ Q R J h
theorem spot_made : Made 1000 fun g => ∀ E (c : ℕ) (y : String × List Bytes) u w, hid c u → Cost.both named (many (sized 98) 4) y w →
    Ev E (pair u w) ((c, label y.1, encode y.2) : Key) (sized (2 ^ 10)) g (2 ^ 19) := by
  apply Exists.intro; refine ⟨fun E c y u w h h' => ?_, ?_⟩
  · have : Has _ c u := ⟨h⟩; have : Has _ y w := ⟨h'⟩
    exact Ev.le evCode (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem ev_spot {d : ℕ} {y : String × List Bytes} (h : Ev E v d hid c m) (h' : Ev E v y (Cost.both named (many (sized 98) 4)) c' m') :
    Ev E v ((d, label y.1, encode y.2) : Key) (sized (2 ^ 10)) (.comp spot_made.code (.pair c c')) (m + m' + 1 + 2 ^ 19 + 1) :=
  (h.two h').comp fun _ ⟨_, _, e, g, g'⟩ => e ▸ spot_made.spec E d y _ _ g g'
theorem ev_two {x : Key} (h : Ev E v x (sized b) c m) : Ev E v ((2, x) : Place) (sized (b + 4)) (.pair (.num 2) c) (m + 4) :=
  (h.tag 2 fun _ g => ⟨by rw [g.1]; rfl, by have := g.2; change 3 + _ + 1 ≤ _; omega⟩).le (by norm_num [size_lit]; omega)
theorem enc_made : Made 410 fun g => ∀ E (y : List Bytes) w, sized (2 ^ 12) y w → Ev E w (encode y) (sized 24576) g (2 ^ 32) :=
  ⟨_, fun E y w h => (Ev.encodeAny (ev_id h)).mono (fun _ => sized_le (by decide)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem ev_encode {y : List Bytes} (h : Ev E v y (sized (2 ^ 12)) c m) :
    Ev E v (encode y) (sized 24576) (.comp enc_made.code c) (m + 2 ^ 32 + 1) := h.comp (enc_made.spec E y)
end MoulinMajority.Counted.Programs.Relay

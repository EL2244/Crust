-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.LatePure`.
import MoulinMajority.Adaptive.Counted.Proof.Code.AlgRoot
import MoulinMajority.Adaptive.Counted.Proof.Code.LateSpread
open Common Cost Shared.Gauss Moulin Moulin.Proof
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code.Late
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {α γ : Type} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j m m' m'' n N β π : ℕ}

abbrev cellsP {ι : Type} [Data ι] : _root_.Cost.Rep (ι → Fp) := table fp
abbrev ints (b : ℕ) : _root_.Cost.Rep Pair := _root_.Cost.both (table (sized b)) (table (sized b))
theorem tight {ι : Type} {_ : Data ι} [Data α] {x : ι → α} [s : _root_.Cost.Small α b] (h : Ev E v x (table (sized a)) c m) (e : b ≤ n := by decide +kernel) :
    Ev E v x (table (sized n)) c m := h.as fun _ u i => ⟨(u i).1, (u i).1 ▸ (s.out _).trans e⟩
theorem wider {ι : Type} {_ : Data ι} [Data α] {x : ι → α} (h : Ev E v x (table (sized a)) c m) (e : a ≤ n := by decide +kernel) :
    Ev E v x (table (sized n)) c m := h.as fun _ u i => sized_le e (u i)
class Tab {ι : Type} [Data ι] [Data α] (E : Library) (v : Val) (e : ι → α) (b : outParam ℕ) (c : outParam Code) (n : outParam ℕ) : Prop where
  out : Ev E v e (table (sized b)) c n
scoped instance {ι : Type} [Data ι] [Data α] {e : ι → α} [h : Ev E v e (table (sized b)) c n] : Tab E v e b c n := ⟨h⟩
theorem rho_eq (ω : Omega) : ∑ j : Fin 10, (ω (j.castLE (by decide))).val * Moulin.P ^ j.val =
    (ω 0).val + Moulin.P * ((ω 1).val + Moulin.P * ((ω 2).val + Moulin.P * ((ω 3).val + Moulin.P * ((ω 4).val + Moulin.P * ((ω 5).val + Moulin.P * ((ω 6).val +
      Moulin.P * ((ω 7).val + Moulin.P * ((ω 8).val + Moulin.P * (ω 9).val)))))))) := by
  have key (f : Fin 12 → ℕ) (p : ℕ) : ∑ j : Fin 10, f (j.castLE (by decide)) * p ^ j.val =
      f 0 + p * (f 1 + p * (f 2 + p * (f 3 + p * (f 4 + p * (f 5 + p * (f 6 + p * (f 7 + p * (f 8 + p * f 9)))))))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change f 0 * p ^ 0 + (f 1 * p ^ 1 + (f 2 * p ^ 2 + (f 3 * p ^ 3 + (f 4 * p ^ 4 + (f 5 * p ^ 5 + (f 6 * p ^ 6 +
      (f 7 * p ^ 7 + (f 8 * p ^ 8 + (f 9 * p ^ 9 + 0))))))))) = _
    ring
  exact key (fun j => (ω j).val) Moulin.P
scoped instance [NeZero n] {i : Fin n} [h : Ev E v ((lit n - i.val) % lit n) (sized b) c m] : Ev E v (-i) (sized b) c m := h.fin (by cases i; rfl)
theorem rhoOf_made : Made (2 ^ 12) fun c => ∀ E (ω : Omega) w,
    _root_.Cost.both cellsP any (ω, ()) w →
    Ev E w (rhoOf ω) (sized 258) c (2 ^ 22) := by
  apply Exists.intro
  refine ⟨fun E ω  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; dsimp only at h0
    apply Ev.le
    · unfold rhoOf
      rw [rho_eq]
      apply Ev.once (f := fun s : ℕ => fun i : Fin 32 => Fin.ofNat 256 (s / 256 ^ i.val)) Ev.wantCode
      intro z
      have (i : _root_.Cost.Held (sized (wd 32) : _root_.Cost.Rep (Fin 32))) : Ev E (pair z.w i.w) (Fin.ofNat 256 (z.a / 256 ^ i.a.val)) _ _ _ :=
        (Ev.byte (x := z.a) (k := i.a.val) Ev.wantCode Ev.wantCode).fin (by rw [pow_mul]; rfl)
      exact evBytes
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem weigh_made : Made (2 ^ 12) fun c => ∀ E (g : Weights) (s : Vec 5 ℤ) (l : Fin 21) w,
    _root_.Cost.both (table (table (sized 9))) (_root_.Cost.both (table (sized 72)) (_root_.Cost.both (sized 6) any)) (g, s, l, ()) w →
    Ev E w (weigh g s l) (sized 100) c (2 ^ 24) := by
  apply Exists.intro
  refine ⟨fun E g s l  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; dsimp only at h0 h1 h2
    apply Ev.le
    · unfold weigh
      exact Ev.wantCode.as fun _ => sized_le (by decide +kernel)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem reduced_made : Made (2 ^ 10) fun c => ∀ E (x : Vec 6 Fp) w,
    _root_.Cost.both cellsP any (x, ()) w →
    Ev E w (Proof.reduced x) (sized 40000) c (2 ^ 24) := by
  apply Exists.intro
  refine ⟨fun E x  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; dsimp only at h0
    apply Ev.le
    · unfold Proof.reduced
      exact (Ev.written Tab.out).as fun _ => sized_le (by decide +kernel)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem residue_made : Made (2 ^ 12) fun c => ∀ E (r : Row) (x : Both Fp) (y : Pair) w,
    _root_.Cost.both row (_root_.Cost.both (_root_.Cost.both cellsP cellsP) (_root_.Cost.both (ints 72) any)) (r, x, y, ()) w →
    Ev E w (residue r x y) (ints 48) c (2 ^ 28) := by
  apply Exists.intro
  refine ⟨fun E r x y  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; dsimp only at h0 h1 h2
    apply Ev.le
    · unfold residue
      exact ev_pair (wider Tab.out) (wider Tab.out)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem admitted_made : Made (2 ^ 12) fun c => ∀ E (r : Row) (x : Fp) (j : ℕ) w,
    _root_.Cost.both row (_root_.Cost.both fp (_root_.Cost.both (sized 8) any)) (r, x, j, ()) w →
    Ev E w (Admitted r x j) (sized 2) c (2 ^ 17) := by
  apply Exists.intro
  refine ⟨fun E r x j  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; dsimp only at h0 h1 h2
    apply Ev.le
    · unfold Admitted
      exact Ev.want
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem slot_made : Made (2 ^ 12) fun c => ∀ E (x : ℕ → Fp) (b k : ℕ) w,
    _root_.Cost.both cellsP (_root_.Cost.both (sized 5) (_root_.Cost.both (sized 10) any)) (x, b, k, ()) w →
    Ev E w (slot x b k) fp c (6 * 2 ^ 20 + 16) := by
  apply Exists.intro
  refine ⟨fun E x b k  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; dsimp only at h0 h1 h2
    apply Ev.le
    · exact (Ev.want (e := (x, b, k)) (r := _root_.Cost.both cellsP (_root_.Cost.both (sized 5) (sized 10)))).comp fun u p => slotAt_made.spec E (256 * b + 256)
        ⟨(x, b, k), u, fun i _ => p.1 i, sized_le (by decide) p.2.1, sized_le (by decide) p.2.2⟩ le_rfl
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem square_made : Made (2 ^ 12) fun c => ∀ E (x : Chal) w,
    _root_.Cost.both (table (sized 5)) any (x, ()) w →
    Ev E w (Shared.Gauss.times x (conj x)) (table (sized 24)) c (2 ^ 28) := by
  apply Exists.intro
  refine ⟨fun E x  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; dsimp only at h0
    apply Ev.le
    · unfold Shared.Gauss.times conj
      exact wider Tab.out
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.Late

import Rime.Counted.Proof.Bytes.Cut
import Rime.Counted.Proof.Bytes.Parts
import Rime.Counted.Proof.Steering.StubHash
open Cost Rime.Encoding
noncomputable section
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4000
namespace Rime.Counted.Strings
open Classical Function Cost.Val
open Rime
open Common (Bytes Mat Prog call)
open Rime.Shake (spot)
open Cost.Data (code)
open Rime.Counted.Steering
open scoped ENNReal
variable {Q β : Type} {R : Q → Type} {x : Caps} {E : Library} {δ : ℝ≥0∞} {θ : Ghost x} {t : Fees} {v : Val} {c c' : Code} {a g m m' s : ℕ}

def _root_.Rime.Counted.Piece.len (L : ℕ) : Piece → ℕ | .str _ | .long _ => L | .xof _ => 1344 | .bits _ n => n
def holds (θ : Ghost x) (s : ℕ) : Cost.Rep Piece := fun p w =>
  w = pair (num (pieceAt θ p).1) (pieceAt θ p).2 ∧ (pieceAt θ p).2.size ≤ s ∧ p.Fits
abbrev askThen (c c' : Code) : Code := .comp c' (.pair .id (.comp .ask c))
theorem piece_ex {p : Piece} (h : Ev E v p (holds θ s) c m) (hs : s ≤ a) (hf : pieceFee t (pieceAt θ p) ≤ g) :
    Ex E δ (piecePort θ a t) v (call p) (pieceReply x.L p) (.comp .ask c) (m + (s + 4) + g + 1) :=
  Ex.call (h := h) (a := ⟨fun w u => ⟨⟨congrArg _ u.1, u.2.1.trans hs, u.2.2⟩, by
    have : (pieceAt θ p).1.size ≤ 2 := by cases p <;> exact Nat.size_le.2 (by simp [pieceAt])
    have := u.2.1; rw [u.1]; simp only [Val.size]; omega, hf⟩⟩)
theorem read_ex {p : Piece} {f : Encoding.Stream → β} {r : Cost.Rep β} (h : Ev E v p (holds θ s) c m) (hs : s ≤ a) (hf : pieceFee t (pieceAt θ p) ≤ g)
    (H : ∀ o N, Shows (p.len x.L) o N → N.size < 8 * p.len x.L + 2 → Ev E (pair v (num N)) (f o) r c' m') :
    Ex E δ (piecePort θ a t) v (f <$> readStr x p) r (askThen c c') (m + s + g + m' + 8) := by
  have A := piece_ex (δ := δ) h hs hf
  have B {n : ℕ} (e : p.len x.L = n) (z : Cost.Held (exact (α := B n))) : Ev E (pair v z.w) (f (Whole.stream z.a)) r c' m' := by
    subst e; rw [z.ok]; exact H _ (pack z.a.bytes) (shows_pack _) (by rw [size_pack, bytes_length]; omega)
  cases p <;> exact (Ex.map (f := fun d => f (Whole.stream d)) (s := fun _ => r) (h := A) (h' := B rfl)).mono (fun _ _ => id) (by omega)
theorem Ways.of {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {W : Port Z V} {J : Port Z' V'} {route : (z : Z) → Prog Z' V' (V z)}
    (h : ∀ z v, W.call z (.inl v) → ∃ n, Ex E 0 J v (route z) (W.reply z) c n ∧ n + 64 ≤ W.fee z) : Ways E W J route c :=
  fun z v u => let ⟨_, a, b⟩ := h z v u; a.out.mono fun _ _ _ ⟨p, q⟩ => ⟨p, by omega⟩

theorem spot_made : Made 300 fun c => ∀ E v (p : Wide.Spot), Ev E (pair v (code p)) (spot p) (sized 274) c 3000 := by
  apply Exists.intro; refine ⟨fun E v ⟨a, r, s⟩ => ?_, ?_⟩
  · change Ev E (pair v (pair (code a) (pair (code r) (code s)))) (a.bytes ++ [.ofNat 256 s, .ofNat 256 r]) _ _ _
    exact (inferInstance : Ev E _ (a.bytes ++ [Fin.ofNat 256 s.val, Fin.ofNat 256 r.val]) (sized _) _ _).mono
      (fun _ u => sized_pack.2 ⟨u.1, by simp⟩) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
abbrev expandBy (c : Code) : Code := viaCode expandA_made.code .id c
theorem expand_ex {J : Port Q R} {read : Wide.Spot → Prog Q R Wide.Stream} {n : ℕ} {rho : Key}
    (H : ∀ p, Ex E δ J (pair (code rho) (code p)) (read p) exact c n) :
    Ex E δ J (code rho) (Wide.expandA read rho) exact (expandBy c) (160000217 + 30 * n) := by
  have A := via_spot (f := n + 7) (ev_id (E := E) (r := exact) (x := rho) rfl) le_rfl fun _ e => e ▸ H
  have B := expandA_made.spec E δ (n + 7) rho
  exact (via_expandA read rho ▸ Ex.via (H := A) (h := B)).mono (fun _ _ u => u.1) (by omega)
abbrev xofCode : Code := expandBy (.comp .ask (.pair (.num 2) spot_made.code))
theorem xof_ex (ha : 274 ≤ a) (rho : Key) : Ex E δ (piecePort θ a t) (code rho)
    (Wide.expandA (fun p => call (R := Piece.Ans x.L) (.xof (spot p))) rho) exact xofCode (160100000 + 30 * t.call + 8220 * t.bit) := by
  refine (expand_ex (n := 3004 + (274 + 4) + (t.call + t.bit * 274) + 1) fun p => piece_ex (p := .xof (spot p)) ?_ ha ?_).mono
    (fun _ _ => id) (by omega)
  · exact ((ev_num 2 3).two (spot_made.spec E _ p)).as fun _ ⟨_, _, e, a, b⟩ => ⟨by rw [e, a.1, b.1]; rfl, le_of_eq_of_le (congrArg Val.size b.1.symm) b.2, by simp [Piece.Fits, spot]⟩
  · change t.call + t.bit * (code (spot p)).size ≤ _
    rw [Cost.Met.bytes_size]; simp [spot]
end Rime.Counted.Strings

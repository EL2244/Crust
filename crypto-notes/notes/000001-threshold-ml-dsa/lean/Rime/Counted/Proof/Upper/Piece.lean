import Rime.Counted.Proof.Protocol.Stub
import Rime.Counted.Proof.Upper.LateBase
import Rime.Counted.Proof.Upper.One
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rime.Counted.Upper
open Classical Finset Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog call)
open Cost.Data (code)
open scoped ENNReal
open Rime.Counted.Protocol
variable {x : Caps} {θ : Ghost x} {φ : Fees} {E : Library} {δ : ℝ≥0∞} {v : Val} {c c' c'' c₁ c₂ c₃ c₄ : Code} {a a' b k m n n' n'' n₁ n₂ n₃ n₄ s : ℕ}
  {α β : Type} {J : Port (Keygen.Op x.T) Keygen.Op.Reply} [U : Under J θ φ] [L : Lends E x φ] {i j : Party x.G}

def pieceOf (i : Party x.G) (m : ℕ) (sid : Dig) (C : PieceSet x.G) : W x.T (Fin 64 × Pair) :=
  text i m do let K : Key ← H (G := x.G) (.dealDraw 0 (.seed C)); piece K sid C
def ownTry (x : Caps) : W x.T (Fin 64 × Pair) := do
  let r : Option (Fin 64) ← OptionT.mk (call Op.tries); r.elim quit fun r => pure (r, (0 : Pair))
def piecesOf (i : Party x.G) (m : ℕ) (sid : Dig) : W x.T (List (Fin 64 × Pair)) :=
  (dealtBy i).mapM fun C => if C = x.U then ownTry x else pieceOf i m sid C
abbrev drawn : _root_.Cost.Rep (Fin 64 × Pair) := both (sized 10) (pairs 9)
def pieceP (x : Caps) : Price := Price.add { a := 1120, call := 1, op := 1, bit := 537 } (Price.times (1) (piecePrice x))
theorem pieceOf_made (x : Caps) : Made 102000 fun c => Given x fun E φ θ δ J => ∀ (i : Party x.G) m sid C t u w o [Has (sized 4) i t] [Has (sized 301) m u]
    [Has (sized 514) sid w] [Has (sized 6) C o], _root_.Cost.Ex E δ J (pair (pair t (pair u w)) o) (pieceOf i m sid C).run (maybe drawn) c ((pieceP x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ J U i m sid C t u w o _ _ _ _ => ?_, ?_⟩
  · unfold pieceOf
    apply Ex.mono (hr := fun _ _ => id)
    case h =>
      exact sub inferInstance
    rcases hold_cases x with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp only [pieceP, Price.add_at, Price.times_at, h, wd_eq, imageSteps, blockSteps,
        sizes, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.zero_mul, Nat.add_zero, max_self] <;>
        exact paid₁ (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def tryP (x : Caps) : Price := { a := 266000, req := 1, op := 1 }
theorem try_made (x : Caps) : Made 453 fun c => Given x fun E φ θ δ J => ∀ v, _root_.Cost.Ex E δ J v (ownTry x).run (maybe drawn) c ((tryP x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ J U v => ?_, ?_⟩
  · unfold ownTry
    apply Ex.mono (hr := fun _ _ => id)
    case h =>
      apply bindI; intro r; exact sub inferInstance
    rcases hold_cases x with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp only [tryP, Price.add_at, Price.times_at, h, wd_eq, imageSteps, blockSteps,
        sizes, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.zero_mul, Nat.add_zero, max_self] <;>
        exact paid₀ (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
omit U L in
theorem mapM_same {M : Type → Type _} [Monad M] [LawfulMonad M] {f g : α → M β} : ∀ {l : List α}, (∀ y ∈ l, f y = g y) → l.mapM f = l.mapM g
  | [], _ => by simp
  | y :: l, h => by rw [List.mapM_cons, List.mapM_cons, h y (by simp), mapM_same fun z e => h z (by simp [e])]
def around (x : Caps) : List (PieceSet x.G) × List (PieceSet x.G) :=
  if h : ∃ i : Party x.G, x.U ∈ dealtBy i then let s := List.append_of_mem h.choose_spec; (s.choose, s.choose_spec.choose) else ([], [])
omit U L in
theorem around_eq (h : x.U ∈ dealtBy i) : dealtBy i = (around x).1 ++ x.U :: (around x).2 := by
  have e : ∃ i : Party x.G, x.U ∈ dealtBy i := ⟨i, h⟩
  have one {j : Party x.G} (g : x.U ∈ dealtBy j) : dealer (G := x.G) x.U = some j := by simpa using (List.mem_filter.1 g).2
  obtain rfl : i = e.choose := Option.some.inj ((one h).symm.trans (one e.choose_spec))
  rw [around, dif_pos e]; exact (List.append_of_mem e.choose_spec).choose_spec.choose_spec
omit U L in
theorem pieces_off {sid} {l : List (PieceSet x.G)} (h : x.U ∉ l) :
    l.mapM (fun C => if C = x.U then ownTry x else pieceOf i m sid C) = l.mapM (pieceOf i m sid) :=
  mapM_same fun y e => if_neg fun q : y = x.U => h (q ▸ e)
omit U L in
theorem pieces_split {sid} (h : x.U ∈ dealtBy i) : piecesOf i m sid = (around x).1.mapM (pieceOf i m sid) >>= fun a => ownTry x >>= fun b =>
    (around x).2.mapM (pieceOf i m sid) >>= fun d => pure (a ++ b :: d) := by
  have d : (dealtBy i).Nodup := (nodup_sets (n := x.ρ.n) (k := x.ρ.t - 1)).filter _
  rw [around_eq h] at d
  have g := (List.nodup_cons.1 (List.nodup_middle.1 d)).1
  rw [piecesOf, around_eq h, List.mapM_append, List.mapM_cons, if_pos rfl, pieces_off fun e => g (List.mem_append_left _ e),
    pieces_off fun e => g (List.mem_append_right _ e)]
  simp only [LawfulMonad.bind_assoc, pure_bind]
def piecesP (x : Caps) : Price := Price.add { a := 2000 + 250 * hold x } (Price.add (tryP x) (Price.times (hold x) (pieceP x)))
theorem pieces_made (x : Caps) : Made 310000 fun c => Given x fun E φ θ δ J => ∀ (i : Party x.G) m sid t u w [Has (sized 4) i t] [Has (sized 301) m u]
    [Has (sized 514) sid w], _root_.Cost.Ex E δ J (pair t (pair u w)) (piecesOf i m sid).run (maybe (many drawn (hold x))) c ((piecesP x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ J U i m sid t u w _ _ _ => ?_, ?_⟩
  · have near (z : _root_.Cost.Held (sized (α := PieceSet x.G) 6)) := (pieceOf_made x).spec E φ θ δ J i m sid z.a t u w z.w
    have far {a b} (z : _root_.Cost.Held (sized (α := PieceSet x.G) 6)) := (near z).after (v := pair (pair (pair (pair t (pair u w)) a) b) z.w)
      (c' := .pair (.comp .fst (.comp .fst .fst)) .snd) (k := 7) rfl
    have list {v} {l : List (PieceSet x.G)} (h : l.length ≤ 6) : Ev E v l (many (sized 6) l.length) (Protocol.fixed l 43) 43 :=
      ev_fixed (short_size (E := E) h) (many_snug (E := E) le_rfl)
    have most := hold_le (x := x)
    apply Ex.mono (hr := fun _ _ => id)
    case h =>
      apply exCase (P := x.U ∈ dealtBy i) (n := 1000 + hold x * ((pieceP x).at φ + 160) + (tryP x).at φ) (n' := 1000 + hold x * ((pieceP x).at φ + 160))
      · exact inferInstance
      · intro h
        have e := congrArg List.length (around_eq h); have := led_hold L.row i
        rw [List.length_append, List.length_cons] at e
        rw [pieces_split h]
        apply Ex.mono (r := maybe (many drawn ((around x).1.length + ((around x).2.length + 1))))
          (hr := maybe_mono fun _ _ g => g.le (g.1.trans (by omega)))
        case h =>
          apply bindThen (optMapM' (list (by omega)) near); intro a
          apply bindThen ((try_made x).spec E φ θ δ J _); intro b
          apply bindThen (optMapM' (list (by omega)) far); intro d
          exact endI
        generalize (around x).1.length = k₁, (around x).2.length = k₂, (pieceP x).at φ = X at *
        have s₁ := Nat.size_le.2 (show k₁ < 2 ^ 3 by omega); have s₂ := Nat.size_le.2 (show k₂ < 2 ^ 3 by omega)
        have a₁ : k₁ * (X + 2 * k₁.size + 105) ≤ k₁ * (X + 160) := Nat.mul_le_mul_left _ (by omega)
        have a₂ : k₂ * (X + 7 + 1 + 2 * k₂.size + 105) ≤ k₂ * (X + 160) := Nat.mul_le_mul_left _ (by omega)
        have a₃ : k₁ * (X + 160) + k₂ * (X + 160) ≤ hold x * (X + 160) := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
        have a₄ : k₁ * (5 + k₁.size + 23) ≤ 6 * 31 := Nat.mul_le_mul (by omega) (by omega)
        omega
      · intro h
        rw [piecesOf, pieces_off h]
        apply Ex.mono (hr := fun _ _ => id)
        case h => exact optMapM' inferInstance near
        rcases hold_cases x with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp only [h, sizes] <;> omega
    rcases hold_cases x with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp only [piecesP, Price.add_at, Price.times_at, Price.mk_at, h, sizes] <;> omega
  · exact Sized.out.trans (by decide +kernel)
instance exPieces {sid : Dig} [h : Ev E v i (sized 4) c n] [h' : Ev E v m (sized 301) c' n'] [h'' : Ev E v sid (sized 514) c'' n''] :
    _root_.Cost.Ex E δ J v (piecesOf i m sid).run (maybe (many drawn (hold x))) (.comp (pieces_made x).code (.pair c (.pair c' c'')))
                  (n + (n' + n'' + 1) + 1 + (piecesP x).at φ + 1) := three h h' h'' fun u w o => (pieces_made x).spec E φ θ δ J i m sid u w o
end Rime.Counted.Upper

import Rime.Counted.Proof.Protocol.Opt
import Rime.Counted.Proof.Protocol.Price
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedSimpArgs false
namespace Rime.Counted.Protocol
open Classical Finset Common Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog)
open Cost.Data (code)
open Cost.Met (bytes_size list_size fun_size fq_size mat_size vec_size)
open scoped ENNReal
variable {α β : Type} {x : Caps} {E : Library} {φ : Fees} {θ : Ghost x} {δ : ℝ≥0∞} {v : Val} {c c' : Code} {a a' b b' e e' k m m' n s N : ℕ}

theorem sizes : Nat.size 0 = 0 ∧ Nat.size 1 = 1 ∧ Nat.size 2 = 2 ∧ Nat.size 3 = 2 ∧ Nat.size 4 = 3 ∧ Nat.size 5 = 3 ∧ Nat.size 6 = 3 ∧ Nat.size 7 = 3 ∧ Nat.size 8 = 4 ∧ Nat.size 9 = 4 ∧ Nat.size 10 = 4 ∧ Nat.size 11 = 4 ∧
    Nat.size 12 = 4 ∧ Nat.size 13 = 4 ∧ Nat.size 14 = 4 ∧ Nat.size 15 = 4 ∧ Nat.size 16 = 5 ∧ Nat.size 17 = 5 ∧ Nat.size 32 = 6 ∧ Nat.size 64 = 7 ∧ Nat.size 256 = 9 ∧ Nat.size 352 = 9 ∧ Nat.size 1536 = 11 := by decide +kernel
theorem bindO {Q R} {J : Port Q R} {p : OptionT (Prog Q R) α} {f : α → OptionT (Prog Q R) β} {T r r'} (h : _root_.Cost.Ex E δ J v p.run T c m)
    [AsMaybe T r] (h' : ∀ z : _root_.Cost.Held r, _root_.Cost.Ex E δ J (pair v z.w) (f z.a).run (maybe r') c' m') :
    _root_.Cost.Ex E δ J v (p >>= f).run (maybe r') (orFail c c') (m + m' + 11) := Ex.optBind (f := fun _ => maybe r')
section
variable {G : Setting} {T : Signer G} (key : Key) (sid : Dig) (C : PieceSet G)
def tryOnce (r : Fin 64) : Y T (Option (Fin 64 × Pair)) := do
  let y ← need (G.dist.draw (G.W.prf.use key (.piece (← H (.piece sid C r)))))
  pure (if G.t < G.n ∨ G.redraw (scaled y) then some (r, y) else none)
def tryNext (o : Option (Fin 64 × Pair)) (r : Fin 64) : Y T (Option (Fin 64 × Pair)) := o.elim (tryOnce key sid C r) fun y => pure (some y)
theorem fold_done (y) : ∀ l : List (Fin 64), l.foldlM (tryNext (T := T) key sid C) (some y) = pure (some y)
  | [] => rfl | r :: l => by rw [List.foldlM_cons]; exact (pure_bind _ _).trans (fold_done y l)
theorem tries_fold : ∀ l : List (Fin 64), pieceTries (T := T) key sid C l = l.foldlM (tryNext key sid C) none >>= need
  | [] => rfl
  | r :: l => by
    rw [pieceTries, List.foldlM_cons, tryNext, Option.elim, tryOnce, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
    refine bind_congr fun _ => ?_
    rw [LawfulMonad.bind_assoc]
    refine bind_congr fun y => ?_
    rw [pure_bind]
    split_ifs
    · rw [fold_done]; rfl
    · exact tries_fold l
end
theorem tries_redo (key : Key) (sid : Dig) (C : PieceSet x.G) :
    pieceTries (T := x.T) key sid C (List.finRange 64) = pieceTries key sid C ((List.finRange 64).take (redo x)) := by
  rcases hold_cases x with ⟨g, -, g₂⟩ | ⟨-, -, g₂⟩ <;> rw [g₂]
  · rw [List.finRange_succ, List.take_succ_cons, List.take_zero]; simp only [pieceTries, show x.G.t < x.G.n from g, true_or, if_true]
  · rw [List.take_of_length_le (by simp)]
def unlessFewer (x : Caps) (c : Code) : Code := if x.ρ.t < x.ρ.n then .num 1 else c
instance sizedUnless [h : Sized c s] : Sized (unlessFewer x c) (s + 2) :=
  ⟨by have := h.out; unfold unlessFewer; split_ifs; exacts [by simp [Code.size], by omega]⟩
instance (priority := 1100) evRedraw {P : Prop} [h : Ev E v P (sized a) c m] :
    Ev E v (x.ρ.t < x.ρ.n ∨ P) (sized 2) (unlessFewer x c) (2 + if x.ρ.t < x.ρ.n then 0 else m) := by
  unfold unlessFewer; split_ifs with g
  · exact ev_true (.inl g)
  · exact (h.test (or_iff_right g).symm).le (by omega)
theorem redo_le : redo x ≤ 64 := by rcases hold_cases x with h | h <;> omega
theorem ev_rounds : Ev E v ((List.finRange 64).take (redo x)) (many (sized 7) (redo x)) (fixed ((List.finRange 64).take (redo x)) 513) 513 :=
  ev_fixed (short_size (E := E) (k := 64) (b := 7) ((List.length_take_le ..).trans redo_le)) (many_snug (E := E) (List.length_take_le ..))
theorem piece_made' (x : Caps) : Made 100000 fun c => ∀ E φ [Lends E x φ] θ δ (seed : Key) (sid : Dig) (C : PieceSet x.G),
    _root_.Cost.Ex E δ (textPort θ φ) (code (seed, sid, C)) (piece seed sid C).run (maybe (both (sized 7) (pairs 9))) c ((piecePrice x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ _ θ δ seed sid C => ?_, ?_⟩
  · have : Has (sized 258) seed (code seed) := ⟨fits _⟩
    have : Has (sized 514) sid (code sid) := ⟨fits _⟩
    have : Has (sized 6) C (code C) := ⟨rfl, Snug.out (E := E) C⟩
    change _root_.Cost.Ex E δ _ (pair (code seed) (pair (code sid) (code C))) _ _ _ _
    simp only [piece, tries_redo]; simp only [tries_fold]
    refine Ex.mono (bindO inferInstance fun z => bindO
      (optFold (fun _ => maybe (both (sized 7) (pairs 9))) ev_rounds evNone fun _ _ y t =>
        by unfold tryNext tryOnce; exact Ex.mono inferInstance Sub.out le_rfl) fun _ => inferInstance) (fun _ _ => id) ?_
    rcases hold_cases x with ⟨g, g₁, g₂⟩ | ⟨g, g₁, g₂⟩ <;>
      simp only [piecePrice, redraw, Price.at, g, g₁, g₂, if_true, if_false, wd_eq, sizes, pieceSteps, checkSteps, shareSteps, imageSteps, blockSteps,
        Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reducePow, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul] <;> omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Protocol

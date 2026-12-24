import Rime.BoundSessions.Proof.KeyGeneration.KemFresh
import Rime.BoundSessions.Proof.KeyGeneration.PrfSpec
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' Kem.via_call starAt triesWith)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Kem
export Rime.Keygen.Kem (via_call)
end Rime.BoundSessions.Keygen.Kem
noncomputable section
namespace Rime.BoundSessions.Keygen.Prf
open Classical Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen.Kem
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β Z : Type} {V : Z → Type} (C' : PieceSet G) (ld : Party G)
theorem like_refl {ρ : Route T V} (p : Act T α) : Like ρ ρ id p p := by simp [Like]
section
variable {ρ ρ' : Route T V} {lv lv' : ℕ} {s : Box' T} (n : Near' ρ ρ' lv lv' s) (l : 6 ≤ lv)
  (kem : ∀ m, ρ (.inr (.kem m)) = ρ' (.inr (.kem m))) (enc : ∀ a j, ρ (.inr (.enc a j)) = ρ' (.inr (.enc a j)))
include n kem
theorem like_kemOf (s' : Box' T) (m) : Like ρ ρ' id (kemOf lv s' m) (kemOf lv' s' m) := by
  have a := n.three; have b := three' n
  exact (Like.got _).both fun _ => Like.map (.ite (by omega) (fun _ => .up (by simp [cell, kem])) fun _ => by omega) fun _ => rfl
include l enc
theorem like_high (x : Op T) (px : ¬ Easy x) (nt : x ≠ .tries) : Like ρ ρ' id (act C' ld lv s x) (act C' ld lv' s x) := by
  have a := n.three; have b := three' n
  have l' : 6 ≤ lv' := (n.level 6 (by decide) (by decide)).1 l
  cases x
  case ek => exact (Like.must .rfl).both fun _ => (like_kemOf n kem ..).both fun _ => .pure rfl
  case dec => exact (Like.must .rfl).both fun _ => (like_kemOf n kem ..).both fun _ => .pure rfl
  case send =>
    refine (like_starOf s.sent _).both fun _ => (like_starOf s.sent _).both fun _ => (like_kemOf n kem ..).both fun _ =>
      (Like.must .rfl).both fun _ => ?_
    simp only [a, b, l, l', show 4 ≤ lv by omega, show 4 ≤ lv' by omega, ↓reduceIte]
    exact (Like.up (by simp [cell, enc])).both fun _ => (Like.up (via_draw _)).both fun _ => (Like.up (via_draw _)).both fun _ => .pure rfl
  case take =>
    refine (like_starOf s.sent _).both fun _ => (like_kemOf n kem ..).both fun _ => (Like.must .rfl).both fun _ => Like.map ?_ fun _ => rfl
    split
    · exact (Like.got _).both fun _ => .ite (by omega) (fun _ => .up (via_cell n id)) fun _ => by omega
    · exact .up (via_base n _)
  case tries => exact (nt rfl).elim
  all_goals exact (px trivial).elim
theorem high_like (h : Helps ρ ρ' lv lv' s s.sent) (x : Op T) (nt : x ≠ .tries) :
    (answer C' ld lv x s).via ρ = (answer C' ld lv' x s).via ρ' := by
  by_cases px : Easy x
  · have m : Near' (T := T) call call lv lv s := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, n.three, fun _ _ _ => .rfl⟩
    have e := answer_like C' ld m (act_like C' ld m (σ := s.sent) ⟨fun _ _ => .rfl, fun _ => ⟨id, fun _ => rfl, like_refl _⟩,
      fun _ _ => like_refl _, fun _ _ _ => like_refl _,
      fun _ _ => rfl, fun _ _ _ _ => like_refl _⟩ x px)
    rw [Kem.via_call, Kem.via_call] at e
    refine Eq.trans ?_ (answer_like C' ld n (act_like C' ld n h x px))
    rw [← Hop.via_map]; exact congrArg _ e.symm
  · have u := (like_high C' ld n l kem enc x px nt).run
    have r : (refuse C' ld lv s x).via ρ = (refuse C' ld lv' s x).via ρ' := by
      unfold refuse; split_ifs
      · rfl
      · exact via_fmap _ u
    cases x
    case ek => exact r
    case dec => exact r
    case send => exact r
    case take => exact r
    case tries => exact (nt rfl).elim
    all_goals exact (px trivial).elim
end
def pieceBy (k : ℕ → Dig → Low T Key) (m : ℕ) (sid : Dig) : Act T (Option (Fin 64 × Pair)) :=
  up (k m sid) >>= fun key => triesOf C' key sid (List.finRange 64) []
theorem tries_eq (lv : ℕ) (s : Box' T) (f : ℕ → Dig → Act T (Option (Fin 64 × Pair)))
    (h : ∀ m sid (k : _ → Act T (Option (Fin 64) × Box' T)), f m sid >>= k = if 10 ≤ lv then up (sample (pieceLaw G (List.finRange 64))) >>= k
      else if 8 ≤ lv then up (cell (.pieceKey m sid)) >>= fun key => triesOf C' key sid (List.finRange 64) [] >>= k
      else dealOf lv s m (.seed C') >>= fun x => up (base (.h (.pieceKey x sid C'))) >>= fun key => triesOf C' key sid (List.finRange 64) [] >>= k) :
    answer C' ld lv .tries s = triesWith ld f s := by
  change refuse C' ld lv s .tries = _
  unfold refuse triesWith
  split_ifs
  · rfl
  simp only [act, starOf_eq, must]
  cases s.piece with
  | some _ => rw [if_neg (Option.some_ne_none _)]; rfl
  | none =>
  rw [if_pos rfl]
  cases starAt s ld with
  | none => rfl
  | some m =>
  cases s.seen with
  | none => rfl
  | some x =>
    simp only [got, OptionT.mk, pure_bind]
    change _ <$> OptionT.run (if 10 ≤ lv then _ else _) = _ <$> _
    rw [← h, ← map_eq_pure_bind, OptionT.run_map, Functor.map_map]
    congr 1; funext r; cases r <;> rfl
theorem tries_nine (s : Box' T) : answer C' ld 9 .tries s = triesWith ld (pieceBy C' fun m sid => cell (.pieceKey m sid)) s :=
  tries_eq C' ld 9 s _ fun _ _ _ => LawfulMonad.bind_assoc ..
theorem tries_ten (s : Box' T) : answer C' ld 10 .tries s = triesWith ld (fun _ _ => up (sample (pieceLaw G (List.finRange 64)))) s :=
  tries_eq C' ld 10 s _ fun _ _ _ => rfl
end Rime.BoundSessions.Keygen.Prf

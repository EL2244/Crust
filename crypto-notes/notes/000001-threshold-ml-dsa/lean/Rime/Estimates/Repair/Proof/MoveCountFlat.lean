import Rime.Estimates.Repair.Proof.KeyGeneration.CountGame
import Rime.Estimates.Repair.Proof.MoveCount
import Rime.Estimates.Repair.Proof.MoveWrapBase
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Moves
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Still.Keygen (Fit)
variable {G : Setting} [M : Caps]
def flatFirst (lv : ℕ) (T : Signer G) (c : Win) := second (seedFirst T c) >>= fun y =>
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((moves lv T).first y.1).serve down y.2
def flatLast (lv : ℕ) (T : Signer G) (c : Win) (a : Forgery G) (s : Over G × Still.State T) :=
  ((moves lv T).last a s.1).serve down s.2 >>= fun r => second (seedLast T c r.1 r.2)
theorem flat_on (lv : ℕ) (T : Signer G) (c : Win) :
    flat lv T c = Game.on law3 (flatFirst lv T c) (Law.nest (moves lv T).host down) (flatLast lv T c) := rfl
structure Paced (lv : ℕ) (T : Signer G) (c : Win) (n : ℕ) : Prop where
  first : Law.Calls (fun _ => true) (flatFirst lv T c) n
  host : ∀ x s, Law.Calls (fun _ => true) (Law.nest (moves lv T).host down x s) n
  last : ∀ a s, Law.Calls (fun _ => true) (flatLast lv T c a s) n

namespace Count
section
variable {Q Q' Z Z₀ σ β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V₀ : Z₀ → Type} {n : ℕ}
theorem calls_thru {p : Prog Q R β} {f : (y : Q) → Prog Q' R' (R y)} (hf : ∀ y, Law.Calls (fun _ => true) (f y) 1)
    (h : Law.Calls (fun _ => true) p n) : Law.Calls (fun _ => true) (p.via f) n := by
  simpa using calls_via (k := 1) h fun y => by simpa using hf y
theorem calls_lower {p : Prog Z V β} (h : Law.Calls (fun _ => true) p n) : Law.Calls (fun _ => true) (lower p) n :=
  calls_thru (fun _ => calls_one _) h
theorem calls_raise {p : Prog (Empty ⊕ Z) (Two Nothing V) β} (h : Law.Calls (fun _ => true) p n) :
    Law.Calls (fun _ => true) (raise p) n :=
  calls_thru (fun | .inl e => e.elim | .inr _ => calls_one _) h
theorem calls_second {p : Prog Z V β} (h : Law.Calls (fun _ => true) p n) :
    Law.Calls (fun _ => true) (second (V₀ := V₀) p) n := calls_thru (fun _ => calls_one _) h
theorem calls_serve2 {h : (y : Q) → σ → Prog Q' R' (R y × σ)} {m : Q → Bool} {K : ℕ}
    (hm : ∀ y t, m y = true → Law.Calls (fun _ => true) (h y t) K) (hn : ∀ y t, m y = false → Law.Calls (fun _ => true) (h y t) 1)
    {p : Prog Q R β} {a b : ℕ} (ha : Law.Calls (fun _ => true) p a) (hb : Law.Calls m p b) (t : σ) :
    Law.Calls (fun _ => true) (p.serve h t) (a + b * K) := by
  induction p generalizing t a b with
  | ret x => trivial
  | draw q k ih => exact fun x hx => ih x (ha x hx) (hb x hx) t
  | ask y k ih =>
    have h0 : 1 ≤ a := ha.1
    cases hy : m y
    · refine calls_le (hn y t hy) (fun r => ih r.1 (ha.2 r.1 : Law.Calls _ _ (a - 1)) (by simpa [hy] using hb.2 r.1) r.2) ?_
      show 1 + ((a - 1) + b * K) ≤ a + b * K
      omega
    · have h1 : 1 ≤ b := by simpa [hy] using hb.1
      obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      refine calls_le (hm y t hy) (fun r => ih r.1 (ha.2 r.1 : Law.Calls _ _ (a - 1)) (by simpa [hy] using hb.2 r.1) r.2) ?_
      show K + ((a - 1) + b * K) ≤ a + (b + 1) * K
      rw [Nat.add_mul]
      omega
end

variable {T : Signer G} {C' : PieceSet G} {ld : Party G} {w : ℕ}

theorem calls_priv (i : Party G) (z : Ora T) : Law.Calls (fun _ => true) (Still.Keygen.priv i z) 1 := by
  unfold Still.Keygen.priv
  split <;> exact calls_one _
theorem calls_openHost (fit : Fit T C' ld w) (y : Still.Call T) (t : Still.State T) :
    Law.Calls (fun _ => true) (openHost y t) (100 * (G.width + 1) ^ 2 + w) := by
  cases y
  case spare => exact calls_pure _
  all_goals
    refine calls_thru (fun z => ?_) (Still.Keygen.cost_answer fit _ t)
    split
    · exact calls_one _
    · exact calls_priv _ _
theorem calls_openOra (z : Ora T) (t : Still.State T) : Law.Calls (fun _ => true) (openHost (.ora z) t) 1 :=
  calls_thru (fun _ => calls_one _) (Law.calls_map.2 (calls_one z))
theorem calls_host_ora (lv : ℕ) (z : Ora T) (s : Over G) {c : Still.Call T ⊕ Spot G → Bool} :
    Law.Calls c ((moves lv T).host (.ora z) s) (c (.inl (.ora z))).toNat := by
  show Law.Calls c (if s.lost then _ else _) _
  cases s.lost <;> exact Law.calls_map.2 (calls_call _ le_rfl)
theorem calls_seedFirst (c : Win) : Law.Calls (fun _ => true) (seedFirst T c) G.n := by
  unfold seedFirst
  simp only [Still.Keygen.seeded, Game.on, raise_lower]
  refine Law.calls_mono (n := G.n * 1 + 0) (calls_add (calls_each (n := 1) fun i => ?_) fun _ => calls_pure _) (by simp)
  exact calls_ite (Law.calls_map.2 (calls_one _)) (calls_pure _)
theorem calls_seedLast (c : Win) (a : Forgery G) (s : Still.State T) :
    Law.Calls (fun _ => true) (seedLast T c a s) (G.width + 18) := by
  unfold seedLast
  simp only [Still.Keygen.seeded, Game.on, raise_lower, Still.Keygen.game_last]
  exact calls_thru (fun _ => calls_one _) (calls_raise (calls_lower (Still.Keygen.cost_ending c a s)))
end Count
open Rime.Estimates.Repair.Moves.Count Count
variable {T : Signer G} {C' : PieceSet G} {ld : Party G} {w : ℕ}
theorem paced (fit : Fit T C' ld w) (c : Win) (lv : ℕ) : Paced lv T c (Keygen.work G w) := by
  have hn : G.n ≤ G.width := Nat.le_add_right _ _
  have big : G.width + 18 ≤ Keygen.work G w := by
    simp only [Keygen.work, Still.Keygen.work]; nlinarith [Nat.zero_le w, Nat.zero_le (G.n * (G.n + 1))]
  refine ⟨?_, fun x (st : Over G × Still.State T) => ?_, fun a st => ?_⟩
  · unfold flatFirst
    exact Law.calls_mono (calls_add (m := 0) (calls_second (calls_seedFirst c)) fun y => Law.calls_map.2 trivial) (le_trans (by omega) big)
  · obtain ⟨s, t⟩ := st
    refine Law.calls_map.2 ?_
    have hm : ∀ y t', (onBelow (!Still.Call.isOra ·) : Still.Call T ⊕ Spot G → Bool) y = true →
        Law.Calls (fun _ => true) (down y t') (100 * (G.width + 1) ^ 2 + w) := fun
      | .inl y, t', _ => calls_second (calls_openHost fit y t')
      | .inr z, _, h => by cases h
    have hl : ∀ y t', (onBelow (!Still.Call.isOra ·) : Still.Call T ⊕ Spot G → Bool) y = false →
        Law.Calls (fun _ => true) (down y t') 1 := fun
      | .inl (.ora z), t', _ => calls_second (calls_openOra z t')
      | .inr z, t', _ => ⟨le_rfl, fun _ => trivial⟩
      | .inl (.name _), _, h | .inl (.start _), _, h | .inl (.step ..), _, h | .inl (.recover ..), _, h
      | .inl (.request ..), _, h | .inl (.away ..), _, h | .inl (.spare ..), _, h | .inl (.adopt ..), _, h => by cases h
    cases hx : x.isOra
    · refine Law.calls_mono (calls_serve2 hm hl (host_calls marks_all lv s x hx) (host_calls marks_msgs lv s x hx) t) ?_
      have h2 : bound G 1 1 1 1 1 1 ≤ 6 * G.n + 10 := by simp only [bound]; omega
      have h3 : bound G 0 0 1 1 1 1 ≤ 2 := by simp only [bound]; omega
      have h4 := Nat.mul_le_mul h3 (le_refl (100 * (G.width + 1) ^ 2 + w))
      simp only [Keygen.work, Still.Keygen.work]
      nlinarith [Nat.zero_le w, Nat.zero_le (G.n * (G.n + 1))]
    · cases x
      case ora z =>
        exact Law.calls_mono (calls_serve2 (a := 1) (b := 0) hm hl (calls_host_ora lv z s) (calls_host_ora lv z s) t)
          (le_trans (by omega) big)
      all_goals cases hx
  · unfold flatLast
    exact Law.calls_mono (calls_add (n := 0) (by exact trivial) fun r => calls_second (calls_seedLast c r.1 r.2)) (le_trans (by omega) big)
end Rime.Estimates.Repair.Moves

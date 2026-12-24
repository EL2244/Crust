import Rime.BoundSessions.Proof.KeyGeneration.OpenTop
import Rime.Proof.KeyGeneration.Idle
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' Twin Twin.ask Twin.lazy Twin.«over» Twin.«then» TwinO TwinO.«over» TwinO.«then» twinO_discard twinO_fail twinO_ite twinO_mapM twinO_pure twin_each twin_ite twin_pure twin_sample)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Opening
export Rime.Keygen.Opening (Idle Still avg_plus climb unit unit_ne_top unit_real unmade unmade_init)
end Rime.BoundSessions.Keygen.Opening
noncomputable section
namespace Rime
namespace BoundSessions
section
namespace Keygen
namespace Opening
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G) {α β γ : Type}
def nonces : Low' T → Bool | .inr (.draw _ _ .nonce) => true | _ => false
theorem got_none : (got none : Act T α) = failure := rfl
theorem fail_bind (f : α → Act T β) : (failure : Act T α) >>= f = failure := rfl
theorem fail_discard : discard (failure : Act T α) = failure := rfl
theorem idle_ask (s : Box' T) (z : Ora T) : Twin nonces Eq (ask C' ld 2 s z) (ask C' ld 2 s z) := by
  rcases z with x | _ | _ | _ <;> (try cases x) <;> simp only [ask, read, readImage, Nat.reduceLeDiff, false_and, if_false]
  all_goals repeat' first
    | with_reducible exact twinO_fail | with_reducible exact twinO_got' _ | with_reducible exact twin_must _
    | with_reducible exact twin_sample _ | with_reducible exact twin_stop
    | intro _ | with_reducible apply twinO_discard | with_reducible apply twinO_up | with_reducible apply twinO_ite
    | with_reducible apply twinO_mapM | with_reducible apply twin_each | with_reducible apply twin_ite
    | with_reducible apply TwinO.over | with_reducible apply TwinO.then | with_reducible apply Twin.over
    | with_reducible apply Twin.then | with_reducible apply twinO_pure | with_reducible apply twin_pure | split
    | exact Twin.ask _ rfl fun _ => .ret rfl | rfl
def Op.Quiet : Op T → Prop | .make .. | .star _ => False | _ => True
theorem idle_act (s : Box' T) (i : Idle s) (x : Op T) (h : Op.Quiet x) :
    TwinO nonces (fun r r' => r = r' ∧ Still s r.2) (act C' ld 2 s x) (act C' ld 2 s x) := by
  have h2 := idle_ask C' ld s
  obtain ⟨a, b, c, d⟩ := i
  cases x <;> first | exact h.elim | simp only [act, drawOf, dealOf, starOf, kemOf, coinOf, keyOf, rootOf, kidOf, pairOf, Nat.reduceLeDiff, if_true,
    if_false, a, b, c, d, got_none, fail_bind, fail_discard, LawfulMonad.bind_assoc, pure_bind, bind_map_left]
  all_goals repeat' first
    | with_reducible exact twinO_fail | with_reducible exact twinO_got' _ | with_reducible exact twin_must _
    | with_reducible exact twin_sample _ | with_reducible exact twin_stop | with_reducible exact h2 _
    | intro _ | with_reducible apply twinO_discard | with_reducible apply twinO_up | with_reducible apply twinO_ite
    | with_reducible apply twinO_mapM | with_reducible apply twin_each | with_reducible apply twin_ite
    | with_reducible apply TwinO.over | with_reducible apply TwinO.then | with_reducible apply Twin.over
    | with_reducible apply Twin.then | with_reducible apply twinO_pure | with_reducible apply twin_pure | split
    | exact Twin.ask _ rfl fun _ => .ret rfl | rfl
    | (simp [Still, Idle, a, b, c, d]; done)
def Calm (M : ℕ) (s : Held' T) (n : ℕ) : Prop := Fresh' s ∧ s.1.won = false ∧ s.1.watched.length + n ≤ M ∧ Idle s.1
theorem idle_step {M : ℕ} (x : Op T) (bar : (x matches .star _) = false) (s : Held' T) (n) (F F' : x.Reply × Held' T → ℝ≥0∞) (i : Calm M s n)
    (l : (!x.isOra).toNat ≤ n) (one : ∀ r, F r ≤ 1) (dead : ∀ r, Dead r.2 → F r = 0)
    (next : ∀ r, Calm M r.2 (n - (!x.isOra).toNat) → F r ≤ F' r + (unmade r.2.1 * (M * unit) + 0)) :
    avg (host C' ld 2 x s) F ≤ avg (host C' ld 2 x s) F' + (unmade s.1 * (M * unit) + 0) := by
  have plain (h : Op.Quiet x) (l : 1 ≤ n) (F F' : Option x.Value × Held' T → ℝ≥0∞) (dead : ∀ r, Dead r.2 → F r = 0)
      (next : ∀ r, Calm M r.2 (n - 1) → F r ≤ F' r + (unmade r.2.1 * (M * unit) + 0)) :
      avg ((lazyT (ν T) (refuse C' ld 2 s.1 x) s.2).map fun r => (r.1.1, r.1.2, r.2)) F ≤
      avg ((lazyT (ν T) (refuse C' ld 2 s.1 x) s.2).map fun r => (r.1.1, r.1.2, r.2)) F' + (unmade s.1 * (M * unit) + 0) :=
    refuse_le _ i.2.1 (idle_act C' ld s.1 i.2.2.2 x h) dead fun y s' U' f e =>
      (next (y, s', U') ⟨fun m V h => (e _ rfl).trans (i.1 m V (f.1 ▸ h)), f.2.2.1.trans i.2.1,
        by have := i.2.2.1; have := f.2.1; dsimp only; omega, f.2.2.2⟩).trans (by simp only [unmade, f.1, le_refl])
  cases x with
  | pub z =>
    simp only [host, answer, avg_map]
    rw [← avg_const (lazyT _ _ _) (_ + 0), ← avg_plus]
    refine Twin.lazy _ ((idle_ask C' ld s.1 z).map (Rl' := fun a b => a = b ∧ a.2 = s.1) fun _ _ e => ⟨by rw [e], rfl⟩) _ ?_
    rintro ⟨y, s'⟩ _ U' ⟨rfl, rfl⟩ e
    exact next (y, s.1, U') ⟨fun m V h => (e _ rfl).trans (i.1 m V h), i.2⟩
  | make m j pid mine =>
    refine make_step C' ld le_rfl le_rfl 0 m j pid mine s i.1 (le_of_add_le_left i.2.2.1) i.2.1 F F' one dead
      fun r ⟨a, b, c, d, _⟩ => next r ?_
    simp only [Prod.mk.injEq] at d
    have l : 1 ≤ n := l
    obtain ⟨-, -, d₁, d₂, d₃, d₄⟩ := d
    exact ⟨a, b, by have := i.2.2.1; show _ + (n - 1) ≤ M; omega, d₁.trans i.2.2.2.1, d₂.trans i.2.2.2.2.1, d₃.trans i.2.2.2.2.2.1,
      d₄.trans i.2.2.2.2.2.2⟩
  | star => cases bar
  | _ => exact plain trivial l F F' dead next
theorem idle_top : Idles := fun G T c C' ld _ B _ M _ _ hM h => by
  have e : ((G.W.qRun * M : ℕ) / 2 ^ 256 : ℝ) = (G.W.qRun * (M * unit) : ℝ≥0∞).toReal := by
    simp only [ENNReal.toReal_mul, unit_real, ENNReal.toReal_natCast]; push_cast; ring
  show (boxed C' ld 2 T c).chance B ≤ _
  rw [boxed_val, e]
  refine ENNReal.toReal_mono (by finiteness [unit_ne_top]) ((avg_le_avg fun x _ => ?_).trans (avg_const ..).le)
  rw [← unmade_init (T := T) x]
  refine (climb (h' := host C' ld 2) (fin' := fun _ _ => 0) (Calm M) Dead (fun s => unmade s.1 * (M * unit) + 0)
    (fun _ _ => PMF.coe_le_one ..) (dead_final c) (dead_stay C' ld 2) (fun a s _ i => ?_) (fun x s n F F' b => idle_step C' ld x b s n F F') (B ()) M _ (hM ()) h
    ⟨fun _ _ _ => rfl, rfl, (zero_add _).le, rfl, rfl, rfl, rfl⟩).trans ?_
  · have : final c a s = 0 := by
      unfold final ending; rw [i.2.1, i.2.2.2.2.2.2]; cases a <;> simp [lazy_pure]
    exact this.le.trans zero_le
  · rw [le_zero_iff.1 (val_le_falls (fun _ => 0) (fun _ _ => le_rfl) (fun _ _ => (avg_const ..).le) _ _), zero_add, add_zero]
end Opening
theorem idles : Idles := Opening.idle_top
end Keygen
end
end BoundSessions
end Rime

import Rime.Proof.Bound.Fit
import Rime.Proof.Game.Cut
import Rime.Proof.Shake.LeastAgree
import Rime.Proof.Tools.All
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Shake.Least
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Model.Moves Rime.Bound Rime.Keygen
open Shared.Games.Roster.Core (val_cut)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {σ : Type}
def run' (x : Tests) (C : Whole.Coding (signer ρ W)) (S : Coded C.L W.identity.VK σ) (weak : Bool) (A : Player ρ W σ C.L) :
    Code C.L (Prop × State ρ W σ) := play (opening C S) (host x C S) (fun f s => (·, s) <$> core' C S weak f s) A
theorem chance_run' (x : Tests) (C : Whole.Coding (signer ρ W)) (S : Coded C.L W.identity.VK σ) (k least weak) (A : Player ρ W σ C.L) :
    (game x C S k least weak).chance A =
    (lazy (law C.L) ((fun r => decide (r.1 ∧ Within k least r.2.base)) <$> run' x C S weak A) (fun _ => none) true).toReal := by
  unfold game
  rw [chance_on]
  simp only [run', play, map_then, final_core', Functor.map_map]
variable (h : Fin ρ.n) {w : Encoding.Wire (setting ρ W)} (S : Coded (code w).L W.identity.VK σ)
def mvCall' : Hash ⊕ Move ρ W σ → Hash ⊕ Move ρ (Model.counting W h) σ := Sum.map id (moveMove h)
def backCall' {L : ℕ} : (y : Hash ⊕ Move ρ W σ) → Replies ρ (Model.counting W h) σ L (mvCall' h y) → Replies ρ W σ L y
  | .inl _, r => r | .inr y, r => backReply h y r
theorem moved_named (A : Player ρ W σ (code w).L) : moved h A = Moves.named (mvCall' h) (backCall' h) (mvOut' h) A :=
  funext fun vk => congrArg (fun g => mvOut' h <$> (A vk).via g) (funext fun | .inl _ => rfl | .inr _ => rfl)
theorem left_mv' (y : Hash ⊕ Move ρ W σ) : (mvCall' h y).isLeft = y.isLeft := by cases y <;> rfl
theorem run_mv (x weak) (A : Player ρ W σ (code w).L) : (run' x (code (wire h w)) (carried h S) weak (moved h A) : Code (code w).L _) =
    (fun r => (r.1, mvAll h r.2)) <$> run' x (code w) S weak A := by
  have two (y s) : (fun r => (backCall' h y r.1, r.2)) <$> (host x (code (wire h w)) (carried h S) (mvCall' h y) (mvAll h s) :
      Code (code w).L _) = (fun r => (r.1, mvAll h r.2)) <$> host x (code w) S y s := by
    rcases y with o | y
    · rfl
    · exact answer_mv h S x y s
  rw [moved_named]
  refine (congrArg (· >>= _) (opening_mv h S)).trans ?_
  refine (bind_map_left ..).trans (Eq.trans (congrArg _ (funext fun y => ?_)) (map_then ..).symm)
  refine (congrArg (· >>= _) (serve_named (mvOut' h) (mvAll h) two (A y.1) y.2)).trans ?_
  refine (bind_map_left ..).trans (Eq.trans (congrArg _ (funext fun r => ?_)) (map_then ..).symm)
  refine (congrArg _ (core_mv h S weak r.1 r.2)).trans (Eq.trans ?_ (Functor.map_map ..).symm)
  rfl
theorem union : Union := fun ρ W σ w S A =>
  ⟨fun x k weak => by
    have e (h) : (game x (code (wire h w)) (carried h S) k False weak).chance (moved h A) = (lazy (law (code w).L) ((fun r => decide (r.1 ∧
        Within k False (mvState h r.2.base))) <$> run' x (code w) S weak A) (fun _ => none) true).toReal :=
      (chance_run' ..).trans (congrArg (fun p => (lazy (law (code w).L) p (fun _ => none) true).toReal)
        ((congrArg _ (run_mv h S x weak A)).trans (Functor.map_map ..)))
    simp only [e]
    rw [chance_run']
    exact lazy_union _ _ _ (fun r : Prop × State ρ W σ => r.1 ∧ Within k True r.2.base) _
      (fun h r => r.1 ∧ Within k False (mvState h r.2.base)) fun r c => (within_mv c.2).imp fun j b => ⟨b.1, c.1, b.2⟩,
  fun h => ⟨wired_mv h w, fun _ ok => ok, fun v b => moved_named h A ▸ named_bounds _ _ _ (left_mv' h) A v b,
    fun N n => moved_named h A ▸ named_sends _ _ _ (left_mv' h) A N n⟩⟩
theorem bound_of (H : Shake.Bound) : Each fun o A v => Pos v ∧ v.Bounds o A :=
  fun ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak v N A f oy xo u b n => by
    obtain ⟨l, m⟩ := union ρ (marked W₀ lab σ) σ w S A
    refine (l x k weak).trans (sum_le_sum fun h hh => ?_)
    exact H ρ hρ (Model.counting W₀ h) VK σ lab (wire h w) (carried h S) c ((m h).1 hw) ⟨(m h).2.1 c ok.toOk, ok.shows⟩ C' ld y x k weak v N _
      ⟨(mem_sdiff.1 hh).2, f.sub, f.lead, f.small, f.sound⟩ oy xo u ⟨b.1, (m h).2.2.1 v b.2⟩ ((m h).2.2.2 N n)
theorem each_mono {P P' : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop}
    (h : ∀ (I Q α : Type) (R : Q → Type) o (A : I → Prog Q R α) v, P' o A v → P o A v) (H : Each P) : Each P' :=
  fun ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak v N A f oy xo u p =>
    H ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak v N A f oy xo u (h _ _ _ _ _ _ _ p)
theorem fewest_of (H : Shake.Bound) : Fewest := ⟨bound_of H,
  each_mono (by rintro I Q α R o A _ ⟨q, rfl, c⟩; exact ⟨pos_counted q, (tools.meets _ _ _ _ _).1 A q c⟩) (bound_of H),
  each_mono (by rintro I Q α R o _ _ ⟨F, q, d, h, rfl, rfl, c⟩; exact ⟨pos_quantum q d h, (tools.meets _ _ _ _ _).2 F q d h c⟩) (bound_of H)⟩
theorem printed_le' (x) (C : Whole.Coding (signer ρ W)) (S : Coded C.L W.identity.VK σ) (k : Model.Counts) (least weak) (d) (A : Player ρ W σ C.L) :
    printed x C S k least weak A ≤ (game x C S k least weak).chance (capped k d A) := by
  have e : (game x C S k least weak).chance (capped k d A) =
      (counting x C S k least weak).chance fun vk => (·, 0) <$> capped k d A vk := by
    unfold game counting
    rw [chance_on, chance_on]
    simp only [play, Moves.serve_map, bind_map_left, Nat.zero_le, decide_true, Bool.and_true, id_map']
  have fin (a : Output ρ W σ) (n : ℕ) (s : State ρ W σ × Tab (Ans C.L)) : (counting x C S k least weak).fin (a, n) s =
      avg (lazy (law C.L) (final C S k least weak a s.1) s.2) fun b => indB (b && decide (n ≤ k.qH)) := by
    simp only [Game.fin, counting, Game.on, raise_lower]
    rw [lazy_map, map_true]
  have pos : 0 ≤ (counting x C S k least weak).chance fun vk => (·, 0) <$> capped k d A vk := ENNReal.toReal_nonneg
  rw [e, ← ENNReal.ofReal_le_ofReal_iff pos, printed, valued, valued]
  refine avg_le_avg fun y _ => val_cut (p := Sum.isLeft) (N := k.qH) d ?_ ?_ (A y.1.1) 0 _ (Nat.zero_le _)
  · intro a n (s : State ρ W σ × Tab (Ans C.L)) e
    refine (fin a n s).trans (le_antisymm ((avg_le_avg fun b _ => ?_).trans (avg_const _ 0).le) bot_le)
    simp [indB, e.not_ge]
  · intro a n (s : State ρ W σ × Tab (Ans C.L))
    refine (fin a n s).le.trans ((avg_le_avg fun b _ => ?_).trans (fin a 0 s).ge)
    cases b <;> cases decide (n ≤ k.qH) <;> simp [indB]
theorem claims_of (H : Shake.Bound) : Claims := ⟨union, fewest_of H,
  fun ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak N A d f oy xo u n => (printed_le' x _ S k True weak d A).trans
    ((fewest_of H).2.1 ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak _ N (capped k d A) f oy xo u
      ⟨k.qH, rfl, fun _ => cut_calls _ _ _ _⟩ fun i => cut_keeps _ _ _ (n i))⟩
end Rime.Shake.Least

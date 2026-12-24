import Graupel.Proof.TextLaw
import Graupel.Proof.Top.MirFrame
import Graupel.Proof.Top.MirLogic
open Common.Hop Graupel.Proof
/-! # Graupel: step B4 on one attempt, against the call below -/
noncomputable section
namespace Graupel.Mirror
open Classical Finset Function Common
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Pads seals handle position hashOf val_yields val_call)
open Graupel.Proof.Whole (setAt setAt_ne setAt_same)
open Graupel.Proof.Sign (Yields)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party}

/-- Uniform bytes give the sampler's law on each coefficient. -/
theorem noise_law {n : ℕ} [Fintype (Fin n → NoiseBytes)] (d : Noise) (d' : NoiseDraw) (nb : d' ≠ .blind)
    (e : ∀ v, d.value v = ∑ j : Fin 20, ((NoiseDraw.weights d').getD j 0 : ℤ) * tableScan (v j)) :
    (unif (Fin n → NoiseBytes)).map (fun u i => d.value (u i)) = each n fun _ => NoiseDraw.noise d' := by
  rw [← Text.chain_law d' nb, ← funext e]; exact Text.map_first d.value le_rfl
set_option maxRecDepth 8000 in
/-- The two strings of B4 give the law of its draw. -/
theorem nonce_law (n : ℕ) (a : Attempt) (i s x y) : Up.Draws.dist (n, a, .noise .nonce (5 * 256 + 6 * 256)) =
    (PrfInput.dist (.coins i s .wideNoise x)).bind fun u => (PrfInput.dist (.coins i s .narrowNoise y)).map fun v =>
      Fin.append (fun k => Noise.wide.value (u k)) fun k => Noise.narrow.value (v k) := by
  refine (Text.each_append _).trans ?_
  simp only [show ∀ i : Fin (5 * 256), SmudgeStep.nonce.draw (i.castAdd (6 * 256)) = .wide from fun i => if_pos i.2,
    show ∀ i : Fin (6 * 256), SmudgeStep.nonce.draw (i.natAdd (5 * 256)) = .narrow from
      fun i => if_neg (Nat.not_lt.2 (Nat.le_add_right ..))]
  rw [← noise_law .wide .wide nofun fun _ => rfl, ← noise_law .narrow .narrow nofun fun _ => rfl, PMF.bind_map]
  refine congrArg _ (funext fun u => ?_)
  rw [comp_apply, PMF.map_comp]; rfl
theorem noisy_eq (k : SmudgeStep) {n : ℕ} (x : Fin n → ZQ) (d : Fin n → ℤ) (i : Fin n) : (setup E T N C).noisy k x d i =
    roundGrid (NoiseDraw.bits (k.draw i)) (E.scaled (NoiseDraw.bits (k.draw i)) (Up.modulus k) (x i)) (d i) := rfl
theorem nonce_eq (x : Fin (5 * 256 + 6 * 256) → ZQ) (u : Fin (5 * 256) → NoiseBytes) (v : Fin (6 * 256) → NoiseBytes) :
    Up.halves ((setup E T N C).noisy .nonce x (Fin.append (fun k => Noise.wide.value (u k)) fun k => Noise.narrow.value (v k))) =
    (fun i => smudge E .wide q (x (i.castAdd _)) (u i), fun i => smudge E .narrow q (x (i.natAdd _)) (v i)) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · refine (noisy_eq ..).trans ?_
    rw [show SmudgeStep.nonce.draw (i.castAdd (6 * 256)) = .wide from if_pos i.2, Fin.append_left]; rfl
  · refine (noisy_eq ..).trans ?_
    rw [show SmudgeStep.nonce.draw (i.natAdd (5 * 256)) = .narrow from if_neg (Nat.not_lt.2 (Nat.le_add_right ..)),
      Fin.append_right]; rfl
/-- Attempt a of the run n has not been used below. -/
def Unspent (w : Under E T N C) (n : ℕ) (a : Attempt) : Prop := w.mem.tries n a = .new ∧ (∀ u, w.drawn (n, a, u) = none) ∧
  ∀ h ∈ handle (C := caps) (E := engine) (some (position a)) (n + a / 7), w.lots h = .new
/-- The changes from w to u lie within attempt a of the run n. -/
structure Moved (w u : Under E T N C) (n : ℕ) (a : Attempt) : Prop where
  (touch : Touch w u n) (run : u.mem.run n = w.mem.run n) (toward : u.mem.toward n = w.mem.toward n) (log : u.mem.log = w.mem.log)
  other : ∀ a', a' ≠ a → Same w u n a' ∧
    ∀ x ∈ handle (C := caps) (E := engine) (some (position a')) (n + a' / 7), u.lots x = w.lots x
namespace Ground
variable {G : Ground F T N C} {w : Under E T N C} {l : Seen E} {i : Party} {t : Task} {n : ℕ} {a : Attempt} {rid : Digest}
set_option maxRecDepth 8000 in
theorem sim_commit {b st B} (hi : i ∉ C) (start : G.Started l w i t n) (run : w.mem.run n = .fixed i B) (bat : G.Batched l t rid B)
    (has : t.Has a) (block : B.blocks (.ofNat 8 (a / 7)) = some b) (room : n + t.extra < 2 ^ 64) (new : Unspent w n a) :
    G.Sim (G.secrets i) (commitW (G.secrets i) t.signers st rid a b) (wide (.b4 n a)) l w fun c l' c' u =>
      l' = l ∧ c' = some c.2 ∧ c.1.block = b ∧ G.Waits u i t n a c.1 c.2.1 ∧ Moved w u n a ∧ u.inputs = .w B a :: w.inputs :=
  fun X Y d e => by
  have le := has_le has
  obtain ⟨hd, hh⟩ := handle_some (some (position a)) (r := n + a / 7) (by omega)
  have task := bat.task
  have asked : a ∈ B.asked := by obtain ⟨⟨L, coin, rfl⟩, -⟩ := bat; exact mem_filter.2 ⟨mem_univ _, has⟩
  obtain rfl := bat.2.1
  refine le_of_le_of_eq ?_ ((val_wide ..).trans (Low.val_b4 (G := G.low) (a := G.attempt i t n a b) run new.1 asked block
    (by rw [start.1]; rfl) hh (new.2.2 _ hh) (new.2.1 _) _)).symm
  rw [nonce_law n a i st ⟨B.rid (links F T N C), a, 0⟩ ⟨B.rid (links F T N C), a, 0⟩, Hyb.avg_bind']
  refine (val_coins (p := G.secrets i) hi ..).trans_le (avg_le_avg fun u _ => ?_)
  rw [Hyb.avg_map]
  refine (val_coins (p := G.secrets i) hi ..).trans_le (avg_le_avg fun u' _ => ?_)
  refine (gives_pad hi start.2.1 .w _ (.w B a) task rfl _ _ _).trans_le ?_
  refine (val_coins (p := G.secrets i) hi ..).trans_le (avg_le_avg fun seed _ => ?_)
  refine (gives_oracle _ _ _ _).trans_le ?_
  have y : G.low.dither (G.attempt i t n a b) (G.task t) (Fin.append (fun k => Noise.wide.value (u k)) fun k => Noise.narrow.value (u' k)) =
      _ := nonce_eq _ u u'
  refine (val_pure ..).trans_le (e _ _ _ _ ⟨rfl, ?_, rfl, ⟨by simp only [Wide.Memory.put, update_self]; rfl,
    ⟨⟨_, setAt_same .., by rw [y]; rfl⟩, fun c ne _ => ?_⟩, has, hd, hh, setAt_same ..⟩,
    ⟨⟨rfl, rfl, fun k ne => ⟨rfl, rfl, by simp only [Wide.Memory.put, update_of_ne ne], fun _ _ => setAt_ne _ (by simp [ne]) _⟩, rfl,
      fun U hU k far => setAt_ne _ ?_ _⟩, rfl, rfl, rfl, fun a' ne => ⟨⟨by simp only [Wide.Memory.put, update_self, update_of_ne ne],
      fun _ => setAt_ne _ (by simp [ne]) _⟩, fun x m => setAt_ne _ (handle_ne m hh ne) _⟩⟩, rfl⟩)
  · rw [task, y, add_assoc]; rfl
  · exact (setAt_ne _ (by simpa using ne _) _).trans (new.2.1 c)
  · rintro rfl
    rw [run] at hU; obtain rfl : B.task = U := Option.some.inj hU
    have : (B.task.nb : ℕ) = t.extra := by rw [task]; rfl
    have := (handle_snd hh).2; omega
end Ground
end Graupel.Mirror

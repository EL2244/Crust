import Moulin.IdealSigner.Statement.ReleasedSteps
import Moulin.IdealSigner.Proof.Released.Top
import Moulin.IdealSigner.Proof.Released.Cheap
import Moulin.IdealSigner.Proof.Shake
/-! # The sampler of the wide masks and SHAKE128 under ExpandA, for late approval -/
noncomputable section
namespace Moulin.IdealSigner.Released
open Common Classical Function
open Shared.Gauss.Core (support_fixed)
open Common.Hop (leaves_bind fixed_map fixed_bind fixed_pure chance_nonneg raise_lower spends_of)
open Common.ExpandA (Apart Slots)
open scoped ENNReal
set_option exponentiation.threshold 400

theorem smooth_le (C new) (A : Adversary) :
    (gameSampled C new).chance A ≤ maskFactor ^ (1301 * (C.resharings + 1)) * (game C new).chance A := by
  have c1 : 1 ≤ ENNReal.ofReal maskFactor := ENNReal.one_le_ofReal.2 one_le_maskFactor
  refine Hop.dom _ one_le_maskFactor _ (fun σ : Pair × State × Book => drawn σ.2.1) (Tidy C ·.2.1) (fun _ => False)
    (fun g => support_fixed g fun _ => ⟨List.nodup_nil, Nat.zero_le _⟩) (fun g x σ h r hr => ?_) (fun g a σ _ => (if_neg id).mpr le_rfl)
    (fun g x ⟨s, σ, B⟩ n F h _ hF => ?_) A
  · have := support_fixed g (leaves_bind (P' := fun y : _ × Pair × State × Book => Tidy C y.2.2.1 ∧ drawn σ.2.1 ≤ drawn y.2.2.1)
      (f := fun y : x.Reply × State => pure (y.1, σ.1, y.2, σ.2.2.note y.2.log.head? x y.1)) (tidy C σ.1 x σ.2.1 h) fun _ h => ⟨h.1, h.2⟩) r hr
    refine ⟨this.1, id, fun _ => ⟨this.2, ?_⟩⟩
    have := this.1.2
    have := List.countP_le_length (p := fun b : ℕ × Run => b.2.done) (l := r.2.2.1.runs)
    unfold drawn; omega
  have gain {k : ℕ} (f : (Fin k → ℤ) → x.Reply × Pair × State × Book) (e : ∀ v, drawn (f v).2.2.1 = drawn σ + k) :
      avg (sampled k) (fun v => F (f v)) ≤ .ofReal maskFactor ^ n * avg (wide k) fun v => F (f v) := by
    by_cases z : ∀ v, F (f v) = 0
    · simp only [z, Shared.Gauss.Core.avg_const]; exact zero_le
    push Not at z
    obtain ⟨v, hv⟩ := z
    obtain rfl : k = n := by have := (hF _ hv).2; have := e v; dsimp only at *; omega
    exact wide_le ..
  rcases x with z | ⟨m, sid⟩ | m | m | _ | _ | _ | _ | _ <;> try exact le_mul_of_one_le_left' (one_le_pow₀ c1)
  · simp only [answer, answerSampled]
    split_ifs
    · simp only [fixed_map, fixed_bind, fixed_sample, fixed_pure, Shared.Gauss.Core.avg_map, Shared.Gauss.Core.avg_bind', avg_pure]
      exact gain _ fun v => by simp only [drawn, List.length_append, List.countP_append]; simp; omega
    · exact le_mul_of_one_le_left' (one_le_pow₀ c1)
  · simp only [answer, answerSampled]
    rcases e : σ.runs.lookup m with _ | ⟨sid, _ | sd, _ | _⟩ <;> try exact le_mul_of_one_le_left' (one_le_pow₀ c1)
    change avg (fixed g (sample (sampled 21) >>= fun v => pure (_, _))) F ≤ _ * avg (fixed g (sample (wide 21) >>= fun v => pure (_, _))) F
    simp only [fixed_bind, fixed_sample, fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure]
    refine gain _ fun v => ?_
    have := count_set h.1 e ⟨sid, some sd, true⟩
    simp only [drawn, (tidy_set C h ..).2, Bool.toNat_false, Bool.toNat_true] at this ⊢; omega
theorem masks : Masks := fun C new A =>
  (smooth_le C new A).trans (mul_le_mul_of_nonneg_right (maskFactor_le _) (chance_nonneg ..))

namespace Shake
open IdealSigner.Shake (Plain typed toMat sorted)
theorem slots (C new) : Slots (game C new) Call.isOracle Plain typed (.oracle <| .expandA ·) (fun _ A => A) sorted 1 := by
  have old := IdealSigner.Shake.slots C new
  refine ⟨old.1, ⟨(0, .empty, .empty)⟩, old.3, old.4, fun rho s => ⟨id, rfl, fun _ => rfl⟩, fun c s k e => ?_,
    fun _ _ => trivial, fun c s e => (raise_lower _).symm ▸ IdealSigner.Shake.left
      (Shared.Gauss.Core.calls_map _ (IdealSigner.Shake.answer_a C _ c e _)),
    fun a s => (raise_lower _).symm ▸ IdealSigner.Shake.left (IdealSigner.Shake.wins_a ..)⟩
  rcases c with (y | rho | ⟨s, w⟩) | _ | _ | _ | _ | _ | _ | _ | _ <;> try cases e
  exacts [⟨.hash y, id, rfl⟩, (k rho rfl).elim, ⟨.weights s w, id, rfl⟩]
theorem slots_sampled (C new) : Slots (gameSampled C new) Call.isOracle Plain typed (.oracle <| .expandA ·) (fun _ A => A) sorted 1 := by
  have old := IdealSigner.Shake.slots C new
  refine ⟨old.1, ⟨(0, .empty, .empty)⟩, old.3, old.4, fun rho s => ⟨id, rfl, fun _ => rfl⟩, fun c s k e => ?_,
    fun _ _ => trivial, fun c s e => (raise_lower _).symm ▸ IdealSigner.Shake.left
      (Shared.Gauss.Core.calls_map _ (IdealSigner.Shake.sampled_a C _ c e _)),
    fun a s => (raise_lower _).symm ▸ IdealSigner.Shake.left (IdealSigner.Shake.wins_a ..)⟩
  rcases c with (y | rho | ⟨s, w⟩) | _ | _ | _ | _ | _ | _ | _ | _ <;> try cases e
  exacts [⟨.hash y, id, rfl⟩, (k rho rfl).elim, ⟨.weights s w, id, rfl⟩]
theorem reads (C) {β : Type} (last : Output → Instance → State × Table → Code β) :
    (reduction C last).Reads Call.isOracle (fun _ => true) (fun u => (u.1, u.2.1.2)) reading (max · 1) := by
  refine ⟨?host, ?weigh⟩
  case host =>
    rintro u ((y | r | ⟨s, d⟩) | _ | _ | _ | _ | _ | _ | _ | _) hx <;> (try cases hx) <;> obtain ⟨⟨i, sd⟩, ⟨σ, T⟩, D⟩ := (u : Kept)
    · simp only [reduction, simulate, IdealSigner.simulate, reading, Functor.map_map]; rfl
    · simp only [reduction, simulate, IdealSigner.simulate, reading]; split_ifs <;> rfl
    · rfl
  case weigh => exact (IdealSigner.reduction_reads C last).2
theorem reduction_steps (C) {β : Type} (last : Output → Instance → State × Table → Code β) (h : ∀ c o i u, Law.Calls c (last o i u) 64) :
    (reduction C last).Steps Call.isOracle (Sum.elim (fun _ => true) fun _ => true) (fun u => Sound C u.1.1 u.2.1) 64 :=
  ⟨fun i => spends_of (fun _ _ => trivial) fun _ => sound_empty .., fun x u _ hu => spends_of
      (Shared.Gauss.Core.calls_map _ (Law.calls_mono (Second.calls_simulate C _ _ _ x _) (by omega)))
      (leaves_bind (Second.sound C _ _ x _ hu) fun _ h => h), fun o u _ => h _ _ _ _⟩
theorem light (C) {β : Type} [Nonempty β] (last : Output → Instance → State × Table → Code β)
    (h : ∀ c o i u, Law.Calls c (last o i u) 64) : Light C last := by
  have r := reads C last
  have n : toMat.Reads IdealSigner.Shake.mark Call.isOracle _ _ _ := ExpandA.narrow_reads fun _ => rfl
  obtain ⟨a, b⟩ := (Hop.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n).2.1 _ _ _ _ _ _ _ _ _ _ r
  have s := Hop.stepsCompose _ _ _ _ _ _ _ _ _ _ _ _ toMat _ IdealSigner.Shake.mark Call.isOracle _ _ _ _ 0 1 64
    (Hop.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1 (ExpandA.narrow_steps _ _ fun x e => by show (Call.isOracle x).toNat ≤ 0; simp [e])
    (ExpandA.narrow_steps _ _ fun _ _ => Bool.toNat_le _) (reduction_steps C last h)
  have e : (fun A => (reduction C last).run (toMat.run A)) = (toMat.comp (reduction C last)).run :=
    funext fun A => (Hop.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ A).symm
  unfold Light; rw [e]
  refine Hop.reduces _ _ _ _ _ _ _ _ _ (toMat.comp (reduction C last)) _ _ _ _ _ _ (fun k => max k 1 + 1) _ 128 4
    ⟨a, fun d => b ((), d)⟩ s (fun _ u => u.2.fits C) ⟨?_, ?_⟩ (ExpandA.small_ask small_calls) (Hop.small_const Out) (.inl le_rfl)
  · rintro (p | z); exacts [ExpandA.narrow_flat p, law_flat z]
  · rintro (p | _ | _ | _)
    exacts [.head _, .tail _ (.head _), .tail _ (.tail _ (.head _)), .tail _ (.tail _ (.tail _ (.head _)))]
theorem cheap : Cheap := fun C => let ⟨a, b, _, d⟩ := lasts_short
  ⟨light C _ a, light C _ b, light C _ fun c o i u => Law.calls_mono (calls_unwritten c o i u) (by omega), light C _ d⟩
theorem few_calls {n M a k : ℕ} (ha : a ≤ 2 ^ 60) (q : n + M ≤ 2 ^ 256) (hk : k ≤ 34 * a + 6 + 34 * (M + 2)) : 2 * n + k ≤ 2 ^ 300 :=
  (add_le_add (Nat.mul_le_mul_left 2 (le_self_add.trans q)) (hk.trans (add_le_add (add_le_add (Nat.mul_le_mul_left 34 ha) le_rfl)
    (Nat.mul_le_mul_left 34 (add_le_add (le_add_self.trans q) le_rfl))))).trans (by norm_num)
variable (W : Wraps) (E : Ends) (D : Digests)
include W E D
theorem secure {C α} (r : Range C α) (A) (v : Gains) (M : ℕ) (b : v.Bounds IdealSigner.Shake.mark A) (n : Sends IdealSigner.Shake.mark A M)
    (small : ∀ k ≤ 34 * C.attempts + 6 + 34 * (M + 2), Proof.Rows.Small (v.under (· + 1) 0) k C.attempts)
    (pos : 0 ≤ v.search 2 (64 * (M + 2)) (1 / 2 ^ 512)) : Secure C A α v M := by
  obtain ⟨y, z⟩ := ExpandA.passes _ _ _ _ Call.isOracle Plain (.oracle <| .expandA ·) (fun _ A => A) A v M (fun _ => rfl) b n
  have both {x : ℝ} (e : (game C .mu).chance (toMat.run A) ≤ x)
      (s : (game C .message).chance (toMat.run A) ≤ (game C .mu).chance (toMat.run A) + v.collide 2 (64 * (M + 2)) (1 / 2 ^ 512)) :
      Under C A v M x := by
    have a := ExpandA.lifts _ _ _ _ _ _ _ _ _ _ _ _ A v M (slots C .mu) b n _ e
    have c := ExpandA.lifts _ _ _ _ _ _ _ _ _ _ _ _ A v M (slots_sampled C .message) b n _
      ((masks C .message _).trans (mul_le_mul_of_nonneg_left (s.trans (add_le_add e le_rfl)) (Real.exp_pos _).le))
    have d := ExpandA.lifts _ _ _ _ _ _ _ _ _ _ _ _ A v M (slots_sampled C .mu) b n _
      ((masks C .mu _).trans (mul_le_mul_of_nonneg_left e (Real.exp_pos _).le))
    rw [one_mul] at a c d
    exact ⟨a, d, c⟩
  obtain ⟨p, q, s⟩ := Released.secure W E D r _ _ M y z small pos
  exact ⟨both p s, both q s⟩
theorem classical_of : Classical := fun C _ A n M r hn hs q => by
  refine secure W E D r A _ M ((Hop.meets _ _ _ _ _).1 A n hn) hs (fun k hk => ?_) (by unfold Gains.counted; positivity)
  have := Proof.Rows.small_counted (q := 2 * n) (few_calls r.1 q hk) r.1
  simpa only [Proof.Rows.Small, Gains.under, Gains.counted, Nat.cast_one, one_mul, mul_zero, add_zero, Nat.cast_mul,
    one_add_one_eq_two] using this
theorem quantum_of : Quantum := fun C _ A n d h M r hn hs q => by
  refine secure W E D r _ _ M ((Hop.meets _ _ _ _ _).2 A n d h hn) hs (fun k hk => ?_) (sq_nonneg _)
  have := Proof.Rows.small_quantum (q := 2 * n) (d := d) (h := 2 * h) (n := k)
    (by rw [add_comm _ (2 * h), ← add_assoc, ← mul_add]; exact few_calls r.1 q hk) r.1
  simpa only [Proof.Rows.Small, Gains.under, Gains.quantum, Nat.cast_one, one_mul, mul_zero, add_zero, Nat.cast_mul,
    one_add_one_eq_two] using this
end Shake
end Moulin.IdealSigner.Released

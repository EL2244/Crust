import Moulin.IdealSigner.Proof.Released.WrapMoves
/-! # The late win as a win of the first game -/
noncomputable section
namespace Moulin.IdealSigner.Released.Wrap
open Common Classical Function
open Common.Hop (val chance_on avg_le_avg fixed_map calls_add calls_one calls_via spends_of leaves_true)
open Shared.Gauss.Four (ends_map)
open scoped ENNReal
variable (C : Caps) (A : Adversary)

instance (z : Oracle) : Countable z.Answer := by cases z <;> infer_instance
theorem enters : (game C .mu).chance A ≤ (IdealSigner.game C .mu).chance (wrap A) := by
  rw [game, IdealSigner.game, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Proof.OneKey.lazy_le_cover Oracle.law fun g => ?_)
  change fixed g _ true ≤ fixed g _ true
  have e (x) : fixed g (call (Oracle.hash x) : Prog Oracle Oracle.Answer Out) = .pure (g (.hash x)) := rfl
  simp only [Proof.OneKey.fixed_play, fixed_map, Shared.Games.Lifted.fixed_sample', Shared.Gauss.Core.avg_map]
  refine avg_le_avg fun s hs => ?_
  have F : Fits (fun x σ => fixed g (answer C s x σ)) id (fun _ x => g (.hash x)) (fun _ r => g (.expandA r))
      (fun σ => ∀ k ∈ σ.key, ValidKey k.1.A k.2 s) := ⟨fun _ _ => rfl, fun _ _ => rfl, fun x σ => answer_moves C g (Stock.key_short hs) x σ⟩
  refine le_trans (le_of_eq ?_) ((le_wrap F (fin := fun o σ => fixed g (wins (call <| Oracle.hash ·) .mu o σ) true)
    (fin' := fun o u => fixed g (wins (call <| Oracle.hash ·) .mu o { u.1 with log := u.2.released }) true)
    (fun o σ B b i hb => ?_) A .empty nofun rfl).trans (le_of_eq ?_))
  · exact val_abs (fun u : State × Book => (s, u)) (fun x u => by rw [withBook, PMF.map_comp]; rfl) (fun _ _ => rfl) _ _
  · rw [fixed_wins e, fixed_wins e]
    refine pure_le fun w => ?_
    obtain ⟨k, hk, -⟩ := id w
    refine (pure_true (decide_eq_true ⟨k, hk, .inr ⟨_, ?_, Classical.epsilon_spec ⟨s, i k hk⟩⟩⟩)).le
    simp only [guess, id, hb.2 w, if_true, held, show σ.key = some k from hk, Option.map_some, Option.toList_some,
      List.mem_singleton]
  · exact Eq.symm (val_abs (fun σ : State => (s, σ)) (fun x u => rfl) (fun _ _ => rfl) _ _)
theorem leaves : (sim C real verdict).chance (wrap A) ≤ (booked C).chance A := by
  rw [sim, booked, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Proof.OneKey.lazy_le_cover simLaw fun g => ?_)
  change fixed g _ true ≤ fixed g _ true
  simp only [Proof.OneKey.fixed_play, bookStart, fixed_map, Shared.Gauss.Core.avg_map]
  refine avg_le_avg fun y hy => ?_
  have F : Fits (fun x u => fixed g (simHost C x u)) (·.2.1) (fun u => seenH g u.2.2) (fun u => matrixAt g u.1.1)
      (fun u => u.1.2.rho = u.1.1.1.1 ∧ ∀ z ∈ seed0 u.2.1, z = u.1.2) := by
    refine ⟨fun x u => ?_, fun r u => ?_, fun x u i => ends_map (simulate_moves C g u.1.1 i.1 x u.2.1 u.2.2 i.2) fun _ h => ⟨⟨i.1, h.1⟩, h.2⟩⟩
    · simp only [simHost, IdealSigner.simulate, fixed_map, read_at, PMF.pure_map]
    · simp only [simHost, IdealSigner.simulate, matrixAt]; split_ifs <;> rfl
  simp only [simStart, Hop.fixed_bind, Shared.Games.Lifted.fixed_sample', Hop.fixed_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hy
  obtain ⟨a, -, t, -, sd, hs, rfl⟩ := hy
  refine (wrap_le F (fin := fun o u => fixed g (verdict o u) true) (fin' := fun o u => fixed g (bookLast o u) true)
    (fun o u B b i hb => ?_) A _ ⟨seed_fits _ _ hs, fun _ h => by cases h⟩ rfl).trans (le_of_eq ?_)
  · rw [verdict, bookLast, fixed_wins (read_at g _), fixed_wins (read_at g _)]
    refine pure_le fun ⟨k, _, w⟩ => (pure_true (decide_eq_true (hb.1 ?_))).le
    rcases w with ⟨_, h, -⟩ | ⟨_, h, -⟩
    · cases h
    · cases b; exacts [(nomatch h), rfl]
  · exact congrArg (val · _ _ _) (funext fun x => funext fun u => (fixed_map ..).symm)

/-! ## Counts -/
def wrapper : Layer Unit Call.Reply Output Unit Call.Reply Output where
  σ := Notes
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := pure ((), (none, none), .empty)
  host x w := up (wrapHost x w)
  last o w := up (wrapLast o w)
theorem wrapper_run : wrapper.run A = wrap A := by
  funext i
  rw [← aside_up (wrap A i)]
  refine congrArg (aside _) ?_
  simp only [wrap, up, via_bind, via_serve]; rfl
theorem calls_up {β : Type} {c : Call → Bool} {p : Boxed β} {n : ℕ} (h : Law.Calls c p n) : Law.Calls (onBelow c) (up p) n :=
  Law.calls_mono (calls_via (k := 1) (c' := onBelow (Z := Empty) c) (r := fun x => (call (Sum.inl x) : Prog _ (Two Call.Reply Nothing) _)) h
    fun x => ⟨by simp, fun _ => trivial⟩) (one_mul n).le
theorem calls_wins (c) (new o σ) : Law.Calls c (wins call new o σ : Common.P Bool) 6 := by
  unfold wins; split
  · trivial
  refine calls_add (n := 6) (m := 0) ?_ fun _ => trivial
  cases o.forgery with
  | none => trivial
  | some f =>
    exact calls_add (n := 4) (m := 2) (calls_add (m := 0) (calls_add (n := 3) (m := 1) (Shared.Gauss.Core.calls_recompute calls_one ..)
      fun _ => calls_add (m := 0) (calls_one _) fun _ => trivial) fun _ => trivial) fun _ =>
      calls_add (m := 0) (Proof.Chain.calls_digest calls_one ..) fun _ => trivial
theorem calls_before (k x) : Law.Calls (fun _ => true) (before k x) 2 := by
  cases x <;> try trivial
  cases k; exacts [trivial, Law.calls_map.2 (Proof.Chain.calls_digest calls_one ..)]
theorem calls_after (w x r) : Law.Calls (fun _ => true) (after w x r) 1 := by
  cases x <;> (try trivial) <;> cases r <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
theorem keeps (v : Gains) (M : ℕ) (hv : v.Bounds Call.isOracle A) (hs : Sends Call.isOracle A M) :
    (v.under id (8 * (M + 2))).Bounds Call.isOracle (wrap A) ∧ Sends Call.isOracle (wrap A) (M + 2) := by
  have pr : wrapper.Profile Call.isOracle Call.isOracle id := by
    rintro (z | _ | _ | _ | _ | _ | _ | _ | _) s h <;> cases h
    exact ⟨up (call (Call.oracle z)), rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  have p := Hop.passes _ _ _ _ _ _ _ _ wrapper _ _ id pr
  have own (c : Call → Bool) (k j w : ℕ) (a : ∀ z, (c (.oracle z)).toNat ≤ k) (b : ∀ x : Call, ¬ x.isOracle → (c x).toNat ≤ j)
      (l : k * 6 + j ≤ w) : wrapper.Own Call.isOracle (onBelow c) A (w * (M + 2)) := by
    refine (Hop.owns _ _ _ _ _ _ _ _ wrapper _ _ A M hs).1 (fun _ => True) w ⟨fun _ => trivial, fun x s o _ =>
      spends_of (calls_up (Law.calls_mono (calls_add (n := k * 2) (m := j + k * 1) (calls_via (calls_before ..) fun _ => ?_) fun _ =>
        calls_add (Hop.calls_call x (b x o)) fun _ => calls_add (m := 0) (calls_via (calls_after ..) fun _ => ?_) fun _ => trivial)
        (by omega))) (leaves_true _), fun o s _ => calls_up (Law.calls_map.2 (Law.calls_mono
          (calls_via (k := k) (calls_wins (fun _ => true) ..) fun _ => ?_) (by omega)))⟩
    all_goals exact Hop.calls_call _ (by simpa using a _)
  rw [← wrapper_run]
  exact ⟨p.1 ⟨((none, none), .empty)⟩ A v _ (own _ 1 0 8 (fun _ => le_rfl) (fun x h => by simp [Bool.eq_false_iff.2 h]) (by omega)) hv,
    by simpa using p.2.1 A _ (own _ 0 1 1 (fun _ => le_rfl) (fun x _ => Bool.toNat_le _) le_rfl)⟩
end Moulin.IdealSigner.Released.Wrap
namespace Moulin.IdealSigner.Released
theorem wraps : Wraps := ⟨Wrap.wrap, fun C A => ⟨Wrap.enters C A, Wrap.leaves C A, Wrap.keeps A⟩⟩
end Moulin.IdealSigner.Released

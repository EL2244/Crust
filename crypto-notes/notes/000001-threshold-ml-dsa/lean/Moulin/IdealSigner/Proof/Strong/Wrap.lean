import Moulin.IdealSigner.Proof.Strong.WrapHost
import Moulin.IdealSigner.Proof.Released.Ghost
/-! # The strong win as a win of the first game -/
noncomputable section
namespace Moulin.IdealSigner.Strong.Wrap
open Common Classical Function
open Common.Hop (val chance_on avg_le_avg fixed_map fixed_bind fixed_pure calls_add calls_one calls_via spends_of leaves_true val_le_rel)
open Shared.Gauss
open Shared.Gauss.Four (ends_map ends_pure ends_bind ends_any)
open Released (fixed_pick fixed_mu' attempt_set)
open Released.Wrap (Boxed seed0 Fits answer_moves simulate_moves matrixAt seed_fits val_abs calls_up calls_before calls_after)
open scoped ENNReal
attribute [local irreducible] ranked offsetBy firstPassing pick digest
variable (C : Caps) (A : Adversary)

theorem entry_opened {σ : State} {no j τ} (h : σ.attempt no j = some τ) (x E s a e y p m mu l m' r q) :
    entry { σ.setAttempt no j ⟨x, E, s, a, e, y, .opened p⟩ with log := (m, mu) :: l } (.commit no j m' r q) =
      p.map fun x => ⟨m, mu, x.ct⟩ := by
  have : State.attempt { σ.setAttempt no j ⟨x, E, s, a, e, y, .opened p⟩ with log := (m, mu) :: l } no j =
      some ⟨x, E, s, a, e, y, .opened p⟩ := (attempt_set ..).trans (by rw [h, Option.map_some, if_pos rfl])
  simp only [entry, List.head?_cons, this]; cases p <;> rfl
/-- In the signer's game the entry read from the hash is the entry of the attempt. -/
theorem entry_seen (g : (z : Oracle) → z.Answer) (s x σ) (B : Book) : Four.Ends g (answer C s x σ) fun y =>
    B.note (entry y.2 x) x y.1 = B.note (seen (fun x => g (.hash x)) y.2.key y.2.log.head? x y.1) x y.1 := by
  cases x
  case commit =>
    have e (x) : fixed g (call (Oracle.hash x) : Prog Oracle Oracle.Answer Out) = .pure (g (.hash x)) := rfl
    simp only [answer]
    split
    swap; · exact ends_pure rfl
    split_ifs
    swap; · exact ends_pure rfl
    rename_i hk ha _
    intro y hy
    simp only [fixed_bind, fixed_mu' e, fixed_pick e, PMF.pure_bind, fixed_pure, PMF.mem_support_pure_iff] at hy
    subst hy
    refine congrArg (B.note · _ _) ((entry_opened ha ..).trans ?_)
    exact (congrArg (seen _ · _ _ _) hk).symm ▸ rfl
  all_goals exact fun _ _ => rfl
theorem enters : (game C .mu).chance A ≤ (IdealSigner.game C .mu).chance (wrap A) := by
  rw [game, IdealSigner.game, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Proof.OneKey.lazy_le_cover Oracle.law fun g => ?_)
  change fixed g _ true ≤ fixed g _ true
  have e (x) : fixed g (call (Oracle.hash x) : Prog Oracle Oracle.Answer Out) = .pure (g (.hash x)) := rfl
  simp only [Proof.OneKey.fixed_play, fixed_map, Shared.Games.Lifted.fixed_sample', Shared.Gauss.Core.avg_map]
  refine avg_le_avg fun s hs => ?_
  have F : Fits (fun x σ => fixed g (answer C s x σ)) id (fun _ x => g (.hash x)) (fun _ r => g (.expandA r))
      (fun σ => ∀ k ∈ σ.key, ValidKey k.1.A k.2 s) := ⟨fun _ _ => rfl, fun _ _ => rfl, fun x σ => answer_moves C g (Stock.key_short hs) x σ⟩
  refine le_trans ?_ ((le_wrap F (fin := fun o σ => fixed g (IdealSigner.wins (call <| Oracle.hash ·) .mu o σ) true)
    (fin' := fun o u => fixed g (wins (call <| Oracle.hash ·) .mu o u.1.key u.2.released) true)
    (fun o σ B b i hb => ?_) A .empty nofun rfl).trans (le_of_eq ?_))
  · refine val_le_rel (fun (a : Pair × State × Book) u => a = (s, u)) ?_ ?_ _ _ _ rfl
    · rintro o _ u rfl; rfl
    · rintro x _ u G G' rfl le
      rw [withBook, Shared.Gauss.Core.avg_map, Shared.Gauss.Core.avg_map]
      exact avg_le_avg fun y hy => le _ _ _ (by rw [entry_seen C g s x u.1 u.2 y hy]; rfl)
  · rw [fixed_won e, fixed_wins e]
    refine pure_le fun w => ?_
    obtain ⟨k, hk, -⟩ := id w
    refine (pure_true (decide_eq_true ⟨k, hk, .inr ⟨_, ?_, Classical.epsilon_spec ⟨s, i k hk⟩⟩⟩)).le
    simp only [guess, Released.Wrap.guess, id, hb.2 w, if_true, Released.Wrap.held, show σ.key = some k from hk, Option.map_some, Option.toList_some,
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
  simp only [simStart, fixed_bind, Shared.Games.Lifted.fixed_sample', fixed_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hy
  obtain ⟨a, -, t, -, sd, hs, rfl⟩ := hy
  refine (wrap_le F (fin := fun o u => fixed g (verdict o u) true) (fin' := fun o u => fixed g (bookLast o u) true)
    (fun o u B b i hb => ?_) A _ ⟨seed_fits _ _ hs, fun _ h => by cases h⟩ rfl).trans (le_of_eq ?_)
  · rw [verdict, bookLast, fixed_wins (read_at g _), fixed_won (read_at g _)]
    refine pure_le fun ⟨k, _, w⟩ => (pure_true (decide_eq_true (hb.1 ?_))).le
    rcases w with ⟨_, h, -⟩ | ⟨_, h, -⟩
    · cases h
    · cases b; exacts [(nomatch h), rfl]
  · refine congrArg (val · _ _ _) (funext fun x => funext fun u => ?_)
    simp only [withBook, bookHost, fixed_bind, fixed_map, readEntry_eq, fixed_read (read_at g _), PMF.pure_map]; rfl

/-! ## Counts -/
def wrapper : Layer Unit Call.Reply (Output × Sig) Unit Call.Reply Output where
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
theorem calls_won {Q : Type} {R : Q → Type} {c} {h : Bytes → Prog Q R Out} (one : ∀ x, Law.Calls c (h x) 1) (new o k l) :
    Law.Calls c (wins h new o k l) 10 := by
  have acc (k m s) : Law.Calls c (accepts h 55 k m s) 4 := calls_add (m := 0) (calls_add (n := 3) (m := 1)
    (Shared.Gauss.Core.calls_recompute one ..) fun _ => calls_add (m := 0) (one _) fun _ => trivial) fun _ => trivial
  unfold wins
  cases k; · trivial
  refine calls_add (n := 10) (m := 0) ?_ fun _ => trivial
  cases o.1.forgery; · trivial
  exact calls_add (n := 4) (m := 6) (acc ..) fun _ => calls_add (n := 4) (m := 2) (acc ..) fun _ =>
    calls_add (m := 0) (Proof.Chain.calls_digest one ..) fun _ => trivial
theorem calls_read (k e) (x : Call) (r : x.Reply) : Law.Calls (fun _ => true) (readWith call k e x r : Common.P _) 32 := by
  cases x <;> try trivial
  cases r; · trivial
  cases k; · trivial
  refine Law.calls_map.2 ?_
  rw [pick_eq _ .c32]; exact Law.calls_map.2 (Proof.Chain.calls_steer calls_one ..)
theorem keeps (v : Gains) (M : ℕ) (hv : v.Bounds Call.isOracle A) (hs : Sends Call.isOracle A M) :
    (v.under id (40 * (M + 2))).Bounds Call.isOracle (wrap A) ∧ Sends Call.isOracle (wrap A) (M + 2) := by
  have pr : wrapper.Profile Call.isOracle Call.isOracle id := by
    rintro (z | _ | _ | _ | _ | _ | _ | _ | _) s h <;> cases h
    exact ⟨up (call (Call.oracle z)), rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  have p := Hop.passes _ _ _ _ _ _ _ _ wrapper _ _ id pr
  have own (c : Call → Bool) (k j w : ℕ) (a : ∀ z, (c (.oracle z)).toNat ≤ k) (b : ∀ x : Call, ¬ x.isOracle → (c x).toNat ≤ j)
      (l : k * 35 + j ≤ w) : wrapper.Own Call.isOracle (onBelow c) A (w * (M + 2)) := by
    refine (Hop.owns _ _ _ _ _ _ _ _ wrapper _ _ A M hs).1 (fun _ => True) w ⟨fun _ => trivial, fun x s o _ =>
      spends_of (calls_up (Law.calls_mono (calls_add (n := k * 2) (m := j + (k * 1 + k * 32)) (calls_via (calls_before ..) fun _ => ?_) fun _ =>
        calls_add (Hop.calls_call x (b x o)) fun _ => calls_add (calls_via (calls_after ..) fun _ => ?_) fun _ =>
          calls_add (m := 0) (calls_via (calls_read ..) fun _ => ?_) fun _ => trivial)
        (by omega))) (leaves_true _), fun o s _ => calls_up (Law.calls_map.2 (Law.calls_mono
          (calls_via (k := k) (calls_won (c := fun _ => true) calls_one ..) fun _ => ?_) (by omega)))⟩
    all_goals exact Hop.calls_call _ (by simpa using a _)
  rw [← wrapper_run]
  exact ⟨p.1 ⟨((none, none), .empty)⟩ A v _ (own _ 1 0 40 (fun _ => le_rfl) (fun x h => by simp [Bool.eq_false_iff.2 h]) (by omega)) hv,
    by simpa using p.2.1 A _ (own _ 0 1 1 (fun _ => le_rfl) (fun x _ => Bool.toNat_le _) le_rfl)⟩
end Moulin.IdealSigner.Strong.Wrap
namespace Moulin.IdealSigner.Strong
theorem wraps : Wraps := ⟨Wrap.wrap, fun C A => ⟨Wrap.enters C A, Wrap.leaves C A, Wrap.keeps A⟩⟩
end Moulin.IdealSigner.Strong

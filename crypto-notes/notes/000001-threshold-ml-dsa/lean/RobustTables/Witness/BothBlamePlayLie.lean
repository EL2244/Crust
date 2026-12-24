import RobustTables.Witness.BothBlamePlayRun

/-! # Blame with the run on messages: a false reveal is played, and the premises of the played orders are met -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint Joined
open RobustTables.Both (Fns Hid)
open RobustTables.Sworn (Keys)
open RobustTools (Committing)
open Adaptive.Records (Scheme)
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {t : J.Streams C} {ε : ℝ} {n : Name} {K : Finset Name}
namespace Clerk
open RobustTables.Witness.Run (message entered blankKnown blankOffer own_put own_seat)

variable (C) in
/-- Cheaters that send zeros in a run, commit to the digest `h` and reveal zeros. On all other words they act as the silent ones. -/
@[reducible] def liar (h : J.R.Dg) : J.Cheats C := ⟨Unit, (), fun
  | .say .., _ => pure (fun _ => some default, ()) | .commit .., _ => pure (fun _ => some h, ()) | .reveal .., _ => pure (fun _ => some default, ())
  | x, s => (mute J C).act x s⟩
variable {μ : J.R.Masks} {G : J.R.Ground} {h : J.R.Dg} {N : J.Net (liar C h).σ}
/-- The digest is not the hash of the zero entry under the zero salt. -/
def Unopened (w : Hid J C) (g : Fns J C) (h : J.R.Dg) : Prop :=
  ∀ κ j, (fixedOf w g).hash (.commit κ j (default : J.R.Shown C).1 (default : J.R.Shown C).2) ≠ h
/-- The reveal names the corrupt preparers. -/
theorem named_at (some' : (X.crew n ∩ C).Nonempty) (off : Unopened w g h) {u : J.R.Sight} {σ : p.Party → Salt} {said} {d : p.Party → J.R.Dg}
    (hd : ∀ j ∈ X.crew n \ C, d j = (fixedOf w g).hash (.commit u.last j (entered C U G n w.2 u j) (σ j))) (hc : ∀ j ∈ X.crew n ∩ C, d j = h) :
    Goes U w Q key g t (fun v => Before key n μ G K v ∧ ∀ j ∈ X.crew n \ C,
        Run.own n v j = (some (u, .committed), update (fun _ => none) u.last (some (seatOf U w G n u j (σ j) none False)), .ready))
      (reveals (liar C h) n u said d N) fun r v => r = (.inl { named := X.crew n ∩ C }, N) ∧ ¬ v.1.2.2 := by
  refine Goes.bind (Goes.ask fun _ _ => nofun) fun ρ => Goes.bind ((Goes.gather (Run.own n) (I := Before key n μ G K) (N := N) (c := fun _ => some default)
    (A := fun j o => o = (some (u, .committed), update (fun _ => none) u.last (some (seatOf U w G n u j (σ j) none False)), .ready))
    (B := fun j x _ => x = some (entered C U G n w.2 u j, σ j)) (fun _ => rfl) ?_).mono (fun v e => e.2) fun _ _ => id) ?_
  · rintro j - ⟨⟨s, T, br⟩, τ⟩ ⟨k, z⟩ o
    refine Goes.map (Goes.step ?_)
    rintro _ rfl
    have seat := congrArg (·.2.1 u.last) o
    simp only [update_self] at seat
    refine Run.on_root (k.stands (congrArg (·.2.2) o)) (congrArg (·.1) o) seat ⟨rfl, id⟩ ?_
    exact ⟨⟨⟨k.known, k.offers, k.ground, k.string, k.true⟩, z.first, z.done, z.broken⟩, rfl, fun l hl => own_seat hl⟩
  rintro ⟨a, M⟩
  refine Goes.fact fun v ⟨m, k, got, lied⟩ => ?_
  obtain rfl : M = N := m
  have split {j} (hj : j ∈ X.crew n) : j ∈ X.crew n ∩ C ∨ j ∈ X.crew n \ C := by by_cases c : j ∈ C <;> simp [hj, c]
  dsimp only
  rw [if_neg fun ⟨j, hj, c⟩ => (split hj).elim (fun x => Option.some_ne_none _ ((lied j x).symm.trans c)) fun x => Option.some_ne_none _ ((got j x).symm.trans c)]
  refine Goes.bind ((Goes.each (fun _ _ => ()) (I := (· = v)) (A := fun _ _ => True) (e := id) injective_id
    (B := fun l x _ => x = (fixedOf w g).hash (.commit u.last l ((a l).getD default).1 ((a l).getD default).2))
    (fun l v' i _ => (Goes.ask (z := .inr (.commit u.last l ((a l).getD default).1 ((a l).getD default).2)) fun _ _ _ _ c => nomatch c).mono (fun _ => id)
      fun _ _ c => ⟨c.2.trans i, c.1, fun _ _ => rfl⟩) v).mono (fun _ c => ⟨c, c, fun _ => trivial⟩) fun _ _ => id) fun x => Goes.pure fun v' c => ⟨?_, by rw [c.1]; simpa using k.2.broken⟩
  have e : {l ∈ X.crew n | x l ≠ d l} = X.crew n ∩ C := by
    ext l
    refine ⟨fun i => (split (mem_filter.1 i).1).elim id fun y => ((mem_filter.1 i).2 ((c.2.1 l).trans ?_)).elim, fun i => mem_filter.2 ⟨(mem_inter.1 i).1, fun y => ?_⟩⟩
    · rw [id, show a l = _ from got l y, hd l y]; rfl
    · refine off u.last l (Eq.trans ?_ (y.trans (hc l i)))
      rw [c.2.1 l, id, show a l = _ from lied l i]; rfl
  obtain ⟨j, hj⟩ := some'
  rw [if_pos ⟨j, mem_filter.1 (e ▸ hj)⟩, e]
theorem lie_goes (some' : (X.crew n ∩ C).Nonempty) (off : Unopened w g h) (flat : J.R.blocks n = none) (sub : K ⊆ (X.attempts n).toFinset) :
    Goes U w Q key g t (Run.Prepared key n μ) (Joint.run (liar C h) n K N) fun r v =>
      (∃ j ∈ X.crew n ∩ C, r.1 = some (j, true)) ∧ r.2.off = N.off ∪ X.crew n ∩ C ∧ (r.2.stalled ↔ N.stalled) ∧ ¬ v.1.2.2 := by
  have split {j} (hj : j ∈ X.crew n) : j ∈ X.crew n ∩ C ∨ j ∈ X.crew n \ C := by by_cases c : j ∈ C <;> simp [hj, c]
  refine Goes.fact fun v₀ e₀ => Goes.bind (c := pure _) (Goes.pure (post := fun r v => r = ((blankOffer J.R, []), N) ∧ v = v₀) fun _ e => ⟨rfl, e⟩) ?_
  rintro _
  refine Goes.fact ?_
  rintro _ ⟨rfl, rfl⟩
  refine Goes.bind (offered fun v e => by rw [e, e₀.track]; simp) fun _ => Goes.bind
    (mid := fun r v => r = (.inl { named := X.crew n ∩ C }, { N with begun := insert n N.begun }) ∧ ¬ v.1.2.2) ?_ ?_
  swap
  · rintro _
    refine Goes.fact ?_
    rintro v ⟨rfl, br⟩
    exact Goes.pure fun _ e => ⟨⟨_, min'_mem _ some', by simp only [ending, dif_pos some']⟩, by simp [ending, Event.all], Iff.rfl, e ▸ br⟩
  have start := before_of (K := K) e₀
  generalize Run.groundOf key _ (blankKnown J.R) (blankOffer J.R, μ) = G at start
  generalize ({ N with begun := insert n N.begun } : J.Net (liar C h).σ) = M
  refine Goes.bind ((started (c := fun _ => some default) fun _ => rfl).mono (fun v e => e ▸ start) fun _ _ => id) ?_
  rintro ⟨a, M'⟩
  refine Goes.fact fun v ⟨m, k, got, lied⟩ => ?_
  obtain rfl : M' = M := m
  dsimp only
  rw [if_neg fun ⟨j, hj, c⟩ => (split hj).elim (fun x => Option.some_ne_none _ ((lied j x).symm.trans c)) fun x => Option.some_ne_none _ ((got j x).1.symm.trans c)]
  refine Goes.bind (Goes.ask fun _ e _ _ c => by cases c; rw [e, k.1.offers]; nofun) fun d => Goes.fact fun v' ⟨hd, e⟩ => ?_
  have o : (fixedOf w g).opening n [] = ⟨d, d, []⟩ := by rw [hd]; rfl
  rw [o] at got
  rw [show Course.Sight.rounds J.R n - 1 = 0 by simp [Course.Sight.rounds, flat], talks]
  refine Goes.bind (Goes.ask fun _ _ _ _ c => nomatch c) fun z => Goes.fact fun v₁ ⟨hz, e₁⟩ => ?_
  obtain ⟨x, hx⟩ : ∃ x, replyTo n K ⟨d, d, []⟩ (fun j => (a j).getD default) = .first x K := ⟨_, if_pos rfl⟩
  dsimp only at hz ⊢
  rw [hx] at hz ⊢
  have hu : (fixedOf w g).next {} ⟨d, d, []⟩ (.first x K) = ⟨d, z.1, [] ++ [(.first x K, z.2)]⟩ := by
    have e : Run.hashed {} (.first x K : J.R.Reply) = .first x K := by simp [Run.hashed]
    rw [hz, Run.Fixed.next, Run.Fixed.coins, e]
  generalize (⟨d, z.1, [] ++ [(.first x K, z.2)]⟩ : J.R.Sight) = u at hu ⊢
  refine Goes.bind ((committed (c := fun _ => some h) (fun _ => rfl) hu ⟨rfl, sub⟩ nofun (by simp [Course.Sight.rounds, flat])).mono (pre' := (· = v₁))
    (fun _ c => by rw [c, e₁, e]; exact ⟨k, fun j hj => (got j hj).2⟩) fun _ _ => id) ?_
  rintro ⟨c, M''⟩
  refine Goes.fact fun v₂ ⟨m, k, sat, told⟩ => ?_
  obtain rfl : M'' = M' := m
  choose! σ hσ sat using sat
  dsimp only
  rw [if_neg fun ⟨j, hj, c⟩ => (split hj).elim (fun x => Option.some_ne_none _ ((told j x).symm.trans c)) fun x => Option.some_ne_none _ ((hσ j x).symm.trans c)]
  exact (named_at (K := K) (μ := μ) (G := G) (u := u) (σ := σ) some' off (fun j hj => by rw [show c j = _ from hσ j hj]; rfl) fun j hj => by rw [show c j = _ from told j hj]; rfl).mono
    (pre' := (· = v₂)) (fun _ e => by rw [e]; exact ⟨k, sat⟩) fun _ _ => id
end Clerk
open Clerk

/-- **The order on the set `K` names a cheater whose reveal is false.** A script brings the honest preparers of a batch with no fold and a corrupt preparer to *ready*. The cheaters send
zeros, commit to a digest that their reveal does not open, and reveal. The order ends in an event on a named cheater. Just the corrupt preparers are noted, and the run is not broken. -/
theorem settle_names (fine : X.Fine C U.1 ε) (hk : KeyTest key.2) (some' : (X.crew n ∩ C).Nonempty) (flat : J.R.blocks n = none) (sub : K ⊆ (X.attempts n).toFinset)
    (w : Hid J C) (Q : ℕ) (g : Fns J C) (t : J.Streams C) (b : Keys J.Y) (h : J.R.Dg) (off : Unopened w g h) :
    ∀ y ∈ (Joined.run U w Q key g t (lifted (Run.prepare n) >>= fun _ => network (liar C h) (.inr (.settle n (some K))) { own := () }) (State.first J C) b).support,
      (∃ j ∈ X.crew n ∩ C, y.1.1.1 = some (j, true)) ∧ y.1.1.2.off = X.crew n ∩ C ∧ ¬ y.1.1.2.stalled ∧ ¬ y.1.2.1.1.2.2 := fun y hy => by
  obtain ⟨a, c, d, e⟩ := from_start fine hk (fun μ => lie_goes (μ := μ) (N := { own := () }) some' off flat sub) b y hy
  exact ⟨a, c.trans (empty_union _), d.1, e⟩
/-- **The premises of the played orders are met** among 4 holders with a stock key, for each scheme and length of digests: a batch with attempts and no fold, which all four prepare,
beside nobody and beside one cheater, and, if there are two digests, oracles under which some digest is not opened. -/
theorem settle_met : ∃ (p : Profile) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁) (key : Key), p.N = 4 ∧ p.f = 1 ∧ key.2 ∈ Stock.key.support ∧ KeyTest key.2 ∧
    ∀ (Γ : Scheme) (d : ℕ), ∀ k ≤ 1, ∃ (C : Finset p.Party) (U : Sets p.Party p.f) (J : X.Joint) (n : Name), JointFits J C U Γ d ∧ J.R.blocks n = none ∧
      X.crew n = univ ∧ #C = k ∧ X.attempts n ≠ [] ∧ (1 < Fintype.card J.R.Dg → ∃ (g : Fns J C) (h : J.R.Dg), ∀ w, Unopened w g h) := by
  obtain ⟨p, d, X, _, _, e, h, all⟩ := joint_met _ List.mem_cons_self
  simp only [Prod.mk.injEq] at e
  obtain ⟨s, hs, hk, -⟩ := MoulinTables.Witness.stock_key
  refine ⟨p, X, ‹_›, ‹_›, (0, s), e.1, e.2.1, hs, hk, fun Γ d k le => ?_⟩
  have whole : #(univ : Finset p.Party) = 4 := by simp [e.1]
  obtain ⟨n, hn⟩ : ∃ n, X.crew n = univ := (h.laid.often univ (by rw [h.ok.holders.2.1]; omega)).nonempty
  obtain ⟨C, -, hC⟩ := exists_subset_card_eq (s := (univ : Finset p.Party)) (n := k) (by omega)
  obtain ⟨U, J, fits⟩ := all Γ d C (by omega)
  refine ⟨C, U, J, n, fits, by rw [fits.run.folds, if_neg (by rw [hn]; omega)], hn, hC, fun c => by simpa [h.laid.attempts] using congrArg List.length c, fun two => ?_⟩
  obtain ⟨a, b, ne⟩ := Fintype.exists_pair_of_one_lt_card two
  let g₀ : Fns J C := fun z => (Both.laws J C (fun _ => unif Out, fun _ => .pure 0) z).support_nonempty.some
  exact ⟨fun | .inl (.inr (.inr _)) => a | z => g₀ z, b, fun _ _ _ => ne⟩

end RobustTables.Witness

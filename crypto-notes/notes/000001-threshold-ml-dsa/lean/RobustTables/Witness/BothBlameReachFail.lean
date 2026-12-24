import RobustTables.Witness.BothBlameReach
import RobustTables.Witness.BothBlameFail
import RobustTables.Witness.BothBlameSigns

/-! # Blame with the run on messages: the coordinator reaches a failed check and takes the accounts -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint Joined
open RobustTables.Both (Fns Hid)
open RobustTables.Sworn (Keys)
set_option linter.unusedSectionVars false
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {α β : Type}
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {t : J.Streams C} {ε : ℝ} {n : Name} {K : Finset Name}
open Adaptive.Records (Scheme)
namespace Clerk
open RobustTables.Witness.Run (blankKnown blankOffer)
open Counts Failing
variable {u : State J C} {b : Keys J.Y}

/-- The keys for claims never change. -/
theorem keys_stay (A : J.Player C α) : Ends U w Q key g t (fun _ _ b' => b'.key = b.key) A u b := fun y hy => by
  rw [run_eq] at hy
  refine lawWith_inv (Inv := fun v : Keys J.Y × Unit => v.1.key = b.key) (fun x v e =>
    lawWith_inv (Inv := fun v : Keys J.Y × Unit => v.1.key = b.key) (fun z ⟨c, _⟩ e r hr => ?_) _ e) _ rfl y hy
  rcases z with z | z
  · rw [desk_left, PMF.mem_support_pure_iff] at hr; rw [hr]; exact e
  · rw [desk_right, PMF.mem_support_map_iff] at hr
    obtain ⟨a, ha, rfl⟩ := hr
    cases z
    case sign => obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 ha; exact e
    all_goals rw [mem_lawWith_pure.1 ha]; exact e
/-- The streams of accounts are named, or not yet, and no account has been given. -/
def Unsworn (named : Prop) (O : J.Oath C) : Prop := (named → O.fixed ≠ none) ∧ ∀ j c, O.proved j c = none
/-- Code with no move that asks for a signature keeps this. -/
theorem unsworn_stays {named} {A : J.Player C α} (h : Takes Signing.signed A 0) (e : Unsworn named u.2.2) : Ends U w Q key g t (fun _ u _ => Unsworn named u.2.2) A u b := fun y hy => by
  rw [run_eq] at hy
  generalize (b, ()) = v at hy
  induction A generalizing u v with
  | ret a => rw [mem_lawWith_pure.1 hy]; exact e
  | draw l k ih => obtain ⟨c, hc, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy; exact ih c (h c hc) e v hy
  | ask x k ih =>
    obtain ⟨z, hz, hy⟩ := mem_lawWith_seq.1 hy
    refine ih z.1.1 ((h.2 _).mono (Nat.sub_le ..)) ?_ z.2 hy
    obtain ⟨s, K, O⟩ := u
    refine lawWith_leaves (P := fun r => Unsworn named r.2.2.2) ?_ _ z hz
    rcases x with x | x
    · exact lv_bind (lv_true _) fun _ _ => e
    cases x
    case prove => exact absurd h.1 (Nat.not_succ_le_zero 0)
    case fix => exact ⟨fun _ => nofun, e.2⟩
    case move => exact lv_bind (lv_true _) fun _ _ => e
    case secret =>
      refine lv_bind (P := fun r : _ × J.Oath C => Unsworn named r.2) ?_ fun _ c => c
      rw [deed]; split
      exacts [lv_bind (lv_true _) fun _ _ => e, e]
    all_goals exact lv_bind (P := fun r : _ × J.Oath C => Unsworn named r.2) (lv_bind (lv_true _) fun _ _ => e) fun _ c => c
variable {Z : J.Cheats C} {N : J.Net Z.σ}
/-- The order for the key names the streams of accounts. -/
theorem key_names : Ends U w Q key g t (fun _ u _ => Unsworn True u.2.2) (network Z (.inr .key) N) (State.first J C) b := by
  have first : Unsworn False (State.first J C).2.2 := ⟨False.elim, fun _ _ => rfl⟩
  refine ends_then (unsworn_stays (Signing.aloud_free ..) first) fun _ _ _ e => ends_then (unsworn_stays (Signing.free_forM (fun _ => .map (Signing.does_takes _ rfl)) _) e)
    fun _ _ _ e => ends_then (unsworn_stays (Signing.tell_free ..) e) ?_
  rintro _ ⟨s, K, O⟩ _ e
  exact ends_seq (on_fix (unsworn_stays (Signing.skip (Signing.does_takes _ rfl) fun _ => Signing.skip (Signing.naming_free ..) fun _ => .pure trivial) ⟨fun _ => nofun, e.2⟩))
theorem meek_dodger (i h) : Meek (rooted (dodger (J := J) C i h)) n := by constructor <;> intros <;> rfl
end Clerk
open Clerk Failing

/-- **The coordinator reaches a failed check, takes the accounts and counts a cheater as late.** The rule names first a batch with no fold and a corrupt preparer, and the empty books admit
it. The cheaters name zeros, give a root at the lock, send zeros in the run, commit, and reveal entries that make the sum 1, under a hash that opens each of their reveals. They give no
account and are silent in step 4. After one step the books hold the batch with an event on one late cheater, and each honest preparer has given the account of its run. Only cheaters
are noted, there is no stall, nobody has passed, and the run is not broken. -/
theorem together_accounts (fine : X.Fine C U.1 ε) (ok : J.Ok C) (room : Rowing.Roomy J) (hk : KeyTest key.2) {i : p.Party} (hi : i ∈ X.crew n ∩ C) (flat : J.R.blocks n = none)
    {next : Books p → Turn p} {a : ℕ} (first : next {} = .batch n a) (admits : Books.Admits {} X Q (.batch n a)) (w : Hid J C) (g : Fns J C) (t : J.Streams C) (b : Keys J.Y)
    (h : J.R.Dg) (loose : Loose w g h) (far : ∀ S, Far g S) (signs : ∀ j ∉ C, Signs b j) :
    ∀ y ∈ (Joined.run U w Q key g t (together (rooted (dodger C i h)) Q next 1) (State.first J C) b).support,
      (∃ j ∈ X.crew n ∩ C, y.1.1.1.batches = [(n, .inl { late := {j} })]) ∧ y.1.1.2.off ⊆ C ∧ ¬ y.1.1.2.stalled ∧ y.1.2.1.1.1.1.chosen n = none ∧ ¬ y.1.2.1.1.2.2 ∧
        ∀ j ∈ X.crew n \ C, ∃ r, y.1.2.2.2.proved j (.inr (n, r)) ≠ none := fun y hy => by
  have all := together_ends (flag := false) (U := U) (w := w) (Q := Q) (key := key) (g := g) (t := t)
    (S := fun u b' => (Unsworn True u.2.2 ∧ b'.key = b.key) ∧ Both.Kept U w key (routes g).low u.1 u.2.1)
    (P := fun M u => M.off ⊆ C ∧ ¬ M.stalled ∧ u.1.1.1.1.chosen n = none ∧ ¬ u.1.1.2.2 ∧ ∀ j ∈ X.crew n \ C, ∃ r, u.2.2.proved j (.inr (n, r)) ≠ none) (meek_dodger i h) fine.ok
    (fun x N u b' hx s => (((unsworn_stays ((Signing.network_takes (.inr x) N).mono (by rcases hx with rfl | rfl | rfl <;> exact le_rfl)) s.1.1).and (keys_stay _)).and
      (ends_kept fine _ s.2)).mono fun _ _ _ e => ⟨⟨e.1.1, e.1.2.trans s.1.2⟩, e.2⟩) ?_ hk first admits ((key_names.and (keys_stay _)).and (ends_kept fine _ (first_kept fine)))
  · obtain ⟨a, c⟩ := all y hy
    exact ⟨a, c⟩
  rintro L sub M bM ⟨s, K, O⟩ b' ⟨⟨o, k⟩, kept⟩ un
  obtain ⟨x, fix⟩ := Option.ne_none_iff_exists'.1 (o.1 trivial)
  have step : Ends U w Q key g t (fun _ u c => (∃ μ, Run.Prepared key n μ (outOf u.1)) ∧ u.2.2 = O ∧ c = b') (turn (.offer n (Run.blankOffer J.R))) (s, K, O) b' := by
    obtain ⟨⟨s, T, br⟩, τ, ⟨⟩⟩ := s
    exact on_turn (Run.on_offer un.1 fun μ => ⟨⟨μ, un.2 μ⟩, rfl, rfl⟩)
  rw [run_rooted]
  have tail (s' K') μ (kept : Both.Kept U w key (routes g).low s' K') (ready : Run.Prepared key n μ (outOf s')) := fail_ends (Q := Q) (t := t) (N := M) (b := b') fine ok room hi loose flat sub far
    (fun j hj m => by rw [k]; exact signs j hj m) fix o.2 ⟨bM.1.1, fun x hx => (List.mem_map.1 hx).elim fun a e => e.2 ▸ bM.1.2 _ (.inr (by
      obtain ⟨y, hy, c⟩ := List.mem_filterMap.1 e.1
      cases y <;> simp_all)), Nat.zero_le _⟩ kept ready
  have offer : tell (dodger C i h) (.offer n) M = pure ((Run.blankOffer J.R, []), M) := rfl
  simp only [Joint.run, offer, pure_bind] at tail ⊢
  refine ends_then (step.and (ends_kept fine _ kept)) ?_
  rintro _ ⟨s', K', _⟩ _ ⟨⟨⟨μ, ready⟩, rfl, rfl⟩, kept'⟩
  refine (ends_skip (offer_stays (by rw [show s'.1.2.1 = _ from ready.track]; simp)) (tail s' K' μ kept' ready)).mono ?_
  rintro r u _ ⟨a, c, d, e, f⟩
  refine ⟨a, by simpa [bM.2.1] using c, fun s => bM.2.2 (d.1 s), by_contra fun o => ?_, by simpa using e.broken, f⟩
  obtain ⟨K₁, o⟩ := Option.ne_none_iff_exists'.1 o
  simpa using e.first K₁ o
/-- **Its premises are met** among 4 holders with one cheater and a stock key, for each scheme and length of digests, under the rule of the witnesses and each cap of 36 attempts or more.
The keys of a correct scheme sign. -/
theorem together_accounts_met : ∃ (p : Profile) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁) (key : Key), p.N = 4 ∧ p.f = 1 ∧ key.2 ∈ Stock.key.support ∧ KeyTest key.2 ∧
    ∀ (Γ : Scheme) (d : ℕ), ∃ (C : Finset p.Party) (U : Sets p.Party p.f) (J : X.Joint) (n : Name) (i : p.Party), JointFits J C U Γ d ∧ J.R.blocks n = none ∧ X.crew n = univ ∧
      C = {i} ∧ (X.attempts n).length = 36 ∧ (∀ k ≥ 1, ∀ msg, rule X k msg {} = .batch n 1) ∧ (∀ Q ≥ 36, Books.Admits {} X Q (.batch n 1)) ∧
      (∃ (g : Fns J C) (h : J.R.Dg), (∀ w, Loose w g h) ∧ ∀ S, Far g S) ∧
      ((∀ k ∈ J.Y.Γ.keygen.support, ∀ m, ∀ s ∈ (J.Y.Γ.sign k.2 m).support, ∃ σ, s = some σ ∧ J.Y.Γ.checks k.1 m σ) →
        ∀ b : Keys J.Y, (∀ j, b.key j ∈ J.Y.Γ.keygen.support) → ∀ j, Signs b j) := by
  obtain ⟨p, X, _, _, key, hN, hf, hs, hk, all⟩ := together_met
  refine ⟨p, X, ‹_›, ‹_›, key, hN, hf, hs, hk, fun Γ d => ?_⟩
  obtain ⟨C, U, J, n, fits, flat, whole, one, len, first, adm, -⟩ := all Γ d
  obtain ⟨i, rfl⟩ := card_eq_one.1 one
  refine ⟨_, U, J, n, i, fits, flat, whole, rfl, len, first, adm, ?_, fun h b hb j => h _ (hb j)⟩
  let g₀ : Fns J {i} := fun z => (Both.laws J {i} (fun _ => unif Out, fun _ => .pure 0) z).support_nonempty.some
  obtain ⟨g', -, -, same, -, far⟩ := both_far_met fits.large.2 (fun | .inl (.inr (.inr _)) => (default : J.R.Dg) | z => g₀ z : Fns J {i})
  refine ⟨g', default, fun w _ _ _ _ => ?_, far⟩
  simp only [Run.Fixed.hash, fixedOf, same]; rfl

end RobustTables.Witness

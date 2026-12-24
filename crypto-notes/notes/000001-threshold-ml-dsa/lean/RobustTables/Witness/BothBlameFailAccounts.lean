import RobustTables.Witness.BothBlameFailVerdict
import RobustTables.Witness.BothPlayedAccount

/-! # Blame with the run on messages: the accounts after a failed check -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint Joined
open RobustTools (Checks Accounting Committing Lies veil only holding)
open RobustTables.Both (Fns Hid Records more keysIn boardOf worldOf statedOf recordOf)
open RobustTables.Sworn (Keys)
open Adaptive.Records (Scheme)
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {α β : Type}
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {t : J.Streams C} {ε : ℝ} {n : Name}
set_option linter.unusedSectionVars false
namespace Failing
open Clerk
open RobustTables.Witness.Run (message entered blankKnown blankOffer own_put own_seat)
variable {s : J.Inside C} {K : Records J} {O : J.Oath C} {b : Keys J.Y} {Z : J.Cheats C}

/-- The record of the clerk has noted cheaters alone. -/
def Noted' {σ : Type} (C : Finset p.Party) (N M : J.Net σ) : Prop := M.front = N.front ∧ M.begun = N.begun ∧ (M.stalled ↔ N.stalled) ∧ M.off ⊆ N.off ∪ C
/-- Beside cheaters that give no account and are silent in step 4, the accounts of a run clear all honest preparers and give no verdict on a cheater. -/
theorem accounted (fine : X.Fine C U.1 ε) (ok : J.Ok C) (room : Rowing.Roomy J) (quiet : ∀ z σ a N, tell Z (.answer z σ a) N = pure (fun _ => none, N))
    (shy : ∀ S c a N, tell Z (.prove S c a) N = pure (fun _ => none, N)) {r : p.Party → J.Record} {N : J.Net Z.σ} {k} (at' : ∀ j, N.Stands (.inr (n, r j)))
    (kept : Both.Kept U w key (routes g).low s K) (known : s.1.2.1.known ≠ none) (fix : O.fixed = some k) (new : ∀ j c, O.proved j c = none)
    (held : ∀ j ∈ X.crew n \ C, K j n = some (r j) ∧ (r j).said.length = 1) (far : ∀ S, Far g S) (signs : ∀ j ∉ C, Signs b j) :
    Ends U w Q key g t (fun x u _ => u.1 = s ∧ Noted' C N x.2 ∧ (∀ j ∈ X.crew n \ C, x.1 j = some True) ∧ (∀ j ∈ C, x.1 j = none) ∧
      ∀ j ∈ X.crew n \ C, ∃ r, u.2.2.proved j (.inr (n, r)) ≠ none) (accounts Z (X.crew n) (fun j => .inr (n, r j)) N) (s, K, O) b := by
  have claim (j) (hj : j ∈ X.crew n \ C) : statedOf (routes g).low s K j (.inr (n, r j)) = some (onRun n j (r j)) := if_pos (held j hj).1
  have adm (j) (hj : j ∈ X.crew n \ C) := Rowing.roomyAdmitted p X J C n j (r j) ok room (by rw [(held j hj).2]; omega)
  refine ends_then (ends_gather' (fun u j => u.2.2.proved j) (I := fun u b' => u.1 = s ∧ u.2.1 = K ∧ u.2.2.fixed = some k ∧ b'.key = b.key) (A := fun j o => o (.inr (n, r j)) = none)
    (B := fun j x o => o (.inr (n, r j)) ≠ none ∧ ∃ σ, x = some ((told U w key g t s k j (.inr (n, r j)) (onRun n j (r j))).map (·.1), σ) ∧
      J.Y.Γ.checks (b.key j).1 (signedText g j (.inr (n, r j)) (onRun n j (r j)) (told U w key g t s k j (.inr (n, r j)) (onRun n j (r j)))) σ)
    (c := fun _ _ => none) (fun a => shy _ _ a N) ?_ ⟨rfl, rfl, fix, rfl⟩ fun j _ => new j _) ?_
  · rintro j hj ⟨s', K', O'⟩ b' ⟨e₁, e₂, e₃, e₄⟩ a
    dsimp only at e₁ e₂ e₃ a
    subst s' K'
    refine ends_map ((proved (mem_sdiff.1 hj).2 e₃ a known (claim j hj) (adm j hj) ((kept_zero fine ok kept known (claim j hj)).2 _) (far _)
      (fun m => by rw [e₄]; exact signs j (mem_sdiff.1 hj).2 m)).mono ?_)
    rintro _ u b'' ⟨c₁, c₂, c₃, c₄, c₅, σ, rfl, pass⟩
    exact ⟨⟨c₁, c₂, c₃, c₅.trans e₄⟩, ⟨c₄.2, σ, rfl, e₄ ▸ pass⟩, c₄.1⟩
  rintro ⟨m, M⟩ ⟨s', K', O'⟩ b' ⟨e₀, ⟨e₁, e₂, e₃, e₄⟩, got, -, a₀, -, none'⟩
  dsimp only at e₀ e₁ e₂ e₃ got none' ⊢
  subst s' K' M
  have loop (l : List p.Party) (mem : ∀ j ∈ l, j ∈ X.crew n) (D : Finset p.Party) (x : (p.Party → Option Prop) × J.Net Z.σ)
      (i : Noted' C N x.2 ∧ (∀ j ∈ D \ C, x.1 j = some True) ∧ ∀ j ∈ C, x.1 j = none) :
      Ends U w Q key g t (fun x u _ => u = (s, K, O') ∧ Noted' C N x.2 ∧ (∀ j ∈ (D ∪ l.toFinset) \ C, x.1 j = some True) ∧ ∀ j ∈ C, x.1 j = none)
        (l.foldlM (fun x j => (m j).elim (pure x) fun y => (fun v => (update x.1 j v.1, v.2)) <$> verdict Z j (.inr (n, r j)) y x.2) x) (s, K, O') b' := by
    induction l generalizing D x with
    | nil => exact ends_pure ⟨rfl, by simpa using i⟩
    | cons j l ih =>
      have e : D ∪ (j :: l).toFinset = insert j D ∪ l.toFinset := by ext; simp [or_assoc, or_left_comm]
      have hj := mem j List.mem_cons_self
      rw [List.foldlM_cons, e]
      by_cases c : j ∈ C
      · rw [none' j (mem_inter.2 ⟨hj, c⟩), Option.elim_none, pure_bind]
        exact ih (fun y hy => mem y (List.mem_cons_of_mem _ hy)) _ x ⟨i.1, fun y hy => i.2.1 y (by
          obtain ⟨a, d⟩ := mem_sdiff.1 hy; exact mem_sdiff.2 ⟨(mem_insert.1 a).resolve_left fun q => d (q ▸ c), d⟩), i.2.2⟩
      have hj' := mem_sdiff.2 ⟨hj, c⟩
      obtain ⟨-, σ, e, pass⟩ := got j hj'
      rw [e, Option.elim_some]
      have z := kept_zero fine ok kept known (claim j hj')
      refine ends_then (T := fun y u b'' => ∃ v, y = (update x.1 j v.1, v.2) ∧ v = (some True, { x.2 with off := x.2.off ∪ C }) ∧ u = (s, K, O') ∧ b'' = b')
        (ends_map ((cleared fine ok quiet (N := x.2) (by rw [Net.Stands, i.1.1, i.1.2.1]; exact at' j) e₃ z.1 (adm j hj') (z.2 _) (far _) (e₄ ▸ pass)).mono
          fun v _ _ h => ⟨v, rfl, h⟩)) ?_
      rintro _ _ _ ⟨_, rfl, rfl, e₅, e₆⟩
      rw [e₅, e₆]
      refine ih (fun y hy => mem y (List.mem_cons_of_mem _ hy)) _ _ ⟨⟨i.1.1, i.1.2.1, i.1.2.2.1, union_subset i.1.2.2.2 subset_union_right⟩, fun y hy => ?_, fun y hy => ?_⟩
      · by_cases q : y = j
        · subst q; exact update_self ..
        · exact (update_of_ne q ..).trans (i.2.1 y (by simpa [q] using hy))
      · exact (update_of_ne (fun q : y = j => c (q ▸ hy)) ..).trans (i.2.2 y hy)
  refine (loop _ (fun _ => mem_toList.1) ∅ (fun _ => none, N) ⟨⟨rfl, rfl, Iff.rfl, subset_union_left⟩, by simp, fun _ _ => rfl⟩).mono ?_
  rintro x _ _ ⟨rfl, a, c, d⟩
  exact ⟨rfl, a, by simpa using c, d, fun j hj => ⟨_, (got j hj).1⟩⟩

variable (C) in
/-- Cheaters that send zeros in a run and commit to the digest `h`. At the reveal `i` shows 1 less the sum of the honest entries, and the others show zero. On all other words they act as
the silent ones. -/
@[reducible] def dodger (i : p.Party) (h : J.R.Dg) : J.Cheats C := ⟨Unit, (), fun
  | .say .., _ => pure (fun _ => some default, ()) | .commit .., _ => pure (fun _ => some h, ())
  | .reveal b _ a, _ => pure (fun l => some (fun _ => if l = i then 1 - ∑ j ∈ X.crew b \ C, ((a j).getD default).1 () else 0, 0), ())
  | x, s => (mute J C).act x s⟩
/-- The hash of tallies gives `h` on each entry of a cheater under the zero salt. -/
def Loose (w : Hid J C) (g : Fns J C) (h : J.R.Dg) : Prop := ∀ κ, ∀ j ∈ C, ∀ e, (fixedOf w g).hash (.commit κ j e 0) = h
variable {μ : J.R.Masks} {G : J.R.Ground} {h : J.R.Dg} {i : p.Party} {L : Finset Name} {N : J.Net (dodger C i h).σ}
/-- What the steps of a run keep, and what a step of `j` changes. -/
abbrev Still (key : Key) (n : Name) (μ : J.R.Masks) (G : J.R.Ground) (L : Finset Name) (O : J.Oath C) (b : Keys J.Y) (u : State J C) (b' : Keys J.Y) : Prop :=
  Before key n μ G L (outOf u.1) ∧ u.2.2 = O ∧ b' = b
abbrev mine (n : Name) (u : State J C) (j : p.Party) := (Run.own n (outOf u.1) j, u.2.1 j n)
theorem ask' {z : J.R.Extra C} {u : State J C} {P : z.Val → State J C → Keys J.Y → Prop} (k : ∀ a x, z = .inl (.name (a, x)) → u.1.1.2.1.offers a ≠ none)
    (e : P ((fixedOf w g).g z) u b) : Ends U w Q key g t P (Joint.chain z) u b := by
  obtain ⟨⟨⟨s, T, br⟩, τ, ⟨⟩⟩, K, O⟩ := u
  exact ends_map (on_turn (Run.on_ask k e))
theorem split {j} (hj : j ∈ X.crew n) : j ∈ X.crew n ∩ C ∨ j ∈ X.crew n \ C := by by_cases c : j ∈ C <;> simp [hj, c]
/-- The list fails at all honest preparers, and the accounts end in an event on a late cheater. -/
theorem closed' (fine : X.Fine C U.1 ε) (ok : J.Ok C) (room : Rowing.Roomy J) (hi : i ∈ X.crew n ∩ C) (far : ∀ S, Far g S) (signs : ∀ j ∉ C, Signs b j) {k} (fix : O.fixed = some k)
    (new : ∀ j c, O.proved j c = none) {y : J.Dossier C} (at' : ∀ r, N.Stands (.inr (n, r))) (off : ∑ l ∈ X.crew n, (y.list l).1 () ≠ 0) (one : y.said.length = 1) {u : State J C}
    (kept : Both.Kept U w key (routes g).low u.1 u.2.1) (still : Still key n μ G L O b u b) (held : ∀ j ∈ X.crew n \ C, u.2.1 j n = some (y.record j) ∧
      (Run.own n (outOf u.1) j).1 = some (y.view, .committed) ∧ (Run.own n (outOf u.1) j).2.2 = .ready ∧ ∃ x ρ, (Run.own n (outOf u.1) j).2.1 y.view.last = some x ∧ x.root = some ρ ∧
        ¬ x.listed ∧ ¬ x.gone ∧ y.list j = (x.m, x.salt) ∧ x.frame = ⟨X.crew n, univ, y.view.name⟩) :
    Ends U w Q key g t (fun r u _ => (∃ j ∈ X.crew n ∩ C, r.1 = some (j, false)) ∧ r.2.off ⊆ N.off ∪ C ∧ (r.2.stalled ↔ N.stalled) ∧ Before key n μ G L (outOf u.1) ∧
      ∀ j ∈ X.crew n \ C, ∃ r, u.2.2.proved j (.inr (n, r)) ≠ none)
      (closing (dodger C i h) n y N) u b := by
  have loop (l : List p.Party) (nd : l.Nodup) (u' : State J C) (st : Still key n μ G L O b u' b) (rec' : u'.2.1 = u.2.1)
      (o : ∀ j ∈ l, (Run.own n (outOf u'.1) j).1 = some (y.view, .committed) ∧ (Run.own n (outOf u'.1) j).2.2 = .ready ∧ ∃ x ρ, (Run.own n (outOf u'.1) j).2.1 y.view.last = some x ∧
        x.root = some ρ ∧ ¬ x.listed ∧ ¬ x.gone ∧ y.list j = (x.m, x.salt) ∧ x.frame = ⟨X.crew n, univ, y.view.name⟩) :
      Ends U w Q key g t (fun _ v b' => Still key n μ G L O b v b' ∧ v.2.1 = u.2.1) (l.forM fun j => (fun _ => ()) <$> turn (.list j n y.list)) u' b := by
    induction l generalizing u' with
    | nil => exact ends_pure ⟨st, rec'⟩
    | cons j l ih =>
      obtain ⟨⟨⟨s, T, br⟩, τ, ⟨⟩⟩, K, O'⟩ := u'
      obtain ⟨⟨kp, z⟩, e₁, -⟩ := st
      obtain ⟨run, ready, x, ρ, seat, root, a₁, a₂, own', frame⟩ := o j List.mem_cons_self
      obtain ⟨fresh, nd⟩ := List.nodup_cons.1 nd
      refine ends_seq (A := (fun _ => ()) <$> turn (.list j n y.list)) (ends_map (on_turn (Falsely.on_fail (kp.stands ready) run seat root ⟨a₁, a₂⟩ own' (by rw [frame]; exact mem_univ _)
        (by rw [frame]; exact off) (ih nd _ ⟨⟨⟨kp.known, kp.offers, kp.ground, kp.string, kp.true⟩, z.first, z.done, z.broken⟩, e₁, rfl⟩ rec' fun l' hl => ?_))))
      have ne : l' ≠ j := fun c => fresh (c ▸ hl)
      have e : Run.own n ((s, T.put j n y.view .over, br), τ.put y.view.last j { x with listed := True }) l' = Run.own n ((s, T, br), τ) l' := (own_seat ne).trans (own_put ne)
      exact e ▸ o l' (List.mem_cons_of_mem _ hl)
  unfold closing
  refine ends_then ((loop _ (nodup_toList _) u still rfl fun j hj => (held j (mem_toList.1 hj)).2).and (ends_kept fine _ kept)) ?_
  rintro _ ⟨s, K, O'⟩ _ ⟨⟨⟨st, e₁, rfl⟩, e₂⟩, kept'⟩
  dsimp only at e₁ e₂ kept' ⊢
  subst O' K
  rw [if_neg off]
  refine ends_then (accounted fine ok room (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ => at' _) kept' (by rw [show s.1.2.1.known = _ from st.1.known]; nofun) fix new
    (fun j hj => ⟨(held j hj).1, by simpa [Dossier.record] using one⟩) far signs) ?_
  rintro ⟨r, M⟩ v _ ⟨e, noted', good, none', given'⟩
  dsimp only at noted' good none' ⊢
  have named : {j ∈ X.crew n | ∃ t ∈ r j, ¬ t} = ∅ := filter_eq_empty_iff.2 fun j hj ⟨x, hx, c⟩ =>
    (split (C := C) hj).elim (fun q => by rw [none' j (mem_inter.1 q).2] at hx; cases hx) fun q => by rw [good j q] at hx; cases hx; exact c trivial
  have late : {j ∈ X.crew n | r j = none} = X.crew n ∩ C := by
    ext j
    exact ⟨fun q => (split (C := C) (mem_filter.1 q).1).elim id fun a => (Option.some_ne_none _ ((good j a).symm.trans (mem_filter.1 q).2)).elim, fun q => mem_filter.2 ⟨(mem_inter.1 q).1, none' j (mem_inter.1 q).2⟩⟩
  have some' : (X.crew n ∩ C).Nonempty := ⟨i, hi⟩
  rw [named, late]
  refine ends_pure ⟨⟨_, min'_mem _ some', ?_⟩, ?_, ?_, e ▸ st, given'⟩
  · simp only [ending, Finset.not_nonempty_empty, dif_neg, not_false_eq_true, dif_pos some']
  · exact union_subset noted'.2.2.2 (by simp only [Event.all, empty_union]; exact inter_subset_right.trans subset_union_right)
  · simp only [ending, Event.all, empty_union, some'.ne_empty, or_false]; exact noted'.2.2.1
end Failing

end RobustTables.Witness

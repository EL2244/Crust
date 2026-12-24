import RobustTables.Witness.JoinedBlame.FailVerdict
import RobustTables.Witness.JoinedBlame.PlayRun
import RobustTables.Witness.BothPlayed

/-! # Blame with joined accounts and the run on messages: the accounts after a failed check -/
noncomputable section
namespace RobustTables.Witness.Knitted
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit Bench
open Firm.Joint (hand wider Record Matter Board sourcesOf flat Allowed Net Dossier ending noted fails joinedRun)
open RobustTools (Checks Accounting Committing Lies veil only holding)
open RobustTables.Knitting (Fns Hid Records more keysIn boardOf worldOf statedOf recordOf)
open RobustTables.Sworn (Keys)
open Adaptive.Records (Scheme)
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party} {α β : Type}
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {t : J.Streams C} {ε : ℝ} {n : Name}
set_option linter.unusedSectionVars false
namespace Failing
open Clerk
open RobustTables.Witness.Run (message entered blankKnown blankOffer own_put own_seat)
variable {s : J.Inside C} {K : Records J} {O : J.Oath C} {b : Keys J.Y}

variable (J C) in
/-- What written cheaters send in a run with no fold: messages, commitments after the reply, entries after the honest ones, and the account that `i` gives on a matter. -/
structure Lines where
  (i : p.Party) (say : p.Party → J.R.Msg) (commit : J.R.Reply → p.Party → J.R.Dg) (reveal : (p.Party → Option (J.R.Shown C)) → p.Party → (J.R.tallying C).Entry)
  account : J.Matter → Option (List (J.accounting C).Part × J.Y.Γ.Sig)
/-- Cheaters that send these lines, with the zero salt. On all other words they act as the silent ones. -/
@[reducible] def player (T : Lines J C) : J.Cheats C := ⟨Unit, (), fun
  | .say .., _ => pure (fun j => some (T.say j), ()) | .commit _ y _, _ => pure (fun j => some (T.commit y j), ())
  | .reveal _ _ a, _ => pure (fun j => some (T.reveal a j, 0), ())
  | .prove _ c _, _ => pure (fun j => if j = T.i then T.account (c T.i) else none, ())
  | x, s => (mute J C).act x s⟩
variable {T : Lines J C}
/-- The record of the clerk has noted cheaters alone. -/
def Noted' {σ : Type} (C : Finset p.Party) (N M : J.Net σ) : Prop := M.front = N.front ∧ M.begun = N.begun ∧ (M.stalled ↔ N.stalled) ∧ M.off ⊆ N.off ∪ C
variable (U w key g t n) in
/-- The account on the record `r` is missing, or it has a signature that passes and `Δ` is not zero. -/
def Odd (T : Lines J C) (s : J.Inside C) (k : X.Side × J.Streams C) (b : Keys J.Y) (r : J.Record) : Prop := ∀ y ∈ T.account (.inr (n, r)), ∃ next,
  y.1 = (spoken g next n T.i r).map (·.1) ∧ J.Y.Γ.checks (b.key T.i).1 (signedText g T.i (.inr (n, r)) (J.account n T.i r) (spoken g next n T.i r)) y.2 ∧
    ¬ ∀ c, Groups.delta (G := (J.accounting C).toChecks) (J.account n T.i r) (spoken g next n T.i r) c (handIn U w key g t s k T.i (.inr (n, r)) (J.account n T.i r) T.i c) = 0
/-- The verdicts on the parties in `D`. -/
def Judged (T : Lines J C) (n : Name) (r : J.Record) (D : Finset p.Party) (x : p.Party → Option Prop) : Prop :=
  (∀ j ∈ D \ C, x j = some True) ∧ (∀ j ∈ C, j ≠ T.i ∨ T.account (.inr (n, r)) = none → x j = none) ∧ (T.i ∈ D → T.account (.inr (n, r)) ≠ none → x T.i = some False)
/-- The accounts of a run clear all honest preparers, give no verdict on a cheater with no account, and a false one on such an account. -/
theorem accounted (fine : X.Fine C U.1 ε) (ok : J.Ok C) (hi : T.i ∈ C) {r : p.Party → J.Record} (room : ∀ j ∈ X.crew n, Allowed C (J.account n j (r j))) {N : J.Net (player T).σ} {k}
    (at' : ∀ j, N.Stands (.inr (n, r j))) (kept : Knitting.Kept U w key (routes g).low s K) (known : s.1.2.1.known ≠ none) (fix : O.fixed = some k) (new : ∀ j c, O.proved j c = none)
    (held : ∀ j ∈ X.crew n \ C, K j n = some (r j)) (far : ∀ S, Far g S) (signs : ∀ j ∉ C, Signs b j) (odd : Odd U w key g t n T s k b (r T.i)) :
    Ends U w Q key g t (fun x u _ => u.1 = s ∧ Noted' C N x.2 ∧ Judged T n (r T.i) (X.crew n) x.1 ∧ ∀ j ∈ X.crew n \ C, ∃ r, u.2.2.proved j (.inr (n, r)) ≠ none)
      (accounts (player T) (X.crew n) (fun j => .inr (n, r j)) N) (s, K, O) b := by
  have claim (j) (hj : j ∈ X.crew n \ C) : statedOf (routes g).low s K j (.inr (n, r j)) = some (J.account n j (r j)) := if_pos (held j hj)
  have adm (j) (hj : j ∈ X.crew n \ C) := room j (mem_sdiff.1 hj).1
  obtain ⟨j₀, a₀, c₀⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := X.crew n) (by have : p.T ≤ #(X.crew n) := fine.ok.crews n; have := fine.ok.holders; have : #C ≤ p.f := fine.card ▸ card_le_card fine.sub; omega)
  have stands := (kept_zero fine ok kept known (claim j₀ (mem_sdiff.2 ⟨a₀, c₀⟩))).1
  refine ends_then (ends_gather' (fun u j => u.2.2.proved j) (I := fun u b' => u.1 = s ∧ u.2.1 = K ∧ u.2.2.fixed = some k ∧ b'.key = b.key) (A := fun j o => o (.inr (n, r j)) = none)
    (B := fun j x o => o (.inr (n, r j)) ≠ none ∧ ∃ σ, x = some ((told U w key g t s k j (.inr (n, r j)) (J.account n j (r j))).map (·.1), σ) ∧
      J.Y.Γ.checks (b.key j).1 (signedText g j (.inr (n, r j)) (J.account n j (r j)) (told U w key g t s k j (.inr (n, r j)) (J.account n j (r j)))) σ)
    (c := fun _ j => if j = T.i then T.account (.inr (n, r T.i)) else none) (N := N) (fun _ => rfl) ?_ ⟨rfl, rfl, fix, rfl⟩ fun j _ => new j _) ?_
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
  have loop (l : List p.Party) (mem : ∀ j ∈ l, j ∈ X.crew n) (D : Finset p.Party) (x : (p.Party → Option Prop) × J.Net (player T).σ) (i : Noted' C N x.2 ∧ Judged T n (r T.i) D x.1) :
      Ends U w Q key g t (fun x u _ => u = (s, K, O') ∧ Noted' C N x.2 ∧ Judged T n (r T.i) (D ∪ l.toFinset) x.1)
        (l.foldlM (fun x j => (m j).elim (pure x) fun y => (fun v => (update x.1 j v.1, v.2)) <$> Knit.verdict (player T) j (.inr (n, r j)) y x.2) x) (s, K, O') b' := by
    induction l generalizing D x with
    | nil => exact ends_pure ⟨rfl, by simpa using i⟩
    | cons j l ih =>
      have e : D ∪ (j :: l).toFinset = insert j D ∪ l.toFinset := by ext; simp
      have hj := mem j List.mem_cons_self
      have rest := ih (fun y hy => mem y (List.mem_cons_of_mem _ hy)) (insert j D)
      have here : x.2.Stands (.inr (n, r j)) := by rw [Net.Stands, i.1.1, i.1.2.1]; exact at' j
      have step {v : Prop} (h : Judged T n (r T.i) (insert j D) (update x.1 j (some v))) {y} (e : Ends U w Q key g t (fun z u b'' => z = (some v, { x.2 with off := x.2.off ∪ C }) ∧
          u = (s, K, O') ∧ b'' = b') (Knit.verdict (player T) j (.inr (n, r j)) y x.2) (s, K, O') b') :
          Ends U w Q key g t (fun x u _ => u = (s, K, O') ∧ Noted' C N x.2 ∧ Judged T n (r T.i) (insert j D ∪ l.toFinset) x.1)
            ((fun v => (update x.1 j v.1, v.2)) <$> Knit.verdict (player T) j (.inr (n, r j)) y x.2 >>= fun x => l.foldlM (fun x j => (m j).elim (pure x) fun y =>
              (fun v => (update x.1 j v.1, v.2)) <$> Knit.verdict (player T) j (.inr (n, r j)) y x.2) x) (s, K, O') b' := by
        refine ends_seq (ends_map (e.mono fun _ _ _ q => ?_))
        rw [q.1, q.2.1, q.2.2]
        exact rest _ ⟨⟨i.1.1, i.1.2.1, i.1.2.2.1, union_subset i.1.2.2.2 subset_union_right⟩, h⟩
      rw [List.foldlM_cons, e]
      by_cases c : j ∈ C
      · have old (y) (hy : y ∈ insert j D \ C) : y ∈ D \ C := mem_sdiff.2 ⟨(mem_insert.1 (mem_sdiff.1 hy).1).resolve_left fun q => (mem_sdiff.1 hy).2 (q ▸ c), (mem_sdiff.1 hy).2⟩
        rw [none' j (mem_inter.2 ⟨hj, c⟩)]
        by_cases q : j = T.i
        · subst q
          rw [if_pos rfl]
          cases z : T.account (.inr (n, r T.i)) with
          | none => exact rest x ⟨i.1, fun y hy => i.2.1 y (old y hy), i.2.2.1, fun _ a => (a z).elim⟩
          | some y =>
            obtain ⟨next, e₅, pass, off⟩ := odd y z
            obtain ⟨y, σ⟩ := y
            obtain rfl := e₅
            rw [Option.elim_some]
            refine step (v := False) ⟨fun y hy => ?_, fun y hy a => ?_, fun _ _ => update_self ..⟩
              ((judged fine ok (fun _ _ _ _ => rfl) here e₃ stands (room _ hj) (far _) (e₄ ▸ pass)).mono fun _ _ _ q => ⟨q.1.trans (by rw [eq_false off]), q.2⟩)
            · exact (update_of_ne (fun q : y = T.i => (mem_sdiff.1 hy).2 (q ▸ c)) ..).trans (i.2.1 y (old y hy))
            · exact (update_of_ne (a.resolve_right fun q => nomatch z.symm.trans q) ..).trans (i.2.2.1 y hy a)
        · rw [if_neg q]
          exact rest x ⟨i.1, fun y hy => i.2.1 y (old y hy), i.2.2.1, fun a => i.2.2.2 ((mem_insert.1 a).resolve_left fun o => q o.symm)⟩
      have hj' := mem_sdiff.2 ⟨hj, c⟩
      obtain ⟨-, σ, e, pass⟩ := got j hj'
      have z := kept_zero fine ok kept known (claim j hj')
      have ne {y} (hy : y ∈ C) : y ≠ j := fun q => c (q ▸ hy)
      rw [e, Option.elim_some]
      refine step (v := True) ⟨fun y hy => ?_, fun y hy a => (update_of_ne (ne hy) ..).trans (i.2.2.1 y hy a), fun a d => (update_of_ne (ne hi) ..).trans
        (i.2.2.2 ((mem_insert.1 a).resolve_left (ne hi)) d)⟩ (cleared fine ok (fun _ _ _ _ => rfl) here e₃ z.1 (adm j hj') (z.2 _) (far _) (e₄ ▸ pass))
      by_cases q : y = j
      · subst q; exact update_self ..
      · exact (update_of_ne q ..).trans (i.2.1 y (by simpa [q] using hy))
  refine (loop _ (fun _ => mem_toList.1) ∅ (fun _ => none, N) ⟨⟨rfl, rfl, Iff.rfl, subset_union_left⟩, by simp, fun _ _ _ => rfl, by simp⟩).mono ?_
  rintro x _ _ ⟨rfl, a, c⟩
  exact ⟨rfl, a, by simpa using c, fun j hj => ⟨_, (got j hj).1⟩⟩

variable {μ : J.R.Masks} {G : J.R.Ground} {L : Finset Name} {N : J.Net (player T).σ}
/-- What the steps of a run keep, and what a step of `j` changes. -/
abbrev Still (key : Key) (n : Name) (μ : J.R.Masks) (G : J.R.Ground) (L : Finset Name) (O : J.Oath C) (b : Keys J.Y) (u : State J C) (b' : Keys J.Y) : Prop :=
  Before key n μ G L (outOf u.1) ∧ u.2.2 = O ∧ b' = b
abbrev mine (n : Name) (u : State J C) (j : p.Party) := (Run.own n (outOf u.1) j, u.2.1 j n)
theorem ask' {z : J.R.Extra C} {u : State J C} {P : z.Val → State J C → Keys J.Y → Prop} (k : ∀ a x, z = .inl (.name (a, x)) → u.1.1.2.1.offers a ≠ none)
    (e : P ((fixedOf w g).g z) u b) : Ends U w Q key g t P (Knit.chain z) u b := by
  obtain ⟨⟨⟨s, T, br⟩, τ, ⟨⟩⟩, K, O⟩ := u
  exact ends_map (on_turn (Run.on_ask k e))
theorem split {j} (hj : j ∈ X.crew n) : j ∈ X.crew n ∩ C ∨ j ∈ X.crew n \ C := by by_cases c : j ∈ C <;> simp [hj, c]
/-- The list fails at all honest preparers, and the accounts end in an event on a late cheater, or on `i` as named if it gives an account. -/
theorem closed' (fine : X.Fine C U.1 ε) (ok : J.Ok C) (hi : T.i ∈ X.crew n ∩ C) (far : ∀ S, Far g S) (signs : ∀ j ∉ C, Signs b j) {k} (fix : O.fixed = some k)
    (new : ∀ j c, O.proved j c = none) {y : J.Dossier C} (room : ∀ j ∈ X.crew n, Allowed C (J.account n j (y.record j))) (at' : ∀ r, N.Stands (.inr (n, r)))
    (off : ∑ l ∈ X.crew n, (y.list l).1 () ≠ 0) {u : State J C} (odd : ∀ s K, Knitting.Kept U w key (routes g).low s K → Before key n μ G L (outOf s) → Odd U w key g t n T s k b (y.record T.i))
    (kept : Knitting.Kept U w key (routes g).low u.1 u.2.1) (still : Still key n μ G L O b u b) (held : ∀ j ∈ X.crew n \ C, u.2.1 j n = some (y.record j) ∧
      (Run.own n (outOf u.1) j).1 = some (y.view, .committed) ∧ (Run.own n (outOf u.1) j).2.2 = .ready ∧ ∃ x ρ, (Run.own n (outOf u.1) j).2.1 y.view.last = some x ∧ x.root = some ρ ∧
        ¬ x.listed ∧ ¬ x.gone ∧ y.list j = (x.m, x.salt) ∧ x.frame = ⟨X.crew n, univ, y.view.name⟩) :
    Ends U w Q key g t (fun r u _ => (if T.account (.inr (n, y.record T.i)) = none then ∃ j ∈ X.crew n ∩ C, r.1 = some (j, false) else r.1 = some (T.i, true)) ∧ r.2.off ⊆ N.off ∪ C ∧
      (r.2.stalled ↔ N.stalled) ∧ Before key n μ G L (outOf u.1) ∧ ∀ j ∈ X.crew n \ C, ∃ r, u.2.2.proved j (.inr (n, r)) ≠ none) (closing (player T) n y N) u b := by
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
  unfold Knit.closing
  refine ends_then ((loop _ (nodup_toList _) u still rfl fun j hj => (held j (mem_toList.1 hj)).2).and (ends_kept fine _ kept)) ?_
  rintro _ ⟨s, K, O'⟩ _ ⟨⟨⟨st, e₁, rfl⟩, e₂⟩, kept'⟩
  dsimp only at e₁ e₂ kept' ⊢
  subst O' K
  rw [if_neg off]
  refine ends_then (accounted fine ok (mem_inter.1 hi).2 room (fun _ => at' _) kept' (by rw [show s.1.2.1.known = _ from st.1.known]; nofun) fix new
    (fun j hj => (held j hj).1) far signs (odd s _ kept' st)) ?_
  rintro ⟨r, M⟩ v _ ⟨e, noted', ⟨good, none', bad⟩, given'⟩
  dsimp only at noted' good none' bad ⊢
  have cheat {j} (hj : j ∈ X.crew n) (q : r j ≠ some True) : j ∈ C := by_contra fun c => q (good j (mem_sdiff.2 ⟨hj, c⟩))
  have named {j} : j ∈ {j ∈ X.crew n | ∃ t ∈ r j, ¬ t} ↔ j = T.i ∧ T.account (.inr (n, y.record T.i)) ≠ none := by
    refine ⟨fun q => ?_, fun ⟨e, c⟩ => e ▸ mem_filter.2 ⟨(mem_inter.1 hi).1, False, bad (mem_inter.1 hi).1 c, id⟩⟩
    obtain ⟨hj, x, hx, c⟩ := mem_filter.1 q
    have := none' j (cheat hj fun o => by rw [o] at hx; cases hx; exact c trivial)
    exact ⟨by_contra fun o => (nomatch (this (.inl o)).symm.trans hx), fun o => nomatch (this (.inr o)).symm.trans hx⟩
  have late {j} (q : j ∈ {j ∈ X.crew n | r j = none}) : j ∈ X.crew n ∩ C := mem_inter.2 ⟨(mem_filter.1 q).1, cheat (mem_filter.1 q).1 fun o => nomatch o.symm.trans (mem_filter.1 q).2⟩
  have some' : T.i ∈ {j ∈ X.crew n | ∃ t ∈ r j, ¬ t} ∪ {j ∈ X.crew n | r j = none} := by
    by_cases c : T.account (.inr (n, y.record T.i)) = none
    exacts [mem_union_right _ (mem_filter.2 ⟨(mem_inter.1 hi).1, none' _ (mem_inter.1 hi).2 (.inr c)⟩), mem_union_left _ (named.2 ⟨rfl, c⟩)]
  refine ends_pure ⟨?_, union_subset noted'.2.2.2 fun j hj => mem_union_right _ ?_, ?_, e ▸ st, given'⟩
  · split_ifs with c
    · have a : ¬ {j ∈ X.crew n | ∃ t ∈ r j, ¬ t}.Nonempty := fun ⟨_, o⟩ => (named.1 o).2 c
      have d : {j ∈ X.crew n | r j = none}.Nonempty := ⟨_, (mem_union.1 some').resolve_left fun q => a ⟨_, q⟩⟩
      exact ⟨_, late (min'_mem _ d), (dif_neg a).trans (dif_pos d)⟩
    · have a : {j ∈ X.crew n | ∃ t ∈ r j, ¬ t}.Nonempty := ⟨_, named.2 ⟨rfl, c⟩⟩
      exact (dif_pos a).trans (by rw [(named.1 (min'_mem _ a)).1])
  · exact (mem_union.1 hj).elim (fun q => (named.1 q).1 ▸ (mem_inter.1 hi).2) fun q => (mem_inter.1 (late q)).2
  · exact (or_iff_left (ne_empty_of_mem some')).trans noted'.2.2.1
end Failing

end RobustTables.Witness.Knitted

import Sylvanite.Proof.Impl.Tokens.ClientStore
import Sylvanite.Spec.Tokens.Gate
import Sylvanite.Proof.Math.Tokens.Bis
/-! What the keeper and the untranslated code do for one action. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok.Gt
open Sylvanite.Tok Sylvanite.Tok.Gate Cl Final Final.Model machine

def On (r : U8) (a : Action) : Prop := a = .Read r ∨ ∃ x y, a = .Swap r x y

theorem read_ans (k s r) (h : Shared.Kept r) (fault : Option Bool) :
    Shared.Answers k s (.Read r) (if fault.isSome then .Failed .Store else ofBytes (s.get k r)) s := by
  split
  · exact .fail ..
  · simp only [ofBytes, Option.bind_some, toVec]
    split
    · exact .read h (by simp [bytesV, Function.comp_def])
    · exact .fail ..

theorem swap_ans (k s r x y) (h : Shared.Kept r) (fault : Option Bool) :
    Shared.Answers k s (.Swap r x y) (if fault.isSome then .Failed .Store else .Flag (decide (s.get k r = bytesV x.val)))
      (if decide (s.get k r = bytesV x.val) && fault != some false then s.put k r (bytesV y.val) else s) := by
  by_cases e : s.get k r = bytesV x.val <;> rcases fault with _ | _ | _ <;> simp only [e, decide_true, decide_false]
  · exact .swap h e.symm (.inl rfl)
  · exact .fail ..
  · exact .swap h e.symm (.inr ⟨_, rfl⟩)
  · exact .miss fun q => e q.symm
  · exact .fail ..
  · exact .fail ..

structure Kept (l : Limits) (ideal : Bool) (s : Keeper) (o : Seen) (a : Action) (ev : Event) (s' : Keeper) : Prop where
  objs : s'.objs = s.objs
  count : (On 3#u8 a ∧ ∀ k (t : Shared.Store), t.failures = s.count o.user →
      ∃ t', Shared.Answers k t a ev t' ∧ t'.wallet = t.wallet ∧ t'.failures = s'.count o.user) ∨
    ¬ On 3#u8 a ∧ s'.count = s.count
  other : ∀ j ≠ o.user, s'.count j = s.count j ∧ s'.clock j = s.clock j
  clock : if swap3 a ∧ ¬ o.drawn then s.clock o.user ≤ o.time + l.skew ∧ s'.clock o.user = max (s.clock o.user) o.time
    else s'.clock o.user = s.clock o.user
  sealed : s'.sealed = s.sealed ∨ ∃ t, a = .Seal t ∧ s'.sealed = bytesV t.val :: s.sealed
  check : ideal → ∀ t u, a = .Check t u → ev = .Flag true → bytesV t.val ∈ s.sealed

theorem answer_kept {l ideal s o ev fault a ev' s'} (h : answer l ideal s o ev fault (redact a) = some (ev', s')) :
    Kept l ideal s o a ev' s' := by
  cases a
  case Read r =>
    cases h
    refine ⟨rfl, ?_, fun _ _ => ⟨rfl, rfl⟩, by simp [swap3], .inl rfl, nofun⟩
    by_cases e : r = 3#u8
    · subst e
      exact .inl ⟨.inl rfl, fun k t ht => ⟨t, ht ▸ read_ans k t 3#u8 (.inr rfl) fault, rfl, ht⟩⟩
    · exact .inr ⟨by simpa [On] using e, rfl⟩
  case Swap r x y =>
    by_cases e : r = 3#u8
    · subst e
      simp only [redact, answer, show ¬ (3#u8 = 2#u8) by decide, if_false, ne_eq, not_true_eq_false] at h
      split at h
      · cases h
      rename_i q
      cases h
      refine ⟨rfl, .inl ⟨.inr ⟨_, _, rfl⟩, fun k t ht => ⟨_, by rw [← ht]; exact swap_ans k t 3#u8 x y (.inr rfl) fault, ?_, ?_⟩⟩,
        fun j hj => ⟨?_, ?_⟩, ?_, .inl rfl, nofun⟩
      · split <;> rfl
      · change _ = (if decide (s.count o.user = _) && _ then _ else _ : ℕ → _) _
        rw [show t.get k 3#u8 = s.count o.user from ht]
        split
        · simp [Shared.Store.put]
        · exact ht
      · dsimp only; split <;> simp [hj]
      · dsimp only; split <;> simp [hj]
      · cases d : o.drawn <;> simp [swap3, d] at q ⊢
        exact q
    · have : (ev', s') = (ev, s) := by
        simp only [redact] at h
        split at h <;> simp only [answer, ne_eq, e, not_false_eq_true, if_true, Option.some.injEq] at h <;> exact h.symm
      cases this
      exact ⟨rfl, .inr ⟨by simpa [On] using e, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, by simp [swap3, e], .inl rfl, nofun⟩
  case Check t u =>
    cases h
    refine ⟨rfl, .inr ⟨by simp [On], rfl⟩, fun _ _ => ⟨rfl, rfl⟩, by simp [swap3], .inl rfl, ?_⟩
    rintro i _ _ ⟨⟩ e
    by_contra n
    split at e
    · cases e
    · rename_i q; exact q ⟨i, e, n⟩
  case Seal t =>
    cases h
    exact ⟨rfl, .inr ⟨by simp [On], rfl⟩, fun _ _ => ⟨rfl, rfl⟩, by simp [swap3], .inr ⟨_, rfl, rfl⟩, nofun⟩
  all_goals
    cases h
    exact ⟨rfl, .inr ⟨by simp [On], rfl⟩, fun _ _ => ⟨rfl, rfl⟩, by simp [swap3], .inl rfl, nofun⟩

def passive : Action → Bool | .Read _ | .Swap .. | .Check .. => true | _ => false

structure Done (w : World) (o : Obj) (ev : Event) (a : Action) (ev' : Event) (w' : World) (o' : Obj) : Prop where
  objs : w'.objs = w.objs
  same : o'.cfg = o.cfg ∧ o'.mem = o.mem ∧ o'.pos = o.pos ∧ o'.wallet = o.wallet
  wallet : (On 2#u8 a ∧ ∀ k (t : Shared.Store), t.wallet k = w.wallets o.wallet →
      ∃ t', Shared.Answers k t a ev' t' ∧ t'.failures = t.failures ∧ t'.wallet k = w'.wallets o.wallet ∧
        ∀ i ≠ k, t'.wallet i = t.wallet i) ∨
    ¬ On 2#u8 a ∧ w'.wallets = w.wallets ∧ (passive a → ev' = ev)
  other : ∀ j ≠ o.wallet, w'.wallets j = w.wallets j
  checked : w.checked ⊆ w'.checked
  valid : ∀ key pk s, a = .Validate key pk → ev' = .Bytes s → bytesV key.val ∈ w'.checked
  rejected : w'.rejected = w.rejected ∨ w'.rejected = w.rejected + 1 ∧ ∀ c, Runs.Failure c (a, ev')
  gated : w'.gated = w.gated ∨ ∃ key s, a = .Load key s ∧ bytesV key.val ∉ w.checked

variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}

theorem bis_all {α β} {Φ : β → β → Prop} (c : Comp Q R α) (f g : α → β) (h : ∀ a, Φ (f a) (g a)) :
    Bis Φ (f <$> c) (g <$> c) := (Bis.refl c).map fun a _ e => e ▸ h a

/-- Loading and starting do not depend on the limit and reject nothing. -/
theorem clients_quiet (lim) (q : Cli (List Final.Bytes)) (h : ∀ j r, q ≠ .finish j r) (s) :
    Bis (fun x y => x = y ∧ x.2.rejected = s.rejected) (hon (M := M) (S.clients lim q s)) (hon (S.clients ⊤ q s)) := by
  rcases q with (_ | _) | _ | _
  · simp only [Scheme.clients, hon_bind]; exact .same _ fun _ => .pure ⟨rfl, rfl⟩
  · simp only [Scheme.clients]; split
    · exact .pure ⟨rfl, rfl⟩
    · simp only [hon_bind]; exact .same _ fun _ => .pure ⟨rfl, rfl⟩
  · simp only [Scheme.clients]; split
    · simp only [hon_bind]; exact .same _ fun _ => .pure ⟨rfl, rfl⟩
    · exact .pure ⟨rfl, rfl⟩
  · exact absurd rfl (h _ _)

theorem clients_finish {lim : ℕ∞} (j r) (s : S.Clients) (h : s.rejected < lim) :
    Bis (fun x y => x = y ∧ x.2.rejected ≤ s.rejected + if x.1.2.isSome then 0 else 1)
      (hon (M := M) (S.clients lim (.finish j r) s)) (hon (S.clients ⊤ (.finish j r) s)) := by
  simp only [Scheme.clients]; split
  · rw [if_neg h.not_ge, if_neg (ENat.coe_lt_top _).not_ge]
    simp only [hon_bind]; exact .same _ fun _ => .pure ⟨rfl, le_rfl⟩
  · exact .pure ⟨rfl, Nat.le_add_right ..⟩

theorem perform_done {lim : ℕ∞} (w : World) (o ev fault a) (s : S.Clients) (hs : s.rejected ≤ w.rejected)
    (hl : ∀ r, a = .Finalize r → w.rejected < lim) :
    Bis (fun x y => x = y ∧ Done w o ev a x.1.2.1 x.1.2.2.1 x.1.2.2.2 ∧ x.2.rejected ≤ x.1.2.2.1.rejected)
      (serve (S.clients lim) (perform (M := M) lim w o ev fault a) s)
      (serve (S.clients ⊤) (perform ⊤ w o ev fault a) s) := by
  have plain : ∀ ev', ¬ On 2#u8 a → (passive a → ev' = ev) → (∀ key pk s, a = .Validate key pk → ev' ≠ .Bytes s) →
      Done w o ev a ev' w o := fun _ h1 h2 h3 =>
    ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, .inr ⟨h1, rfl, h2⟩, fun _ _ => rfl, fun _ => id, fun _ _ _ a b => absurd b (h3 _ _ _ a),
      .inl rfl, .inl rfl⟩
  cases a <;> simp only [perform]
  case Read r =>
    refine .pure ⟨rfl, ?_⟩
    by_cases e : r = 2#u8
    · subst e
      exact ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, .inl ⟨.inl rfl, fun k t ht => ⟨t, ht ▸ read_ans k t 2#u8 (.inl rfl) fault, rfl, ht, fun _ _ => rfl⟩⟩,
        fun _ _ => rfl, fun _ => id, nofun, .inl rfl, .inl rfl⟩, hs⟩
    · rw [if_pos e]; exact ⟨plain _ (by simpa [On] using e) (fun _ => rfl) nofun, hs⟩
  case Swap r x y =>
    refine .pure ⟨rfl, ?_⟩
    by_cases e : r = 2#u8
    · subst e
      rw [if_neg (not_not.2 rfl)]
      dsimp only
      have A := fun k t => swap_ans k t 2#u8 x y (.inl rfl) fault
      by_cases q : (decide (w.wallets o.wallet = bytesV x.val) && fault != some false) = true
      · rw [if_pos q]
        refine ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, .inl ⟨.inr ⟨_, _, rfl⟩, fun k t ht => ?_⟩, fun j hj => by simp [hj], fun _ => id,
          nofun, .inl rfl, .inl rfl⟩, hs⟩
        have := A k t
        rw [show t.get k 2#u8 = _ from ht, if_pos q] at this
        exact ⟨_, this, rfl, by simp [Shared.Store.put], fun i q => by simp [Shared.Store.put, q]⟩
      · rw [if_neg q]
        refine ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, .inl ⟨.inr ⟨_, _, rfl⟩, fun k t ht => ?_⟩, fun j hj => rfl, fun _ => id,
          nofun, .inl rfl, .inl rfl⟩, hs⟩
        have := A k t
        rw [show t.get k 2#u8 = _ from ht, if_neg q] at this
        exact ⟨_, this, rfl, ht, fun _ _ => rfl⟩
    · rw [if_pos e]; exact ⟨plain _ (by simpa [On] using e) (fun _ => rfl) nofun, hs⟩
  case Random n =>
    split
    · exact .pure ⟨rfl, plain _ (by simp [On]) nofun nofun, hs⟩
    simp only [serve_map, serve_coin, Functor.map_map]
    exact bis_all _ _ _ fun _ => ⟨rfl, plain _ (by simp [On]) nofun nofun, hs⟩
  case Validate ref pk =>
    simp only [serve_bind, serve_call]
    refine (clients_quiet S lim _ (fun _ _ h => by cases h) s).bind ?_
    rintro ⟨⟨l, r⟩, s'⟩ _ ⟨rfl, e⟩
    refine .pure ⟨rfl, ?_⟩
    dsimp only at e ⊢
    split
    · exact ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, .inr ⟨by simp [On], rfl, nofun⟩, fun _ _ => rfl, fun _ => id, nofun,
        .inl rfl, .inl rfl⟩, e ▸ hs⟩
    · exact ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, .inr ⟨by simp [On], rfl, nofun⟩, fun _ _ => rfl,
        List.subset_cons_self _ _, by rintro _ _ _ ⟨⟩ _; exact .head _, .inl rfl, .inl rfl⟩, e ▸ hs⟩
  case Load ref sh =>
    simp only [serve_bind, serve_call]
    refine (clients_quiet S lim _ (fun _ _ h => by cases h) s).bind ?_
    rintro ⟨⟨l, r⟩, s'⟩ _ ⟨rfl, e⟩
    have g : (w.gated || decide (bytesV ref.val ∉ w.checked)) = w.gated ∨
        ∃ key s, Action.Load ref sh = .Load key s ∧ bytesV key.val ∉ w.checked := by
      by_cases q : bytesV ref.val ∈ w.checked
      · exact .inl (by simp [q])
      · exact .inr ⟨_, _, rfl, q⟩
    refine .pure ⟨rfl, ?_⟩
    dsimp only at e ⊢
    split <;> exact ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, .inr ⟨by simp [On], rfl, nofun⟩, fun _ _ => rfl, fun _ => id, nofun,
      .inl rfl, g⟩, e ▸ hs⟩
  case Blind xs tag =>
    split
    · exact .pure ⟨rfl, plain _ (by simp [On]) nofun nofun, hs⟩
    split
    · exact .pure ⟨rfl, plain _ (by simp [On]) nofun nofun, hs⟩
    · simp only [serve_bind, serve_call]
      refine (clients_quiet S lim _ (fun _ _ h => by cases h) s).bind ?_
      rintro ⟨⟨l, r⟩, s'⟩ _ ⟨rfl, e⟩
      exact .pure ⟨rfl, ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, .inr ⟨by simp [On], rfl, nofun⟩, fun _ _ => rfl, fun _ => id, nofun,
        .inl rfl, .inl rfl⟩, e ▸ hs⟩
  case Finalize resp =>
    have hl := hl _ rfl
    split
    · exact .pure ⟨rfl, plain _ (by simp [On]) nofun nofun, hs⟩
    · simp only [serve_bind, serve_call]
      refine (clients_finish S _ _ s ((Nat.cast_le.2 hs).trans_lt hl)).bind ?_
      rintro ⟨⟨l, r⟩, s'⟩ _ ⟨rfl, e⟩
      simp only [hl.not_ge, (ENat.coe_lt_top w.rejected).not_ge, decide_false, Bool.or_false]
      refine .pure ⟨rfl, ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, .inr ⟨by simp [On], rfl, nofun⟩, fun _ _ => rfl, fun _ => id, nofun,
        ?_, .inl rfl⟩, e.trans (Nat.add_le_add_right hs _)⟩
      cases r
      · exact .inr ⟨rfl, fun _ => nofun⟩
      · exact .inl rfl
  all_goals exact .pure ⟨rfl, plain _ (by simp [On]) (fun _ => rfl) nofun, hs⟩

end Sylvanite.Impl.Tok.Gt

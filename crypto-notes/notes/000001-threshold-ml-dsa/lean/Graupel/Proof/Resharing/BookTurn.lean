import Graupel.Proof.Resharing.Book
import Graupel.Proof.Resharing.BookPaths
/-! # Graupel across resharing: a change within one run keeps what holds of all runs -/
noncomputable section
namespace Graupel.Reshare.Runs
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.Out (hashed drawn Hid)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {P P' P'' : Past L}
  {core core' core'' : Seat L → Core E L} {l l' : Trace E L} {v v' v'' : Vault L kem.CT} {table : Table}
  {Begun Begun' : Seat L → ℕ → Prop} {s : Seat L} {r : ℕ} {c' : Core E L}

/-- What stays from one state to a later one. -/
structure After (P : Past L) (core : Seat L → Core E L) (v : Vault L kem.CT) (P' : Past L) (core' : Seat L → Core E L)
    (v' : Vault L kem.CT) : Prop where
  (later : Later P P' v v') (stay : Stay core core')
  kept : ∀ s, (core s).held.isSome → (v'.ring s).held = (v.ring s).held ∧ (v'.ring s).rid = (v.ring s).rid
  nonce : ∀ s r x, P.nonce s r = some x → P'.nonce s r = some x
/-- The past differs in the run r of s alone. -/
def Near (s : Seat L) (r : ℕ) (P P' : Past L) : Prop := ∀ s' r', ¬ (s' = s ∧ r' = r) →
  P'.nonce s' r' = P.nonce s' r' ∧ P'.joined s' r' = P.joined s' r' ∧ P'.view s' r' = P.view s' r'
theorem Near.refl : Near s r P P := fun _ _ _ => ⟨rfl, rfl, rfl⟩
variable (C) in
/-- A value was read under a stored key at its place, or as a stream under the key that the new party holds. -/
def Fair (P : Past L) (core : Seat L → Core E L) (v : Vault L kem.CT) (e : Read L kem.CT) : Prop :=
  (∃ s ∉ C, (core s).held.isSome ∧ ∃ j x, Reading s (v.ring s) (.sign j x) e) ∨ ∃ d lo hi pad s r o,
    e.1 = .point d lo hi pad ∧ e.2.2 = none ∧ P.joined s r = some (o, d) ∧ o.me = hi ∧ (v.ring s).made r lo = .inr e.2.1
theorem Fair.after {e} (h : Fair C P core v e) (a : After P core v P' core' v') : Fair C P' core' v' e := by
  rcases h with ⟨s, hs, held, j, x, rd⟩ | ⟨d, lo, hi, pad, s, r, o, x, y, j, me, key⟩
  · obtain ⟨st, e⟩ := Option.isSome_iff_exists.1 held
    obtain ⟨st', e', -⟩ := a.stay s st e
    refine .inl ⟨s, hs, Option.isSome_iff_exists.2 ⟨_, e'⟩, j, x, ?_⟩
    unfold Reading at *
    rwa [(a.kept s held).1, (a.kept s held).2]
  · exact .inr ⟨d, lo, hi, pad, s, r, o, x, y, (a.later.joined _ _ _ j).1, me, by rwa [(a.later.joined _ _ _ j).2]⟩

theorem Book.turn (B : Book F C P core l v table Begun) (near : Near s r P P') (within : Within s r v v')
    (runs : l.runs ⊆ l'.runs) (base : l.base ⊆ l'.base) (begun : ∀ s r, Begun s r → Begun' s r)
    (seat : c'.seat = (core s).seat ∧ c'.table = (core s).table) (other : ∀ r' ≠ r, c'.runs r' = (core s).runs r')
    (nonce : P'.nonce s r = P.nonce s r ∨
      P.nonce s r = none ∧ ∃ x, P'.nonce s r = some x ∧ Begun' s r ∧ .inr x ∈ l'.runs ∧ .inr x ∉ l.runs)
    (idle : P'.nonce s r = none → c'.runs r = .idle ∧ P'.joined s r = none)
    (joined : P'.joined s r = P.joined s r ∧ (v'.ring s).made r = (v.ring s).made r ∨ P.joined s r = none ∧ ∃ o d,
      P'.joined s r = some (o, d) ∧ Valid C s o ∧ (∃ u, Ran F l' o.q d u ∧ u o.me = P'.nonce s r) ∧
      ∀ k, (o.q.Keyed o.me k → (((v'.ring s).made r k).isRight ↔ o.q.seat k ∉ C)) ∧
        (¬ o.q.Keyed o.me k → (v'.ring s).made r k = (v.ring s).made r k))
    (view : P'.view s r = P.view s r ∨ P.view s r = none ∧ ∃ w o d b, P'.view s r = some w ∧ P'.joined s r = some (o, d) ∧
      128 ≤ o.me.val ∧ Listed F l' (.view d b) w)
    (tags : ∀ e ∈ v'.sent, e ∈ v.sent ∨ (∃ o, P'.joined s r = some (o, e.2.rid) ∧ o.me = e.2.sender) ∧ (128 ≤ e.2.sender.val → ∃ o k, P'.joined s r = some (o, e.2.rid) ∧ o.me = e.2.sender ∧
      e.2.lo = min o.me k ∧ e.2.hi = max o.me k ∧ (v'.ring s).made r k = .inr e.1 ∧
      (e.2.name = .weights → P'.view s r = some e.2.view)))
    (stage : Later P P' v v' → Stay core (update core s c') → Tie F C P' (update core s c') l' v' s r (c'.runs r))
    (held : c'.held.map (·.secrets) = (core s).held.map (·.secrets) ∧ (v'.ring s).held = (v.ring s).held ∧
        (v'.ring s).rid = (v.ring s).rid ∨ (core s).held = none ∧ ((v'.ring s).held s.2).isRight ∧
      (Later P P' v v' → ∀ st ∈ c'.held, Holds F C P' l' v' table s st.secrets))
    (tasks : ∀ h t, .task h t ∈ l'.base → .task h t ∈ l.base ∨ s ∉ C ∧ ∃ st ∈ c'.held, st.secrets.handle = h)
    (fresh : ∀ T N r k, .inl (.committee T N r k) ∈ l'.runs → .inl (.committee T N r k) ∈ l.runs)
    (names : c'.names = (core s).names := by rfl) :
    Book F C P' (update core s c') l' v' table Begun' ∧ After P core v P' (update core s c') v' := by
  have made {s' r'} (n : ¬ (s' = s ∧ r' = r)) : (v'.ring s').made r' = (v.ring s').made r' ∧
      (v'.ring s').sent r' = (v.ring s').sent r' := by
    by_cases e : s' = s
    · subst e; exact (within.mine r' fun u => n ⟨rfl, u⟩).symm
    · rw [within.ring s' e]; exact ⟨rfl, rfl⟩
  have later : Later P P' v v' := by
    refine ⟨fun s' r' x e => ?_, fun s' r' x e => ?_⟩ <;> by_cases n : s' = s ∧ r' = r
    · obtain ⟨rfl, rfl⟩ := n
      exact joined.elim (fun u => ⟨u.1.trans e, u.2⟩) fun u => absurd (u.1.symm.trans e) nofun
    · exact ⟨(near _ _ n).2.1.trans e, (made n).1⟩
    · obtain ⟨rfl, rfl⟩ := n
      exact view.elim (·.trans e) fun u => absurd (u.1.symm.trans e) nofun
    · exact (near _ _ n).2.2.trans e
  have stay : Stay core (update core s c') := fun s' st e => by
    by_cases n : s' = s
    · subst n
      rw [update_self]
      rcases held with u | u
      · have := u.1
        rw [show (core s').held = some st from e] at this
        exact Option.map_eq_some_iff.1 this
      · exact absurd (u.1.symm.trans e) nofun
    · rw [update_of_ne n]; exact ⟨st, e, rfl⟩
  have kept (s') (e : (core s').held.isSome) : (v'.ring s').held = (v.ring s').held ∧ (v'.ring s').rid = (v.ring s').rid := by
    by_cases n : s' = s
    · subst n; exact held.elim (·.2) fun u => by simp [u.1] at e
    · rw [within.ring s' n]; exact ⟨rfl, rfl⟩
  have mono (s' r' x) (e : P.nonce s' r' = some x) : P'.nonce s' r' = some x := by
    by_cases n : s' = s ∧ r' = r
    · obtain ⟨rfl, rfl⟩ := n
      exact nonce.elim (·.trans e) fun u => absurd (u.1.symm.trans e) nofun
    · exact (near _ _ n).1.trans e
  have old {s' r' x} (e : P'.nonce s' r' = some x) : P.nonce s' r' = some x ∨
      s' = s ∧ r' = r ∧ Begun' s r ∧ .inr x ∈ l'.runs ∧ .inr x ∉ l.runs := by
    by_cases n : s' = s ∧ r' = r
    · obtain ⟨rfl, rfl⟩ := n
      rcases nonce with u | ⟨-, y, u, z⟩
      · exact .inl (u ▸ e)
      · cases u.symm.trans e; exact .inr ⟨rfl, rfl, z⟩
    · exact .inl ((near _ _ n).1 ▸ e)
  have was {s' r' x} (e : P'.joined s' r' = some x) : P.joined s' r' = some x ∨ s' = s ∧ r' = r ∧ P.joined s r = none := by
    by_cases n : s' = s ∧ r' = r
    · obtain ⟨rfl, rfl⟩ := n
      exact joined.elim (fun u => .inl (u.1.symm.trans e)) fun u => .inr ⟨rfl, rfl, u.1⟩
    · exact .inl ((near _ _ n).2.1 ▸ e)
  have run (s' r') (n : ¬ (s' = s ∧ r' = r)) : (update core s c' s').runs r' = (core s').runs r' := by
    by_cases e : s' = s
    · subst e; rw [update_self]; exact other r' fun u => n ⟨rfl, u⟩
    · rw [update_of_ne e]
  refine ⟨⟨fun s' => ?_, fun s' hs => ?_, base B.sharing, fun s' r' x e => ?_, fun s' r' e => ?_, fun s₁ r₁ s₂ r₂ x a b => ?_,
    fun s' r' o d e => ?_, fun s' r' k e => ?_, fun s' r' w e => ?_, fun e m new => ?_, fun e m => ?_, fun s' r' => ?_, fun s' hs st e => ?_,
    fun h t m => ?_, fun s' => ?_, fun _ _ _ _ _ _ _ a b => B.one _ _ _ _ _ _ _ (fresh _ _ _ _ a) (fresh _ _ _ _ b)⟩, later, stay, kept, mono⟩
  · by_cases n : s' = s
    · subst n; rw [update_self, seat.1, seat.2]; exact B.seat _
    · rw [update_of_ne n]; exact B.seat _
  · by_cases n : s' = s
    · subst n
      exact ⟨within.hk ▸ (B.hid _ hs).1, held.elim (fun u => u.2.1 ▸ (B.hid _ hs).2) (·.2.1)⟩
    · rw [within.ring _ n]; exact B.hid _ hs
  · rcases old e with u | ⟨rfl, rfl, u, w, -⟩
    · exact ⟨begun _ _ (B.begun _ _ _ u).1, runs (B.begun _ _ _ u).2⟩
    · exact ⟨u, w⟩
  · by_cases n : s' = s ∧ r' = r
    · obtain ⟨rfl, rfl⟩ := n; rw [update_self]; exact idle e
    · rw [run _ _ n, (near _ _ n).2.1]; exact B.idle _ _ ((near _ _ n).1 ▸ e)
  · rcases old a with u | ⟨rfl, rfl, -, -, u⟩ <;> rcases old b with w | ⟨rfl, rfl, -, -, w⟩
    exacts [B.apart _ _ _ _ _ u w, (w (B.begun _ _ _ u).2).elim, (u (B.begun _ _ _ w).2).elim, ⟨rfl, rfl⟩]
  · rcases was e with u | ⟨rfl, rfl, u⟩
    · obtain ⟨x, ⟨n, y, z⟩, k⟩ := B.joined _ _ _ _ u
      refine ⟨x, ⟨n, y.mono runs, ?_⟩, by rwa [(later.joined _ _ _ u).2]⟩
      cases q : P.nonce s' r' with
      | none => exact absurd ((B.idle _ _ q).2.symm.trans u) nofun
      | some t => rw [z, q, mono _ _ _ q]
    · rcases joined with j | ⟨-, o', d', j, x, y, z⟩
      · exact absurd ((j.1.trans u).symm.trans e) nofun
      · cases j.symm.trans e; exact ⟨x, y, fun k => (z k).1⟩
  · have back (q : (v'.ring s').made r' k = (v.ring s').made r' k) : ∃ o d, P'.joined s' r' = some (o, d) ∧ o.q.Keyed o.me k :=
      let ⟨o, d, j, x⟩ := B.made s' r' k (q ▸ e); ⟨o, d, (later.joined _ _ _ j).1, x⟩
    by_cases n : s' = s ∧ r' = r
    · obtain ⟨rfl, rfl⟩ := n
      rcases joined with j | ⟨-, o, d, j, -, -, z⟩
      · exact back (congrFun j.2 k)
      · by_cases q : o.q.Keyed o.me k
        exacts [⟨o, d, j, q⟩, back ((z k).2 q)]
    · exact back (congrFun (made n).1 k)
  · have back (q : P.view s' r' = some w) : ∃ o d b, P'.joined s' r' = some (o, d) ∧ 128 ≤ o.me.val ∧ Listed F l' (.view d b) w :=
      let ⟨o, d, b, j, x, y⟩ := B.view _ _ _ q; ⟨o, d, b, (later.joined _ _ _ j).1, x, y.mono runs⟩
    by_cases n : s' = s ∧ r' = r
    · obtain ⟨rfl, rfl⟩ := n
      rcases view with j | ⟨-, w', o, d, b, j, z⟩
      · exact back (j ▸ e)
      · cases j.symm.trans e; exact ⟨o, d, b, z⟩
    · exact back ((near _ _ n).2.2 ▸ e)
  · rcases tags e m with u | u
    · obtain ⟨s', r', o, k, j, a, b, c, d, f⟩ := B.tags e u new
      exact ⟨s', r', o, k, (later.joined _ _ _ j).1, a, b, c, by rwa [(later.joined _ _ _ j).2], fun n => later.view _ _ _ (f n)⟩
    · exact ⟨s, r, u.2 new⟩
  · rcases tags e m with u | u
    · obtain ⟨s', r', o, j, a⟩ := B.senders e u
      exact ⟨s', r', o, (later.joined _ _ _ j).1, a⟩
    · exact ⟨s, r, u.1⟩
  · by_cases n : s' = s ∧ r' = r
    · obtain ⟨rfl, rfl⟩ := n; rw [update_self]; exact stage later stay
    · rw [run _ _ n]
      exact (B.stage s' r').later later stay runs (near _ _ n).1 (near _ _ n).2.1 (near _ _ n).2.2 (made n).2
  · have back {st₀ : State E} (q : st₀ ∈ (core s').held) : Holds F C P' l' v' table s' st₀.secrets :=
      have k := kept s' (Option.isSome_iff_exists.2 ⟨_, q⟩); (B.held s' hs _ q).later later runs k.2 k.1
    by_cases n : s' = s
    · subst n
      rw [update_self] at e
      rcases held with u | u
      · have := u.1.symm
        rw [show c'.held = some st from e] at this
        obtain ⟨st₀, a, b⟩ := Option.map_eq_some_iff.1 this
        exact (show st₀.secrets = st.secrets from b) ▸ back a
      · exact u.2.2 later st e
    · rw [update_of_ne n] at e; exact back e
  · rcases tasks h t m with u | ⟨hs, u⟩
    · obtain ⟨s', hs, st, a, b⟩ := B.tasks h t u
      obtain ⟨st', x, y⟩ := stay s' st a
      exact ⟨s', hs, st', x, y ▸ b⟩
    · exact ⟨s, hs, by rwa [update_self]⟩
  · by_cases n : s' = s
    · subst n; rw [update_self, names]; exact (B.titled _).mono runs
    · rw [update_of_ne n]; exact (B.titled _).mono runs
end Graupel.Reshare.Runs

import Gyre.Keyed.Quantum.Proof.FollowBase
/-! # Follows: tools on walks and on the relation -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}

section Walk
variable {T : Table p π} {z : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop} {m : Mem p π} {b : Book p.N π}
theorem walk_pure (a : α) (l) : walk T z ν inlaid m (pure a) b l = pure (a, b, l) := rfl
theorem Gives.walk {c : Code p π α} {a A} (h : Gives T z ν inlaid m b c a A) (l) :
    ∃ l', After T l l' A ∧ ∀ (β : Type) (f : α → Code p π β), walk T z ν inlaid m (c >>= f) b l = walk T z ν inlaid m (f a) b l' := by
  obtain ⟨l', e, s⟩ := h l
  exact ⟨l', s, fun β f => by unfold Lifted.walk at *; rw [serve_seq, e]; rfl⟩
theorem walk_closed (c : Shut α) (f : α → Code p π β) (l) :
    walk T z ν inlaid m (closed c >>= f) b l = c >>= fun a => walk T z ν inlaid m (f a) b l := by
  induction c with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x => exact x.elim
theorem closed_self (c : Shut α) : closed c = c := by
  induction c with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x => exact x.elim
theorem walk_signOn (enc) {i : Party p} (hi : i ∉ p.C) (u x) (f : _ → Code p π β) (l) :
    walk T z ν inlaid m (signOn enc i u x >>= f) b l = π.sig.sign (z.id i).2 (enc (u, T.hash x)) >>= fun σ =>
      walk T z ν inlaid m (f σ) { b with signed := (i, enc (u, T.hash x)) :: b.signed } ((x, T.hash x) :: l) := by
  unfold walk signOn use hash ask
  simp only [serve_seq, serve_call, hostC, service, serveWith, if_neg hi, closed_self, pure_bind, bind_map_left, Functor.map_map]; rfl
theorem sieve_other (Γ H E) (m : Mem p π) {mv : Move p π} (h : match mv with | .pass .. | .take .. | .disclose .. => False | _ => True) :
    sieve Γ H E m mv = pure mv := by
  unfold sieve
  split; swap; · rfl
  split; swap; · rfl
  split; · rfl
  split <;> first | exact h.elim | rfl
end Walk

variable {T : Table p π} {z : Seeds p.N π} {ω : Late.Draws (kinds p π)} {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)}
theorem find_map {A B C : Type} {l : List A} {l' : List B} {f : A → C} {g : B → C} (e : l.map f = l'.map g) (q : C → Bool) :
    (l.find? fun a => q (f a)).map f = (l'.find? fun a => q (g a)).map g := by
  have h₁ := List.find?_map (f := f) (p := q) (l := l); have h₂ := List.find?_map (f := g) (p := q) (l := l')
  exact h₁.symm.trans (e ▸ h₂)
theorem Rel.stored (R : Rel T z ω u v) (i a) : (v.1.state.stored i a).map (fun k => (k.party, k.name, k.rho, k.t)) =
    (u.1.state.stored i a).map fun k => (k.party, k.name, k.rho, k.t) := by
  refine find_map (f := fun k : Share p => (k.party, k.name, k.rho, k.t)) (g := fun k : Share p => (k.party, k.name, k.rho, k.t)) ?_
    fun c => c.1 = i ∧ c.2.1 = a
  have := R.shares
  generalize u.1.state.disk = l, v.1.state.disk = l' at this
  induction this with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, ih, h]
theorem Rel.late_stored (R : Rel T z ω u v) (i a) : (v.2.stored i a).map (fun k => (k.party, k.name, k.rho, k.t, k.s1)) =
    (u.1.state.stored i a).map fun k => (k.party, k.name, k.rho, k.t, k.s1) := by
  unfold Late.State.stored State.stored; convert find_map R.disk fun c => c.1 = i ∧ c.2.1 = a
theorem Says.more {l l' : Log p π} {sid d a} (h : Says l sid d a) (s : l ⊆ l') : Says l' sid d a := by
  cases a
  exacts [h.imp fun _ a => ⟨s a.1, a.2⟩, h.imp fun _ => .imp fun _ a => ⟨s a.1, s a.2⟩, s h]
theorem Twins.disk {c} {l l' : Log p π} {s s' x y} (h : Twins c l s x y) (e : s'.disk = s.disk) (w : l ⊆ l') : Twins c l' s' x y :=
  { h with
    key := by rw [← h.key]; unfold Late.State.key Late.State.stored; rw [e]
    said := h.said.imp fun _ _ a => a.imp fun _ a => ⟨a.1, a.2.more w⟩ }
theorem padKey_congr (ν i) (m m' : Mem p π) (x sid j) : padKey T z ν i m x sid j = padKey T z ν i m' x sid j := by
  unfold padKey; rw [rd_congr T z ν i (m' := m') _ (fun _ _ _ _ h => by cases h), rd_congr T z ν i (m := m) (m' := m') _ fun _ _ _ _ h => by cases h]
theorem Rel.shadow (R : Rel T z ω u v) {n : ℕ} {x} (h : u.1.state.procs[n]? = some x) :
    ∃ a b c, v.1.state.procs[n]? = some { x with s1 := a, mine := b, points := c } := by
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have l := R.shadows.length_eq
  exact ⟨_, _, _, (List.getElem?_eq_getElem (l ▸ hn)).trans (congrArg some (List.forall₂_iff_get.1 R.shadows |>.2 n hn (l ▸ hn)))⟩
theorem append_one {A : Type} {l : List A} {a x} {n : ℕ} (h : (l ++ [a])[n]? = some x) : l[n]? = some x ∨ n = l.length ∧ x = a := by
  rcases lt_trichotomy n l.length with c | c | c
  · exact .inl (by rwa [List.getElem?_append_left c] at h)
  · subst c; exact .inr ⟨rfl, by simpa using h.symm⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h
theorem append_old {A : Type} {l : List A} {a x} {n : ℕ} (h : l[n]? = some x) : (l ++ [a])[n]? = some x := by
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]

variable {enc : Use × Digest → Bytes} {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
theorem moveAt_plain (mv : Move p π) (h : match mv with | .deal .. | .disclose .. | .pass .. | .take .. => False | _ => True) (m l) :
    onT T (moveAt 3 z ω enc mat Γ H E mv m l) = (fun y => (y.1.1, { m with state := y.1.2, book := y.2.1 }, y.2.2)) <$>
      walk T z (nth ω.2) True m (drive enc mat Γ H E z.public mv m.state) m.book l := by
  rw [← eq_self (3 : Stage)]
  have e := onT_inside T z (nth ω.2) ((3 : Stage) = 3) m (drive enc mat Γ H E z.public mv m.state) l
  have s := sieve_other Γ H E m (mv := mv) (by cases mv <;> trivial)
  unfold moveAt
  split
  · exact h.elim
  unfold onT at e ⊢
  rw [via_map, if_neg (by decide), s, pure_bind, e, Functor.map_map]
  congr 1; funext y
  rename_i mv _ _ _ _
  rw [if_neg (by cases mv <;> simp at h ⊢)]
theorem shadowed_plain (mv : Move p π) (h : match mv with | .disclose .. | .pass .. | .take .. => False | _ => True) (m : Mem p π) (ν s l)
    (f : _ → Outer p π β) : sim T ω mat Γ H E (run z m (do drive enc mat Γ H E z.public (← sieve Γ H E m mv) m.state) ν >>= f) s =
      walk (cut T s) z ν True m (drive enc mat Γ H E z.public mv m.state) m.book l >>= fun y => sim T ω mat Γ H E (f (y.1, y.2.1)) s := by
  rw [sieve_other Γ H E m (by cases mv <;> trivial), pure_bind, sim_bind, sim_run T z ω mat Γ H E m _ ν s l, bind_map_left]
/-- A change of flags and of the book on both sides. -/
theorem Rel.flags (R : Rel T z ω u v) {f : Bool} {bk l l₂} (s : u.2 ⊆ l) :
    Rel T z ω ({ u.1 with state := { u.1.state with forged := f }, book := bk }, l)
      ({ v.1 with state := { v.1.state with forged := f }, book := bk }, { v.2 with log := l₂ }) :=
  { R with
    state := by rw [R.state], book := rfl
    procs := fun n x h => (R.procs n x h).imp fun _ a => ⟨a.1, a.2.disk rfl s⟩
    pads := fun n x y a b c d e i hi => (R.pads n x y a b c d e i hi).trans (padKey_congr ..)
    names := fun k hk => (R.names k hk).imp fun _ => .imp fun _ a => ⟨s a.1, s a.2⟩ }
theorem sim_signOn {i : Party p} (hi : i ∉ p.C) (m : Mem p π) (w x ν s) (f : _ → Outer p π β) :
    sim T ω mat Γ H E (run z m (signOn enc i w x) ν >>= f) s = π.sig.sign (z.id i).2 (enc (w, T.hash x)) >>= fun σ =>
      sim T ω mat Γ H E (f (σ, { m.book with signed := (i, enc (w, T.hash x)) :: m.book.signed })) s := by
  rw [sim_bind, sim_run T z ω mat Γ H E m _ ν s [], ← bind_pure (signOn ..), walk_signOn enc hi]
  simp only [walk_pure, _root_.map_bind, LawfulMonad.bind_assoc, map_pure, pure_bind]; rfl
end Gyre.Keyed.Typed.Lifted

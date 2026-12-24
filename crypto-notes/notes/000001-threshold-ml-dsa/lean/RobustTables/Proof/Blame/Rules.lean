import RobustTables.Proof.Blame.Tools

/-! # Blame with accounts as messages: rules for code that runs alike -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
open MoulinCores (coupled_seq coupled_binds)

section General
variable {Z σ τ α β ε : Type} {V : Z → Type}
/-- Two hosts, and a bad event on the left side that stays. -/
structure Pair' (V : Z → Type) (σ τ : Type) where
  (left : (x : Z) → σ → PMF (V x × σ)) (right : (x : Z) → τ → PMF (V x × τ)) (Bad : σ → Prop)
  stays : ∀ x s, Bad s → ∀ r ∈ (left x s).support, Bad r.2
variable (H : Pair' V σ τ)
/-- The code gives one result under both hosts, unless the bad event comes. -/
def Twin (pre : σ → τ → Prop) (c : Prog Z V α) (post : α → σ → τ → Prop) : Prop :=
  ∀ s t, pre s t → Coupled (fun r r' => H.Bad r.2 ∨ r.1 = r'.1 ∧ post r.1 r.2 r'.2) 1 0 (lawWith H.left c s) (lawWith H.right c t)
/-- The relation after code that may end with an event. -/
def orElse (ok : α → σ → τ → Prop) (err : σ → τ → Prop) : Except ε α → σ → τ → Prop | .ok a => ok a | .error _ => err
/-- The same for code that may end with an event, after which `err` holds. -/
def Twins (pre : σ → τ → Prop) (c : ExceptT ε (Prog Z V) α) (ok : α → σ → τ → Prop) (err : σ → τ → Prop) : Prop := Twin H pre c.run (orElse ok err)
variable {H} {I I' E : σ → τ → Prop} {J J' : α → σ → τ → Prop} {K : β → σ → τ → Prop}
namespace Twin
theorem mono {c : Prog Z V α} (h : Twin H I c J) (a : ∀ s t, I' s t → I s t) (b : ∀ x s t, J x s t → J' x s t) : Twin H I' c J' := fun s t i =>
  (h s t (a s t i)).mono (fun _ _ r => r.imp_right fun e => ⟨e.1, b _ _ _ e.2⟩) le_rfl le_rfl
theorem pure {a : α} (h : ∀ s t, I s t → J a s t) : Twin H I (Pure.pure a) J := fun s t i => .pure (.inr ⟨rfl, h s t i⟩)
theorem bind {c : Prog Z V α} {f : α → Prog Z V β} (h : Twin H I c J) (k : ∀ a, Twin H (J a) (f a) K) : Twin H I (c >>= f) K := fun s t i =>
  until_bind H.stays (h s t i) fun r r' e => by rw [← e.1]; exact k r.1 r.2 r'.2 e.2
/-- A fact on the result that reads no state. -/
theorem given {P : Prop} {c : Prog Z V α} (h : P → Twin H I c J) : Twin H (fun s t => P ∧ I s t) c J := fun s t i => h i.1 s t i.2
theorem draw (l : PMF β) {k : β → Prog Z V α} (h : ∀ b, Twin H I (k b) J) : Twin H I (.draw l k) J := fun s t i => coupled_binds l fun b _ => h b s t i
theorem sample (l : PMF α) : Twin H I (Common.sample l) fun _ => I := draw l fun _ => pure fun _ _ => id
theorem map {c : Prog Z V α} {f : α → β} (h : Twin H I c fun a => K (f a)) : Twin H I (f <$> c) K := by
  rw [← bind_pure_comp]; exact h.bind fun _ => pure fun _ _ => id
theorem ite {q : Prop} [Decidable q] {c c' : Prog Z V α} (h : q → Twin H I c J) (h' : ¬ q → Twin H I c' J) : Twin H I (if q then c else c') J := by
  split; exacts [h ‹_›, h' ‹_›]
theorem each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, Twin H I (f i) fun _ => I) : Twin H I (Common.each n f) fun _ => I := by
  induction n with
  | zero => exact pure fun _ _ => id
  | succ n ih => rw [each_succ]; exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => pure fun _ _ => id
theorem mapM {f : β → Prog Z V α} {l : List β} (h : ∀ b ∈ l, Twin H I (f b) fun _ => I) : Twin H I (l.mapM f) fun _ => I := by
  induction l with
  | nil => exact pure fun _ _ => id
  | cons b l ih => rw [List.mapM_cons]; exact (h b (by simp)).bind fun _ => (ih fun c hc => h c (by simp [hc])).bind fun _ => pure fun _ _ => id
/-- Code whose calls each keep the relation. -/
theorem safely {ok : Z → Prop} {P : α → Prop} (h : ∀ x, ok x → Twin H I (call x) fun _ => I) {c : Prog Z V α} (s : Safely ok P c) :
    Twin H I c fun a s t => P a ∧ I s t := by
  induction c with
  | ret a => exact pure fun _ _ i => ⟨s, i⟩
  | draw l k ih => exact draw l fun b => ih b (s b)
  | ask x k ih => exact (h x s.1).bind (f := k) fun r => ih r (s.2 r)
end Twin
namespace Twins
theorem mono {c : ExceptT ε (Prog Z V) α} {E' : σ → τ → Prop} (h : Twins H I c J E) (a : ∀ s t, I' s t → I s t) (b : ∀ x s t, J x s t → J' x s t)
    (e : ∀ s t, E s t → E' s t) : Twins H I' c J' E' := Twin.mono h a fun x s t => by cases x; exacts [e s t, b _ s t]
theorem pure {a : α} (h : ∀ s t, I s t → J a s t) : Twins (ε := ε) H I (Pure.pure a) J E := Twin.pure h
theorem throw {e : ε} (h : ∀ s t, I s t → E s t) : Twins H I (MonadExcept.throw e) J E := Twin.pure (J := orElse J E) (a := Except.error e) h
theorem bind {c : ExceptT ε (Prog Z V) α} {f : α → ExceptT ε (Prog Z V) β} (h : Twins H I c J E) (k : ∀ a, Twins H (J a) (f a) K E) : Twins H I (c >>= f) K E := by
  unfold Twins
  rw [ExceptT.run_bind]
  exact Twin.bind h fun a => by cases a; exacts [Twin.pure fun _ _ => id, k _]
theorem given {P : Prop} {c : ExceptT ε (Prog Z V) α} (h : P → Twins H I c J E) : Twins H (fun s t => P ∧ I s t) c J E := Twin.given h
theorem lift {c : Prog Z V α} (h : Twin H I c J) : Twins (ε := ε) H I (ExceptT.lift c) J E := Twin.map (f := Except.ok) (K := orElse J E) h
theorem ite {q : Prop} [Decidable q] {c c' : ExceptT ε (Prog Z V) α} (h : q → Twins H I c J E) (h' : ¬ q → Twins H I c' J E) :
    Twins H I (if q then c else c') J E := by
  split; exacts [h ‹_›, h' ‹_›]
theorem mapM {f : β → ExceptT ε (Prog Z V) α} {l : List β} (h : ∀ b ∈ l, Twins H I (f b) (fun _ => I) E) : Twins H I (l.mapM f) (fun _ => I) E := by
  induction l with
  | nil => exact pure fun _ _ => id
  | cons b l ih => rw [List.mapM_cons]; exact (h b (by simp)).bind fun _ => (ih fun c hc => h c (by simp [hc])).bind fun _ => pure fun _ _ => id
theorem forM {f : β → ExceptT ε (Prog Z V) Unit} {l : List β} (h : ∀ b ∈ l, Twins H I (f b) (fun _ => I) E) : Twins H I (l.forM f) (fun _ => I) E := by
  induction l with
  | nil => exact pure fun _ _ => id
  | cons b l ih => exact (h b (by simp)).bind fun _ => ih fun c hc => h c (by simp [hc])
/-- One relation after both kinds of end. -/
theorem run {c : ExceptT ε (Prog Z V) α} (h : Twins H I c (fun _ => E) E) : Twin H I c.run fun _ => E := Twin.mono h (fun _ _ => id) fun x _ _ => by
  cases x <;> exact id
theorem of_run {c : ExceptT ε (Prog Z V) α} (h : Twin H I c.run fun _ => E) : Twins H I c (fun _ => E) E := Twin.mono h (fun _ _ => id) fun x _ _ => by
  cases x <;> exact id
end Twins
end General

variable {C' : Finset p.Party} {Q : ℕ} {key : Key} {g : Fns Y C} {Z : Y.Cheats C} {b : Keys Y}
/-- A bad event of the simulated run stays along each order. -/
theorem order_stays (h : ∀ x (u : Sim Y C) r u', Step C' Q key g x u r u' → u.Bad → u'.Bad) (x) (σ : Left' Z) (e : σ.2.Bad) :
    ∀ r ∈ (simOrder C' Q key Z g x σ).support, r.2.2.Bad := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact lawWith_inv (Inv := Sim.Bad) (fun x u e r hr => h x u r.1 r.2 hr e) _ e y hy
variable (b) in
/-- The two runs as a pair of hosts for orders. -/
def orderPair (h : ∀ x (u : Sim Y C) r u', Step C' Q key g x u r u' → u.Bad → u'.Bad) :
    Pair' (Two (fun _ : Bytes => Out) (Order.Reply (X := X))) (Left' Z) (Right' C' g Z b) :=
  ⟨simOrder C' Q key Z g, idealOrder C' Q key Z g b, fun σ => σ.2.Bad, order_stays h⟩
theorem alike_iff (h : ∀ x (u : Sim Y C) r u', Step C' Q key g x u r u' → u.Bad → u'.Bad) {α : Type} {pre} {c : X.Office α} {post} :
    Alike C' Q key g Z b pre c post ↔ Twin (orderPair b h) pre c post := .rfl
theorem Near.mono {D D' : ℤ} {u : Sim Y C} {v : Ideal X} (h : Near D u v) (e : D ≤ D') : Near D' u v :=
  ⟨h.state, h.hash, h.tries, h.others.trans (by omega)⟩
/-- Fewer moves to spare, and no list. -/
theorem Tied.weaken {l l' : Option (Listing p)} {k k' : ℕ} {σ τ} (h : Tied C' key g Z b l k σ τ) (e : k' ≤ k) (e' : ∀ x ∈ l', x ∈ l) : Tied C' key g Z b l' k' σ τ :=
  ⟨h.inv, h.ready, h.near.mono (by omega), h.own, h.held, h.front, h.named, h.off, fun x hx => h.laid x (e' x hx)⟩
theorem Tied.base {l : Option (Listing p)} {k : ℕ} {σ τ} (h : Tied C' key g Z b l k σ τ) : Tied C' key g Z b none 0 σ τ := h.weaken (Nat.zero_le _) nofun

/-! ## Parts of the coordinator -/
section Parts
variable {σ τ α : Type} {H : Pair' (Two (fun _ : Bytes => Out) (Order.Reply (X := X))) σ τ} {I E : σ → τ → Prop}
theorem twins_raise (e : Event p) (h : ∀ s t, I s t → E s t) : Twins H I (raise e) (fun _ s t => e.all = ∅ ∧ I s t) E :=
  .ite (fun _ => .throw h) fun n => .pure fun _ _ i => ⟨not_nonempty_iff_eq_empty.1 n, i⟩
theorem twins_raise' (e : Event p) (h : ∀ s t, I s t → E s t) : Twins H I (raise e) (fun _ => I) E := (twins_raise e h).mono (fun _ _ => id) (fun _ _ _ i => i.2) fun _ _ => id
theorem twins_does {c : X.Office α} {J} (h : Twin H I c J) : Twins H I (Firm.does c) J E := .lift h
theorem twins_orders {x : X.Order} {J} (h : Twin H I (order x) J) : Twins H I (orders x) J E := .lift h
/-- A round. After it all parties have answered. -/
theorem twins_round {S : Finset p.Party} {r : X.Round} {J : (p.Party → Option r.Answer) → σ → τ → Prop} {K : σ → τ → Prop} (h : Twin H I (order (.round S r)) J)
    (err : ∀ a s t, J a s t → E s t) (ok : ∀ a s t, (∀ j ∈ S, a j ≠ none) → J a s t → K s t) : Twins H I (round S r) (fun _ => K) E :=
  (twins_orders h).bind fun a => (twins_raise _ (err a)).bind fun _ => .pure fun s t i => ok a s t (fun j hj n => by
    have := i.1
    simp only [Event.all, empty_union, filter_eq_empty_iff] at this
    exact this hj n) i.2
theorem twins_round' {S : Finset p.Party} {r : X.Round} {K : σ → τ → Prop} (h : Twin H I (order (.round S r)) fun _ => K) (err : ∀ s t, K s t → E s t) :
    Twins H I (round S r) (fun _ => K) E := twins_round h (fun _ => err) fun _ _ _ _ => id
theorem twin_verdicts {S : Finset p.Party} {c} (h : Twin H I (order (.account S c)) fun _ => I) : Twin H I (verdicts S c) fun _ => I := .map h
theorem twins_accounts {S : Finset p.Party} {c} (h : Twin H I (order (.account S c)) fun _ => I) (err : ∀ s t, I s t → E s t) :
    Twins H I (accounts S c) (fun _ => I) E := (twins_does (twin_verdicts h)).bind fun _ => twins_raise' _ err
end Parts

end RobustTables.Blame

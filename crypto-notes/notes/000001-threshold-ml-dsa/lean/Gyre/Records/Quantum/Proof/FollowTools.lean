import Gyre.Records.Quantum.Proof.FollowBase
/-! # Follows: tools on walks and on the relation -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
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
theorem forall₂_find {A B : Type} {R : A → B → Prop} {l : List A} {l' : List B} (h : List.Forall₂ R l l') {q : A → Bool} {q' : B → Bool}
    (e : ∀ a b, R a b → q a = q' b) : (l.find? q = none ∧ l'.find? q' = none) ∨ ∃ a b, l.find? q = some a ∧ l'.find? q' = some b ∧ R a b := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons a b _ _ r _ ih =>
    rw [List.find?_cons, List.find?_cons, ← e a b r]
    cases q a
    exacts [ih, .inr ⟨a, b, rfl, rfl, r⟩]
/-- The shadow stores what game 3 stores, but for the shares. -/
theorem Rel.stored (R : Rel T z ω u v) (i a) : (v.1.state.stored i a).map (·.1) = (u.1.state.stored i a).map (·.1) :=
  find_map (f := fun k : Held p π × Vec 5 Fq => k.1) (g := fun k : Held p π × Vec 5 Fq => k.1) R.shares fun c => c.party = i ∧ c.name = a
theorem Rel.stored_cases (R : Rel T z ω u v) (i a) : (u.1.state.stored i a = none ∧ v.2.stored i a = none) ∨
    ∃ k k', u.1.state.stored i a = some k ∧ v.2.stored i a = some k' ∧ Paired k k' :=
  forall₂_find R.disk fun _ _ r => by rw [r.party, r.name]; congr
theorem Rel.late_stored (R : Rel T z ω u v) {i a k} (h : u.1.state.stored i a = some k) : ∃ k', v.2.stored i a = some k' ∧ Paired k k' := by
  rcases R.stored_cases i a with e | ⟨k₁, k', e₁, e₂, r⟩
  · cases h.symm.trans e.1
  · cases h.symm.trans e₁; exact ⟨k', e₂, r⟩
theorem Rel.stored_late (R : Rel T z ω u v) {i a k'} (h : v.2.stored i a = some k') : ∃ k, u.1.state.stored i a = some k ∧ Paired k k' := by
  rcases R.stored_cases i a with e | ⟨k, k₁, e₁, e₂, r⟩
  · cases h.symm.trans e.2
  · cases h.symm.trans e₂; exact ⟨k, e₁, r⟩
theorem find_stored (s : State p π) (i a) : find (s.disk.map (·.1)) i a = (s.stored i a).map (·.1) := List.find?_map
theorem find_prefix {A : Type} {l l' : List A} (h : l <+: l') {q : A → Bool} {a} (e : l.find? q = some a) : l'.find? q = some a := by
  obtain ⟨d, rfl⟩ := h; rw [List.find?_append, e]; rfl
theorem Says.more {l l' : Log p π} {sid d a} (h : Says l sid d a) (s : l ⊆ l') : Says l' sid d a := by
  cases a
  exacts [h.imp fun _ a => ⟨s a.1, a.2⟩, h.imp fun _ => .imp fun _ a => ⟨s a.1, s a.2⟩, s h]
theorem gift_grow {s s' : Late.State (kinds p π)} (g : s.gifts <+: s'.gifts) {i sid V w} (h : s.gift i sid V = some w) : s'.gift i sid V = some w := by
  obtain ⟨a, ha, e⟩ := Option.map_eq_some_iff.1 h
  exact Option.map_eq_some_iff.2 ⟨a, find_prefix g ha, e⟩
/-- Twins stay twins while the late game stores more shares and keeps more vectors. -/
theorem Twins.grow {l l' : Log p π} {s s' x y} (h : Twins l s x y) (e : s.disk <+: s'.disk) (g : s.gifts <+: s'.gifts) (w : l ⊆ l') :
    Twins l' s' x y :=
  { h with
    share := by
      rw [← h.share]; unfold Late.State.share
      cases hn : y.job.name with
      | none => rfl
      | some a =>
        obtain ⟨k, hk, -⟩ := h.line a hn
        have : s'.stored y.party a = some k := find_prefix e hk
        rw [Option.bind_some, Option.bind_some, this, Option.mem_def.1 hk]
    line := fun a ha => let ⟨k, hk, r⟩ := h.line a ha; ⟨k, find_prefix e hk, r⟩
    said := h.said.imp fun _ _ a => a.imp fun _ a => ⟨a.1, a.2.more w⟩
    gave := fun a ha b hb V d hd => let ⟨_, q⟩ := Option.isSome_iff_exists.1 (h.gave a ha b hb V d hd)
      Option.isSome_iff_exists.2 ⟨_, gift_grow g q⟩ }
theorem Twins.disk {l l' : Log p π} {s s' x y} (h : Twins l s x y) (e : s'.disk = s.disk) (g : s'.gifts = s.gifts) (w : l ⊆ l') :
    Twins l' s' x y := h.grow (e ▸ List.prefix_refl _) (g ▸ List.prefix_refl _) w
theorem rd_half_dealt (ν i) {m m' : Mem p π} (k sid a b) (h : m.Dealt sid a ↔ m'.Dealt sid a) :
    rd T z ν i m (.half k sid a b) = rd T z ν i m' (.half k sid a b) := by
  unfold rd look; simp only [if_true, h]
theorem padKey_dealt (ν i) {m m' : Mem p π} (x : Proc p π) (sid j) (h : m.Dealt sid (x.num x.party) ↔ m'.Dealt sid (x.num x.party))
    (h' : m.Dealt sid (x.num j) ↔ m'.Dealt sid (x.num j)) : padKey T z ν i m x sid j = padKey T z ν i m' x sid j := by
  unfold padKey; rw [rd_half_dealt ν i _ _ _ _ h, rd_half_dealt ν i _ _ _ _ h']
theorem padKey_congr (ν i) (m m' : Mem p π) (x sid j) (h : m.dealt = m'.dealt := by rfl) : padKey T z ν i m x sid j = padKey T z ν i m' x sid j :=
  padKey_dealt ν i x sid j (by unfold Mem.Dealt; rw [h]) (by unfold Mem.Dealt; rw [h])
/-- Each process that has dealt has a later form with its party, task and batch. -/
def Later (L L' : List (Proc p π)) : Prop :=
  ∀ x ∈ L, ∀ b ∈ x.batch, ∃ y ∈ L', y.party = x.party ∧ y.duty = x.duty ∧ y.batch = some b ∧ (Told x → Told y)
theorem Later.refl (L : List (Proc p π)) : Later L L := fun x h _ hb => ⟨x, h, rfl, rfl, hb, id⟩
theorem Later.append (L L' : List (Proc p π)) : Later L (L ++ L') := fun x h _ hb => ⟨x, List.mem_append_left _ h, rfl, rfl, hb, id⟩
theorem Later.set {L : List (Proc p π)} {n : ℕ} {x y} (hx : L[n]? = some x) (e₁ : y.party = x.party) (e₂ : y.duty = x.duty)
    (e₃ : ∀ b ∈ x.batch, y.batch = some b) (e₄ : Told x → Told y) : Later L (L.set n y) := fun w hw b hb => by
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hw
  have ln := (List.getElem?_eq_some_iff.1 hx).1
  by_cases e : k = n
  · subst e; cases hk.symm.trans hx
    exact ⟨y, List.mem_of_getElem? (i := k) (by simp [ln]), e₁, e₂, e₃ b hb, e₄⟩
  · exact ⟨w, List.mem_of_getElem? (i := k) (by rw [List.getElem?_set_ne (Ne.symm e)]; exact hk), rfl, rfl, hb, id⟩
theorem Marked.later {L L' : List (Proc p π)} {k k'} (h : Marked L k k') (g : Later L L') : Marked L' k k' :=
  { h with
    job := by
      obtain ⟨x, hx, e, r⟩ := h.job
      obtain ⟨b, hb, e'⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨y, hy, -, e₂, e₃, -⟩ := g x hx b hb
      exact ⟨y, hy, by rw [e₃]; exact congrArg some e', e₂ ▸ r⟩ }
theorem Handed.later {m m' : Mem p π} {g} (h : Handed z m g) (G : Later m.state.procs m'.state.procs) (e : m'.gifts = m.gifts) :
    Handed z m' g := by
  obtain ⟨x, ⟨hx, e₀, e₁⟩, hj, ht, hg⟩ := h
  obtain ⟨b, hb, e'⟩ := Option.map_eq_some_iff.1 e₁
  obtain ⟨y, hy, e₂, e₃, e₄, e₅⟩ := G x hx b hb
  refine ⟨y, ⟨hy, e₂.trans e₀, by rw [e₄]; exact congrArg some e'⟩, e₃ ▸ hj, e₅ ht, ?_⟩
  unfold Proc.num sent at *
  rw [e, e₂, e₃, hg]
theorem Rel.first_later (R : Rel T z ω u v) {L} (G : Later u.1.state.procs L) : List.Forall₂ (Marked L) u.1.state.first v.2.first :=
  R.first.imp fun _ _ h => h.later G
theorem told_append {x y : Proc p π} {V W : Seen p} (hx : x.seen = some V) (hy : y.seen = some W) (h : V.rest ⊆ W.rest) : Told x → Told y :=
  fun ⟨_, hV, q⟩ => ⟨W, hy, h (by cases hx.symm.trans hV; exact q)⟩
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
theorem noted_state (m : Mem p π) (mv) : (noted z Γ H E m mv).state = m.state ∧ (noted z Γ H E m mv).book = m.book := by
  unfold noted
  split; swap; · exact ⟨rfl, rfl⟩
  split; swap; · exact ⟨rfl, rfl⟩
  split <;> exact ⟨rfl, rfl⟩
theorem noted_other (m : Mem p π) {mv : Move p π} (h : ∀ n, mv ≠ .release n) : noted z Γ H E m mv = m := by
  cases mv <;> first | rfl | exact (h _ rfl).elim
/-- A change of the book and of the lists on both sides. -/
theorem Rel.flags (R : Rel T z ω u v) {bk l l₂} (s : u.2 ⊆ l) :
    Rel T z ω ({ u.1 with book := bk }, l) ({ v.1 with book := bk }, { v.2 with log := l₂ }) :=
  { R with
    book := rfl
    procs := fun n x h => (R.procs n x h).imp fun _ a => ⟨a.1, a.2.disk rfl rfl s⟩
    pads := fun n x y a b c d V e i hi hc => (R.pads n x y a b c d V e i hi hc).trans (padKey_congr ..) }
variable [Inhabited π.kem.EK]
/-- A move that needs no sieve runs on the memory with the shares noted. -/
theorem moveAt_noted (mv : Move p π) (h : match mv with | .deal .. | .disclose .. | .pass .. | .take .. => False | _ => True) (m l) :
    onT T (moveAt 3 z ω enc mat Γ H E mv m l) = (fun y => (y.1.1, { noted z Γ H E m mv with state := y.1.2, book := y.2.1 }, y.2.2)) <$>
      walk T z (nth ω.2) True (noted z Γ H E m mv) (drive enc mat Γ H E z.public mv m.state) m.book l := by
  rw [← eq_self (3 : Stage), ← (noted_state (z := z) (Γ := Γ) (H := H) (E := E) m mv).1, ← (noted_state (z := z) (Γ := Γ) (H := H) (E := E) m mv).2]
  have e := onT_inside T z (nth ω.2) ((3 : Stage) = 3) (noted z Γ H E m mv) (drive enc mat Γ H E z.public mv (noted z Γ H E m mv).state) l
  have s := sieve_other Γ H E (noted z Γ H E m mv) (mv := mv) (by cases mv <;> trivial)
  unfold moveAt
  split
  · exact h.elim
  unfold onT at e ⊢
  dsimp only
  rw [via_map, if_neg (by decide), s, pure_bind, e, Functor.map_map]
  congr 1; funext y
  rw [if_neg fun q => by
    have := q.1
    split at this
    exacts [h, Bool.false_ne_true this]]
theorem moveAt_plain (mv : Move p π) (h : match mv with | .deal .. | .disclose .. | .pass .. | .take .. | .release _ => False | _ => True) (m l) :
    onT T (moveAt 3 z ω enc mat Γ H E mv m l) = (fun y => (y.1.1, { m with state := y.1.2, book := y.2.1 }, y.2.2)) <$>
      walk T z (nth ω.2) True m (drive enc mat Γ H E z.public mv m.state) m.book l := by
  rw [moveAt_noted mv (by cases mv <;> trivial), noted_other m (by rintro n rfl; exact h)]
theorem shadowed_plain (mv : Move p π) (h : match mv with | .disclose .. | .pass .. | .take .. => False | _ => True) (m : Mem p π) (ν s l)
    (f : _ → Outer p π β) : sim T z ω mat Γ H E (run z m (do drive enc mat Γ H E z.public (← sieve Γ H E m mv) m.state) ν >>= f) s =
      walk (cut T s) z ν True m (drive enc mat Γ H E z.public mv m.state) m.book l >>= fun y => sim T z ω mat Γ H E (f (y.1, y.2.1)) s := by
  rw [sieve_other Γ H E m (by cases mv <;> trivial), pure_bind, sim_bind, sim_run T z ω mat Γ H E m _ ν s l, bind_map_left]
theorem sim_signOn {i : Party p} (hi : i ∉ p.C) (m : Mem p π) (w x ν s) (f : _ → Outer p π β) :
    sim T z ω mat Γ H E (run z m (signOn enc i w x) ν >>= f) s = π.sig.sign (z.id i).2 (enc (w, T.hash x)) >>= fun σ =>
      sim T z ω mat Γ H E (f (σ, { m.book with signed := (i, enc (w, T.hash x)) :: m.book.signed })) s := by
  rw [sim_bind, sim_run T z ω mat Γ H E m _ ν s [], ← bind_pure (signOn ..), walk_signOn enc hi]
  simp only [walk_pure, _root_.map_bind, LawfulMonad.bind_assoc, map_pure, pure_bind]; rfl
end Gyre.Records.Typed.Lifted

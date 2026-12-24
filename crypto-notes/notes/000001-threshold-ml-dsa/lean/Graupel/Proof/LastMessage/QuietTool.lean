import Graupel.Statement.LastMessage.Base
open Common
/-! # Graupel: properties of all runs of a program, and their passage through a layer -/
noncomputable section
namespace Graupel.LastMessage
open Classical Function Graupel.Proof.Games Common
open Common (Layer)
open Graupel.Proof.Hops.Core (muOf)
variable {I Q α β σ τ I' Q' α' Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-! ## A record of calls and replies -/
/-- In each run whose replies meet ok, the output and the record of calls and replies meet P. -/
def Stays (ok : (x : Q) → R x → Prop) (note : (x : Q) → R x → σ → σ) (P : α → σ → Prop) : Prog Q R α → σ → Prop
  | .ret a, s => P a s
  | .draw _ k, s => ∀ b, Stays ok note P (k b) s
  | .ask x k, s => ∀ r, ok x r → Stays ok note P (k r) (note x r s)
variable {ok : (x : Q) → R x → Prop} {note : (x : Q) → R x → σ → σ} {ok' : (y : Q') → R' y → Prop}
  {note' : (y : Q') → R' y → τ → τ}
theorem Stays.bind {P : β → σ → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {s}
    (h : Stays ok note (fun a s => Stays ok note P (f a) s) p s) : Stays ok note P (p >>= f) s := by
  induction p generalizing s with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r u => ih r (h r u)
theorem Stays.mono {P P' : α → σ → Prop} {p : Prog Q R α} {s} (h : Stays ok note P p s) (u : ∀ a s, P a s → P' a s) :
    Stays ok note P' p s := by
  induction p generalizing s with
  | ret a => exact u _ _ h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r v => ih r (h r v)
theorem Stays.serve {υ : Type} {h : (x : Q) → υ → Prog Q' R' (R x × υ)} {J : σ → υ → τ → Prop} {P : α → σ → Prop}
    (step : ∀ x m s m', J m s m' → Stays ok' note' (fun r n => ok x r.1 ∧ J (note x r.1 m) r.2 n) (h x s) m')
    {p : Prog Q R α} {m s m'} (u : Stays ok note P p m) (j : J m s m') :
    Stays ok' note' (fun r n => ∃ m, P r.1 m ∧ J m r.2 n) (p.serve h s) m' := by
  induction p generalizing m s m' with
  | ret a => exact ⟨m, u, j⟩
  | draw q k ih => exact fun b => ih b (u b) j
  | ask x k ih => exact Stays.bind ((step x m s m' j).mono fun r n v => ih r.1 (u r.1 v.1) v.2)
/-- Side calls get any reply and leave no record. -/
def sideOk (ok : (x : Q) → R x → Prop) : (y : Q ⊕ Z) → Two R V y → Prop | .inl x, r => ok x r | .inr _, _ => True
def sideNote (note : (x : Q) → R x → σ → σ) : (y : Q ⊕ Z) → Two R V y → σ → σ
  | .inl x, r, s => note x r s
  | .inr _, _, s => s
theorem Stays.aside (ν : (z : Z) → PMF (V z)) {P : α → σ → Prop} {p : Prog (Q ⊕ Z) (Two R V) α} {s}
    (h : Stays (sideOk ok) (sideNote note) P p s) : Stays ok note P (Common.aside ν p) s := by
  refine Stays.bind ((Stays.serve (J := fun m _ m' => m = m') (fun x m t m' e => ?_) h rfl).mono fun r n ⟨m, u, e⟩ => e ▸ u)
  subst e
  rcases x with x | z
  · exact fun r u => ⟨u, rfl⟩
  · simp only [Common.keeps]; split
    · exact ⟨trivial, rfl⟩
    · exact fun _ => ⟨trivial, rfl⟩
theorem Stays.run (L : Layer I R α I' R' α') (J : σ → L.σ → τ → Prop) {P : α → σ → Prop} {P' : α' → τ → Prop}
    {A : I → Prog Q R α} {i m₀ n₀}
    (first : Stays (sideOk ok') (sideNote note') (fun y n => Stays ok note P (A y.1) m₀ ∧ J m₀ y.2 n) (L.first i) n₀)
    (host : ∀ x m s n, J m s n →
      Stays (sideOk ok') (sideNote note') (fun r n => ok x r.1 ∧ J (note x r.1 m) r.2 n) (L.host x s) n)
    (last : ∀ a m s n, P a m → J m s n → Stays (sideOk ok') (sideNote note') P' (L.last a s) n) :
    Stays ok' note' P' (L.run A i) n₀ :=
  .aside _ (.bind (first.mono fun _ _ u => .bind ((Stays.serve host u.1 u.2).mono fun _ _ ⟨_, v, w⟩ => last _ _ _ _ v w)))

/-! ## The calls that a program makes -/
/-- In each run whose replies meet ok, all calls meet c and the output meets P. -/
def Does (ok : (x : Q) → R x → Prop) (c : Q → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Does ok c P (k b)
  | .ask x k => c x ∧ ∀ r, ok x r → Does ok c P (k r)
variable {c : Q → Prop} {P : α → Prop} {P' : β → Prop} {p : Prog Q R α}
theorem Does.pure {a : α} (h : P a) : Does ok c P (Pure.pure a : Prog Q R α) := h
theorem Does.bind {f : α → Prog Q R β} (h : Does ok c P p) (u : ∀ a, P a → Does ok c P' (f a)) : Does ok c P' (p >>= f) := by
  induction p with
  | ret a => exact u a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r v => ih r (h.2 r v)⟩
theorem Does.mono {P₁ : α → Prop} (h : Does ok c P p) (u : ∀ a, P a → P₁ a) : Does ok c P₁ p := by
  induction p with
  | ret a => exact u a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r v => ih r (h.2 r v)⟩
theorem Does.map {f : α → β} (h : Does ok c P p) (u : ∀ a, P a → P' (f a)) : Does ok c P' (f <$> p) := h.bind u
/-- The first part may give any value. -/
theorem Does.then {f : α → Prog Q R β} (h : Does ok c (fun _ => True) p) (u : ∀ a, Does ok c P' (f a)) :
    Does ok c P' (p >>= f) := h.bind fun a _ => u a
theorem Does.over {f : α → β} (h : Does ok c (fun _ => True) p) (u : ∀ a, P' (f a)) : Does ok c P' (f <$> p) :=
  h.bind fun a _ => u a
theorem Does.ite {u : Prop} {_ : Decidable u} {a b : Prog Q R α} (yes : u → Does ok c P a) (no : ¬ u → Does ok c P b) :
    Does ok c P (_root_.ite u a b) := by
  by_cases h : u
  · rw [if_pos h]; exact yes h
  · rw [if_neg h]; exact no h
theorem Does.call {x : Q} (h : c x) : Does ok c (ok x) (Common.call x) := ⟨h, fun _ u => u⟩
theorem Does.ask {x : Q} (h : c x) : Does ok c (fun _ => True) (Common.call x) := ⟨h, fun _ _ => trivial⟩
theorem Does.sample (q : PMF α) : Does ok c (fun _ => True) (Common.sample q : Prog Q R α) := fun _ => trivial
theorem Does.each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Does ok c (fun _ => True) (f i)) :
    Does ok c (fun _ => True) (Common.each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).then fun _ => (ih fun i => h i.succ).then fun _ => trivial
theorem Does.via {g : (z : Z) → Prog Q R (V z)} (h : ∀ z, Does ok c (fun _ => True) (g z)) (q : Prog Z V α) :
    Does ok c (fun _ => True) (q.via g) := by
  induction q with
  | ret a => trivial
  | draw _ k ih => exact ih
  | ask z k ih => exact (h z).then ih
/-- A digest whose two calls get exact replies is the μ of the message. -/
theorem Does.digest {g : Bytes → Out} {pk pk' : PK} {H : Bytes → Prog Q R Out} (e : pk'.encode = pk.encode)
    (h : ∀ y, Does ok c (Exact g pk y) (H y)) (m : Bytes) : Does ok c (· = muOf g pk m) (Common.digest H pk' m) := by
  refine (h _).bind fun o u => (h _).bind fun o' u' => ?_
  rw [u (.inl e), e] at u'
  exact congrArg (take 64) (u' (.inr (List.prefix_append ..)))
/-- What holds of all runs holds of the outcomes under a host whose replies meet ok. -/
theorem Does.support {h : (x : Q) → σ → PMF (R x × σ)} (good : ∀ x s, ∀ r ∈ (h x s).support, ok x r.1)
    (u : Does ok c P p) (s : σ) : ∀ r ∈ (lawWith h p s).support, P r.1 := by
  induction p generalizing s with
  | ret a => intro r hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact u
  | draw q k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (u b) s r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b.1 (u.2 _ (good x s b hb)) b.2 r hr

/-! ## The list of calls as the record -/
def listed (R : Q → Type) (x : Q) (_ : R x) (l : List Q) : List Q := x :: l
def onLeft (c : Q → Prop) : Q ⊕ Z → Prop | .inl x => c x | .inr _ => True
theorem Does.stays {p : Prog (Q ⊕ Z) (Two R V) α} (h : Does (sideOk ok) (onLeft c) P p) (l : List Q) :
    Stays (sideOk ok) (sideNote (listed R)) (fun a l' => P a ∧ ∀ y ∈ l', y ∈ l ∨ c y) p l := by
  induction p generalizing l with
  | ret a => exact ⟨h, fun _ => .inl⟩
  | draw q k ih => exact fun b => ih b (h b) l
  | ask x k ih =>
    refine fun r u => (ih r (h.2 r u) _).mono fun a l' v => ⟨v.1, fun y hy => (v.2 y hy).elim (fun w => ?_) .inr⟩
    rcases x with x | z
    · exact (List.mem_cons.1 w).elim (fun e => .inr (e ▸ h.1)) .inl
    · exact .inl w
/-- Each call below has a reason Just in the record above and the layer's state, and reasons last. -/
theorem Stays.lift (L : Layer I R α I' R' α') (Inv : σ → L.σ → Prop) (Just : σ → L.σ → Q' → Prop) {P : α → σ → Prop}
    {P' : α' → List Q' → Prop} {A : I → Prog Q R α} {i m₀} {c₀ : Q' → Prop}
    (first : Does (sideOk ok') (onLeft c₀) (fun y => Stays ok note P (A y.1) m₀ ∧ Inv m₀ y.2 ∧ ∀ z, c₀ z → Just m₀ y.2 z)
      (L.first i))
    (host : ∀ x m s, Inv m s → ∃ c, Does (sideOk ok') (onLeft c) (fun r => ok x r.1 ∧ Inv (note x r.1 m) r.2 ∧
      ∀ z, Just m s z ∨ c z → Just (note x r.1 m) r.2 z) (L.host x s))
    (last : ∀ a m s, P a m → Inv m s → ∃ a', L.last a s = pure a' ∧ ∀ l, (∀ z ∈ l, Just m s z) → P' a' l) :
    Stays ok' (listed R') P' (L.run A i) [] := by
  refine Stays.run (ok := ok) (note := note) (P := P) (m₀ := m₀) L (fun m s l => Inv m s ∧ ∀ z ∈ l, Just m s z) ((first.stays _).mono fun y l u => ?_)
    (fun x m s l j => ?_) fun a m s l u j => ?_
  · exact ⟨u.1.1, u.1.2.1, fun z hz => u.1.2.2 z ((u.2 z hz).resolve_left List.not_mem_nil)⟩
  · obtain ⟨c, h⟩ := host x m s j.1
    exact (h.stays l).mono fun r l' u => ⟨u.1.1, u.1.2.1, fun z hz => u.1.2.2 z ((u.2 z hz).imp_left (j.2 z))⟩
  · obtain ⟨a', e, h⟩ := last a m s u j.1
    exact e ▸ h l j.2
theorem Stays.keeps {n : Q → σ → σ} {P : α → List Q → Prop} {P₁ : α → σ → Prop} {s₀ : σ} {l}
    (h : Stays ok (listed R) P p l) (u : ∀ a l, P a l → P₁ a (l.foldr n s₀)) : Keeps ok n P₁ p (l.foldr n s₀) := by
  induction p generalizing l with
  | ret a => exact u a l h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r v => ih r (h r v)
end Graupel.LastMessage

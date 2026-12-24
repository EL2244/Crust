import Gyre.Records.Quantum.Proof.Sound
import Gyre.Records.Late.Proof.Mirror
/-! # Honest code on fixed tables -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid leaves_mono leaves_bind_all)
open scoped BigOperators
variable {p : Setup} {π : Primitives} {α β : Type}

theorem noDraw_bind {Z : Type} {V : Z → Type} {c : Prog Z V α} {f : α → Prog Z V β} (hc : NoDraw c) (hf : ∀ a, NoDraw (f a)) :
    NoDraw (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw => exact hc.elim
  | ask x k ih => exact fun r => ih r (hc r)
theorem noDraw_call {Z : Type} {V : Z → Type} (x : Z) : NoDraw (call (R := V) x) := fun _ => trivial
theorem noDraw_each {Z : Type} {V : Z → Type} {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, NoDraw (f i)) : NoDraw (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact noDraw_bind (h 0) fun _ => noDraw_bind (ih fun i => h i.succ) fun _ => trivial
theorem noDraw_ite {Z : Type} {V : Z → Type} {c : Prop} [Decidable c] {a b : Prog Z V α} (ha : NoDraw a) (hb : NoDraw b) :
    NoDraw (if c then a else b) := by split <;> assumption
theorem noDraw_dite {Z : Type} {V : Z → Type} {c : Prop} [Decidable c] {a : c → Prog Z V α} {b : ¬ c → Prog Z V α} (ha : ∀ h, NoDraw (a h))
    (hb : ∀ h, NoDraw (b h)) : NoDraw (dite c a b) := by split; exacts [ha _, hb _]
attribute [local irreducible] each in
theorem noDraw_column (k sid d b) (i l : ℕ) : NoDraw (column (p := p) (π := π) k sid d b i l) := by
  unfold column; exact noDraw_each fun _ => noDraw_call _
attribute [local irreducible] column
theorem noDraw_pub (x : In p π) : NoDraw (pub x) := by
  cases x with
  | pad k sid i l d b =>
    unfold pub; dsimp only; split
    · exact noDraw_column ..
    · exact noDraw_call _
  | _ => exact noDraw_call _
theorem noDraw_look (z : Seeds p.N π) (ν honest all inlaid m) (x : In p π) : NoDraw (look z ν honest all inlaid m x) := by
  have c (x : In p π) : NoDraw (priv x) := noDraw_call _
  have k (a : Address) : NoDraw (drawn (p := p) (π := π) a) := noDraw_bind (noDraw_call _) fun _ => trivial
  cases x with
  | mask => exact noDraw_ite (c _) (noDraw_pub _)
  | give => exact noDraw_ite (noDraw_bind (c _) fun _ => trivial) (noDraw_pub _)
  | tag => exact noDraw_ite (noDraw_bind (k _) fun _ => noDraw_bind (c _) fun _ => noDraw_ite (c _) (noDraw_pub _)) (noDraw_pub _)
  | pad k' sid i l d b =>
    unfold look; dsimp only
    refine noDraw_dite (fun _ => ?_) fun _ => ?_
    · exact noDraw_bind (k _) fun _ => noDraw_bind (c _) fun _ => noDraw_bind (k _) fun _ => noDraw_bind (c _) fun _ =>
        noDraw_ite (noDraw_column ..) (noDraw_pub _)
    · exact noDraw_pub _
  | nonce => trivial
  | coin d => exact noDraw_pub (.coin d)
  | hash x => exact noDraw_pub (.hash x)
  | _ => exact noDraw_ite (noDraw_bind (k _) fun _ => noDraw_ite (noDraw_bind (c _) fun _ => trivial) (noDraw_pub _)) (noDraw_pub _)
variable (T : Table p π) (z : Seeds p.N π) (ν : ℕ → Digest) (inlaid : Prop)
theorem onT_noDraw [Inhabited α] {c : Tabs p π α} (h : NoDraw c) : onT T c = pure (evalT T c) := by
  induction c with
  | ret a => rfl
  | draw => exact h.elim
  | ask x k ih => exact ih _ (h _)
theorem onT_look (m : Mem p π) (x : In p π) : onT T (look z ν True False inlaid m x) = pure (rd T z ν inlaid m x) :=
  onT_noDraw T (noDraw_look ..)
theorem rd_hash (m : Mem p π) (x : Node p π) : rd T z ν inlaid m (.hash x) = T.hash x := rfl
theorem rd_coin (m : Mem p π) (d : Digest) : rd T z ν inlaid m (.coin d) = T (.inl (.challenge d)) := rfl
theorem rd_nonce (m : Mem p π) (n i t e) : rd T z ν inlaid m (.nonce n i t e) = ν n := rfl
/-- The parts of the memory that an honest read of the input depends on are the same. -/
def Agree (m m' : Mem p π) : In p π → Prop
  | .kappa _ sid i _ | .half _ sid i _ | .tagKey _ sid i _ | .tag _ sid i _ _ => m.Dealt sid i ↔ m'.Dealt sid i
  | .stream _ sid i _ => (m.Dealt sid i ↔ m'.Dealt sid i) ∧ (m.Dealt sid i → m.streams (sid, i) = m'.streams (sid, i))
  | .pad _ sid i l _ _ => (m.Dealt sid i ↔ m'.Dealt sid i) ∧ (m.Dealt sid l ↔ m'.Dealt sid l)
  | .give _ _ sid _ i j => m.gifts (sid, i) j = m'.gifts (sid, i) j
  | _ => True
/-- An honest read depends on the memory through the dealt addresses, the streams and the noted shares alone. -/
theorem rd_congr {m m' : Mem p π} (x : In p π) (h : Agree m m' x) : rd T z ν inlaid m x = rd T z ν inlaid m' x := by
  cases x with
  | stream k sid i l =>
    unfold rd look; simp only [if_true, ← h.1]
    by_cases d : m.Dealt sid i
    · rw [h.2 d]
    · simp only [d, and_false, if_false]
  | pad k sid i l d b => unfold rd look; simp only [if_true, ← h.1, ← h.2]
  | give K ct sid V i j => unfold rd look; dsimp only; rw [show m.gifts (sid, i) j = m'.gifts (sid, i) j from h]
  | kappa k sid i l | half k sid i l | tagKey k sid i l | tag k sid i l y =>
    unfold rd look; simp only [if_true, ← show m.Dealt sid i ↔ m'.Dealt sid i from h]
  | _ => rfl
theorem Agree.of_eq {m m' : Mem p π} (h : m'.dealt = m.dealt ∧ m'.streams = m.streams ∧ m'.gifts = m.gifts) (x : In p π) : Agree m m' x := by
  cases x <;> simp [Agree, Mem.Dealt, h.1, h.2.1, h.2.2]
/-- The state, the book and the opened addresses do not enter an honest read. -/
theorem rd_same {m m' : Mem p π} (h : m'.dealt = m.dealt ∧ m'.streams = m.streams ∧ m'.gifts = m.gifts) :
    rd T z ν inlaid m = rd T z ν inlaid m' := funext fun x => rd_congr T z ν inlaid x (.of_eq h x)
/-- The ideal service and the tables, with the list of digests. -/
def hostC (m : Mem p π) : (x : Service p.N π ⊕ In p π) → Book p.N π × Log p π → Prog Empty Nil (Two Service.Reply In.Out x × Book p.N π × Log p π)
  | .inl x, s => (fun y => (y.1, y.2, s.2)) <$> service p.C True True z x s.1
  | .inr x, s => pure (rd T z ν inlaid m x, s.1, match x with | .hash y => (y, T.hash y) :: s.2 | _ => s.2)
theorem via_closed {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (f : (x : Q) → Prog Q' R' (R x)) (c : Prog Empty Nil α) :
    (closed c : Prog Q R α).via f = closed c := by
  unfold closed; rw [via_via]; congr 1; funext x; exact x.elim
theorem via_service {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (f : (x : Q) → Prog Q' R' (R x)) (x : Service p.N π) (b) :
    (service (Q := Q) (R := R) p.C True True z x b).via f = service p.C True True z x b := by
  cases x with
  | enrol => rfl
  | sign i m => unfold service serveWith; dsimp only; split <;> simp [via_closed]
  | verify => rfl
  | key => rfl
  | link => rfl
  | wrap a ek =>
    unfold service serveWith; dsimp only; split; · rfl
    split <;> simp [via_closed]
  | decaps l c => unfold service serveWith; dsimp only; cases uniformKey True z l c <;> rfl
/-- Honest code as it runs in a game. -/
def walk (m : Mem p π) (c : Code p π α) (b : Book p.N π) (l : Log p π) := c.serve (hostC T z ν inlaid m) (b, l)
theorem serve_swap {Q Q' σ τ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ × τ → Prog Q' R' (R x × σ × τ))
    (h' : (x : Q) → τ × σ → Prog Q' R' (R x × τ × σ)) (e : ∀ x a b, h x (a, b) = (fun y => (y.1, y.2.2, y.2.1)) <$> h' x (b, a))
    (c : Prog Q R α) (a b) : (fun r => ((r.1, r.2.1), r.2.2)) <$> c.serve h (a, b) = (fun y => ((y.1, y.2.2), y.2.1)) <$> c.serve h' (b, a) := by
  induction c using Prog.induction_do generalizing a b with
  | hp a => rfl
  | hs β q k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x k ih => simp only [serve_seq, serve_call, e, bind_map_left, _root_.map_bind, ih]
theorem onT_inside (m : Mem p π) (c : Code p π α) (l : Log p π) : onT T (inside z ν inlaid m (logged c l)) =
    (fun y => ((y.1, y.2.2), y.2.1)) <$> walk T z ν inlaid m c m.book l := by
  unfold onT inside logged walk
  rw [via_serve, serve_serve_pair]
  refine serve_swap _ _ (fun x l b => ?_) c l m.book
  rcases x with x | x
  · simp only [use, serve_map, serve_call, via_service, Functor.map_map, hostC]
  · have := onT_look T z ν inlaid m x
    unfold onT at this
    cases x <;> simp only [ask, hash, serve_map, serve_call, via_map, this, hostC] <;> rfl
variable {T z ν inlaid}
/-- The code changes the book not at all, returns `a`, and lists the inputs in `A`. -/
def Gives (T : Table p π) (z : Seeds p.N π) (ν : ℕ → Digest) (inlaid : Prop) (m : Mem p π) (b : Book p.N π) (c : Code p π α) (a : α) (A : Set (Node p π)) : Prop :=
  ∀ l, ∃ l', walk T z ν inlaid m c b l = pure (a, b, l') ∧ l <:+ l' ∧ (∀ x ∈ A, (x, T.hash x) ∈ l') ∧ ∀ e ∈ l', e ∈ l ∨ e.2 = T.hash e.1
variable {m : Mem p π} {b : Book p.N π}
theorem Gives.pure (a : α) : Gives T z ν inlaid m b (pure a) a ∅ := fun l => ⟨l, rfl, List.suffix_refl _, by simp, fun _ => .inl⟩
theorem Gives.mono {c : Code p π α} {a a' A A'} (h : Gives T z ν inlaid m b c a A) (e : a = a') (s : A' ⊆ A) : Gives T z ν inlaid m b c a' A' :=
  fun l => let ⟨l', h₁, h₂, h₃, h₄⟩ := h l; ⟨l', e ▸ h₁, h₂, fun x hx => h₃ x (s hx), h₄⟩
theorem Gives.bind {c : Code p π α} {f : α → Code p π β} {a a' A B} (h : Gives T z ν inlaid m b c a A) (h' : Gives T z ν inlaid m b (f a) a' B) :
    Gives T z ν inlaid m b (c >>= f) a' (A ∪ B) := fun l => by
  obtain ⟨l₁, e₁, s₁, a₁, b₁⟩ := h l
  obtain ⟨l₂, e₂, s₂, a₂, b₂⟩ := h' l₁
  refine ⟨l₂, ?_, s₁.trans s₂, fun x hx => hx.elim (fun h => s₂.subset (a₁ x h)) (a₂ x), fun e he => (b₂ e he).elim (b₁ e) .inr⟩
  unfold walk at *; rw [serve_seq, e₁]; exact e₂
theorem Gives.map {c : Code p π α} (f : α → β) {a A} (h : Gives T z ν inlaid m b c a A) : Gives T z ν inlaid m b (f <$> c) (f a) A :=
  (h.bind (f := fun a => Pure.pure (f a)) (.pure _)).mono rfl Set.subset_union_left
theorem Gives.hash (x : Node p π) : Gives T z ν inlaid m b (hash x) (T.hash x) {x} := fun l =>
  ⟨_, serve_call .., List.suffix_cons _ _, by simp, by simp +contextual⟩
theorem Gives.ask (x : In p π) : Gives T z ν inlaid m b (ask x) (rd T z ν inlaid m x) ∅ := fun l => by
  refine ⟨_, serve_call .., ?_, by simp, ?_⟩ <;> cases x <;> simp +contextual
theorem Gives.each {n : ℕ} {f : Fin n → Code p π α} {a : Fin n → α} {A : Fin n → Set (Node p π)} (h : ∀ i, Gives T z ν inlaid m b (f i) (a i) (A i)) :
    Gives T z ν inlaid m b (each n f) a (⋃ i, A i) := by
  induction n with
  | zero => exact (Gives.pure _).mono (funext fun i => i.elim0) (by simp)
  | succ n ih =>
    refine ((h 0).bind ((ih fun i => h i.succ).bind (f := fun v => Pure.pure (Fin.cons (a 0) v : Fin (n + 1) → α))
      (.pure (Fin.cons (a 0) (Fin.tail a))))).mono (Fin.cons_self_tail a) fun x hx => ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    cases i using Fin.cases
    · exact .inl hi
    · exact .inr (.inl (Set.mem_iUnion.2 ⟨_, hi⟩))
theorem Gives.mapM {ι : Type} {f : ι → Code p π α} {a : ι → α} {A : ι → Set (Node p π)} (L : List ι) (h : ∀ i, Gives T z ν inlaid m b (f i) (a i) (A i)) :
    Gives T z ν inlaid m b (L.mapM f) (L.map a) (⋃ i ∈ L, A i) := by
  induction L with
  | nil => exact (Gives.pure _).mono rfl (by simp)
  | cons i L ih =>
    rw [List.mapM_cons]
    exact ((h i).bind (ih.bind (f := fun v => Pure.pure (a i :: v)) (.pure _))).mono rfl (by simp)
theorem Gives.foldlM {ι : Type} {f : α → ι → Code p π α} {v : α → ι → α} (L : List ι) (h : ∀ a i, Gives T z ν inlaid m b (f a i) (v a i) ∅) (a : α) :
    Gives T z ν inlaid m b (L.foldlM f a) (L.foldl v a) ∅ := by
  induction L generalizing a with
  | nil => exact .pure _
  | cons i L ih => rw [List.foldlM_cons]; exact ((h a i).bind (ih _)).mono rfl (by simp)
/-- The verdict of the ideal service. -/
def verdict (z : Seeds p.N π) (b : Book p.N π) (i : Party p) (t : Bytes) (s : π.sig.Sig) : Prop :=
  if i ∈ p.C then ∃ k ∈ b.enrolled i, π.checks k t s else π.checks (z.id i).1 t s ∧ (True → (i, t) ∈ b.signed)
theorem Gives.verify (i t s) : Gives T z ν inlaid m b (use (.verify i t s)) (verdict z b i t s) ∅ := fun l =>
  ⟨l, serve_call .., List.suffix_refl _, by simp, fun _ => .inl⟩
theorem Gives.link (t s) : Gives T z ν inlaid m b (use (.link t s)) (some (linkV z t s)) ∅ := fun l =>
  ⟨l, serve_call .., List.suffix_refl _, by simp, fun _ => .inl⟩
/-- The key that slot `a` finds for a ciphertext. -/
def opensAt (z : Seeds p.N π) (a : Slot π) (c : π.kem.CT) : Key := (uniformKey True z a c).getD (π.opens (z.kem a).2 c)
theorem Gives.decaps (a c) : Gives T z ν inlaid m b (use (.decaps a c)) (opensAt z a c) ∅ := fun l => by
  refine ⟨l, (serve_call ..).trans ?_, List.suffix_refl _, by simp, fun _ => .inl⟩
  simp only [hostC, service, serveWith, opensAt]; cases uniformKey True z a c <;> rfl
theorem Gives.ite {c : Prop} [Decidable c] {x y : Code p π α} {a a' A A'} (h : c → Gives T z ν inlaid m b x a A)
    (h' : ¬ c → Gives T z ν inlaid m b y a' A') : Gives T z ν inlaid m b (if c then x else y) (if c then a else a') (if c then A else A') := by
  split
  · exact h ‹_›
  · exact h' ‹_›

/-- A triple for code that may sign and draw. -/
def W (T : Table p π) (z : Seeds p.N π) (ν : ℕ → Digest) (inlaid : Prop) (m : Mem p π) (c : Code p π α) (b : Book p.N π) (l : Log p π) (P : α → Book p.N π → Log p π → Prop) : Prop :=
  Leaves (fun y => P y.1 y.2.1 y.2.2) (walk T z ν inlaid m c b l)
variable {l : Log p π}
theorem W.pure {a : α} {P} (h : P a b l) : W T z ν inlaid m (pure a) b l P := h
theorem W.bind {c : Code p π α} {f : α → Code p π β} {P Q} (h : W T z ν inlaid m c b l P)
    (h' : ∀ a b l, P a b l → W T z ν inlaid m (f a) b l Q) : W T z ν inlaid m (c >>= f) b l Q := by
  unfold W walk; rw [serve_seq]; exact Late.leaves_seq h fun y hy => h' _ _ _ hy
theorem W.mono {c : Code p π α} {P Q} (h : W T z ν inlaid m c b l P) (h' : ∀ a b l, P a b l → Q a b l) : W T z ν inlaid m c b l Q :=
  leaves_mono (fun _ => h' _ _ _) h
/-- The list after quiet code. -/
def After (T : Table p π) (l l' : Log p π) (A : Set (Node p π)) : Prop :=
  l <:+ l' ∧ (∀ x ∈ A, (x, T.hash x) ∈ l') ∧ ∀ e ∈ l', e ∈ l ∨ e.2 = T.hash e.1
theorem After.trans {l₁ l₂ l₃ : Log p π} {A B} (h : After T l₁ l₂ A) (h' : After T l₂ l₃ B) : After T l₁ l₃ (A ∪ B) :=
  ⟨h.1.trans h'.1, fun x hx => hx.elim (fun a => h'.1.subset (h.2.1 x a)) (h'.2.1 x), fun e he => (h'.2.2 e he).elim (h.2.2 e) .inr⟩
theorem After.refl (l : Log p π) : After T l l ∅ := ⟨List.suffix_refl _, by simp, fun _ => .inl⟩
theorem After.mono {l₁ l₂ : Log p π} {A B} (h : After T l₁ l₂ A) (s : B ⊆ A) : After T l₁ l₂ B := ⟨h.1, fun x hx => h.2.1 x (s hx), h.2.2⟩
theorem W.gives {c : Code p π α} {f : α → Code p π β} {a A Q} (h : Gives T z ν inlaid m b c a A)
    (h' : ∀ l', After T l l' A → W T z ν inlaid m (f a) b l' Q) : W T z ν inlaid m (c >>= f) b l Q := by
  obtain ⟨l', e, s⟩ := h l
  unfold W walk at *; rw [serve_seq, e]; exact h' l' s
theorem W.last {c : Code p π α} {a A Q} (h : Gives T z ν inlaid m b c a A) (h' : ∀ l', After T l l' A → Q a b l') : W T z ν inlaid m c b l Q := by
  obtain ⟨l', e, s⟩ := h l
  unfold W; rw [e]; exact h' l' s
theorem leaves_all {Z : Type} {V : Z → Type} {P : α → Prop} (c : Prog Z V α) (h : ∀ a, P a) : Leaves P c := by
  induction c with
  | ret a => exact h a
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem W.sign {i : Party p} (hi : i ∉ p.C) (t) {Q} (h : ∀ σ, Q σ { b with signed := (i, t) :: b.signed } l) :
    W T z ν inlaid m (use (.sign i t)) b l Q := by
  unfold W walk use; rw [serve_call]
  simp only [hostC, service, serveWith, if_neg hi, Functor.map_map]
  exact leaves_bind_all _ h
theorem W.closed (c : Prog Empty Nil α) {Q} (h : ∀ a, Q a b l) : W T z ν inlaid m (closed c) b l Q := by
  unfold W walk Keyed.closed
  induction c with
  | ret a => exact h a
  | draw _ _ ih => exact ih
  | ask x => exact x.elim
theorem W.map {c : Code p π α} {f : α → β} {Q} (h : W T z ν inlaid m c b l fun a => Q (f a)) : W T z ν inlaid m (f <$> c) b l Q :=
  h.bind (f := fun a => Pure.pure (f a)) fun _ _ _ h => h
theorem W.signOn (enc) {i : Party p} (hi : i ∉ p.C) (u x) {Q} (h : ∀ σ l', After T l l' {x} →
    Q σ { b with signed := (i, enc (u, T.hash x)) :: b.signed } l') : W T z ν inlaid m (signOn enc i u x) b l Q :=
  .gives (.hash x) fun l' s => .sign hi _ fun σ => h σ l' s
theorem W.key (a : Slot π) {Q} (h : Q (z.kem a).1 { b with shown := a :: b.shown } l) : W T z ν inlaid m (use (.key a)) b l Q := by
  unfold W walk use; rw [serve_call]; exact h
theorem W.sample (d : PMF α) {Q} (h : ∀ a, Q a b l) : W T z ν inlaid m (sample d) b l Q := h

/-! ## Code that calls the service alone -/
/-- The code makes no call of the oracle. -/
def Served : Code p π α → Prop
  | .ret _ => True | .draw _ k => ∀ v, Served (k v) | .ask (.inl _) k => ∀ v, Served (k v) | .ask (.inr _) _ => False
/-- Code on the ideal service alone. -/
def serving (z : Seeds p.N π) (c : Code p π α) (b : Book p.N π) : Prog Empty Nil (α × Book p.N π) := c.serve (fun
  | .inl x, b => service p.C True True z x b
  | .inr _, b => Pure.pure (default, b)) b
theorem Served.pure (a : α) : Served (Pure.pure a : Code p π α) := trivial
theorem Served.use (x : Service p.N π) : Served (use x) := fun _ => trivial
theorem Served.bind {c : Code p π α} {f : α → Code p π β} (hc : Served c) (hf : ∀ a, Served (f a)) : Served (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw _ _ ih => exact fun v => ih v (hc v)
  | ask x k ih => rcases x with x | x; exacts [fun v => ih v (hc v), hc.elim]
theorem Served.map {c : Code p π α} (f : α → β) (hc : Served c) : Served (f <$> c) := hc.bind fun _ => trivial
theorem Served.each {n : ℕ} {f : Fin n → Code p π α} (h : ∀ i, Served (f i)) : Served (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem Served.ite {q : Prop} [Decidable q] {c c' : Code p π α} (h : Served c) (h' : Served c') : Served (if q then c else c') := by
  split <;> assumption
theorem Served.linkTo (σ : Drawn p π) (a i u c ek) : Served (linkTo σ a i u c ek) := by
  have h (g s) : Served (linkAt (π := π) c i g s) := by unfold linkAt; cases seatOf π c i; exacts [trivial, .use _]
  unfold Typed.linkTo; split
  exacts [h .., h .., .use _]
/-- Such code runs alike on all tables and memories, and adds nothing to the list. -/
theorem Served.walk {c : Code p π α} (h : Served c) (b l) : walk T z ν inlaid m c b l = (fun y => (y.1, y.2, l)) <$> serving z c b := by
  induction c generalizing b with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun v => ih v (h v) b)
  | ask x k ih =>
    rcases x with x | x
    · show ((fun y => (y.1, y.2, l)) <$> service p.C True True z x b >>= fun r => (k r.1).serve (hostC T z ν inlaid m) r.2) =
        _ <$> (service p.C True True z x b >>= fun r => serving z (k r.1) r.2)
      rw [bind_map_left, _root_.map_bind]
      exact congrArg _ (funext fun r => ih r.1 (h r.1) r.2)
    · exact h.elim
/-- The book has gained encapsulations, and keeps the others. -/
structure Wraps (z : Seeds p.N π) (b b' : Book p.N π) : Prop where
  eq : b' = { b with wraps := b'.wraps }
  suffix : b.wraps <:+ b'.wraps
  keeps : ∀ a ek e, wrapOf z b a ek = some e → wrapOf z b' a ek = some e
theorem Wraps.refl (b : Book p.N π) : Wraps z b b := ⟨rfl, List.suffix_refl _, fun _ _ _ => id⟩
theorem Wraps.trans {b₁ b₂ b₃ : Book p.N π} (h : Wraps z b₁ b₂) (h' : Wraps z b₂ b₃) : Wraps z b₁ b₃ :=
  ⟨by rw [h'.eq, h.eq], h.suffix.trans h'.suffix, fun a ek e q => h'.keeps a ek e (h.keeps a ek e q)⟩
theorem Wraps.signed {b' : Book p.N π} (h : Wraps z b b') : b'.signed = b.signed := by rw [h.eq]
theorem Wraps.shown {b' : Book p.N π} (h : Wraps z b b') : b'.shown = b.shown := by rw [h.eq]
theorem Wraps.enrolled {b' : Book p.N π} (h : Wraps z b b') : b'.enrolled = b.enrolled := by rw [h.eq]
theorem Wraps.linkOf {b' : Book p.N π} (h : Wraps z b b') {σ a i u c ek e} (q : linkOf z σ b a i u c ek = some e) :
    linkOf z σ b' a i u c ek = some e := by
  unfold Lifted.linkOf at q ⊢
  split at q
  exacts [q, q, h.keeps _ _ _ q]
theorem Touch.mono {b' : Book p.N π} (h : Touch z b) (s : b.wraps ⊆ b'.wraps) : Touch z b' := h.imp (fun ⟨w, hw, e⟩ => ⟨w, s hw, e⟩) id
/-- The value `r` of a call of `linkTo` is read from this book and from each later one with more encapsulations. -/
def Settled (z : Seeds p.N π) (σ : Drawn p π) (b : Book p.N π) (a : Slot π) (i : Party p) (u : Digest) (c : Committee p) (ek : π.kem.EK)
    (r : Option (π.kem.CT × Key)) : Prop := ∀ b', Wraps z b b' → r = linkOf z σ b' a i u c ek
theorem leaves_linkTo (σ : Drawn p π) (a i u c ek) (b : Book p.N π) :
    Leaves (fun y => Wraps z b y.2 ∧ Settled z σ y.2 a i u c ek y.1) (serving z (linkTo σ a i u c ek) b) := by
  unfold Typed.linkTo Settled linkOf
  rcases σ.slot fun x => x.2.2.2 = ek ∧ x.2.1 = u with _ | s
  swap
  · unfold linkAt; cases seatOf π c i <;> exact ⟨.refl b, fun _ _ => rfl⟩
  rcases σ.slot fun x => x.2.2.2 = ek ∧ x.2.2.1 = some u with _ | s
  swap
  · unfold linkAt; cases seatOf π c i <;> exact ⟨.refl b, fun _ _ => rfl⟩
  unfold serving use; dsimp only; rw [serve_call]
  simp only [service, serveWith]
  split
  · rename_i h
    exact ⟨.refl b, fun b' w => by rw [wrapOf, w.shown, if_pos h]⟩
  rename_i h
  split
  · rename_i y hy
    exact ⟨.refl b, fun b' w => (w.keeps a ek y.2 (by rw [wrapOf, if_neg h, hy]; rfl)).symm⟩
  · rename_i hy
    refine leaves_bind_all _ fun y => ⟨⟨rfl, List.suffix_cons _ _, fun a' ek' e q => ?_⟩, fun b' w => (w.keeps a ek y ?_).symm⟩
    · unfold wrapOf at q ⊢
      split at q
      · cases q
      rename_i h'
      rw [if_neg h', List.find?_cons_of_neg, q]
      intro e'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (of_decide_eq_true e')
      rw [hy] at q; cases q
    · rw [wrapOf, if_neg h, List.find?_cons_of_pos (by simp)]; rfl
/-- The encapsulations to the keys of some parties. -/
theorem leaves_links {n : ℕ} (q : Fin n → Prop) [DecidablePred q] (σ : Drawn p π) (a i u c) (ek : Fin n → π.kem.EK) (b : Book p.N π) :
    Leaves (fun y => Wraps z b y.2 ∧ ∀ j, if q j then Settled z σ y.2 a i u c (ek j) (y.1 j) else y.1 j = none)
      (serving z (each n fun j => if q j then linkTo σ a i u c (ek j) else Pure.pure none) b) := by
  induction n generalizing b with
  | zero => exact ⟨.refl b, fun j => j.elim0⟩
  | succ n ih =>
    have one : Leaves (fun y => Wraps z b y.2 ∧ if q 0 then Settled z σ y.2 a i u c (ek 0) y.1 else y.1 = none)
        (serving z (if q 0 then linkTo σ a i u c (ek 0) else Pure.pure none) b) := by
      split
      exacts [leaves_linkTo σ a i u c _ b, ⟨.refl b, rfl⟩]
    unfold serving at one ih ⊢
    refine (serve_seq ..).symm ▸ Late.leaves_seq one fun y hy => ?_
    refine (serve_seq ..).symm ▸ Late.leaves_seq (ih (fun j => q j.succ) (fun j => ek j.succ) y.2) fun y' hy' => ⟨hy.1.trans hy'.1, fun j => ?_⟩
    cases j using Fin.cases with
    | zero =>
      have := hy.2
      split
      · rw [if_pos ‹_›] at this; exact fun b' w => this b' (hy'.1.trans w)
      · rwa [if_neg ‹_›] at this
    | succ j => exact hy'.2 j
theorem W.served {c : Code p π α} (h : Served c) {P : α × Book p.N π → Prop} (k : Leaves P (serving z c b)) :
    W T z ν inlaid m c b l fun a b' l' => l' = l ∧ P (a, b') := by
  unfold W; rw [h.walk]; exact Late.leaves_seq k fun _ q => ⟨rfl, q⟩
end Gyre.Records.Typed.Lifted

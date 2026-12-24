import Gyre.Keyed.Quantum.Proof.Sound
import Gyre.Late.Proof.Mirror
/-! # Honest code on fixed tables -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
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
attribute [local irreducible] each in
theorem noDraw_column (k sid d b) (i l : Party p) : NoDraw (column (π := π) k sid d b i l) := by
  unfold column; exact noDraw_each fun _ => noDraw_call _
attribute [local irreducible] column
theorem noDraw_pub (x : In p π) : NoDraw (pub x) := by
  cases x with
  | pad k sid i l d b =>
    unfold pub; dsimp only; split
    · exact noDraw_column ..
    · exact noDraw_call _
  | _ => exact noDraw_call _
theorem noDraw_look (z : Seeds p.N π) (ν all inlaid m) (x : In p π) : NoDraw (look z ν all inlaid m x) := by
  have c (x : In p π) : NoDraw (priv x) := noDraw_call _
  have k (a : Address p) : NoDraw (drawn (π := π) a) := noDraw_call _
  cases x with
  | mask => exact noDraw_ite (c _) (noDraw_pub _)
  | tag => exact noDraw_ite (noDraw_bind (k _) fun _ => noDraw_bind (c _) fun _ => noDraw_ite (c _) (noDraw_pub _)) (noDraw_pub _)
  | pad k' sid i l d b =>
    unfold look; dsimp only; split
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
theorem onT_look (m : Mem p π) (x : In p π) : onT T (look z ν True inlaid m x) = pure (rd T z ν inlaid m x) :=
  onT_noDraw T (noDraw_look ..)
theorem rd_hash (m : Mem p π) (x : Node p π) : rd T z ν inlaid m (.hash x) = T.hash x := rfl
theorem rd_coin (m : Mem p π) (d : Digest) : rd T z ν inlaid m (.coin d) = T (.inl (.challenge d)) := rfl
theorem rd_nonce (m : Mem p π) (n i t e) : rd T z ν inlaid m (.nonce n i t e) = ν n := rfl
/-- Only a stream depends on the memory, and on its streams alone. -/
theorem rd_congr {m m' : Mem p π} (x : In p π) (h : ∀ k sid i l, x = .stream k sid i l → m.streams (sid, i) = m'.streams (sid, i)) :
    rd T z ν inlaid m x = rd T z ν inlaid m' x := by
  cases x with
  | stream k sid i l => unfold rd look; simp only [true_or, h k sid i l rfl]
  | _ => unfold rd look; simp only [true_or]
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
  | enrol i vk ek => unfold service serveWith; dsimp only; split <;> simp [via_closed]
  | sign i m => unfold service serveWith; dsimp only; split <;> simp [via_closed]
  | verify => rfl
  | link i l => unfold service serveWith; dsimp only; split <;> [rfl; split <;> rfl]
  | decaps l c => unfold service serveWith; dsimp only; split; · rfl
                  cases uniformKey p.C True z l c <;> rfl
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
  if i ∈ p.C then ∃ k ∈ b.enrolled i, π.checks k.1 t s else π.checks (z.id i).1 t s ∧ (True → (i, t) ∈ b.signed)
theorem Gives.verify (i t s) : Gives T z ν inlaid m b (use (.verify i t s)) (verdict z b i t s) ∅ := fun l =>
  ⟨l, serve_call .., List.suffix_refl _, by simp, fun _ => .inl⟩
theorem Gives.link {i : Party p} (hi : i ∉ p.C) (j) : Gives T z ν inlaid m b (use (.link i j)) (linkOf z b i j) ∅ := fun l => by
  refine ⟨l, (serve_call ..).trans ?_, List.suffix_refl _, by simp, fun _ => .inl⟩
  simp only [hostC, service, serveWith, if_neg hi, linkOf]; split <;> rfl
def opensAt (z : Seeds p.N π) (l : Party p) (c : π.kem.CT) : Key := (uniformKey p.C True z l c).getD (π.opens (z.kem l).2 c)
theorem Gives.decaps {j : Party p} (hj : j ∉ p.C) (c) : Gives T z ν inlaid m b (use (.decaps j c)) (opensAt z j c) ∅ := fun l => by
  refine ⟨l, (serve_call ..).trans ?_, List.suffix_refl _, by simp, fun _ => .inl⟩
  simp only [hostC, service, serveWith, if_neg hj, opensAt]; cases uniformKey p.C True z j c <;> rfl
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
end Gyre.Keyed.Typed.Lifted

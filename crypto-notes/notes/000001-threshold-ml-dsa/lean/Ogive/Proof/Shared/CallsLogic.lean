import Common.Tools.Calls
import Common.Hops.Proof.Basic
import Ogive.Statement.Keeper
/-! # Counts of calls, with a condition on the result -/
noncomputable section
namespace Ogive
open Classical Function Common Common.Hop

/-- A count of marked calls with a condition on the result, for a monad. -/
structure Logic (M : Type → Type 1) [Monad M] where
  t : {α : Type} → M α → ℕ → (α → Prop) → Prop
  pure' : ∀ {α : Type} {a : α} {m : ℕ} {P : α → Prop}, P a → t (pure a) m P
  bind' : ∀ {α β : Type} {x : M α} {f : α → M β} {a b : ℕ} {P : α → Prop} {P' : β → Prop}, t x a P → (∀ y, P y → t (f y) b P') → t (x >>= f) (a + b) P'
  map' : ∀ {α β : Type} {x : M α} {f : α → β} {m : ℕ} {P : β → Prop}, t x m (fun a => P (f a)) → t (f <$> x) m P
  void' : ∀ {α : Type} {x : M α} {m : ℕ} {P : α → Prop}, t x m P → t (discard x) m fun _ => True
  mono' : ∀ {α : Type} {x : M α} {a m : ℕ} {P P' : α → Prop}, t x a P → a ≤ m → (∀ y, P y → P' y) → t x m P'
namespace Logic
variable {M : Type → Type 1} [Monad M] (L : Logic M) {α β σ : Type} {a b m : ℕ} {P : α → Prop} {P' : β → Prop}
/-- x makes at most m marked calls on each path and returns a value in P. -/
def T (x : M α) (m : ℕ) (P : α → Prop) : Prop := L.t x m P
/-- A count with no condition. -/
abbrev U (x : M α) (m : ℕ) : Prop := L.T x m fun _ => True
variable {L}
theorem gives {x : α} (h : P x) : L.T (Pure.pure x) m P := L.pure' h
theorem seq {x : M α} {f : α → M β} (h : L.T x a P) (k : ∀ y, P y → L.T (f y) b P') : L.T (x >>= f) (a + b) P' := L.bind' h k
theorem onMap {x : M α} {f : α → β} (h : L.T x m fun a => P' (f a)) : L.T (f <$> x) m P' := L.map' h
theorem void {x : M α} (h : L.T x m P) : L.U (discard x) m := L.void' h
theorem T.le {x : M α} (h : L.T x a P) (l : a ≤ m) : L.T x m P := L.mono' h l fun _ => id
theorem T.any {x : M α} (h : L.T x a P) : L.U x a := L.mono' h le_rfl fun _ _ => trivial
theorem T.imp {x : M α} {P'' : α → Prop} (h : L.T x a P) (k : ∀ y, P y → P'' y) : L.T x a P'' := L.mono' h le_rfl k
theorem ret {x : α} : L.U (Pure.pure x) m := gives trivial
/-- A first part with no condition. -/
theorem next {x : M α} {f : α → M β} (h : L.U x a) (k : ∀ y, L.T (f y) b P') : L.T (x >>= f) (a + b) P' := seq h fun y _ => k y
/-- A first part that makes no call. -/
theorem free {x : M α} {f : α → M β} (h : L.T x 0 P) (k : ∀ y, P y → L.T (f y) b P') : L.T (x >>= f) b P' := (seq h k).le (by omega)
theorem last {x : M α} {f : α → β} (h : L.U x a) (k : ∀ y, P' (f y)) : L.T (x >>= fun y => Pure.pure (f y)) a P' := seq (b := 0) h fun y _ => gives (k y)
theorem onto {x : M α} {f : α → β} (h : L.U x a) (k : ∀ y, P' (f y)) : L.T (f <$> x) a P' := onMap (h.imp fun y _ => k y)
theorem umap {x : M α} {f : α → β} (h : L.U x a) : L.U (f <$> x) a := onMap h
theorem onIte {p : Prop} [Decidable p] {x y : M α} (h : p → L.T x m P) (h' : ¬ p → L.T y m P) : L.T (if p then x else y) m P := by
  split_ifs with c; exacts [h c, h' c]
theorem onElim {o : Option β} {x : M α} {y : β → M α} (h : L.T x m P) (h' : ∀ c, o = some c → L.T (y c) m P) : L.T (o.elim x y) m P := by
  cases o; exacts [h, h' _ rfl]
theorem onEach {n : ℕ} {x : Fin n → M α} (h : ∀ i, L.U (x i) a) : L.U (Common.each n x) (n * a) := by
  induction n with
  | zero => exact ret
  | succ n ih => exact T.le (next (h 0) fun _ => last (P' := fun _ => True) (ih fun i => h i.succ) fun _ => trivial) (by ring_nf; omega)
theorem onMapM [LawfulMonad M] {ι : Type} {l : List ι} {x : ι → M α} (h : ∀ i, L.U (x i) a) :
    L.T (l.mapM x) (l.length * a) fun r => r.length = l.length := by
  induction l with
  | nil => exact gives rfl
  | cons i l ih =>
    rw [List.mapM_cons]
    exact (next (h i) fun _ => seq (b := 0) ih fun _ e => gives (by simp [e])).le (by simp [Nat.succ_mul]; omega)

/-! ## Programs, states and steps that may refuse -/
section
variable {Q : Type} {R : Q → Type}
theorem calls_leaves {o : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} (h : p.Calls o a) (l : Leaves P p) (k : ∀ y, P y → (f y).Calls o b) :
    (p >>= f).Calls o (a + b) := by
  show (p.bind f).Calls o _
  induction p generalizing a with
  | ret y => exact (k y l).mono (Nat.le_add_left ..)
  | draw q c ih => exact fun y => ih y (h y) (l y)
  | ask x c ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun r => (ih r (h.2 r) (l r)).mono (by have := h.1; omega)⟩
theorem leaves_mono {P'' : α → Prop} {p : Prog Q R α} (l : Leaves P p) (k : ∀ y, P y → P'' y) : Leaves P'' p := by
  induction p with
  | ret y => exact k y l
  | draw q c ih => exact fun y => ih y (l y)
  | ask x c ih => exact fun r => ih r (l r)
def prog (o : Q → Bool) : Logic (Prog Q R) where
  t p m P := p.Calls o m ∧ Leaves P p
  pure' h := ⟨trivial, h⟩
  bind' h k := ⟨calls_leaves h.1 h.2 fun y hy => (k y hy).1, leaves_bind h.2 fun y hy => (k y hy).2⟩
  map' h := ⟨h.1.map, leaves_bind h.2 fun _ hy => hy⟩
  void' h := ⟨h.1.map, leaves_true _⟩
  mono' h l k := ⟨h.1.mono l, leaves_mono h.2 k⟩
theorem of_calls {o : Q → Bool} {p : Prog Q R α} (h : p.Calls o m) : (prog o).U p m := ⟨h, leaves_true _⟩
theorem onSample {o : Q → Bool} (p : PMF α) : (prog (R := R) o).U (Common.sample p) m := of_calls (Prog.Calls.sample p m)
end
variable (L) in
def state (σ : Type) : Logic (StateT σ M) where
  t x m P := ∀ s, L.T (x s) m fun r => P r.1
  pure' h _ := gives h
  bind' h k s := seq (h s) fun y hy => k y.1 hy y.2
  map' h s := seq (b := 0) (h s) fun _ hy => gives hy
  void' h s := seq (b := 0) (h s) fun _ _ => gives trivial
  mono' h l k s := L.mono' (h s) l fun y => k y.1
theorem onGet : (L.state σ).U (MonadState.get : StateT σ M σ) m := fun _ => gives trivial
theorem onModify (j : σ → σ) : (L.state σ).U (_root_.modify j : StateT σ M Unit) m := fun _ => gives trivial
variable (L) in
def option : Logic (OptionT M) where
  t x m P := L.T x.run m fun r => ∀ a ∈ r, P a
  pure' h := gives fun _ e => Option.some.inj e ▸ h
  bind' h k := seq h fun | some y, hy => k y (hy y rfl) | none, _ => gives nofun
  map' h := seq (b := 0) h fun | some y, hy => gives fun _ e => Option.some.inj e ▸ hy y rfl | none, _ => gives nofun
  void' h := seq (b := 0) h fun | some _, _ => gives fun _ _ => trivial | none, _ => gives nofun
  mono' h l k := L.mono' h l fun _ hy y e => k y (hy y e)
theorem onNeed (o : Option α) : L.option.T (Ogive.need o) m fun y => o = some y := gives fun _ e => e
theorem onTest (p : Prop) : L.option.T (Ogive.test p) m fun _ => p := gives fun _ e => by by_contra c; simp [c] at e
theorem onFail : L.option.T (failure : OptionT M α) m P := gives nofun
theorem onLift {x : M α} (h : L.T x m P) : L.option.T (OptionT.lift x) m P := seq (b := 0) h fun _ hy => gives fun _ e => Option.some.inj e ▸ hy
theorem mk' {x : M (Option α)} (h : L.T x m fun r => ∀ a ∈ r, P a) : L.option.T (OptionT.mk x) m P := h
theorem umk {x : M (Option α)} (h : L.U x m) : L.option.U (OptionT.mk x) m := T.imp (L := L) h fun _ _ _ _ => trivial
theorem onRun {x : OptionT M α} (h : L.option.T x m P) : L.U x.run m := T.any (L := L) h
/-- A step that may refuse keeps Inv if it does so where it passes and where it refuses. -/
theorem onElse {Inv : σ → Prop} {s : σ} {x : OptionT M (α × σ)} (h₀ : Inv s) (h : L.option.T x m fun r => Inv r.2) :
    L.T (Ogive.orElse s x) m fun r => Inv r.2 := onMap (T.imp (L := L) h fun | none, _ => h₀ | some r, hr => hr r rfl)
end Logic

/-! ## A host along a run -/
variable {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
theorem Logic.T.spends {p : Prog Q R α} {c N : ℕ} {P : α → Prop} (h : (Logic.prog o).T p c P) (l : c ≤ N) :
    Law.Spends o p N fun a m => P a ∧ N - c ≤ m := by
  obtain ⟨h, k⟩ := h
  induction p generalizing c N with
  | ret a => exact ⟨k, Nat.sub_le ..⟩
  | draw d j ih => exact fun b _ => ih b l (h b) (k b)
  | ask x j ih => exact ⟨h.1.trans l, fun r => (ih r (Nat.sub_le_sub_right l _) (h.2 r) (k r)).imp fun _ _ e => ⟨e.1, by have := h.1; have := e.2; omega⟩⟩
/-- A marked call costs at most 1 and each other call at most w, on states that keep Inv. At least e calls are left. -/
theorem spends_serve (Inv : σ → Prop) (w e : ℕ) (step : ∀ x s, Inv s → (Logic.prog o').T (h x s) (if o x then 1 else w) fun r => Inv r.2)
    {p : Prog Q R α} {q n N : ℕ} (hq : Law.Calls o p q) (hn : Law.Calls (!o ·) p n) {s : σ} (hs : Inv s) (l : q + w * n + e ≤ N) :
    Law.Spends o' (p.serve h s) N fun r m => Inv r.2 ∧ e ≤ m := by
  induction p generalizing q n s N with
  | ret a => exact ⟨hs, by omega⟩
  | draw d k ih => exact fun b hb => ih b (hq b hb) (hn b hb) hs l
  | ask x k ih =>
    obtain ⟨q₁, q₂⟩ := hq; obtain ⟨n₁, n₂⟩ := hn
    have t := step x s hs
    cases c : o x
    · simp only [c, Bool.not_false, Bool.toNat_true, Bool.toNat_false, Bool.false_eq_true, if_false, Nat.sub_zero] at q₂ n₁ n₂ t
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' n₁
      rw [Nat.mul_succ] at l
      exact Law.spends_bind.2 ((t.spends (by omega)).imp fun r m y => ih r.1 (q₂ _) (n₂ _) y.1 (by have := y.2; rw [Nat.add_sub_cancel]; omega))
    · simp only [c, Bool.not_true, Bool.toNat_true, Bool.toNat_false, if_true, Nat.sub_zero] at q₁ q₂ n₂ t
      exact Law.spends_bind.2 ((t.spends (by omega)).imp fun r m y => ih r.1 (q₂ _) (n₂ _) y.1 (by have := y.2; omega))
theorem calls_serve (Inv : σ → Prop) (w : ℕ) (step : ∀ x s, Inv s → (Logic.prog o').T (h x s) (if o x then 1 else w) fun r => Inv r.2)
    {p : Prog Q R α} {q n : ℕ} (hq : Law.Calls o p q) (hn : Law.Calls (!o ·) p n) {s : σ} (hs : Inv s) : Law.Calls o' (p.serve h s) (q + w * n) :=
  Law.calls_iff.2 ((spends_serve Inv w 0 step hq hn hs le_rfl).imp fun _ _ _ => trivial)
end Ogive

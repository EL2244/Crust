import Nunatak.Engine.Keygen.Statement.Party
import Common.Tools.OracleTable
/-! # Results that a table of answers explains, counts of calls, and potentials with a budget

A run of a program under lazily drawn oracles ends with tables that hold every answer that it read. `Ev τ p a` says that
`p` can return `a` when each call gets an answer that `τ` allows; `Ok` is the form for an honest party's programs, which
may stop. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Sound
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal

section General
variable {Q α β σ : Type} {R : Q → Type}

/-- The program can return `b` when each of its calls `x` gets an answer `y` with `τ x y`. -/
def Ev (τ : (x : Q) → R x → Prop) : Prog Q R α → α → Prop
  | .ret a, b => a = b
  | .draw _ k, b => ∃ y, Ev τ (k y) b
  | .ask x k, b => ∃ y, τ x y ∧ Ev τ (k y) b
theorem Ev.mono {τ τ' : (x : Q) → R x → Prop} (h : ∀ x y, τ x y → τ' x y) {p : Prog Q R α} {b : α} (e : Ev τ p b) :
    Ev τ' p b := by
  induction p with
  | ret a => exact e
  | draw l k ih => obtain ⟨y, e⟩ := e; exact ⟨y, ih y e⟩
  | ask x k ih => obtain ⟨y, t, e⟩ := e; exact ⟨y, h x y t, ih y e⟩
theorem ev_bind {τ : (x : Q) → R x → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {b : β} :
    Ev τ (p >>= f) b ↔ ∃ a, Ev τ p a ∧ Ev τ (f a) b := by
  induction p with
  | ret a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, e, h⟩ => by cases e; exact h⟩
  | draw l k ih =>
    exact ⟨fun ⟨y, h⟩ => let ⟨a, h1, h2⟩ := (ih y).1 h; ⟨a, ⟨y, h1⟩, h2⟩, fun ⟨a, ⟨y, h1⟩, h2⟩ => ⟨y, (ih y).2 ⟨a, h1, h2⟩⟩⟩
  | ask x k ih =>
    exact ⟨fun ⟨y, t, h⟩ => let ⟨a, h1, h2⟩ := (ih y).1 h; ⟨a, ⟨y, t, h1⟩, h2⟩,
      fun ⟨a, ⟨y, t, h1⟩, h2⟩ => ⟨y, t, (ih y).2 ⟨a, h1, h2⟩⟩⟩
/-- The end of a run explains its result, if states only grow and each answer is explained by the state after it. -/
theorem ev_of_mem {h : (x : Q) → σ → PMF (R x × σ)} {le : σ → σ → Prop} (refl : ∀ s, le s s)
    (trans : ∀ s s' s'', le s s' → le s' s'' → le s s'') {τ : σ → (x : Q) → R x → Prop}
    (hτ : ∀ s s', le s s' → ∀ x y, τ s x y → τ s' x y) (hh : ∀ x s, ∀ r ∈ (h x s).support, le s r.2 ∧ τ r.2 x r.1)
    (p : Prog Q R α) (s : σ) : ∀ r ∈ (lawWith h p s).support, le s r.2 ∧ Ev (τ r.2) p r.1 := by
  induction p generalizing s with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨refl s, rfl⟩
  | draw l k ih =>
    intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ⟨(ih b s r hb).1, b, (ih b s r hb).2⟩
  | ask x k ih =>
    intro r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨l1, t⟩ := hh x s y hy
    obtain ⟨l2, e⟩ := ih y.1 y.2 r hb
    exact ⟨trans _ _ _ l1 l2, y.1, hτ _ _ l2 x _ t, e⟩

/-- Two counts of calls give one budget with weights. -/
theorem spent_of_two {o o' : Q → Bool} (k : ℕ) {p : Prog Q R α} {a b : ℕ} (h : p.Calls o a) (h' : p.Calls o' b) :
    p.Spent (fun x => (o x).toNat + k * (o' x).toNat) (a + k * b) := by
  suffices ∀ {a b m}, p.Calls o a → p.Calls o' b → a + k * b ≤ m → p.Spent (fun x => (o x).toNat + k * (o' x).toNat) m from
    this h h' le_rfl
  clear h h'
  induction p with
  | ret a => intros; trivial
  | draw l f ih => intro a b m h h' l y; exact ih y (h y) (h' y) l
  | ask x f ih =>
    intro a b m h h' l
    have e1 := h.1
    have e2 := Nat.mul_le_mul_left k h'.1
    refine ⟨by dsimp only; omega, fun y => ih y (h.2 y) (h'.2 y) ?_⟩
    rw [Nat.mul_sub]; dsimp only; omega
/-- **A potential with a budget.** If no answer raises the potential in the mean as the budget falls, the potential at the
start bounds the mean of any value below it at the end. -/
theorem mean_le_budget {h : (x : Q) → σ → PMF (R x × σ)} {w : Q → ℕ} {Inv : ℕ → σ → Prop} {Ψ : ℕ → σ → ℝ≥0∞}
    {φ : α × σ → ℝ≥0∞} (hi : ∀ x s m, w x ≤ m → Inv m s → ∀ r ∈ (h x s).support, Inv (m - w x) r.2)
    (hh : ∀ x s m, w x ≤ m → Inv m s → mean (h x s) (fun r => Ψ (m - w x) r.2) ≤ Ψ m s)
    (hφ : ∀ m a s, Inv m s → φ (a, s) ≤ Ψ m s) {p : Prog Q R α} {m : ℕ} (hp : p.Spent w m) {s : σ} (hs : Inv m s) :
    mean (lawWith h p s) φ ≤ Ψ m s := by
  induction p generalizing s m with
  | ret a => exact (mean_pure _ _).le.trans (hφ m a s hs)
  | draw l k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b _ => ih b (hp b) hs)
  | ask x k ih =>
    exact (mean_bind _ _ _).le.trans ((mean_mono _ fun r hr => ih r.1 (hp.2 _) (hi x s m hp.1 hs r hr)).trans
      (hh x s m hp.1 hs))
/-- The values that the entries of a table name, at most `k` each. -/
theorem encard_named {Z Y : Type} {V : Z → Type} (T : Tab V) (f : (x : Z) → V x → Finset Y) {k m : ℕ}
    (hf : ∀ x v, (f x v).card ≤ k) (hT : Tab.size T ≤ m) :
    {y | ∃ x v, T x = some v ∧ y ∈ f x v}.encard ≤ (k * m : ℕ) := by
  have hfin : (Tab.dom T).Finite := Set.finite_of_encard_le_coe hT
  have hcard : hfin.toFinset.card ≤ m := by
    have : (hfin.toFinset.card : ℕ∞) ≤ m := by rw [← hfin.encard_eq_coe_toFinset_card]; exact hT
    exact_mod_cast this
  refine (Set.encard_le_encard (t := ↑(hfin.toFinset.biUnion fun x => (T x).elim ∅ (f x))) ?_).trans ?_
  · rintro y ⟨x, v, e, hy⟩
    exact mem_coe.2 (mem_biUnion.2 ⟨x, by simp [Tab.dom, e], by simpa [e] using hy⟩)
  · rw [Set.encard_coe_eq_coe_finsetCard]
    refine Nat.cast_le.2 ((card_biUnion_le_card_mul _ _ k fun x _ => ?_).trans ?_)
    · cases T x <;> simp [hf]
    · rw [Nat.mul_comm]; exact Nat.mul_le_mul_left k hcard
end General

/-! ## Programs of an honest party -/

variable {G : FieldQ} {κ : Kem} {α β : Type}

/-- The party's program can give `a`, without stopping, on answers that `τ` allows. -/
def Ok (τ : (x : PCall G κ) → x.Reply → Prop) (p : PProg G κ α) (a : α) : Prop := Ev τ p.run (some a)

variable {τ : (x : PCall G κ) → x.Reply → Prop}
theorem Ok.mono {τ' : (x : PCall G κ) → x.Reply → Prop} (h : ∀ x y, τ x y → τ' x y) {p : PProg G κ α} {a : α}
    (e : Ok τ p a) : Ok τ' p a := Ev.mono h e
@[simp] theorem ok_pure {a b : α} : Ok τ (pure a) b ↔ a = b := Option.some_inj
@[simp] theorem ok_fail {b : α} : Ok τ failure b ↔ False := ⟨fun h => (nomatch h), False.elim⟩
@[simp] theorem ok_bind {p : PProg G κ α} {f : α → PProg G κ β} {b : β} :
    Ok τ (p >>= f) b ↔ ∃ a, Ok τ p a ∧ Ok τ (f a) b := by
  unfold Ok
  rw [OptionT.run_bind, Option.elimM, ev_bind]
  refine ⟨fun ⟨o, h1, h2⟩ => ?_, fun ⟨a, h1, h2⟩ => ⟨some a, h1, h2⟩⟩
  cases o with
  | none => exact nomatch h2
  | some a => exact ⟨a, h1, h2⟩
@[simp] theorem ok_map {p : PProg G κ α} {f : α → β} {b : β} : Ok τ (f <$> p) b ↔ ∃ a, Ok τ p a ∧ f a = b := by
  rw [← bind_pure_comp, ok_bind]; simp only [ok_pure]
@[simp] theorem ok_kem {x : PCall G κ} {y : x.Reply} : Ok τ (kem x) y ↔ τ x y :=
  ⟨fun ⟨_, t, e⟩ => by cases e; exact t, fun t => ⟨y, t, rfl⟩⟩
@[simp] theorem ok_ask {x : Call G κ} {y : x.Reply} : Ok τ (ask x) y ↔ τ (.oracle x) y := ok_kem (x := .oracle x)
@[simp] theorem ok_need {b : Prop} {u : Unit} : Ok τ (need b : PProg G κ Unit) u ↔ b := by
  unfold need; split_ifs <;> simp [*]
theorem ok_ite {b : Prop} [Decidable b] {p p' : PProg G κ α} {a : α} :
    Ok τ (if b then p else p') a ↔ (b ∧ Ok τ p a) ∨ (¬ b ∧ Ok τ p' a) := by split_ifs <;> simp [*]

/-- Each result of the program meets `P`, on any answers. -/
def Post (P : α → Prop) (p : PProg G κ α) : Prop := ∀ τ a, Ok τ p a → P a
theorem Post.pure {P : α → Prop} {a : α} (h : P a) : Post P (pure a : PProg G κ α) := fun _ _ e => ok_pure.1 e ▸ h
theorem Post.fail {P : α → Prop} : Post P (failure : PProg G κ α) := fun _ _ e => (ok_fail.1 e).elim
theorem Post.bind' {P : β → Prop} {p : PProg G κ α} {f : α → PProg G κ β} (S : α → Prop) (hp : Post S p)
    (h : ∀ a, S a → Post P (f a)) : Post P (p >>= f) := fun τ b e =>
  let ⟨a, h1, h2⟩ := ok_bind.1 e; h a (hp τ a h1) τ b h2
theorem Post.bind {P : β → Prop} {p : PProg G κ α} {f : α → PProg G κ β} (h : ∀ a, Post P (f a)) : Post P (p >>= f) :=
  Post.bind' (fun _ => True) (fun _ _ _ => trivial) fun a _ => h a
theorem Post.pure_bind {P : β → Prop} {a : α} {f : α → PProg G κ β} (h : Post P (f a)) : Post P (Pure.pure a >>= f) :=
  Post.bind' (· = a) (Post.pure rfl) fun _ e => e ▸ h
theorem Post.fail_bind {P : β → Prop} {f : α → PProg G κ β} : Post P (failure >>= f) :=
  Post.bind' (fun _ => False) Post.fail fun _ e => e.elim

/-- The calls of the oracles among a party's calls. -/
def isOracle : PCall G κ → Bool
  | .oracle _ => true
  | _ => false
/-- The program makes at most `n` calls of the oracles. -/
class Cnt (p : PProg G κ α) (n : outParam ℕ) : Prop where
  calls : p.run.Calls isOracle n
namespace Cnt
theorem of {p : PProg G κ α} {a n : ℕ} [h : Cnt p a] (l : a ≤ n) : Cnt p n := ⟨h.calls.mono l⟩
theorem pure {a : α} {n : ℕ} : Cnt (Pure.pure a : PProg G κ α) n := ⟨trivial⟩
theorem fail {n : ℕ} : Cnt (failure : PProg G κ α) n := ⟨trivial⟩
theorem bind {p : PProg G κ α} {f : α → PProg G κ β} {a n : ℕ} [h : Cnt p a] (l : a ≤ n) (hf : ∀ x, Cnt (f x) (n - a)) :
    Cnt (p >>= f) n := by
  refine ⟨?_⟩
  rw [OptionT.run_bind, Option.elimM]
  refine h.calls.bind_le (b := n - a) (fun o => ?_) (by omega)
  cases o with
  | none => trivial
  | some x => exact (hf x).calls
instance (a : α) : Cnt (Pure.pure a : PProg G κ α) 0 := pure
instance : Cnt (failure : PProg G κ α) 0 := fail
instance (x : Call G κ) : Cnt (ask x) 1 := ⟨⟨le_rfl, fun _ => trivial⟩⟩
instance (p : Party) (ss : Str32) (s : Str64) : Cnt (kem (.derive p ss s) : PProg G κ _) 0 := ⟨⟨le_rfl, fun _ => trivial⟩⟩
instance (p : Party) (k : Str32) (s : Str64) : Cnt (kem (.seed p k s) : PProg G κ _) 0 := ⟨⟨le_rfl, fun _ => trivial⟩⟩
instance (j : Party) : Cnt (kem (.keypair j) : PProg G κ _) 0 := ⟨⟨le_rfl, fun _ => trivial⟩⟩
instance (j : Party) (ek : κ.EK) : Cnt (kem (.encaps j ek) : PProg G κ _) 0 := ⟨⟨le_rfl, fun _ => trivial⟩⟩
instance (j : Party) (ct : κ.CT) : Cnt (kem (.decaps j ct) : PProg G κ _) 0 := ⟨⟨le_rfl, fun _ => trivial⟩⟩
instance (b : Prop) : Cnt (need b : PProg G κ Unit) 0 := by unfold need; split; exacts [pure, fail]
instance {p : PProg G κ α} {f : α → β} {a : ℕ} [Cnt p a] : Cnt (f <$> p) a := by
  rw [← bind_pure_comp]; exact bind le_rfl fun _ => pure
theorem mapM {γ : Type} {f : γ → PProg G κ α} {a : ℕ} (h : ∀ x, Cnt (f x) a) (l : List γ) {k : ℕ} (hl : l.length ≤ k) :
    Cnt (l.mapM f) (k * a) := by
  induction l generalizing k with
  | nil => exact pure
  | cons x l ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hl; omega⟩
    have := ih (k := k) (by simpa using hl)
    have := h x
    rw [List.mapM_cons]
    exact bind (a := a) (by nlinarith) fun _ => bind (a := k * a) (by rw [Nat.succ_mul]; omega) fun _ => pure
theorem foldlM {γ : Type} {f : α → γ → PProg G κ α} {a : ℕ} (h : ∀ s x, Cnt (f s x) a) (l : List γ) {k : ℕ}
    (hl : l.length ≤ k) (s : α) : Cnt (l.foldlM f s) (k * a) := by
  induction l generalizing k s with
  | nil => exact pure
  | cons x l ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hl; omega⟩
    have := h s x
    rw [List.foldlM_cons]
    refine bind (a := a) (by nlinarith) fun s' => ?_
    have := ih (k := k) (by simpa using hl) s'
    exact of (a := k * a) (by rw [Nat.succ_mul]; omega)
end Cnt

end Nunatak.Engine.Keygen.Sound

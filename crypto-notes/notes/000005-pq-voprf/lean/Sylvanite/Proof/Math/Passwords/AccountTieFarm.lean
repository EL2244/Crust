import Sylvanite.Proof.Math.Passwords.AccountTieView
/-! All accounts against the layer's table. -/
namespace Sylvanite.Pw.Account
open Final Harden Web

variable {K St : Type} {s s' : Rear K St} {V V' : ℕ → Option ℕ} {t t' : Table}

def Vers (V : ℕ → Option ℕ) (c : ℕ) (s : Rear K St) : Prop :=
  (∀ v i, V v = some i → 2 ≤ v ∧ v < c ∧ i < s.back.stored.length) ∧ ∀ v v' i, V v = some i → V v' = some i → v = v'

structure Farm (V : ℕ → Option ℕ) (A : ℕ → Acct St) (kept : ℕ → Option Bytes) (t : Table) (s : Rear K St) : Prop where
  one : ∀ n, One V t s (A n) (kept n)
  two : 2 ≤ t.count
  vers : Vers V t.count s
  stamps : ∀ n n', ∀ e ∈ (A n).book.log, ∀ e' ∈ (A n').book.log, e.1 = e'.1 → n = n'
  names : ∀ n n', (A n).book.notes.named → (A n').book.notes.named → (A n).name = (A n').name → n = n'
  free : ∀ g, t.count ≤ g → t.jobs g = []
  apart : ∀ g g' (x x' : ℕ) (w w' : Wait), (t.jobs g)[x]? = some (some w) → (t.jobs g')[x']? = some (some w') → w.j = w'.j →
    g = g' ∧ x = x'
  below : ∀ g (x : ℕ) (w : Wait), (t.jobs g)[x]? = some (some w) → w.j < s.back.jobs.length
  unknown : ∀ u ∈ s.back.unknown, ∃ n g, (A n).book.notes.named ∧ u = ((A n).name, len64 g) ∧ (A n).book.notes.unknown = some g

/-- What a step of the account `a` does. -/
structure Step (V : ℕ → Option ℕ) (t : Table) (s : Rear K St) (a : Acct St) (V' : ℕ → Option ℕ) (t' : Table) (s' : Rear K St)
    (a' : Acct St) (kept' : Option Bytes) : Prop where
  one : One V' t' s' a' kept'
  later : ∃ j, Later j s s' ∧ ∀ n ∈ j, ∃ (g x : ℕ) (w : Wait), a.book.owns g ∧ (t.jobs g)[x]? = some (some w) ∧ w.j = n
  more : ∀ v i, V v = some i → V' v = some i
  vers : Vers V' t'.count s'
  table : ∀ g, ¬ a'.book.owns g → t'.cur g = t.cur g ∧ t'.jobs g = t.jobs g
  grows : t.stored <+: t'.stored ∧ t.names ⊆ t'.names ∧ t.count ≤ t'.count
  due : ∀ v, (∀ e, (v, e) ∉ a.book.log) → t'.due v = t.due v
  stamps : ∀ e ∈ a'.book.log, e ∈ a.book.log ∨ t.count ≤ e.1
  name : a'.book.notes.named → a.book.notes.named ∧ a'.name = a.name ∨ a'.name ∉ t.names
  keeps : a.book.notes.named → a'.book.notes.named ∧ a'.name = a.name ∧ ∀ g, a.book.notes.unknown = some g → a'.book.notes.unknown = some g
  jobs : ∃ g₀, ∀ g (x : ℕ) (w : Wait), (t'.jobs g)[x]? = some (some w) →
    (t.jobs g)[x]? = some (some w) ∨ g = g₀ ∧ x = (t.jobs g).length ∧ s.back.jobs.length ≤ w.j
  unknown : ∀ u ∈ s'.back.unknown, u ∈ s.back.unknown ∨
    ∃ g, a'.book.notes.named ∧ u = (a'.name, len64 g) ∧ a'.book.notes.unknown = some g

variable {A : ℕ → Acct St} {kept : ℕ → Option Bytes}

theorem One.lt {a : Acct St} {k g} (o : One V t s a k) (x : a.book.owns g) : g < t.count :=
  x.elim (fun x => (o.stamps _ x).2) fun x => (o.stamps _ x).2

theorem Farm.update (F : Farm V A kept t s) {n a' k'} (p : Step V t s (A n) V' t' s' a' k') :
    Farm V' (Function.update A n a') (Function.update kept n k') t' s' := by
  obtain ⟨j, l, hj⟩ := p.later
  obtain ⟨g₀, mv⟩ := p.jobs
  have own {m g} (e : m ≠ n) (x : (A m).book.owns g) : ¬ (A n).book.owns g ∧ ¬ a'.book.owns g := by
    have a : ∀ y, (g, y) ∉ (A n).book.log := fun y z => x.elim (fun x => e (F.stamps _ _ _ x _ z rfl)) fun x => e (F.stamps _ _ _ x _ z rfl)
    have b : ∀ y, (g, y) ∉ a'.book.log := fun y z => (p.stamps _ z).elim (a y) (((F.one m).lt x).not_ge ·)
    exact ⟨fun z => z.elim (a _) (a _), fun z => z.elim (b _) (b _)⟩
  have up {P : ℕ → Acct St → Prop} (x : P n a') (y : ∀ m ≠ n, P m (A m)) (m) : P m (Function.update A n a' m) := by
    by_cases e : m = n
    · subst e; rwa [Function.update_self]
    · rw [Function.update_of_ne e]; exact y m e
  refine ⟨fun m => ?_, F.two.trans p.grows.2.2, p.vers, fun m m' => ?_, fun m m' => ?_, fun g x => ?_,
    fun g g' x x' w w' a a' y => ?_, fun g x w a => ?_, fun u x => ?_⟩
  · by_cases e : m = n
    · subst e; simp only [Function.update_self]; exact p.one
    simp only [Function.update_of_ne e]
    refine (F.one m).grow l p.more (fun g x y z c => ?_) (fun g x => p.table g (own e x).2) p.grows.1 p.grows.2.1 p.grows.2.2
      fun v _ x => p.due v fun _ z => e (F.stamps _ _ _ x _ z rfl)
    obtain ⟨_, z⟩ := List.getElem?_of_mem z
    obtain ⟨g', _, _, o, z', c⟩ := hj _ c.symm
    exact (own e x).1 ((F.apart _ _ _ _ _ _ z z' c.symm).1 ▸ o)
  · have new {m} (e : m ≠ n) : ∀ x ∈ a'.book.log, ∀ y ∈ (A m).book.log, x.1 ≠ y.1 := fun x a y b c =>
      (p.stamps x a).elim (fun a => e (F.stamps _ _ _ b _ a c.symm)) fun a => by have := ((F.one m).stamps y b).2; omega
    refine up (P := fun m a => ∀ e ∈ a.book.log, ∀ e' ∈ (Function.update A n a' m').book.log, e.1 = e'.1 → m = m')
      (up (P := fun m' a => ∀ e ∈ a'.book.log, ∀ e' ∈ a.book.log, e.1 = e'.1 → n = m') (fun _ _ _ _ _ => rfl)
        (fun m e x a y b c => (new e x a y b c).elim) m') (fun m e => ?_) m
    exact up (P := fun m' a => ∀ e ∈ (A m).book.log, ∀ e' ∈ a.book.log, e.1 = e'.1 → m = m')
      (fun x a y b c => (new e y b x a c.symm).elim) (fun m' _ => F.stamps m m') m'
  · have new {m} (e : m ≠ n) (a : a'.book.notes.named) (b : (A m).book.notes.named) : a'.name ≠ (A m).name := fun c =>
      (p.name a).elim (fun a => e (F.names _ _ b a.1 (c.symm.trans a.2))) fun a => a (c ▸ ((F.one m).name b).1)
    refine up (P := fun m a => a.book.notes.named → (Function.update A n a' m').book.notes.named →
        a.name = (Function.update A n a' m').name → m = m')
      (up (P := fun m' a => a'.book.notes.named → a.book.notes.named → a'.name = a.name → n = m') (fun _ _ _ => rfl)
        (fun m e a b c => (new e a b c).elim) m') (fun m e => ?_) m
    exact up (P := fun m' a => (A m).book.notes.named → a.book.notes.named → (A m).name = a.name → m = m')
      (fun a b c => (new e b a c.symm).elim) (fun m' _ => F.names m m') m'
  · rw [(p.table g fun y => (p.one.lt y).not_ge x).2]; exact F.free g (p.grows.2.2.trans x)
  · rcases mv _ _ _ a with a | a <;> rcases mv _ _ _ a' with a' | a'
    · exact F.apart _ _ _ _ _ _ a a' y
    · have := F.below _ _ _ a; omega
    · have := F.below _ _ _ a'; omega
    · obtain ⟨rfl, rfl, -⟩ := a; obtain ⟨rfl, rfl, -⟩ := a'; exact ⟨rfl, rfl⟩
  · by_cases e : a'.book.owns g
    · have := rel_get (p.one.jobs g e) x
      rw [a] at this
      generalize (a'.jobs g)[x]? = r at this
      rcases this with (_ | m) | _
      exact (‹Due ..›).1.lt
    · rw [(p.table g e).2] at a
      exact (F.below _ _ _ a).trans_le l.jobs.length_le
  · rcases p.unknown u x with x | ⟨g, x⟩
    · obtain ⟨m, g, a, b, c⟩ := F.unknown u x
      refine ⟨m, g, ?_⟩
      by_cases e : m = n
      · subst e; rw [Function.update_self]
        have := p.keeps a
        exact ⟨this.1, this.2.1 ▸ b, this.2.2 _ c⟩
      · rw [Function.update_of_ne e]; exact ⟨a, b, c⟩
    · exact ⟨n, g, by rwa [Function.update_self]⟩

/-- The game changes only where the accounts do not look. -/
theorem Farm.still (F : Farm V A kept t s) (l : Later none s s') (st : s'.back.stored = s.back.stored)
    (u : s'.back.unknown = s.back.unknown) {ks c} (h : t.count ≤ c) : Farm V A kept { t with keys := ks, count := c } s' :=
  { F with
    one := fun n => (F.one n).grow l (fun _ _ => id) (fun _ _ _ _ => nofun) (fun _ _ => ⟨rfl, rfl⟩) List.prefix_rfl (fun _ => id) h
      fun _ _ _ => rfl
    two := F.two.trans h
    vers := ⟨fun v i x => have := F.vers.1 v i x; ⟨this.1, this.2.1.trans_le h, st ▸ this.2.2⟩, F.vers.2⟩
    free := fun g x => F.free g (h.trans x)
    below := fun g x w a => (F.below g x w a).trans_le l.jobs.length_le
    unknown := u ▸ F.unknown }

theorem Farm.tell (F : Farm V A kept t s) (n u) :
    Farm V (Function.update A n { A n with book.told := (A n).book.told ++ [u] }) kept t s := by
  have := F.update (n := n) (k' := kept n) ⟨(F.one n).tell u, ⟨none, .refl .., nofun⟩, fun _ _ => id, F.vers, fun _ _ => ⟨rfl, rfl⟩,
    ⟨List.prefix_rfl, fun _ => id, le_rfl⟩, fun _ _ => rfl, fun _ => .inl, fun x => .inl ⟨x, rfl⟩, fun x => ⟨x, rfl, fun _ => id⟩,
    ⟨0, fun _ _ _ => .inl⟩, fun _ => .inl⟩
  rwa [Function.update_eq_self] at this

theorem Farm.init : Farm (K := K) (St := St) (fun _ => none) (fun _ => {}) (fun _ => none) {} {} where
  one _ := ⟨.nil, nofun, nofun, fun _ => rfl, fun _ => rfl, nofun, rfl, nofun, ⟨nofun, nofun⟩, by rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩), fun _ _ => rfl⟩
  two := le_rfl
  vers := ⟨nofun, nofun⟩
  stamps := nofun
  names := nofun
  free _ _ := rfl
  apart := nofun
  below := nofun
  unknown := nofun

end Sylvanite.Pw.Account

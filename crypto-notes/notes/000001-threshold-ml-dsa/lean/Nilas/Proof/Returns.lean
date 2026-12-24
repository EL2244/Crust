import Nilas.Statement.Returns
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Group.Action.Defs
/-! # The invariant behind `Nilas.Returns.OneLine` -/
namespace Nilas.Returns
open Function Classical Finset
variable {Y : Setting}

/-- A run has passed the raises below its count, in order, and its ledger and nonces follow them. -/
structure Line (w : World Y) (m : Memory Y) (r : Run Y) (f : ℕ → Act Y) (A : Finset ℕ) : Prop where
  yes : ∀ i < r.count, (r.o, i, f i) ∈ w.raised
  shut : r.opened = none → r.count = 0 ∧ r.revealed = 0
  counts : r.opened ≠ none → r.count = r.revealed + 1
  old : ∀ i t q, 1 ≤ i → i < r.count → f i = .reveal t q → t.2.2.2 < r.made
  free : ∀ t, t.1 = r.o → m.nonces t = some none → t.2.2.2 < r.made ∧ ∀ i q, 1 ≤ i → i < r.count → f i ≠ .reveal t q
  held : ∀ t q, t.1 = r.o → m.nonces t = some (some q) →
    (t, q) ∈ w.bound ∧ ∃ i, 1 ≤ i ∧ i < r.count ∧ i ∉ A ∧ f i = .reveal t q
  sub : A ⊆ Ico 1 r.count
  card : A.card = r.answered
  ledger : ∀ j, r.ledger j = ∑ i ∈ A, (f i).charge j
structure Sound (w : World Y) (m : Memory Y) : Prop where
  one : ∀ ℓ ℓ' r r', m.runs ℓ = some r → m.runs ℓ' = some r' → r.o = r'.o → ℓ = ℓ'
  owned : ∀ t v, m.nonces t = some v → m.Holds t.1
  line : ∀ ℓ r, m.runs ℓ = some r → Nonempty Y.Request → ∃ f A, Line w m r f A
structure Store (w : World Y) : Prop where
  marked : ∀ o ∈ w.marked, w.count o = none
  below : ∀ o j x, (o, j, x) ∈ w.raised → o ∈ w.marked ∨ ∃ c, w.count o = some c ∧ j < c
  oneRaise : ∀ o j x x', (o, j, x) ∈ w.raised → (o, j, x') ∈ w.raised → x = x'
  filed : ∀ o a, (o, a) ∈ w.made → o ∈ w.marked ∨ w.count o ≠ none
  oneMake : ∀ o a a', (o, a) ∈ w.made → (o, a') ∈ w.made → a = a'
structure Left (w : World Y) : Prop where
  offered : w.offered ⊆ w.made
  opened : ∀ o q, (o, q) ∈ w.opened → (o, 0, Act.open q) ∈ w.raised
  bound : ∀ t q, (t, q) ∈ w.bound → ∃ k, ∃ f : ℕ → Act Y, 1 ≤ k ∧ (∀ i ≤ k, (t.1, i, f i) ∈ w.raised) ∧ f k = .reveal t q ∧
    ∀ i q', 1 ≤ i → i < k → f i ≠ .reveal t q'
  answered : ∀ t q, (t, q) ∈ w.answered → (t, q) ∈ w.bound ∧ ∃ k, ∃ f : ℕ → Act Y, 1 ≤ k ∧ (∀ i ≤ k, (t.1, i, f i) ∈ w.raised) ∧
    f k = .reveal t q ∧ ∀ j, ∑ i ∈ Icc 1 k, (f i).charge j ≤ Y.B
def Inv (w : World Y) : Prop := Store w ∧ Left w ∧ ∀ m ∈ w.versions, Sound w m

theorem Line.mono {w w' : World Y} {m r f A} (h : Line w m r f A) (a : w.raised ⊆ w'.raised) (b : w.bound ⊆ w'.bound) :
    Line w' m r f A :=
  { h with yes := fun i hi => a (h.yes i hi), held := fun t q x y => ⟨b (h.held t q x y).1, (h.held t q x y).2⟩ }
theorem Sound.mono {w w' : World Y} {m} (h : Sound w m) (a : w.raised ⊆ w'.raised) (b : w.bound ⊆ w'.bound) : Sound w' m :=
  { h with line := fun ℓ r x n => let ⟨f, A, y⟩ := h.line ℓ r x n; ⟨f, A, y.mono a b⟩ }
theorem Left.more {w w' : World Y} (h : Left w) (a : w.raised ⊆ w'.raised) (b : w.made ⊆ w'.made) (c : w'.offered = w.offered)
    (d : w'.opened = w.opened) (e : w'.bound = w.bound) (g : w'.answered = w.answered) : Left w' where
  offered := c ▸ h.offered.trans b
  opened o q x := a (h.opened o q (d ▸ x))
  bound t q x := let ⟨k, f, p, y, z⟩ := h.bound t q (e ▸ x); ⟨k, f, p, fun i hi => a (y i hi), z⟩
  answered t q x := let ⟨u, k, f, p, y, z⟩ := h.answered t q (g ▸ x); ⟨e ▸ u, k, f, p, fun i hi => a (y i hi), z⟩

/-- A step that changes run `ℓ`, keeps its origin and touches only nonces of this origin keeps the memory sound, if the new run has its line. -/
theorem Sound.change {w w' : World Y} {m m' : Memory Y} {ℓ r r'} (h : Sound w m) (a : w.raised ⊆ w'.raised) (b : w.bound ⊆ w'.bound)
    (hr : m.runs ℓ = some r) (runs : m'.runs = update m.runs ℓ (some r')) (ho : r'.o = r.o)
    (ns : ∀ t, t.1 ≠ r.o → m'.nonces t = m.nonces t) (new : ∃ f A, Line w' m' r' f A) : Sound w' m' := by
  have back : ∀ k x, m'.runs k = some x → ∃ y, m.runs k = some y ∧ y.o = x.o ∧ (k ≠ ℓ → y = x) ∧ (k = ℓ → x = r') := fun k x hx => by
    rw [runs] at hx
    by_cases e : k = ℓ
    · subst e; rw [update_self] at hx; cases hx; exact ⟨r, hr, ho.symm, fun n => (n rfl).elim, fun _ => rfl⟩
    · rw [update_of_ne e] at hx; exact ⟨x, hx, rfl, fun _ => rfl, fun n => (e n).elim⟩
  refine ⟨fun k k' x x' p p' e => ?_, fun t v p => ?_, fun k x p ne0 => ?_⟩
  · obtain ⟨y, u, v, -⟩ := back k x p; obtain ⟨y', u', v', -⟩ := back k' x' p'
    exact h.one k k' y y' u u' (by rw [v, v', e])
  · by_cases e : t.1 = r.o
    · exact ⟨ℓ, r', by rw [runs, update_self], ho.trans e.symm⟩
    · obtain ⟨k, x, u, v'⟩ := h.owned t v (ns t e ▸ p)
      have : k ≠ ℓ := fun n => e (by subst n; rw [hr] at u; cases u; exact v'.symm)
      exact ⟨k, x, by rw [runs, update_of_ne this, u], v'⟩
  · obtain ⟨y, u, -, v, v'⟩ := back k x p
    by_cases e : k = ℓ
    · exact v' e ▸ new
    · cases v e
      obtain ⟨f, A, l⟩ := h.line k x u ne0
      have ne : x.o ≠ r.o := fun n => e (h.one k ℓ x r u hr n)
      have l' := l.mono a b
      exact ⟨f, A, { l' with
        free := fun t p q => l'.free t p (ns t (p ▸ ne) ▸ q)
        held := fun t z p q => l'.held t z p (ns t (p ▸ ne) ▸ q) }⟩

theorem Sound.fewer {w : World Y} {m m' : Memory Y} (h : Sound w m) (runs : ∀ k x, m'.runs k = some x → m.runs k = some x)
    (ns : ∀ t v, m'.nonces t = some v → m.nonces t = some v ∧ (m.Holds t.1 → m'.Holds t.1)) : Sound w m' :=
  ⟨fun k k' x x' p p' => h.one k k' x x' (runs _ _ p) (runs _ _ p'), fun t v p => (ns t v p).2 (h.owned t v (ns t v p).1),
    fun k x p n => let ⟨f, A, l⟩ := h.line k x (runs _ _ p) n
      ⟨f, A, { l with free := fun t a b => l.free t a (ns t _ b).1, held := fun t q a b => l.held t q a (ns t _ b).1 }⟩⟩

theorem versions_add {w w' : World Y} {m} (h : ∀ x ∈ w.versions, Sound w x) (a : w.raised ⊆ w'.raised) (b : w.bound ⊆ w'.bound)
    (v : w'.versions = insert m w.versions) (new : Sound w' m) : ∀ x ∈ w'.versions, Sound w' x := fun x hx => by
  rw [v] at hx
  rcases hx with rfl | hx
  · exact new
  · exact (h x hx).mono a b

/-- The test of Answer bounds the charges of all Reveals on the path. -/
theorem path_fits (hW : ∀ t q j, Y.e t q j ≤ Y.W) {w m} {r : Run Y} {f A} (l : Line w m r f A) {i t q} (h1 : 1 ≤ i) (h2 : i < r.count)
    (hA : i ∉ A) (hf : f i = .reveal t q) (ho : r.opened ≠ none) (j)
    (fit : r.ledger j + Y.W * (r.revealed - r.answered - 1) + Y.e t q j ≤ Y.B) : ∑ k ∈ Icc 1 i, (f k).charge j ≤ Y.B := by
  have c := l.counts ho
  have sub : insert i A ⊆ Ico 1 r.count := insert_subset (mem_Ico.2 ⟨h1, h2⟩) l.sub
  have rest : ∑ k ∈ Ico 1 r.count \ insert i A, (f k).charge j ≤ Y.W * (r.revealed - r.answered - 1) := by
    refine (sum_le_card_nsmul _ _ Y.W fun k _ => ?_).trans ?_
    · cases f k
      · exact Nat.zero_le _
      · exact hW ..
    · rw [card_sdiff_of_subset sub, card_insert_of_notMem hA, l.card, Nat.card_Ico, smul_eq_mul, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
  have all := sum_sdiff (f := fun k => (f k).charge j) sub
  rw [sum_insert hA, ← l.ledger, hf] at all
  have le : ∑ k ∈ Icc 1 i, (f k).charge j ≤ ∑ k ∈ Ico 1 r.count, (f k).charge j :=
    sum_le_sum_of_subset fun k hk => mem_Ico.2 ⟨(mem_Icc.1 hk).1, by have := (mem_Icc.1 hk).2; omega⟩
  simp only [Act.charge] at all le rest ⊢
  omega

theorem step (hW : ∀ t q j, Y.e t q j ≤ Y.W) {w w' : World Y} (s : Step .all w w') (h : Inv w) : Inv w' := by
  obtain ⟨S, L, V⟩ := h
  have id := @Set.Subset.rfl
  cases s with
  | @make o a h0 h1 =>
    refine ⟨⟨fun p hp => ?_, fun p j x hp => ?_, S.oneRaise, fun p b hp => ?_, fun p b b' hp hp' => ?_⟩,
      L.more id (Set.subset_insert ..) rfl rfl rfl rfl, fun m hm => (V m hm).mono id id⟩
    · have : p ≠ o := fun e => h1 (e ▸ hp)
      simpa [update_of_ne this] using S.marked p hp
    · by_cases e : p = o
      · subst e; rcases S.below p j x hp with u | ⟨c, u, -⟩
        · exact .inl u
        · rw [h0] at u; cases u
      · simpa [update_of_ne e] using S.below p j x hp
    · by_cases e : p = o
      · subst e; exact .inr (by simp)
      · rcases hp with u | u
        · cases u; exact (e rfl).elim
        · simpa [update_of_ne e] using S.filed p b u
    · have no : ∀ c, (o, c) ∉ w.made := fun c u => (S.filed o c u).elim h1 fun n => n h0
      rcases hp with u | u <;> rcases hp' with u' | u'
      · cases u; cases u'; rfl
      · cases u; exact (no _ u').elim
      · cases u'; exact (no _ u).elim
      · exact S.oneMake p b b' u u'
  | @raise o j x h0 =>
    have un : o ∉ w.marked := fun u => by rw [S.marked o u] at h0; cases h0
    refine ⟨⟨fun p hp => ?_, fun p k y hp => ?_, fun p k y y' hp hp' => ?_, fun p b hp => ?_, S.oneMake⟩,
      L.more (Set.subset_insert ..) id rfl rfl rfl rfl, fun m hm => (V m hm).mono (Set.subset_insert ..) id⟩
    · have : p ≠ o := fun e => un (e ▸ hp)
      simpa [update_of_ne this] using S.marked p hp
    · by_cases e : p = o
      · subst e
        refine .inr ⟨j + 1, by simp, ?_⟩
        rcases hp with u | u
        · cases u; omega
        · rcases S.below p k y u with v | ⟨c, v, v'⟩
          · exact (un v).elim
          · rw [h0] at v; cases v; omega
      · rcases hp with u | u
        · cases u; exact (e rfl).elim
        · simpa [update_of_ne e] using S.below p k y u
    · have no : ∀ z, (o, j, z) ∉ w.raised := fun z u => (S.below o j z u).elim un fun ⟨c, v, v'⟩ => by
        rw [h0] at v; cases v; omega
      rcases hp with u | u <;> rcases hp' with u' | u'
      · cases u; cases u'; rfl
      · cases u; exact (no _ u').elim
      · cases u'; exact (no _ u).elim
      · exact S.oneRaise p k y y' u u'
    · by_cases e : p = o
      · subst e; exact .inr (by simp)
      · simpa [update_of_ne e] using S.filed p b hp
  | @close o n h0 h1 =>
    have un : o ∉ w.marked := fun u => h1 (S.marked o u) u
    refine ⟨⟨fun p hp => ?_, fun p k y hp => ?_, S.oneRaise, fun p b hp => ?_, S.oneMake⟩,
      L.more id id rfl rfl rfl rfl, fun m hm => (V m hm).mono id id⟩
    · have : p ≠ o := fun e => un (e ▸ hp)
      simpa [update_of_ne this] using S.marked p hp
    · by_cases e : p = o
      · subst e
        rcases S.below p k y hp with v | ⟨c, v, v'⟩
        · exact (un v).elim
        · exact .inr ⟨n, by simp, v'.trans_le (h0 c v)⟩
      · simpa [update_of_ne e] using S.below p k y hp
    · by_cases e : p = o
      · subst e; exact .inr (by simp)
      · simpa [update_of_ne e] using S.filed p b hp
  | drop o =>
    refine ⟨⟨fun p hp => ?_, fun p k y hp => ?_, S.oneRaise, fun p b hp => ?_, S.oneMake⟩,
      L.more id id rfl rfl rfl rfl, fun m hm => (V m hm).mono id id⟩
    · by_cases e : p = o
      · subst e; simp
      · simpa [update_of_ne e] using S.marked p (hp.resolve_left e)
    · by_cases e : p = o
      · exact .inl (.inl e)
      · exact (S.below p k y hp).imp .inr (by simp [update_of_ne e])
    · by_cases e : p = o
      · exact .inl (.inl e)
      · exact (S.filed p b hp).imp .inr (by simp [update_of_ne e])
  | @offer m ℓ o a hm h0 h1 h2 =>
    have M := V m hm
    have un := h1 trivial
    refine ⟨{ S with }, { L with offered := Set.insert_subset h2 L.offered }, versions_add V id id rfl ?_⟩
    have back : ∀ k x, (m.run ℓ (some ⟨o, 0, none, 0, 0, 0, fun _ => 0⟩)).runs k = some x →
        (k = ℓ ∧ x = ⟨o, 0, none, 0, 0, 0, fun _ => 0⟩) ∨ m.runs k = some x := fun k x hx => by
      by_cases e : k = ℓ
      · subst e; simp only [Memory.run, update_self] at hx; cases hx; exact .inl ⟨rfl, rfl⟩
      · simp only [Memory.run, update_of_ne e] at hx; exact .inr hx
    refine ⟨fun k k' x x' p p' e => ?_, fun t v p => ?_, fun k x p n => ?_⟩
    · rcases back k x p with ⟨rfl, rfl⟩ | u <;> rcases back k' x' p' with ⟨rfl, rfl⟩ | u'
      · rfl
      · exact (un ⟨k', x', u', e.symm⟩).elim
      · exact (un ⟨k, x, u, e⟩).elim
      · exact M.one k k' x x' u u' e
    · obtain ⟨k, x, u, v'⟩ := M.owned t v p
      have : k ≠ ℓ := fun n => by subst n; rw [h0] at u; cases u
      exact ⟨k, x, by simp only [Memory.run, update_of_ne this, u], v'⟩
    · rcases back k x p with ⟨rfl, rfl⟩ | u
      · have no : ∀ t v, t.1 = o → m.nonces t ≠ some v := fun t v e y => un (e ▸ M.owned t v y)
        exact ⟨fun _ => .open n.some, ∅, by simp, by simp, by simp, by simp, fun t e y => (no t _ e y).elim,
          fun t _ e y => (no t _ e y).elim, by simp, by simp, by simp⟩
      · obtain ⟨f, A, l⟩ := M.line k x u n
        exact ⟨f, A, { l.mono id id with }⟩
  | @«open» m ℓ r q hm h0 h1 h2 =>
    have M := V m hm
    obtain ⟨f, A, l⟩ := M.line ℓ r h0 ⟨q⟩
    obtain ⟨c, rv⟩ := l.shut h1
    have y := h2 trivial
    refine ⟨{ S with }, { L with opened := fun o x hx => ?_ }, versions_add V id id rfl
      (M.change id id h0 rfl rfl (fun _ _ => rfl) ⟨fun _ => .open q, A, fun i hi => ?_, by simp, fun _ => ?_, by simp,
        fun t e u => ⟨(l.free t e u).1, by simp⟩, fun t x e u => ?_, ?_, l.card, fun j => ?_⟩)⟩
    · rcases hx with u | u
      · cases u; exact c ▸ y
      · exact L.opened o x u
    · have : i = r.count := by simp only at hi; omega
      exact this ▸ y
    · simp only; omega
    · obtain ⟨-, i, a, b, -⟩ := l.held t x e u; omega
    · have := l.sub; rw [c] at this; simp only [c]; simpa using this
    · have : A = ∅ := by have := l.sub; rw [c] at this; simpa using this
      simpa [this] using l.ledger j
  | @commit m ℓ r q s hm h0 h1 =>
    have M := V m hm
    obtain ⟨f, A, l⟩ := M.line ℓ r h0 ⟨q⟩
    refine ⟨{ S with }, { L with }, versions_add V id id rfl
      (M.change id id h0 rfl rfl (fun t e => update_of_ne (fun n => e (by rw [n])) ..) ⟨f, A, { l with
        old := fun i t x a b c => (l.old i t x a b c).trans (Nat.lt_succ_self _)
        free := fun t e u => ?_
        held := fun t x e u => ?_ }⟩)⟩
    · by_cases n : t = (r.o, Y.kid q, s, r.made)
      · subst n; exact ⟨Nat.lt_succ_self _, fun i x a b c => (l.old i _ x a b c).false⟩
      · simp only [Memory.nonce, Memory.run, update_of_ne n] at u
        exact ⟨(l.free t e u).1.trans (Nat.lt_succ_self _), (l.free t e u).2⟩
    · by_cases n : t = (r.o, Y.kid q, s, r.made)
      · subst n; simp [Memory.nonce] at u
      · simp only [Memory.nonce, Memory.run, update_of_ne n] at u
        exact l.held t x e u
  | @reveal m ℓ r t q hm h0 h1 h2 h3 =>
    have M := V m hm
    obtain ⟨f, A, l⟩ := M.line ℓ r h0 ⟨q⟩
    obtain ⟨ot, q₀, op, -⟩ := h1
    have isO : r.opened ≠ none := by simp [op]
    have c := l.counts isO
    have y := h3 trivial
    have fr := l.free t ot h2
    have low : ∀ i < r.count, update f r.count (.reveal t q) i = f i := fun i hi => update_of_ne hi.ne ..
    have yes : ∀ i < r.count + 1, (r.o, i, update f r.count (.reveal t q) i) ∈ w.raised := fun i hi => by
      by_cases e : i = r.count
      · subst e; rw [update_self]; exact y
      · rw [update_of_ne e]; exact l.yes i (by omega)
    have sb : w.bound ⊆ insert (t, q) w.bound := Set.subset_insert ..
    refine ⟨{ S with }, ⟨L.offered, L.opened, fun t' x hx => ?_, fun t' x hx => ⟨sb (L.answered t' x hx).1, (L.answered t' x hx).2⟩⟩,
      versions_add V id sb rfl (M.change id sb h0 rfl rfl (fun t' e => update_of_ne (fun n : t' = t => e (n ▸ ot)) ..)
        ⟨update f r.count (.reveal t q), A, yes, fun e => (isO e).elim, fun _ => ?_, fun i t' x a b e => ?_, fun t' e u => ?_,
          fun t' x e u => ?_, l.sub.trans (Ico_subset_Ico_right (Nat.le_succ _)), l.card, fun j => ?_⟩)⟩
    · rcases hx with u | u
      · cases u
        exact ⟨r.count, _, by omega, fun i hi => ot ▸ yes i (by omega), update_self .., fun i x a b => low i b ▸ fr.2 i x a b⟩
      · exact L.bound t' x u
    · simp only; omega
    · by_cases n : i = r.count
      · subst n; rw [update_self] at e; cases e; exact fr.1
      · rw [update_of_ne n] at e; exact l.old i t' x a (by simp only at b; omega) e
    · by_cases n : t' = t
      · subst n; simp [Memory.nonce] at u
      · simp only [Memory.nonce, Memory.run, update_of_ne n] at u
        refine ⟨(l.free t' e u).1, fun i x a b z => ?_⟩
        by_cases n' : i = r.count
        · subst n'; rw [update_self] at z; cases z; exact n rfl
        · rw [update_of_ne n'] at z; exact (l.free t' e u).2 i x a (by simp only at b; omega) z
    · by_cases n : t' = t
      · subst n
        simp only [Memory.nonce, update_self, Option.some.injEq] at u; subst u
        exact ⟨.inl rfl, r.count, by omega, Nat.lt_succ_self _, fun z => (mem_Ico.1 (l.sub z)).2.false, update_self ..⟩
      · simp only [Memory.nonce, Memory.run, update_of_ne n] at u
        obtain ⟨z, i, a, b, d, g⟩ := l.held t' x e u
        exact ⟨sb z, i, a, b.trans (Nat.lt_succ_self _), d, (low i b).trans g⟩
    · exact (l.ledger j).trans (sum_congr rfl fun i hi => by rw [low i (mem_Ico.1 (l.sub hi)).2])
  | @answer m ℓ r t q hm h0 h1 h2 h3 h4 =>
    have M := V m hm
    obtain ⟨f, A, l⟩ := M.line ℓ r h0 ⟨q⟩
    obtain ⟨ot, q₀, op, -⟩ := h1
    have isO : r.opened ≠ none := by simp [op]
    obtain ⟨z, i, a, b, d, g⟩ := l.held t q ot h2
    refine ⟨{ S with }, ⟨L.offered, L.opened, L.bound, fun t' x hx => ?_⟩,
      versions_add V id id rfl (M.change id id h0 rfl rfl (fun t' e => update_of_ne (fun n : t' = t => e (n ▸ ot)) ..)
        ⟨f, insert i A, l.yes, l.shut, l.counts, l.old, fun t' e u => ?_, fun t' x e u => ?_,
          insert_subset (mem_Ico.2 ⟨a, b⟩) l.sub, by rw [card_insert_of_notMem d, l.card], fun j => ?_⟩)⟩
    · rcases hx with u | u
      · cases u
        exact ⟨z, i, f, a, fun k hk => ot ▸ l.yes k (by omega), g, fun j => path_fits hW l a b d g isO j (h4 j)⟩
      · exact L.answered t' x u
    · by_cases n : t' = t
      · subst n; simp [Memory.nonce] at u
      · simp only [Memory.nonce, Memory.run, update_of_ne n] at u; exact l.free t' e u
    · by_cases n : t' = t
      · subst n; simp [Memory.nonce] at u
      · simp only [Memory.nonce, Memory.run, update_of_ne n] at u
        obtain ⟨z', i', a', b', d', g'⟩ := l.held t' x e u
        refine ⟨z', i', a', b', fun hi => ?_, g'⟩
        rcases mem_insert.1 hi with rfl | hi
        · rw [g] at g'; cases g'; exact n rfl
        · exact d' hi
    · rw [sum_insert d, g, ← l.ledger]; exact Nat.add_comm ..
  | @burn m t hm =>
    refine ⟨{ S with }, { L with }, versions_add V id id rfl (((V m hm).fewer (m' := m.nonce t none) (fun _ _ p => p) fun t' v p => ⟨?_, fun x => x⟩).mono id id)⟩
    by_cases n : t' = t
    · subst n; simp [Memory.nonce] at p
    · simpa only [Memory.nonce, update_of_ne n] using p
  | @erase m ℓ r hm h0 =>
    refine ⟨{ S with }, { L with }, versions_add V id id rfl (((V m hm).fewer (fun k x p => ?_) fun t v p => ?_).mono id id)⟩
    · by_cases e : k = ℓ
      · subst e; simp at p
      · simpa only [update_of_ne e] using p
    · by_cases e : t.1 = r.o
      · simp [Rules.all, e] at p
      · refine ⟨by simpa [e] using p, fun ⟨k, x, u, v'⟩ => ⟨k, x, ?_, v'⟩⟩
        have : k ≠ ℓ := fun n => e (by subst n; rw [h0] at u; cases u; exact v'.symm)
        simp only [update_of_ne this, u]

theorem inv_start : Inv (start Y) :=
  ⟨⟨by simp [start], by simp [start], by simp [start], by simp [start], by simp [start]⟩,
    ⟨by simp [start], by simp [start], by simp [start], by simp [start]⟩,
    fun m hm => by cases hm; exact ⟨by simp, by simp, by simp⟩⟩

theorem oneLine : OneLine := fun Y hW w h => by
  have ⟨S, L, _⟩ : Inv w := by
    induction h with
    | refl => exact inv_start
    | tail _ s ih => exact step hW s ih
  refine ⟨⟨fun o a a' x y => S.oneMake o a a' (L.offered x) (L.offered y), fun o q q' x y => ?_⟩,
    ⟨fun t q q' x y => ?_, fun p x => (L.answered p.1 p.2 x).1⟩, L.bound, fun o s hs j => ?_,
    fun t q x => let ⟨_, k, f, _, b, c, d⟩ := L.answered t q x
      ⟨k, f, fun i hi => ⟨b i hi, fun _ y => S.oneRaise _ _ _ _ y (b i hi)⟩, c, d⟩⟩
  · cases S.oneRaise o 0 _ _ (L.opened o q x) (L.opened o q' y); rfl
  · obtain ⟨k, f, a, b, c, d⟩ := L.bound t q x
    obtain ⟨k', f', a', b', c', d'⟩ := L.bound t q' y
    rcases lt_trichotomy k k' with n | rfl | n
    · exact (d' k q a n ((S.oneRaise _ _ _ _ (b' k n.le) (b k le_rfl)).trans c)).elim
    · have := S.oneRaise _ _ _ _ (b k le_rfl) (b' k le_rfl); rw [c, c'] at this; cases this; rfl
    · exact (d k' q' a' n ((S.oneRaise _ _ _ _ (b k' n.le) (b' k' le_rfl)).trans c')).elim
  · rcases s.eq_empty_or_nonempty with rfl | ne
    · simp
    have ch : ∀ p, ∃ k, ∃ f : ℕ → Act Y, p ∈ s → 1 ≤ k ∧ (∀ i ≤ k, (o, i, f i) ∈ w.raised) ∧ f k = .reveal p.1 p.2 ∧
        ∑ i ∈ Icc 1 k, (f i).charge j ≤ Y.B := fun p => by
      by_cases hp : p ∈ s
      · obtain ⟨-, k, f, a, b, c, d⟩ := L.answered p.1 p.2 (hs p hp).1
        exact ⟨k, f, fun _ => ⟨a, (hs p hp).2 ▸ b, c, d j⟩⟩
      · exact ⟨0, fun _ => .open p.2, fun x => (hp x).elim⟩
    choose k f hk using ch
    obtain ⟨p, hp, top⟩ := s.exists_max_image k ne
    have at_ : ∀ x ∈ s, f p (k x) = .reveal x.1 x.2 := fun x hx =>
      (S.oneRaise _ _ _ _ ((hk p hp).2.1 _ (top x hx)) ((hk x hx).2.1 _ le_rfl)).trans (hk x hx).2.2.1
    have inj : Set.InjOn k s := fun x hx y hy e => by
      have := (at_ x hx).symm.trans (e ▸ at_ y hy)
      injection this with u v; exact Prod.ext u v
    calc ∑ x ∈ s, Y.e x.1 x.2 j = ∑ x ∈ s, (f p (k x)).charge j := sum_congr rfl fun x hx => by rw [at_ x hx]; rfl
      _ = ∑ i ∈ s.image k, (f p i).charge j := (sum_image (f := fun i => (f p i).charge j) inj).symm
      _ ≤ ∑ i ∈ Icc 1 (k p), (f p i).charge j := sum_le_sum_of_subset fun i hi => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
        exact mem_Icc.2 ⟨(hk x hx).1, top x hx⟩
      _ ≤ Y.B := (hk p hp).2.2.2
end Nilas.Returns

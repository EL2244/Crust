import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.TablesTwin
/-! # Hidden names that may be shown, for any type of handles, numbered at their first use -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Many
open Classical Function Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions (Upto)
open MoulinMajority.Sealed (own_of_cost weighs_zero)
open MoulinMajority.Sealed.Many (grown grown_at)
open Common hiding put put_self put_ne
open scoped ENNReal
variable {N K X Z Q α β σ : Type} {Y : X → Type} {V : Z → Type} {R : Q → Type}

/-- A call of the oracle at a name and a rest, one at the hidden name of a handle, the release of a name, and a look at the name of a handle
that is released or never used. -/
inductive Ask (N K X : Type) | ask (n : N) (x : X) | eval (k : K) (x : X) | «show» (k : K) | peek (k : K)
abbrev Ask.Ans (Y : X → Type) : Ask N K X → Type | .ask _ x => Y x | .eval _ x => Y x | .show _ => N | .peek _ => N
/-- The oracle, the private values of a handle, its name, and values under its name at rests that it does not read itself. -/
inductive Spot (N K X : Type) | base (n : N) (x : X) | own (k : K) (x : X) | name (k : K) | near (k : K) (n : N) (x : X)
abbrev Spot.Ans (Y : X → Type) : Spot N K X → Type | .base _ x => Y x | .own _ x => Y x | .name _ => N | .near _ _ x => Y x
abbrev Up (N K : Type) (Y : X → Type) (V : Z → Type) := Two (Ask.Ans (N := N) (K := K) Y) V
abbrev Low (N K : Type) (Y : X → Type) (V : Z → Type) := Two (Spot.Ans (N := N) (K := K) Y) V
abbrev Side (N K : Type) (V : Z → Type) := Two V fun _ : K => N
abbrev Box (N K : Type) (m : ℕ) (Y : X → Type) (V : Z → Type) := Two (Side N K V) (Hop.Keyed.Cell.Ans (N := N) (H := Fin m) Y)
def isAsk : Ask N K X ⊕ Z → Bool | .inl (.ask ..) => true | _ => false
def isOpen : Ask N K X ⊕ Z → Bool | .inl (.eval ..) | .inl (.show _) => false | _ => true
variable (may fits : K → X → Prop)
def low (late : Bool) : (c : Ask N K X ⊕ Z) → List (K × N) → Prog _ (Low N K Y V) (Up N K Y V c × List (K × N))
  | .inl (.ask n x), s => match if late then s.find? fun p => p.2 = n ∧ may p.1 x else none with
    | some p => if fits p.1 x then .ask (.inl (.own p.1 x)) fun y => .ret (y, s) else .ask (.inl (.near p.1 n x)) fun y => .ret (y, s)
    | none => .ask (.inl (.base n x)) fun y => .ret (y, s)
  | .inl (.eval k x), s => if late then .ask (.inl (.own k x)) fun y => .ret (y, s)
      else .ask (.inl (.name k)) fun n => .ask (.inl (.base n x)) fun y => .ret (y, s)
  | .inl (.show k), s => .ask (.inl (.name k)) fun n => .ret (n, s ++ [(k, n)])
  | .inl (.peek k), s => .ask (.inl (.name k)) fun n => .ret (n, s)
  | .inr z, s => .ask (.inr z) fun y => .ret (y, s)
variable {may fits} in
theorem low_late {n : N} {x : X} {s : List (K × N)} {P : K × N → Bool} (h : ∀ p, P p ↔ p.2 = n ∧ may p.1 x) :
    low (Y := Y) (V := V) may fits true (.inl (.ask n x)) s = match s.find? P with
      | some p => if fits p.1 x then .ask (.inl (.own p.1 x)) fun y => .ret (y, s) else .ask (.inl (.near p.1 n x)) fun y => .ret (y, s)
      | none => .ask (.inl (.base n x)) fun y => .ret (y, s) := by
  rw [low, if_pos rfl, show P = fun p => decide (p.2 = n ∧ may p.1 x) from funext fun p => Bool.eq_iff_iff.2 ((h p).trans decide_eq_true_iff.symm)]

/-! ## The rules for callers -/
/-- The handles in use, in order, those that were shown, and those at which a look came before any use. -/
structure Ghost (K : Type) where (d out dead : List K)
variable (m : ℕ)
def Ghost.Ok (g : Ghost K) : Ask N K X ⊕ Z → Prop
  | .inl (.eval k x) => k ∉ g.dead ∧ (grown g.d k).length ≤ m ∧ may k x ∧ fits k x
  | .inl (.show k) => k ∉ g.dead ∧ (grown g.d k).length ≤ m
  | .inl (.peek k) => k ∈ g.out ∨ k ∉ g.d
  | _ => True
def Ghost.next (g : Ghost K) : Ask N K X ⊕ Z → Ghost K
  | .inl (.eval k _) => { g with d := grown g.d k }
  | .inl (.show k) => { g with d := grown g.d k, out := g.out ++ [k] }
  | .inl (.peek k) => if k ∈ g.out then g else { g with dead := k :: g.dead }
  | _ => g
/-- At most m handles are used, none after a look that came first, and the end meets P. -/
def Fair : Prog _ (Up N K Y V) α → Ghost K → (α → Ghost K → Prop) → Prop
  | .ret a, g, P => P a g
  | .draw p k, g, P => ∀ b ∈ p.support, Fair (k b) g P
  | .ask x k, g, P => g.Ok may fits m x ∧ ∀ y, Fair (k y) (g.next x) P
variable {may fits m}
theorem Fair.bind {p : Prog _ (Up N K Y V) α} {f : α → Prog _ (Up N K Y V) β} {g P P'} (h : Fair may fits m p g P)
    (u : ∀ a g, P a g → Fair may fits m (f a) g P') : Fair may fits m (p >>= f) g P' := by
  induction p generalizing g with
  | ret a => exact u a g h
  | draw q k ih => exact fun b c => ih b (h b c)
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem Fair.mono {p : Prog _ (Up N K Y V) α} {g P P'} (h : Fair may fits m p g P) (u : ∀ a g, P a g → P' a g) : Fair may fits m p g P' :=
  bind_pure p ▸ h.bind (f := pure) u
theorem Fair.map {p : Prog _ (Up N K Y V) α} (f : α → β) {g P P'} (h : Fair may fits m p g P) (u : ∀ a g, P a g → P' (f a) g) :
    Fair may fits m (f <$> p) g P' := h.bind u
theorem Fair.runOut {r : (q : Q) → σ → Prog _ (Up N K Y V) (R q × σ)} {c : Q → Bool} {Inv : ℕ → σ → Ghost K → Prop}
    (step : ∀ q s g n, Inv (n + (c q).toNat) s g → Fair may fits m (r q s) g fun y g => Inv n y.2 g) (p : Prog Q R α) :
    ∀ n s g, Law.Calls c p n → Inv n s g → Fair may fits m (runOut p r s) g fun _ _ => True := by
  induction p with
  | ret a => exact fun _ _ _ _ _ => trivial
  | draw q k ih => exact fun n s g u i b hb => ih b n s g (u b hb) i
  | ask x k ih =>
    intro n s g u i
    rw [runOut_ask]
    exact (step x s g (n - (c x).toNat) (by rwa [Nat.sub_add_cancel u.1])).bind fun y g j => ih y.1 _ y.2 g (u.2 y.1) j

/-! ## Handles by number -/
variable (may m) (d₀ : List K)
def mayAt (h : Fin m) (x : X) : Prop := ∀ k, d₀[h.1]? = some k → may k x
variable (junk : (x : X) → Y x)
def step [Nonempty N] : (c : Ask N K X ⊕ Z) → List K × List (K × N) →
    Prog (Hop.Keyed.Call N (mayAt may m d₀) ⊕ Z ⊕ K) (Two (Hop.Keyed.Call.Reply Y (mayAt may m d₀)) (Side N K V)) (Up N K Y V c × List K × List (K × N))
  | .inl (.ask n x), t => .ask (.inl (.ask n x)) fun y => .ret (y, t)
  | .inl (.eval k x), t => if h : ∃ u : (grown t.1 k).idxOf k < m, mayAt may m d₀ ⟨_, u⟩ x then
      .ask (.inl (.eval ⟨_, h.fst⟩ x h.snd)) fun y => .ret (y, grown t.1 k, t.2) else .ret (junk x, t)
  | .inl (.show k), t => if h : (grown t.1 k).idxOf k < m then .ask (.inl (.show ⟨_, h⟩)) fun n => .ret (n, grown t.1 k, t.2 ++ [(k, n)])
      else .ret (Classical.arbitrary N, t)
  | .inl (.peek k), t => match t.2.find? (·.1 = k) with
    | some p => .ret (p.2, t)
    | none => .ask (.inr (.inr k)) fun n => .ret (n, t)
  | .inr z, t => .ask (.inr (.inl z)) fun y => .ret (y, t)
variable (fits)
/-- Handle number h stands for the h-th handle used. -/
inductive Tied (d : List K) (s : List (K × N)) (dead : List K) : Spot N K X ⊕ Z → (Z ⊕ K) ⊕ Hop.Keyed.Cell N (Fin m) X → Prop
  | side z : Tied d s dead (.inr z) (.inl (.inl z))
  | base n x : Tied d s dead (.inl (.base n x)) (.inr (.base n x))
  | name {h k} : d[h.1]? = some k → Tied d s dead (.inl (.name k)) (.inr (.name h))
  | own {h k x} : d[h.1]? = some k → fits k x → Tied d s dead (.inl (.own k x)) (.inr (.own h x))
  | near {h k n x} : d[h.1]? = some k → (k, n) ∈ s → ¬ fits k x → Tied d s dead (.inl (.near k n x)) (.inr (.own h x))
  | spare {k} : k ∈ dead → Tied d s dead (.inl (.name k)) (.inl (.inr k))
structure Agree (g : Ghost K) (s : List (K × N)) (s' : List (Fin m × N)) (T : Tab (Low N K Y V)) (T' : Tab (Box N K m Y V)) : Prop where
  (nodup : g.d.Nodup) (start : d₀ <+: g.d) (apart : ∀ k ∈ g.dead, k ∉ g.d) (out : g.out = s.map (·.1))
  lists : List.Forall₂ (fun p p' => g.d[p'.1.1]? = some p.1 ∧ p.2 = p'.2) s s'
  known : ∀ p ∈ s, T (.inl (.name p.1)) = some p.2
  twin : Twin (Tied fits m g.d s g.dead) T T'
variable {may fits m d₀} {d d' dead dead' : List K} {s s₁ : List (K × N)} {s' : List (Fin m × N)} {g : Ghost K} {T : Tab (Low N K Y V)} {T' : Tab (Box N K m Y V)}
theorem at_inj (h : d.Nodup) {j j' : Fin m} {k} (e : d[j.1]? = some k) (e' : d[j'.1]? = some k) : j = j' := by
  obtain ⟨l, u⟩ := List.getElem?_eq_some_iff.1 e
  obtain ⟨l', u'⟩ := List.getElem?_eq_some_iff.1 e'
  exact Fin.ext ((List.Nodup.getElem_inj_iff h).1 (u.trans u'.symm))
theorem tied_pairs (nd : d.Nodup) (apart : ∀ k ∈ dead, k ∉ d) (known : ∀ p ∈ s, T (.inl (.name p.1)) = some p.2) :
    Pairs (Low N K Y V) (Box N K m Y V) (Tied fits m d s dead) := by
  refine ⟨fun u v => ?_, fun u v => ?_, fun u => by cases u <;> rfl⟩
  · cases u with
    | side | base => cases v; rfl
    | name e => cases v with
      | name e' => rw [at_inj nd e e']
      | spare c => exact (apart _ c (List.mem_of_getElem? e)).elim
    | own e _ => cases v with | own e' _ => rw [at_inj nd e e']
    | near e _ _ => cases v with | near e' _ _ => rw [at_inj nd e e']
    | spare c => cases v with
      | name e => exact (apart _ c (List.mem_of_getElem? e)).elim
      | spare => rfl
  · cases u with
    | side | base | spare => cases v; rfl
    | name e => cases v with | name e' => cases e.symm.trans e'; rfl
    | own e f => cases v with
      | own e' _ => cases e.symm.trans e'; rfl
      | near e' _ f' => cases e.symm.trans e'; exact (f' f).elim
    | near e c f => cases v with
      | own e' f' => cases e.symm.trans e'; exact (f f').elim
      | near e' c' _ => cases e.symm.trans e'; have := known _ c'; cases (known _ c).symm.trans this; rfl
theorem Tied.mono (a : ∀ (j : ℕ) k, d[j]? = some k → d'[j]? = some k) (b : s ⊆ s₁) (c : dead ⊆ dead') (z : Spot N K X ⊕ Z) (z')
    (h : Tied fits m d s dead z z') : Tied fits m d' s₁ dead' z z' := by
  cases h with
  | side => exact .side _
  | base => exact .base ..
  | name e => exact .name (a _ _ e)
  | own e f => exact .own (a _ _ e) f
  | near e u f => exact .near (a _ _ e) (b u) f
  | spare u => exact .spare (c u)
theorem Agree.pairs (h : Agree fits m d₀ g s s' T T') : Pairs (Low N K Y V) (Box N K m Y V) (Tied fits m g.d s g.dead) := tied_pairs h.nodup h.apart h.known
theorem Agree.table (h : Agree fits m d₀ g s s' T T') {T₁ T₁'} (u : ∀ y w, T y = some w → T₁ y = some w) (t : Twin (Tied fits m g.d s g.dead) T₁ T₁') :
    Agree fits m d₀ g s s' T₁ T₁' := ⟨h.nodup, h.start, h.apart, h.out, h.lists, fun p c => u _ _ (h.known p c), t⟩
theorem grown_keeps (k : K) (j : ℕ) (k' : K) (e : d[j]? = some k') : (grown d k)[j]? = some k' := by
  unfold grown; split_ifs
  exacts [e, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]]
theorem mem_grown {k k' : K} : k' ∈ grown d k ↔ k' ∈ d ∨ k' = k := by
  unfold grown; split_ifs with c
  exacts [⟨.inl, fun u => u.elim id (· ▸ c)⟩, by simp]
theorem grown_nodup (h : d.Nodup) (k : K) : (grown d k).Nodup := by
  unfold grown; split_ifs with c
  exacts [h, List.nodup_append.2 ⟨h, List.nodup_singleton _, fun a u b v => by cases List.mem_singleton.1 v; rintro rfl; exact c u⟩]
theorem Agree.used (h : Agree fits m d₀ g s s' T T') {k : K} (c : k ∉ g.dead) : Agree fits m d₀ { g with d := grown g.d k } s s' T T' := by
  have apart : ∀ k' ∈ g.dead, k' ∉ grown g.d k := fun k' u v => (mem_grown.1 v).elim (h.apart k' u) fun w => c (w ▸ u)
  refine ⟨grown_nodup h.nodup k, h.start.trans ?_, apart, h.out, h.lists.imp fun _ _ u => ⟨grown_keeps _ _ _ u.1, u.2⟩, h.known,
    h.twin.grow (tied_pairs (grown_nodup h.nodup k) apart h.known) (Tied.mono (grown_keeps k) (fun _ => id) fun _ => id)⟩
  unfold MoulinMajority.Sealed.Many.grown; split_ifs
  exacts [List.prefix_refl _, List.prefix_append ..]
theorem Agree.shown (h : Agree fits m d₀ g s s' T T') {j : Fin m} {k n} (e : g.d[j.1]? = some k) (u : T (.inl (.name k)) = some n) :
    Agree fits m d₀ { g with out := g.out ++ [k] } (s ++ [(k, n)]) (s' ++ [(j, n)]) T T' := by
  have known : ∀ p ∈ s ++ [(k, n)], T (.inl (.name p.1)) = some p.2 := fun p c =>
    (List.mem_append.1 c).elim (h.known p) fun w => by cases List.mem_singleton.1 w; exact u
  exact ⟨h.nodup, h.start, h.apart, by simp [h.out], List.rel_append h.lists (.cons ⟨e, rfl⟩ .nil), known,
    h.twin.grow (tied_pairs h.nodup h.apart known) (Tied.mono (fun _ _ => id) (List.subset_append_left ..) fun _ => id)⟩
theorem Agree.barred (h : Agree fits m d₀ g s s' T T') {k} (u : k ∉ g.d) : Agree fits m d₀ { g with dead := k :: g.dead } s s' T T' := by
  have apart : ∀ k' ∈ k :: g.dead, k' ∉ g.d := List.forall_mem_cons.2 ⟨u, h.apart⟩
  exact ⟨h.nodup, h.start, apart, h.out, h.lists, h.known,
    h.twin.grow (tied_pairs h.nodup apart h.known) (Tied.mono (fun _ _ => id) (fun _ => id) (List.subset_cons_self ..))⟩
theorem Agree.may_iff (h : Agree fits m d₀ g s s' T T') (free : ∀ k ∉ d₀, ∀ x, may k x) {j : Fin m} {k} (e : g.d[j.1]? = some k) (x) :
    mayAt may m d₀ j x ↔ may k x := by
  obtain ⟨l, u⟩ := h.start
  have nd := h.nodup
  rw [← u] at e nd
  rcases lt_or_ge j.1 d₀.length with c | c
  · rw [List.getElem?_append_left c] at e
    exact ⟨fun w => w k e, fun w k' e' => Option.some.inj (e.symm.trans e') ▸ w⟩
  · rw [List.getElem?_append_right c] at e
    exact ⟨fun _ => free k (fun w => (List.nodup_append.1 nd).2.2 k w k (List.mem_of_getElem? e) rfl) x,
      fun _ k' e' => absurd (List.getElem?_eq_some_iff.1 e').1 (not_lt.2 c)⟩
theorem find_both {A B : Type} {r : A → B → Prop} {P : A → Bool} {P' : B → Bool} {l l'} (h : List.Forall₂ r l l') (e : ∀ a b, r a b → P a = P' b) :
    l.find? P = none ∧ l'.find? P' = none ∨ ∃ a b, l.find? P = some a ∧ l'.find? P' = some b ∧ r a b := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons a b _ _ u _ ih =>
    rw [List.find?_cons, List.find?_cons, ← e a b u]
    cases P a
    exacts [ih, .inr ⟨a, b, rfl, rfl, u⟩]

variable [Fintype N] [Nonempty N] (ν : (x : X) → PMF (Y x)) (μ : (z : Z) → PMF (V z))
def Spot.law : (c : Spot N K X) → PMF (c.Ans Y) | .base _ x => ν x | .own _ x => ν x | .name _ => unif N | .near _ _ x => ν x
abbrev lowLaw : (c : Spot N K X ⊕ Z) → PMF (Low N K Y V c) := laws (Spot.law ν) μ
abbrev sideLaw : (c : Z ⊕ K) → PMF (Side N K V c) := laws μ fun _ => unif N
abbrev boxLaw (m : ℕ) : (c : (Z ⊕ K) ⊕ Hop.Keyed.Cell N (Fin m) X) → PMF (Box N K m Y V c) := laws (sideLaw μ) (Hop.Keyed.Cell.law ν)
abbrev both (late : Bool) := Law.nest (step (V := V) may m d₀ junk) (Hop.under (Side N K V) (inBox (N := N) (Y := Y) (mayAt may m d₀) late))
theorem numbered (free : ∀ k ∉ d₀, ∀ x, may k x) (late : Bool) (p : Prog _ (Up N K Y V) Bool) : ∀ g s s' (T : Tab (Low N K Y V)) (T' : Tab (Box N K m Y V)),
    Fair may fits m p g (fun _ _ => True) → Agree fits m d₀ g s s' T T' → lazy (lowLaw ν μ) (runOut p (low may fits late) s) T true =
      lazy (boxLaw ν μ m) (runOut p (both (may := may) (d₀ := d₀) junk late) ((g.d, s), s')) T' true := by
  induction p with
  | ret a => intros; rfl
  | draw q k ih =>
    intro g s s' T T' c A
    refine (lazy_drawn q _ T).trans (Eq.trans ?_ (lazy_drawn q _ T').symm)
    exact le_antisymm (avg_le_avg fun b hb => (ih b g s s' T T' (c b hb) A).le) (avg_le_avg fun b hb => (ih b g s s' T T' (c b hb) A).ge)
  | ask x k ih =>
    intro g s s' T T' c A
    rw [runOut_ask, runOut_ask]
    have at' {a} (u : (grown g.d a).length ≤ m) : (grown g.d a).idxOf a < m := (grown_at g.d a).2.1.trans_le u
    rcases x with (⟨n, x⟩ | ⟨a, x⟩ | a | a) | z
    · have base (e : (if late then s.find? fun p => p.2 = n ∧ may p.1 x else none) = none)
          (e' : (if late then s'.find? fun p => p.2 = n ∧ mayAt may m d₀ p.1 x else none) = none) := by
        exact A.twin.ask (ν := lowLaw ν μ) (ν' := boxLaw ν μ m) A.pairs (.base n x) (fun v => v) (fun _ => .rfl) (PMF.map_id _)
          (k := fun y => runOut (k y) (low may fits late) s) (k' := fun y => runOut (k y) (both (may := may) (d₀ := d₀) junk late) ((g.d, s), s'))
          fun v _ _ _ u t => ih v g s s' _ _ (c.2 v) (A.table u t)
      show lazy _ (low may fits late (.inl (.ask n x)) s >>= _) T true =
        lazy _ (_ <$> (second (inBox (mayAt may m d₀) late (.ask n x) s') >>= _) >>= _) T' true
      rcases late with _ | _
      · exact base rfl rfl
      rcases find_both (P := fun p => p.2 = n ∧ may p.1 x) (P' := fun p => p.2 = n ∧ mayAt may m d₀ p.1 x) A.lists
        (fun p p' u => by rw [A.may_iff free u.1, u.2]) with ⟨e, e'⟩ | ⟨p, p', e, e', u⟩
      · simp only [low, inBox, if_true, e, e']; exact base e e'
      simp only [low, inBox, if_true, e, e']
      have hn : p.2 = n := (by simpa using List.find?_some e : p.2 = n ∧ may p.1 x).1
      split_ifs with f
      · exact A.twin.ask (ν := lowLaw ν μ) (ν' := boxLaw ν μ m) A.pairs (.own u.1 f) (fun v => v) (fun _ => .rfl) (PMF.map_id _)
          fun v _ _ _ u t => ih v g s s' _ _ (c.2 v) (A.table u t)
      · exact A.twin.ask (ν := lowLaw ν μ) (ν' := boxLaw ν μ m) A.pairs (.near u.1 (hn ▸ List.mem_of_find?_eq_some e) f) (fun v => v) (fun _ => .rfl)
          (PMF.map_id _) fun v _ _ _ u t => ih v g s s' _ _ (c.2 v) (A.table u t)
    · have A' := A.used c.1.1
      have e := (grown_at g.d a).1
      have h : ∃ u : (grown g.d a).idxOf a < m, mayAt may m d₀ ⟨_, u⟩ x := ⟨at' c.1.2.1, (A'.may_iff free e x).2 c.1.2.2.1⟩
      simp only [both, Law.nest, step, dif_pos h, low]
      cases late
      · exact A'.twin.ask (ν := lowLaw ν μ) (ν' := boxLaw ν μ m) A'.pairs (.name (h := ⟨_, h.fst⟩) e) (fun v => v) (fun _ => .rfl) (PMF.map_id _)
          fun n _ _ _ u t => t.ask (ν := lowLaw ν μ) (ν' := boxLaw ν μ m) A'.pairs (.base n x) (fun v => v) (fun _ => .rfl) (PMF.map_id _)
            fun v _ _ _ u' t' => ih v _ s s' _ _ (c.2 v) ((A'.table u t).table u' t')
      · exact A'.twin.ask (ν := lowLaw ν μ) (ν' := boxLaw ν μ m) A'.pairs (.own (h := ⟨_, h.fst⟩) e c.1.2.2.2) (fun v => v) (fun _ => .rfl) (PMF.map_id _)
          fun v _ _ _ u t => ih v _ s s' _ _ (c.2 v) (A'.table u t)
    · have A' := A.used c.1.1
      have h := at' c.1.2
      simp only [both, Law.nest, step, dif_pos h, low]
      exact A'.twin.ask (ν := lowLaw ν μ) (ν' := boxLaw ν μ m) A'.pairs (.name (h := ⟨_, h⟩) (grown_at g.d a).1) (fun v => v) (fun _ => .rfl) (PMF.map_id _)
        fun n _ _ w u t => ih n _ _ _ _ _ (c.2 n) ((A'.table u t).shown (j := ⟨_, h⟩) (grown_at g.d a).1 w)
    · have c₂ := c.2
      simp only [both, Law.nest, step, low]
      cases e : s.find? (·.1 = a) with
      | some p =>
        obtain rfl : p.1 = a := by simpa using List.find?_some e
        have i := List.mem_of_find?_eq_some e
        rw [Ghost.next, if_pos (A.out ▸ List.mem_map_of_mem i)] at c₂
        exact (congrArg (· true) (lazy_ask_some (z := .inl (.name p.1)) (fun n : N => runOut (k n) (low may fits late) s) (A.known p i))).trans (ih _ g s s' T T' (c₂ _) A)
      | none =>
        have o : a ∉ g.out := by
          rw [A.out]; simp only [List.find?_eq_none, decide_eq_true_eq] at e
          simpa using fun n u => e _ u rfl
        have A' := A.barred (c.1.resolve_left o)
        rw [Ghost.next, if_neg o] at c₂
        exact A'.twin.ask (ν := lowLaw ν μ) (ν' := boxLaw ν μ m) A'.pairs (.spare (.head _)) (fun v => v) (fun _ => .rfl) (PMF.map_id _)
          fun v _ _ _ u t => ih v { g with dead := a :: g.dead } s s' _ _ (c₂ v) (A'.table u t)
    · exact A.twin.ask (ν := lowLaw ν μ) (ν' := boxLaw ν μ m) A.pairs (.side z) (fun v => v) (fun _ => .rfl) (PMF.map_id _)
        fun v _ _ _ u t => ih v g s s' _ _ (c.2 v) (A.table u t)

/-! ## The layer into the box -/
variable (may m d₀) (r : (q : Q) → σ → Prog _ (Up N K Y V) (R q × σ)) (p₀ : PMF β) (s₀ : β → σ)
def numbering : Common.Layer Unit R Bool Unit (Hop.Keyed.Call.Reply (N := N) Y (mayAt may m d₀)) Bool where
  σ := σ × List K × List (K × N)
  Z := Z ⊕ K
  V := Side N K V
  ν := sideLaw μ
  first _ := .draw p₀ fun b => .ret ((), s₀ b, d₀, [])
  host := Law.nest r (step may m d₀ junk)
  last b _ := pure b
theorem box_eq (late : Bool) (B : Caller R) : (boxed (mayAt may m d₀) ν late).chance ((numbering may m d₀ junk μ r p₀ s₀).run B) =
    (lazy (boxLaw ν μ m) (runOut (.draw p₀ fun b => runOut (B ()) r (s₀ b)) (both (may := may) (d₀ := d₀) junk late) ((d₀, []), [])) (fun _ => none) true).toReal := by
  rw [boxed, Hop.box, comp_on, chance_on]
  refine congrArg (fun p => (lazy (boxLaw ν μ m) p (fun _ => none) true).toReal) (congrArg (Prog.draw p₀) (funext fun b => ?_))
  refine Eq.trans ?_ ((runOut_twice ..).symm.trans ((congrArg (runOut · _ _) (runOut_twice ..).symm).trans (runOut_twice ..)))
  exact congrArg (Prog.bind _) (funext fun y => congrArg Prog.ret (by simp))
variable {may m d₀}
/-- Names are hidden until they are shown, if at most m handles are used. Marked calls make one call, and the others never call the oracle at a name. -/
theorem hidden [∀ x, Countable (Y x)] (free : ∀ k ∉ d₀, ∀ x, may k x) (nd : d₀.Nodup) (o : Q → Bool)
    (marked : ∀ q s, o q → ∃ c, ∃ f : Up N K Y V c → R q, r q s = .ask c (fun y => .ret (f y, s)) ∧ isOpen c)
    (quiet : ∀ q s, ¬ o q → Upto isAsk (r q s) 0) (B : Caller R) (v : Gains) (hv : v.Bounds o B)
    (h : ∀ b, Fair may fits m (runOut (B ()) r (s₀ b)) ⟨d₀, [], []⟩ fun _ _ => True) :
    Near (avg p₀ fun b => lazy (lowLaw ν μ) (runOut (runOut (B ()) r (s₀ b)) (low may fits false) []) (fun _ => none) true).toReal
      (avg p₀ fun b => lazy (lowLaw ν μ) (runOut (runOut (B ()) r (s₀ b)) (low may fits true) []) (fun _ => none) true).toReal (v.hideX 1 0 (m / Fintype.card N))
      (v.hideE 1 0 (m / Fintype.card N) + m ^ 2 / (2 * Fintype.card N)) := by
  let junk (x : X) : Y x := (ν x).support_nonempty.some
  let o' : Hop.Keyed.Call N (mayAt may m d₀) → Bool := (· matches .ask ..)
  have start : Agree (N := N) (Y := Y) (V := V) fits m d₀ ⟨d₀, [], []⟩ [] [] (fun _ => none) fun _ => none :=
    ⟨nd, List.prefix_refl _, nofun, rfl, .nil, nofun, fun _ _ u => heq_none (by cases u <;> rfl), fun _ _ => rfl, fun _ _ => rfl⟩
  have prof : (numbering may m d₀ junk μ r p₀ s₀).Profile o o' (max · 1) := fun q s u => by
    obtain ⟨c, f, e, n⟩ := marked q s.1 u
    rcases c with (⟨a, x⟩ | ⟨a, x⟩ | a | a) | z
    · exact ⟨.ask (.inl (.ask a x)) fun y => .ret (f y), by simp only [numbering, Law.nest, e]; rfl, fun k => And.intro rfl ⟨le_max_left .., fun _ => trivial⟩⟩
    · cases n
    · cases n
    · cases w : s.2.2.find? (·.1 = a) with
      | some p => exact ⟨.ret (f p.2), by simp only [numbering, Law.nest, e, Prog.serve, step, w]; rfl, fun k => trivial⟩
      | none => exact ⟨.ask (.inr (.inr a)) fun y => .ret (f y), by simp only [numbering, Law.nest, e, Prog.serve, step, w]; rfl,
          fun k => And.intro (le_max_right ..) fun _ => trivial⟩
    · exact ⟨.ask (.inr (.inl z)) fun y => .ret (f y), by simp only [numbering, Law.nest, e]; rfl, fun k => And.intro (le_max_right ..) fun _ => trivial⟩
  have calm {β : Type} (p : Prog _ (Up N K Y V) β) (c : Law.Calls isAsk p 0) (d) : Upto (onBelow o') (p.serve (step may m d₀ junk) d) 0 := by
    induction p generalizing d with
    | ret a => exact .ret _
    | draw q k ih => exact ⟨fun b u => (ih b (c b u) d).1⟩
    | ask x k ih =>
      refine Upto.then (p := step may m d₀ junk x d) ?_ fun y => ih y.1 (Law.calls_mono (c.2 y.1) (Nat.sub_le ..)) y.2
      rcases x with (⟨a, x⟩ | ⟨a, x⟩ | a | a) | z
      · exact absurd c.1 (Nat.not_succ_le_zero 0)
      · simp only [step]; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, .ret _]
      · simp only [step]; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, .ret _]
      · simp only [step]; split; exacts [.ret _, ⟨le_rfl, fun _ => trivial⟩]
      · exact ⟨le_rfl, fun _ => trivial⟩
  have gains := (tools.passes _ _ _ _ _ _ _ _ (numbering may m d₀ junk μ r p₀ s₀) o o' _ prof).1 ⟨(s₀ p₀.support_nonempty.some, [], [])⟩ B v 0
    (own_of_cost (numbering may m d₀ junk μ r p₀ s₀) o _ (fun _ => 0) (fun _ => false) (fun _ => ⟨fun _ _ => trivial⟩) (fun q s u _ => (calm _ (quiet q s.1 u).1 s.2).map _) (fun _ _ => .ret _) B 0
      (fun _ => weighs_zero _) fun _ => calls_none _) hv
  have k := tools.keyed N (Fin m) X Y (mayAt may m d₀) ν m ((numbering may m d₀ junk μ r p₀ s₀).run B) (v.under (max · 1) 0)
    (fun x => (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)) (by convert gains using 2; rename_i x; cases x <;> rfl)
  simp only [Gains.under, max_self, mul_zero, add_zero, Fintype.card_fin] at k
  have e (late) := (lazy_drawn p₀ _ _).symm.trans
    (numbered junk ν μ free late (.draw p₀ fun b => runOut (B ()) r (s₀ b)) ⟨d₀, [], []⟩ [] [] _ _ (fun b _ => h b) start)
  refine MoulinMajority.Sealed.near_widen k ?_ (add_le_add ?_ le_rfl) le_rfl
  · exact ((congrArg ENNReal.toReal (e false)).trans (box_eq may m d₀ junk ν μ r p₀ s₀ false B).symm).trans_le (boxed_early ..)
  · exact (boxed_late ..).trans_eq ((box_eq may m d₀ junk ν μ r p₀ s₀ true B).trans (congrArg ENNReal.toReal (e true)).symm)
end MoulinMajority.Adaptive.Sealed.OnBytes.Many

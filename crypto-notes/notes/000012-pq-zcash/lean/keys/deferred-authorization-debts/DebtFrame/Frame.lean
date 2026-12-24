/-! Definitions 2 to 4, Lemma 2, Corollary 1 and the case analysis of Theorem 1, as the page states them, with the freedoms that the programs use:
    pol and clr hash one more word, an empty subtree may be 0, and the second word of a leaf of kind H may be a call under its own tag. -/
namespace DebtFrame
/-- A tag with its inputs. -/
inductive Call (W : Type)
  | pair (x y : W) | owe (x d : W) | debt (f v : W) | tx (τ ι : W) | cov (ξ m : W)
  | val (x : W) | auth (A ι : W) (j : Nat) | ok (n l : Nat) (m α : W)
  | msg (ι : W) (lo hi : Nat) | ident (As : List W) (rest : W) | cell (o z : W) | own (α β : W)
  | pol (t : Nat) (rt hv : W) | node (x y : W) | leaf (pk y : W) | clr (ak b : W) | tok (xs : List W)
open Call
/-- The hash, the set C of calls, the depth of accounts, and what witnesses are at hand: for value (wit), hidden signatures (sig pk m), L ak v and R v f.
    These four are arbitrary, so they may be read as the witnesses that the derivation holds. -/
structure Sys (W : Type) where
  H : Call W → W
  zero : W
  C : Call W → Prop
  depth : Nat
  wit : W → Prop
  (sig L R : W → W → Prop)
variable {W : Type} (S : Sys W)
structure Clean : Prop where
  inj : ∀ {a b}, S.C a → S.C b → S.H a = S.H b → a = b
  nz : ∀ {a}, S.C a → S.H a ≠ S.zero
/-- w is the output of the call c, which lies in C -/
def Is (w : W) (c : Call W) : Prop := S.C c ∧ w = S.H c
/-- a path of k levels from w, at position p, to a root -/
inductive Path : Nat → Nat → W → W → Prop
  | here {w} : Path 0 0 w w
  | left {k p w x y r} : Path k p w x → Is S r (node x y) → Path (k + 1) p w r
  | right {k p w x y r} : Path k p w y → Is S r (node x y) → Path (k + 1) (p + 2 ^ k) w r
def Seat (α : W) (p : Nat) (pk y : W) : Prop := ∃ t rt hv w, Is S α (pol t rt hv) ∧ Is S w (leaf pk y) ∧ Path S S.depth p w rt
def Opens (A α : W) : Prop := ∃ o z β, Is S A (cell o z) ∧ Is S o (own α β)
/-- k = debt(tx(cov(ξ, m), ·), v) -/
def DebtOn (k m v : W) : Prop := ∃ f τ ξ ι, Is S k (debt f v) ∧ Is S f (tx τ ι) ∧ Is S τ (cov ξ m)

/-! Definition 2 -/
structure St (W : Type) where
  (T Q N : W → Prop)
/-- X is T if b, and Q otherwise -/
def St.has (s : St W) (b : Bool) (w : W) : Prop := if b then s.T w else s.Q w
def St.add (s : St W) (b : Bool) (w : W) : St W := ⟨fun x => s.T x ∨ b ∧ x = w, fun x => s.Q x ∨ x = w, s.N⟩
def St.owes (s : St W) (N : W → Prop) : St W := { s with N }
/-- counting seat p, whose leaf is leaf(pk, y), takes u to w -/
def Count (u w m pk y : W) : Prop := ∃ n l p α, Is S u (ok (n + 1) l m α) ∧ Is S w (ok n (p + 1) m α) ∧ l ≤ p ∧ Seat S α p pk y
/-- The moves, given what the link leaves and row leaves among the children list. Link may be used more than once, and the reset at any time. -/
inductive Move (links : List (W × W)) (rows : List W) (s : St W) : St W → Prop
  | pair {b x y w} : s.has b x → s.has b y → Is S w (pair x y) → Move links rows s (s.add b w)
  | fst {b x y w} : s.has b w → Is S w (pair x y) → Move links rows s (s.add b x)
  | snd {b x y w} : s.has b w → Is S w (pair x y) → Move links rows s (s.add b y)
  | value {x w} : S.wit x → Is S w (val x) → Move links rows s (s.add true w)
  | start {t rt hv m α w} : 1 ≤ t → Is S α (pol t rt hv) → Is S w (ok t 0 m α) → Move links rows s (s.add true w)
  | raise {b n l l' m α u w} : s.has b u → Is S u (ok n l m α) → l ≤ l' → Is S w (ok n l' m α) → Move links rows s (s.add b w)
  | sign {b u w m pk y} : s.has b u → Count S u w m pk y → S.sig pk m → Move links rows s (s.add b w)
  | link {u w m pk y ak b v k} : s.Q u → Count S u w m pk y → Is S y (clr ak b) → (ak, v) ∈ links → DebtOn S k m v →
      Move links rows s ((s.add false w).owes fun x => s.N x ∨ x = k)
  | authorize {b u l m α A ι j lo hi w} : s.has b u → Is S u (ok 0 l m α) → Opens S A α → Is S m (msg ι lo hi) → lo ≤ j → j < hi → Is S w (auth A ι j) →
      Move links rows s (s.add b w)
  | «open» {u x d} : s.Q u → Is S u (owe x d) → Move links rows s ((s.add false x).owes fun y => s.N y ∨ y = d)
  | split {u x y} : s.N u → Is S u (pair x y) → Move links rows s (s.owes fun z => s.N z ∧ z ≠ u ∨ z = x ∨ z = y)
  | join {u x y} : s.N x → s.N y → Is S u (pair x y) → Move links rows s (s.owes fun z => s.N z ∧ z ≠ x ∧ z ≠ y ∨ z = u)
  | more {w} : Move links rows s (s.owes fun z => s.N z ∨ z = w)
  | drop {w} : w = S.zero ∨ w ∈ rows → Move links rows s (s.owes fun z => s.N z ∧ z ≠ w)
  | close {x d w} : s.Q x → (∀ z, s.N z ↔ z = d) → Is S w (owe x d) → Move links rows s (s.add true w)
  | free {x} : s.Q x → (∀ z, ¬ s.N z) → Move links rows s (s.add true x)
  | reset : Move links rows s ⟨s.T, s.T, fun _ => False⟩
inductive Moves (M : St W → St W → Prop) : St W → St W → Prop
  | done {s} : Moves M s s
  | next {s t u} : M s t → Moves M t u → Moves M s u
/-- a debt with a witness for R -/
def Paid (k : W) : Prop := ∃ f v, Is S k (debt f v) ∧ S.R v f
abbrev Rules (W : Type) := List (W × W) → List W → St W → St W → Prop
/-- the roots of steps that have a derivation under the moves M -/
inductive Root (M : Rules W) : W → Prop
  | step {kids : List W} {links rows s r} : (∀ k ∈ kids, Root M k) → (∀ x ∈ links, S.L x.1 x.2) → (∀ k ∈ rows, Paid S k) →
      Moves (M links rows) ⟨fun w => w = S.zero ∨ w ∈ kids, fun w => w = S.zero ∨ w ∈ kids, fun _ => False⟩ s → s.T r → Root M r
/-- w lies in the tree of pairs under r -/
inductive Below (w : W) : W → Prop
  | here : Below w w
  | fst {x y r} : Is S r (pair x y) → Below w x → Below w r
  | snd {x y r} : Is S r (pair x y) → Below w y → Below w r
/-- Check: w is an item of a paid form, or of a riding form. An accepting run of Ver gives the witness for R. -/
inductive Accepted (M : Rules W) (w : W) : Prop
  | paid {r} : Root S M r → Below S w r → Accepted M w
  | riding {r core k f τ ι v} : Root S M r → Is S r (owe core k) → Is S k (debt f v) → Is S f (tx τ ι) → S.R v f → Below S w core → Accepted M w

/-! Definition 3 -/
/-- k ∈ Δ(d) -/
def Delta (d k : W) : Prop := Below S k d ∧ ∃ f v, Is S k (debt f v)
def Counts (K : W → Prop) (m α : W) (p : Nat) : Prop := ∃ pk y, Seat S α p pk y ∧
  (S.sig pk m ∨ ∃ ak b v k, Is S y (clr ak b) ∧ S.L ak v ∧ DebtOn S k m v ∧ (K k ∨ Paid S k))
inductive Holds : (W → Prop) → W → Prop
  | zero {K} : Holds K S.zero
  | val {K x w} : Is S w (val x) → S.wit x → Holds K w
  | pair {K x y w} : Is S w (pair x y) → Holds K x → Holds K y → Holds K w
  | ok {K n l m α t rt hv w} (s : List Nat) : Is S w (ok n l m α) → Is S α (pol t rt hv) → 1 ≤ t → s.Nodup → s.length + n = t →
      (∀ p ∈ s, p < l ∧ Counts S K m α p) → Holds K w
  | auth {K A ι j lo hi l m α u w} : Is S w (auth A ι j) → Opens S A α → Is S m (msg ι lo hi) → lo ≤ j → j < hi → Is S u (ok 0 l m α) → Holds K u → Holds K w
  | owe {K x d w} : Is S w (owe x d) → Holds (fun k => K k ∨ Delta S d k) x → Holds K w
abbrev none : W → Prop := fun _ => False

variable {S} {K K' : W → Prop}
theorem Is.eq (c : Clean S) {w a b} (h : Is S w a) (g : Is S w b) : a = b := c.inj h.1 g.1 (h.2.symm.trans g.2)
theorem Is.ne (c : Clean S) {a} (h : Is S S.zero a) : False := c.nz h.1 h.2.symm
/-- observation (i) -/
theorem Holds.mono {w} (h : Holds S K w) : ∀ {K'}, (∀ k, K k → K' k ∨ Paid S k) → Holds S K' w := by
  induction h with
  | zero => exact fun _ => .zero
  | val a b => exact fun _ => .val a b
  | pair a _ _ i j => exact fun e => .pair a (i e) (j e)
  | ok s a b c d e f => exact fun g => .ok s a b c d e fun p m => ⟨(f p m).1, let ⟨pk, y, u, v⟩ := (f p m).2
      ⟨pk, y, u, v.imp_right fun ⟨ak, x, v, k, a, b, c, d⟩ => ⟨ak, x, v, k, a, b, c, d.elim (g k) .inr⟩⟩⟩
  | auth a b c d e f _ i => exact fun g => .auth a b c d e f (i g)
  | owe a _ i => exact fun g => .owe a (i fun k e => e.elim (fun e => (g k e).imp_left .inl) fun e => .inl (.inr e))
/-! observation (ii) -/
section
variable (c : Clean S)
include c
theorem Holds.of_pair {w x y} (h : Holds S K w) (e : Is S w (.pair x y)) : Holds S K x ∧ Holds S K y := by
  cases h with
  | zero => exact (e.ne c).elim
  | pair a p q => cases a.eq c e; exact ⟨p, q⟩
  | val a | ok _ a | auth a | owe a => cases a.eq c e
theorem Holds.of_owe {w x d} (h : Holds S K w) (e : Is S w (.owe x d)) : Holds S (fun k => K k ∨ Delta S d k) x := by
  cases h with
  | zero => exact (e.ne c).elim
  | owe a p => cases a.eq c e; exact p
  | val a | ok _ a | auth a | pair a => cases a.eq c e
theorem Holds.of_val {w x} (h : Holds S K w) (e : Is S w (.val x)) : S.wit x := by
  cases h with
  | zero => exact (e.ne c).elim
  | val a p => cases a.eq c e; exact p
  | owe a | ok _ a | auth a | pair a => cases a.eq c e
theorem Holds.of_ok {w n l m α} (h : Holds S K w) (e : Is S w (.ok n l m α)) :
    ∃ t rt hv, ∃ s : List Nat, Is S α (pol t rt hv) ∧ 1 ≤ t ∧ s.Nodup ∧ s.length + n = t ∧ ∀ p ∈ s, p < l ∧ Counts S K m α p := by
  cases h with
  | zero => exact (e.ne c).elim
  | ok s a p q r u v => cases a.eq c e; exact ⟨_, _, _, s, p, q, r, u, v⟩
  | owe a | val a | auth a | pair a => cases a.eq c e
theorem Holds.of_auth {w A ι j} (h : Holds S K w) (e : Is S w (.auth A ι j)) :
    ∃ lo hi l m α u, Opens S A α ∧ Is S m (msg ι lo hi) ∧ lo ≤ j ∧ j < hi ∧ Is S u (.ok 0 l m α) ∧ Holds S K u := by
  cases h with
  | zero => exact (e.ne c).elim
  | auth a p q r u v z => cases a.eq c e; exact ⟨_, _, _, _, _, _, p, q, r, u, v, z⟩
  | owe a | val a | ok _ a | pair a => cases a.eq c e
theorem Holds.down {w r} (b : Below S w r) (h : Holds S K r) : Holds S K w := by
  induction b with
  | here => exact h
  | fst e _ i => exact i (h.of_pair c e).1
  | snd e _ i => exact i (h.of_pair c e).2
theorem Delta.split {u x y k} (h : Delta S u k) (e : Is S u (.pair x y)) : Delta S x k ∨ Delta S y k := by
  obtain ⟨b, f, v, g⟩ := h
  cases b with
  | here => cases g.eq c e
  | fst a b => cases a.eq c e; exact .inl ⟨b, f, v, g⟩
  | snd a b => cases a.eq c e; exact .inr ⟨b, f, v, g⟩
theorem Delta.paid {u k} (h : Delta S u k) (e : u = S.zero ∨ Paid S u) : Paid S k := by
  obtain ⟨b, _, _, g⟩ := h
  obtain rfl | ⟨f, v, e, r⟩ := e <;> cases b with
  | here => first | exact (g.ne c).elim | exact ⟨f, v, e, r⟩
  | fst a | snd a => first | exact (a.ne c).elim | cases a.eq c e
theorem Holds.count {u w m pk y} (h : Holds S K u) (e : Count S u w m pk y) (g : ∀ α p, Seat S α p pk y → Counts S K m α p) : Holds S K w := by
  obtain ⟨n, l, p, α, a, b, le, st⟩ := e
  obtain ⟨t, rt, _, s, h1, h2, h3, h4, h5⟩ := h.of_ok c a
  refine .ok (p :: s) b h1 h2 (List.nodup_cons.2 ⟨fun z => by have := (h5 p z).1; omega, h3⟩) (by simp; omega) fun q z => ?_
  obtain rfl | z := List.mem_cons.1 z
  · exact ⟨by omega, g _ _ st⟩
  · exact ⟨by have := (h5 q z).1; omega, (h5 q z).2⟩
/-- Δ(N) -/
def St.D (S : Sys W) (s : St W) (k : W) : Prop := ∃ d, s.N d ∧ Delta S d k
/-- the invariant of the proof of Lemma 2 -/
def Inv (S : Sys W) (s : St W) : Prop := (∀ w, s.T w → Holds S none w) ∧ ∀ w, s.Q w → Holds S (s.D S) w
omit c in
theorem Inv.has {s : St W} {b : Bool} {w} (i : Inv S s) (h : s.has b w) : Holds S (fun k => ¬ b ∧ s.D S k) w := by
  cases b
  · exact (i.2 w h).mono fun _ e => .inl ⟨by simp, e⟩
  · exact (i.1 w h).mono nofun
omit c in
theorem Inv.add {s : St W} {b : Bool} {w} (i : Inv S s) (h : Holds S (fun k => ¬ b ∧ s.D S k) w) : Inv S (s.add b w) :=
  ⟨fun x e => e.elim (i.1 x) fun e => e.2 ▸ h.mono fun _ z => (z.1 e.1).elim, fun x e => e.elim (i.2 x) fun e => e ▸ h.mono fun _ z => .inl z.2⟩
omit c in
theorem Inv.owes {s : St W} {N} (i : Inv S s) (h : ∀ d k, s.N d → Delta S d k → (∃ d, N d ∧ Delta S d k) ∨ Paid S k) : Inv S (s.owes N) :=
  ⟨i.1, fun w e => (i.2 w e).mono fun k ⟨d, a, b⟩ => h d k a b⟩
theorem Inv.move {links rows s t} (hl : ∀ x ∈ links, S.L x.1 x.2) (hr : ∀ k ∈ rows, Paid S k) (i : Inv S s) (h : Move S links rows s t) : Inv S t := by
  have grow := fun w => i.owes (N := fun z => s.N z ∨ z = w) fun d _ a b => .inl ⟨d, .inl a, b⟩
  cases h with
  | pair a b e => exact i.add (.pair e (i.has a) (i.has b))
  | fst a e => exact i.add ((i.has a).of_pair c e).1
  | snd a e => exact i.add ((i.has a).of_pair c e).2
  | value a e => exact i.add (.val e a)
  | start a b e => exact i.add (.ok [] e b a .nil (by simp) nofun)
  | raise a b le e =>
    obtain ⟨_, _, _, s, h1, h2, h3, h4, h5⟩ := (i.has a).of_ok c b
    exact i.add (.ok s e h1 h2 h3 h4 fun p z => ⟨by have := (h5 p z).1; omega, (h5 p z).2⟩)
  | sign a e g => exact i.add ((i.has a).count c e fun _ _ st => ⟨_, _, st, .inl g⟩)
  | @link _ _ _ _ _ _ _ _ k a e y m g =>
    have ⟨f, _, _, _, z, _⟩ := g
    exact (grow k).add (b := false) (((grow k).has (b := false) a).count c e fun _ _ st =>
      ⟨_, _, st, .inr ⟨_, _, _, k, y, hl _ m, g, .inl ⟨by simp, k, .inr rfl, .here, f, _, z⟩⟩⟩)
  | authorize a u o m lo hi e => exact i.add (.auth e o m lo hi u (i.has a))
  | @«open» _ _ d a e =>
    exact (grow d).add (b := false) (((i.2 _ a).of_owe c e).mono fun k z => .inl ⟨by simp, z.elim (fun ⟨d, p, q⟩ => ⟨d, .inl p, q⟩) fun z => ⟨d, .inr rfl, z⟩⟩)
  | @split u x y _ e =>
    exact i.owes fun d k a b => .inl <| (Classical.em (d = u)).elim (fun z => ((z ▸ b).split c e).elim (⟨x, .inr (.inl rfl), ·⟩) (⟨y, .inr (.inr rfl), ·⟩))
      fun z => ⟨d, .inl ⟨a, z⟩, b⟩
  | @join u x y _ _ e =>
    exact i.owes fun d k a b => .inl <| (Classical.em (d = x)).elim (fun z => ⟨u, .inr rfl, .fst e (z ▸ b.1), b.2⟩) fun z =>
      (Classical.em (d = y)).elim (fun z => ⟨u, .inr rfl, .snd e (z ▸ b.1), b.2⟩) fun z' => ⟨d, .inl ⟨a, z, z'⟩, b⟩
  | more => exact grow _
  | @drop w e => exact i.owes fun d k a b => (Classical.em (d = w)).elim (fun z => .inr ((z ▸ b).paid c (e.imp_right (hr w)))) fun z => .inl ⟨d, ⟨a, z⟩, b⟩
  | close a n e => exact i.add (.owe e ((i.2 _ a).mono fun k ⟨d, p, q⟩ => .inl (.inr ((n d).1 p ▸ q))))
  | free a n => exact i.add ((i.2 _ a).mono fun k ⟨d, p, _⟩ => (n d p).elim)
  | reset => exact ⟨i.1, fun w e => (i.1 w e).mono nofun⟩
/-- Lemma 2, first half: the root of every step is true. -/
theorem root_true {r} (h : Root S (Move S) r) : Holds S none r := by
  induction h with
  | step _ hl hr ms t ih =>
    have run : ∀ {s u}, Moves (Move S _ _) s u → Inv S s → Inv S u := fun m => by
      induction m with
      | done => exact id
      | next a _ j => exact fun i => j (i.move c hl hr a)
    exact (run ms ⟨fun w e => e.elim (· ▸ .zero) (ih w), fun w e => e.elim (fun z => by subst z; exact .zero) fun e => (ih w e).mono nofun⟩).1 _ t
/-- Lemma 2, second half: every item of a form that passes Check is true. -/
theorem item_true {w} (h : Accepted S (Move S) w) : Holds S none w := by
  cases h with
  | paid r b => exact (root_true c r).down c b
  | riding r e k _ g b => exact (((root_true c r).of_owe c e).mono fun _ z => .inr ((z.resolve_left id).paid c (.inr ⟨_, _, k, g⟩))).down c b
end
/-- the same system, with every signature, link and row accepted -/
def Sys.lax (S : Sys W) : Sys W := { S with sig _ _ := True, L _ _ := True, R _ _ := True }
/-- Corollary 1 -/
theorem value_held (c : Clean S) {w x} (h : Accepted S.lax (Move S.lax) w) (e : Is S w (val x)) : S.wit x :=
  have c : Clean S.lax := ⟨c.inj, c.nz⟩; (item_true c h).of_val c e

/-! Definition 4 and Theorem 1 -/
variable (S) in
/-- rt is the root of the tree of depth k over the words f 0, f 1, ..., in which a subtree over zeros may be 0 -/
inductive Tree : Nat → (Nat → W) → W → Prop
  | leaf {f} : Tree 0 f (f 0)
  | empty {k f} : (∀ i < 2 ^ k, f i = S.zero) → Tree k f S.zero
  | node {k f x y r} : Tree k f x → Tree k (fun i => f (i + 2 ^ k)) y → Is S r (node x y) → Tree (k + 1) f r
theorem Path.leaf_eq (c : Clean S) {k p w r} (h : Path S k p w r) : ∀ {f}, Tree S k f r → w = f p := by
  induction h with
  | here =>
    intro _ t; generalize e : 0 = k at t; cases t with
    | leaf => rfl
    | empty z => subst e; exact (z 0 Nat.one_pos).symm
    | node => cases e
  | left _ e i =>
    intro _ t; cases t with
    | node a _ g => cases g.eq c e; exact i a
    | empty => exact (e.ne c).elim
  | right _ e i =>
    intro _ t; cases t with
    | node _ a g => cases g.eq c e; exact i a
    | empty => exact (e.ne c).elim
/-- a member of kind H (ak = none) or W -/
structure Member (W : Type) where
  pk : W
  ak : Option W
variable (S) in
def Member.Leaf (i : Member W) (w : W) : Prop := ∃ y, Is S w (leaf i.pk y) ∧ match i.ak with | .none => y = S.zero ∨ ∃ xs, Is S y (tok xs) | .some ak => ∃ b, Is S y (clr ak b)
/-- An approval: the device rebuilt the groups of the range on its account α, then ι and m. -/
structure Log (S : Sys W) where
  who : Member W
  (α ι m rest : W)
  As : List W
  (lo hi : Nat)
  id : Is S ι (ident As rest)
  message : Is S m (msg ι lo hi)
  groups : ∀ j, lo ≤ j → j < hi → ∃ A, As[j]? = some A ∧ Opens S A α
/-- the word f that a clear signer signs after the approval g -/
def Log.Signs (g : Log S) (f : W) : Prop := ∃ τ ξ, Is S f (tx τ g.ι) ∧ Is S τ (cov ξ g.m)
theorem Opens.eq (c : Clean S) {A α α'} (h : Opens S A α) (g : Opens S A α') : α = α' := by
  obtain ⟨_, _, _, a, b⟩ := h; obtain ⟨_, _, _, a', b'⟩ := g; cases a.eq c a'; cases b.eq c b'; rfl
/-- Theorem 1, after extraction. Group j of the transaction ι is accepted, and its word A opens to α, which is what (Own) gives. The account α was enrolled on the words f.
    The calls in logged are all the approvals. If for no range are t seats each bad or held by a member who logged, then some uncorrupted member never approved a message m,
    and there is a hidden signature on m under its key, or witnesses for L and R on a word that none of its approvals signs. -/
theorem theft (c : Clean S) {w A ι j As rest α t rt hv f} {honest : Member W → Prop} {logged : Log S → Prop}
    (acc : Accepted S (Move S) w) (item : Is S w (auth A ι j)) (id : Is S ι (ident As rest)) (group : As[j]? = some A)
    (own : Opens S A α) (account : Is S α (pol t rt hv)) (enrolled : Tree S S.depth f rt)
    (short : ∀ lo hi m, Is S m (msg ι lo hi) → lo ≤ j → j < hi → ∀ s : List Nat, s.Nodup → s.length = t →
      ¬ ∀ p ∈ s, (f p ≠ S.zero ∧ ∀ i, honest i → ¬ i.Leaf S (f p)) ∨ ∃ g, logged g ∧ g.who.Leaf S (f p) ∧ g.α = α ∧ g.m = m) :
    ∃ i p m, honest i ∧ i.Leaf S (f p) ∧ (∀ g, logged g → g.who = i → g.m ≠ m) ∧
      (S.sig i.pk m ∨ ∃ ak v u, i.ak = some ak ∧ S.L ak v ∧ S.R v u ∧ ∀ g, logged g → g.who = i → ¬ g.Signs u) := by
  obtain ⟨lo, hi, l, m, α', u, o, hm, h1, h2, hu, h⟩ := (item_true c acc).of_auth c item
  cases o.eq c own
  obtain ⟨_, _, _, s, a, -, nd, len, cnt⟩ := h.of_ok c hu
  cases a.eq c account
  refine Classical.byContradiction fun n => short lo hi m hm h1 h2 s nd len fun p z => Classical.byContradiction fun bad => n ?_
  obtain ⟨pk, y, ⟨_, _, _, x, a, lf, path⟩, g⟩ := (cnt p z).2
  cases a.eq c account
  cases path.leaf_eq c enrolled
  have ⟨i, hi', il⟩ : ∃ i, honest i ∧ i.Leaf S (f p) := Classical.byContradiction fun q =>
    bad (.inl ⟨fun e => (e ▸ lf).ne c, fun i a b => q ⟨i, a, b⟩⟩)
  have never : ∀ g, logged g → g.who = i → g.m ≠ m := fun g a b e => bad (.inr ⟨g, a, b ▸ il, by
    have q := g.message.eq c (e ▸ hm); injection q with q1 q2 q3
    have q := g.id.eq c (q1 ▸ id); injection q with q4
    obtain ⟨A', p1, p2⟩ := g.groups j (q2 ▸ h1) (q3 ▸ h2)
    rw [q4, group] at p1; cases p1; exact p2.eq c own, e⟩)
  refine ⟨i, p, m, hi', il, never, ?_⟩
  obtain ⟨y', a, b⟩ := il
  have q := a.eq c lf; injection q with q1 q2; subst q2
  refine g.imp (q1 ▸ ·) fun ⟨ak, _, v, k, cl, lk, ⟨u, τ, ξ, _, d1, d2, d3⟩, pd⟩ => ?_
  obtain ⟨_, _, e, r⟩ := pd.resolve_left _root_.id
  cases e.eq c d1
  refine ⟨ak, v, u, ?_, lk, r, fun g a b ⟨_, _, s1, s2⟩ => never g a b ?_⟩
  · split at b
    · obtain b | ⟨_, b⟩ := b
      · exact ((b ▸ cl).ne c).elim
      · cases b.eq c cl
    · next e => obtain ⟨_, b⟩ := b; cases b.eq c cl; exact e
  · have q := s1.eq c d2; injection q with q; subst q
    have q := s2.eq c d3; injection q
end DebtFrame
#print axioms DebtFrame.root_true
#print axioms DebtFrame.item_true
#print axioms DebtFrame.value_held
#print axioms DebtFrame.theft

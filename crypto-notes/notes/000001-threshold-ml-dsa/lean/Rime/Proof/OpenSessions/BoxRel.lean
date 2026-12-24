import Rime.Proof.OpenSessions.BoxGrow
noncomputable section
namespace Rime.Sess.Box
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n} (g : Table ℓ W) (C' : PieceSet (setting ℓ W))
abbrev Links (ℓ : Line) (W : World ℓ.n) := Parties ℓ × ℕ × ℕ → Link ℓ W
abbrev Notes (ℓ : Line) (W : World ℓ.n) := List (Parties ℓ × Note (setting ℓ W))
def blind (i : Parties ℓ) (E : PieceSet (setting ℓ W) → Pair) : PieceSet (setting ℓ W) → Pair := if i ∈ C'.1 then E else update E C' 0
def mirror (s : State ℓ W) (L : Links ℓ W) (lost : Bool) (n : ℕ) : State ℓ W := { s with
  star := s.star.map (·.map fun x => (x.1, 0)), shares := fun i => (s.shares i).map (blind C' i), links := L, lost := lost
  kept := s.kept.at n }
structure Ghost (ℓ : Line) (W : World ℓ.n) where (i : Parties ℓ) (S : Set ℓ W) (c : Cont ℓ) (msg : Bytes) (sd : Seed)
def tr (G : Group (setting ℓ W)) : Bytes := take 64 (hash g G.pk.encode)
def Logged (G : Group (setting ℓ W)) (K : Kept ℓ W) (S : Set ℓ W) (c : Cont ℓ) (msg : Bytes) : Prop :=
  (.inl (.ct G.gid c.mu.bytes S c.pick (c.cms ·) c.sealed), c.ct) ∈ K.log ∧ (.inr (tr g G ++ msg), c.mu) ∈ K.log
structure Entry (G : Group (setting ℓ W)) (log : Notes ℓ W) (K : Kept ℓ W) (e : Tries.Bound ℓ) (y : Ghost ℓ W) : Prop where
  hidden : Hidden C' y.i y.S
  mu : e.mu = y.c.mu
  bind : (y.i, .bind y.S y.c.ct y.msg) ∈ log
  logged : Logged g G K y.S y.c y.msg
  cm : (.inl (.cm G.gid y.i y.S y.sd), y.c.cms y.i) ∈ K.log
  shown : (.cm G.gid y.i y.S, y.sd) ∈ K.shown
  head : ∀ k, ∀ p ∈ e.picks k, p.point.take 64 = e.mu.bytes
  signed : e.signed → (∃ sig, (y.S, y.c.ct, sig) ∈ K.passed) ∧ (y.i, .answer y.c.ct (points e.pick e.picks)) ∈ log
def pads (G : Group (setting ℓ W)) (i : Parties ℓ) (S : Set ℓ W) (c : Cont ℓ) (j : Parties ℓ) : Wraps ℓ :=
  if j ∈ S.1.erase i then g (.inr (.pad G.gid j S (c.cms j))) else 0
def Tok.pad (k : Tok ℓ W) : Wraps ℓ := fun j => k.sw j - (k.hv j).wrap
def entry (G : Group (setting ℓ W)) (E : PieceSet (setting ℓ W) → Pair) (i : Parties ℓ) (k : Tok ℓ W) (c : Cont ℓ) : Tries.Bound ℓ :=
  ⟨placeOf ℓ i k.S.1, shareOf E i k.S, c.mu, c.pick, fun m => k.x (live ℓ.K c.pick m),
    Hop.eval (hash g) (picks G call c.content (∑ j, pads g G i k.S c j + Tok.pad k) : P _), false⟩
structure Waits (G : Group (setting ℓ W)) (E : PieceSet (setting ℓ W) → Pair) (K : Kept ℓ W) (B : List (Tries.Bound ℓ))
    (y : ℕ → Ghost ℓ W) (i : Parties ℓ) (k : Tok ℓ W) (c : Cont ℓ) (n : ℕ) : Prop where
  hidden : Hidden C' i k.S
  entry : B[n]? = some (entry g G E i k c)
  seat : (y n).i = i
  set : (y n).S = k.S
  cont : (y n).c = c
  cell : K.cells (.cm G.gid i k.S, (y n).sd) = some (k.cm, Tok.pad k)
  shown : (.cm G.gid i k.S, (y n).sd) ∈ K.shown
  cm : c.cms i = k.cm
def Plain (i : Parties ℓ) (o : Option (Tok ℓ W × Option (Cont ℓ))) : Prop := ∀ k c, o = some (k, some c) → ¬ Hidden C' i k.S
def Pairs (G : Group (setting ℓ W)) (E : PieceSet (setting ℓ W) → Pair) (K : Kept ℓ W) (B : List (Tries.Bound ℓ)) (y : ℕ → Ghost ℓ W)
    (i : Parties ℓ) (o o' : Option (Tok ℓ W × Option (Cont ℓ))) : Prop :=
  (o' = o ∧ Plain C' i o) ∨ ∃ k c x n, o = some (k, some c) ∧ o' = some (k.with x n, some c) ∧ Waits g C' G E K B y i k c n
def Slot (i : Parties ℓ) (o : Option (Tok ℓ W × Option (Cont ℓ))) (n : ℕ) : Prop :=
  ∃ k c, o = some (k, some c) ∧ Hidden C' i k.S ∧ k.slot = n
structure Body (G : Group (setting ℓ W)) (y : ℕ → Ghost ℓ W) (s : State ℓ W) (L : Links ℓ W) (B : List (Tries.Bound ℓ)) : Prop where
  rho : G.rho = s.rho
  A : G.A = s.A
  img : s.img = some G.img
  shares : ∀ i, Honest (G := setting ℓ W) i → (s.shares i).isSome
  binds : ∀ j S ct msg, (j, .bind S ct msg) ∈ s.log → ∃ c : Cont ℓ, c.ct = ct ∧ Logged g G s.kept S c msg
  few : #(sessionIds (G := setting ℓ W) s.log) ≤ W.qS
  entries : ∀ n e, B[n]? = some e → Entry g C' G s.log s.kept e (y n)
  inj : ∀ n < B.length, ∀ n' < B.length, (y n).c.ct = (y n').c.ct → n = n'
  offers : ∀ l, (L l).offer = (s.links l).offer
  links : ∀ l, Pairs g C' G ((s.shares l.1).getD 0) s.kept B y l.1 (s.links l).other (L l).other
  slots : ∀ l l' n, Slot C' l.1 (L l).other n → Slot C' l'.1 (L l').other n → l = l'
structure Core (y : ℕ → Ghost ℓ W) (s : State ℓ W) (L : Links ℓ W) (b : Tries.State ℓ) : Prop where
  rho : b.rho = s.rho
  A : b.A = s.A
  star : b.star = s.star
  key : b.key = s.img.map (∑ C, · C)
  lost : b.lost = false
  rows : b.rows = s.kept.rows.map fun p => (placeOf ℓ p.1 p.2.1, shareOf ((s.shares p.1).getD 0) p.1 p.2)
  rowed : ∀ p ∈ s.kept.rows, (s.shares p.1).isSome
  all : ∀ i S, (s.shares i).isSome → Hidden C' i S → (i, S) ∈ s.kept.rows
  good : Good C' s.kept
  idle : s.group = none → s.log = [] ∧ b.bound = [] ∧ ∀ l, s.links l = ⟨none, none⟩ ∧ L l = ⟨none, none⟩
  body : ∀ G, s.group = some G → Body g C' G y s L b.bound
def Sync (s : State ℓ W) (t : State ℓ W × Held ℓ) : Prop :=
  ∃ y L lost, t.1 = mirror C' s L lost t.2.1.bound.length ∧ Core g C' y s L t.2.1

variable {g C'} {G : Group (setting ℓ W)} {K K' : Kept ℓ W} {log log' : Notes ℓ W} {y y' : ℕ → Ghost ℓ W} {B B' : List (Tries.Bound ℓ)}
theorem Logged.mono {S c msg} (h : Logged g G K S c msg) (e : Ext C' K K') : Logged g G K' S c msg := ⟨e.log h.1, e.log h.2⟩
theorem Entry.mono {e z} (h : Entry g C' G log K e z) (a : Ext C' K K') (b : log ⊆ log') : Entry g C' G log' K' e z :=
  ⟨h.hidden, h.mu, b h.bind, h.logged.mono a, a.log h.cm, a.shown.subset h.shown, h.head,
    fun s => ⟨(h.signed s).1.imp fun _ => (a.passed ·), b (h.signed s).2⟩⟩
theorem Pairs.mono {E i o o'} (h : Pairs g C' G E K B y i o o') (a : Ext C' K K') (n : K'.shown.Nodup)
    (b : ∀ n, Slot C' i o' n → B'[n]? = B[n]? ∧ y' n = y n) : Pairs g C' G E K' B' y' i o o' := by
  refine h.imp id ?_
  rintro ⟨k, c, x, m, e, e', w⟩
  obtain ⟨b1, b2⟩ := b m ⟨_, _, e', w.hidden, rfl⟩
  exact ⟨k, c, x, m, e, e', w.hidden, b1 ▸ w.entry, b2 ▸ w.seat, b2 ▸ w.set, b2 ▸ w.cont, b2 ▸ (a.keep n _ w.shown).trans w.cell,
    b2 ▸ a.shown.subset w.shown, w.cm⟩
theorem Pairs.slot {E i o o' n} (h : Pairs g C' G E K B y i o o') (s : Slot C' i o' n) : n < B.length := by
  obtain ⟨k, c, e, hk, rfl⟩ := s
  rcases h with ⟨rfl, p⟩ | ⟨k', c', x, m, -, e', w⟩
  · exact absurd hk (p k c e)
  · obtain ⟨rfl, -⟩ : k = k'.with x m ∧ _ := by simpa using e.symm.trans e'
    exact (List.getElem?_eq_some_iff.1 w.entry).1
def after (s : State ℓ W) (l : Parties ℓ × ℕ × ℕ) (o : Link ℓ W) (notes : List (Note (setting ℓ W))) (lost : Bool) (K : Kept ℓ W) :
    State ℓ W := { s with links := update s.links l o, log := notes.map (l.1, ·) ++ s.log, lost := lost, kept := K }
theorem Core.next {s : State ℓ W} {L : Links ℓ W} {b : Tries.State ℓ} (h : Core g C' y s L b) (hG : s.group = some G) {l o o' notes lost}
    (a : Ext C' s.kept K) (nd : K.shown.Nodup)
    (binds : ∀ S ct msg, .bind S ct msg ∈ notes → ∃ c : Cont ℓ, c.ct = ct ∧ Logged g G K S c msg)
    (few : #(sessionIds (G := setting ℓ W) (notes.map (l.1, ·) ++ s.log)) ≤ W.qS)
    (entries : ∀ n e, B[n]? = some e → Entry g C' G (notes.map (l.1, ·) ++ s.log) K e (y' n))
    (inj : ∀ n < B.length, ∀ n' < B.length, (y' n).c.ct = (y' n').c.ct → n = n')
    (others : ∀ l' ≠ l, ∀ n, Slot C' l'.1 (L l').other n → B[n]? = b.bound[n]? ∧ y' n = y n ∧ ¬ Slot C' l.1 o'.other n)
    (offer : o'.offer = o.offer) (link : Pairs g C' G ((s.shares l.1).getD 0) K B y' l.1 o.other o'.other) :
    Core g C' y' (after s l o notes lost K) (update L l o') { b with bound := B } := by
  have z := h.body G hG
  refine ⟨h.rho, h.A, h.star, h.key, h.lost, h.rows.trans (by rw [← a.rows]; rfl), fun p hp => h.rowed p (a.rows ▸ hp),
    fun i S x w => a.rows ▸ h.all i S x w, a.good h.good, fun e => absurd (hG.symm.trans e) nofun, fun G' e => ?_⟩
  obtain rfl : G = G' := Option.some.inj (hG.symm.trans e)
  refine ⟨z.rho, z.A, z.img, z.shares, fun j S ct msg m => ?_, few, entries, inj, fun l' => ?_, fun l' => ?_, fun l₁ l₂ n s₁ s₂ => ?_⟩
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨x, hx, e⟩ := List.mem_map.1 m; cases e; exact binds _ _ _ hx
    · exact (z.binds j S ct msg m).imp fun _ x => ⟨x.1, x.2.mono a⟩
  · by_cases e : l' = l
    · subst e; simpa [after] using offer
    · simpa [after, update_of_ne e] using z.offers l'
  · by_cases e : l' = l
    · subst e; simpa [after] using link
    · simpa [after, update_of_ne e] using (z.links l').mono a nd fun n s => ⟨(others l' e n s).1, (others l' e n s).2.1⟩
  · by_cases e₁ : l₁ = l <;> by_cases e₂ : l₂ = l
    · rw [e₁, e₂]
    · subst e₁; rw [update_self] at s₁; rw [update_of_ne e₂] at s₂; exact absurd s₁ (others _ e₂ n s₂).2.2
    · subst e₂; rw [update_self] at s₂; rw [update_of_ne e₁] at s₁; exact absurd s₂ (others _ e₁ n s₁).2.2
    · rw [update_of_ne e₁] at s₁; rw [update_of_ne e₂] at s₂; exact z.slots _ _ n s₁ s₂
theorem Core.quiet {s : State ℓ W} {L : Links ℓ W} {b : Tries.State ℓ} (h : Core g C' y s L b) (hG : s.group = some G)
    {l o o' notes lost} (a : Ext C' s.kept K) (nd : K.shown.Nodup)
    (binds : ∀ S ct msg, .bind S ct msg ∈ notes → ∃ c : Cont ℓ, c.ct = ct ∧ Logged g G K S c msg)
    (few : #(sessionIds (G := setting ℓ W) (notes.map (l.1, ·) ++ s.log)) ≤ W.qS) (offer : o'.offer = o.offer)
    (link : (o.other = (s.links l).other ∧ o'.other = (L l).other) ∨ (o'.other = o.other ∧ Plain C' l.1 o.other)) :
    Core g C' y (after s l o notes lost K) (update L l o') b := by
  have z := h.body G hG
  refine h.next (B := b.bound) hG a nd binds few (fun n e x => (z.entries n e x).mono a (List.subset_append_right _ _)) z.inj
    (fun l' e n s' => ⟨rfl, rfl, fun s'' => ?_⟩) offer ?_
  · rcases link with ⟨-, e'⟩ | ⟨e', p⟩
    · exact e (z.slots _ _ n s' (e' ▸ s''))
    · obtain ⟨k, c, x, hk, -⟩ := s''; exact p k c (e'.symm.trans x) hk
  · rcases link with ⟨e, e'⟩ | e
    · rw [e, e']; exact (z.links l).mono a nd fun _ _ => ⟨rfl, rfl⟩
    · exact .inl e
theorem contents_quiet {i : Parties ℓ} {notes : List (Note (setting ℓ W))} (h : ∀ S ct msg, .bind S ct msg ∉ notes) (log : Notes ℓ W) :
    sessionIds (G := setting ℓ W) (notes.map (i, ·) ++ log) = sessionIds (G := setting ℓ W) log := by
  induction notes with
  | nil => rfl
  | cons x l ih =>
    rw [← ih fun S ct msg m => h S ct msg (List.mem_cons_of_mem _ m)]
    cases x
    case bind S ct msg => exact absurd List.mem_cons_self (h S ct msg)
    all_goals rfl
theorem contents_bind (i : Parties ℓ) (S ct msg) (log : Notes ℓ W) :
    sessionIds (G := setting ℓ W) ([Note.bind S ct msg].map (i, ·) ++ log) = insert ct (sessionIds (G := setting ℓ W) log) :=
  List.toFinset_cons
theorem mem_contents {i : Parties ℓ} {S ct msg} {log : Notes ℓ W} (h : (i, .bind S ct msg) ∈ log) : ct ∈ sessionIds (G := setting ℓ W) log :=
  List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, h, rfl⟩)
end Rime.Sess.Box

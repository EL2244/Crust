import Rime.Proof.Functions
import Rime.Proof.OpenSessions.Own
import Rime.Proof.OpenSessions.Pad.Cpl
import Rime.Proof.OpenSessions.Plan
noncomputable section
namespace Rime.Sess.Pair
open Classical Function Shared.Games Shared.GamesRime Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n} {Q Q' τ τ' α ι : Type} {R : Q → Type} {R' : Q' → Type}
abbrev Pend (ℓ : Line) (W : World ℓ.n) := ℕ × (st : Stem ℓ W) × st.Ans
def Shaped (m : Sim ℓ W R) : Prop := m = { drawn m.h m.f with close := m.close, «show» := m.show }
structure Match (w : (x : Q) → τ → PMF (R x × τ)) (w' : (x : Q') → τ' → PMF (R' x × τ')) (m : Sim ℓ W R) (m' : Sim ℓ W R')
    (cap : ℕ) (Rel : (Pend ℓ W → Prop) → ℕ → Two ℓ W τ τ' → Prop) : Prop where
  left : Shaped m
  right : Shaped m'
  mono : ∀ {P P' n n' x}, Rel P n x → (∀ p, P' p → P p) → n ≤ n' → Rel P' n' x
  same : ∀ {P n x}, Rel P n x → x.K'.next = x.K.next ∧ x.K'.passed = x.K.passed ∧ x.K'.rows = x.K.rows
  note : ∀ {P n x} a d, Rel P n x → Rel P n ⟨x.K.note a d, x.t, x.K'.note a d, x.t'⟩
  set : ∀ {P n x} a b c, Rel P n x →
    Rel P n ⟨{ x.K with next := a, passed := b, rows := c }, x.t, { x.K' with next := a, passed := b, rows := c }, x.t'⟩
  h : ∀ {P n x} y, Rel P n x → Twin w w' x.t x.t' (m.h y x.K) (m'.h y x.K')
  f : ∀ t t' y, Twin w w' t t' (m.f y) (m'.f y)
  close : ∀ {P n x} st sd j, Rel P n x → n ≤ j → j < cap → Both w w' (m.close st sd j) (m'.close st sd j) x
    fun v y => Rel (fun p => P p ∨ p = (j, ⟨st, v⟩)) (j + 1) y ∧ y.K.next = x.K.next
  «show» : ∀ {P n x} st j v, Rel P n x → P (j, ⟨st, v⟩) → Both w w' (m.show st j v) (m'.show st j v) x
    fun _ y => Rel (fun p => P p ∧ p.1 ≠ j) n y ∧ y.K.next = x.K.next
variable {w : (x : Q) → τ → PMF (R x × τ)} {w' : (x : Q') → τ' → PMF (R' x × τ')} {m : Sim ℓ W R} {m' : Sim ℓ W R'} {cap : ℕ}
  {Rel : (Pend ℓ W → Prop) → ℕ → Two ℓ W τ τ' → Prop} {P P' : Pend ℓ W → Prop} {n a : ℕ} {x : Two ℓ W τ τ'}
def At (Rel : (Pend ℓ W → Prop) → ℕ → Two ℓ W τ τ' → Prop) (P : Pend ℓ W → Prop) (n a : ℕ) (x : Two ℓ W τ τ') : Prop :=
  Rel P n x ∧ x.K.next = a
variable (H : Match w w' m m' cap Rel)
include H
theorem At.mono {n'} (h : At Rel P n a x) (i : ∀ p, P' p → P p) (l : n ≤ n') : At Rel P' n' a x := ⟨H.mono h.1 i l, h.2⟩
theorem both_up {p : Prog Q R α} {p'} (h : At Rel P n a x) (t : Twin w w' x.t x.t' p p') :
    Both w w' (up p) (up p') x fun _ => At Rel P n a := (Both.up t).mono fun _ _ e => by have := H; exact e ▸ h
theorem both_ask (y) (h : At Rel P n a x) : Both w w' (ask m y) (ask m' y) x fun _ => At Rel P n a :=
  Cpl.map (H.h y h.1) fun _ _ _ _ ⟨e, e1, e2⟩ => by subst e e1 e2; exact ⟨rfl, h⟩
theorem both_look (y) (h : At Rel P n a x) : Both w w' (look m y) (look m' y) x fun _ => At Rel P n a :=
  Cpl.map (H.h y h.1) fun v _ _ _ ⟨e, e1, e2⟩ => by
    subst e e1 e2
    refine ⟨rfl, ?_⟩
    cases mark y v with
    | none => exact h
    | some d => exact ⟨H.note _ d h.1, h.2⟩
theorem both_muOf (k msg) (h : At Rel P n a x) : Both w w' (muOf m.f k msg) (muOf m'.f k msg) x fun _ => At Rel P n a :=
  Cpl.bind (H.f _ _ _) fun _ _ _ _ ⟨e, e1, e2⟩ => by
    subst e e1 e2
    exact Cpl.bind (H.f _ _ _) fun _ _ _ _ ⟨e, e1, e2⟩ => by subst e e1 e2; exact .pure ⟨rfl, H.note _ _ h.1, h.2⟩
theorem both_number (k) (h : At Rel P n a x) : Both w w' (number k) (number k) x fun v y => v = a ∧ At Rel P n (a + k) y := by
  obtain ⟨e1, e2, e3⟩ := H.same h.1
  refine Cpl.pure ⟨e1.symm, h.2, ?_, congrArg (· + k) h.2⟩
  have := H.set (x.K.next + k) x.K.passed x.K.rows h.1
  rwa [show ({ x.K' with next := x.K.next + k, passed := x.K.passed, rows := x.K.rows } : Kept ℓ W) =
    { x.K' with next := x.K'.next + k } by rw [← e1, ← e2, ← e3]] at this
theorem both_passed (y) (h : At Rel P n a x) : Both w w' (modify fun K => { K with passed := y :: K.passed })
    (modify fun K => { K with passed := y :: K.passed }) x fun _ => At Rel P n a := by
  obtain ⟨e1, e2, e3⟩ := H.same h.1
  refine Cpl.pure ⟨rfl, ?_, h.2⟩
  have := H.set x.K.next (y :: x.K.passed) x.K.rows h.1
  rwa [show ({ x.K' with next := x.K.next, passed := y :: x.K.passed, rows := x.K.rows } : Kept ℓ W) =
    { x.K' with passed := y :: x.K'.passed } by rw [← e1, ← e2, ← e3]] at this
theorem both_close (st sd j) (h : At Rel P n a x) (l : n ≤ j) (c : j < cap) : Both w w' (m.close st sd j) (m'.close st sd j) x
    fun v => At Rel (fun p => P p ∨ p = (j, ⟨st, v⟩)) (j + 1) a :=
  (H.close st sd j h.1 l c).mono fun _ _ i => ⟨i.1, i.2.trans h.2⟩
theorem both_show (st j v) (h : At Rel P n a x) (i : P (j, ⟨st, v⟩)) (o : ∀ p, P' p → P p ∧ p.1 ≠ j) :
    Both w w' (m.show st j v) (m'.show st j v) x fun _ => At Rel P' n a :=
  (H.show st j v h.1 i).mono fun _ _ i => ⟨H.mono i.1 o le_rfl, i.2.trans h.2⟩
theorem both_shows (pt : ι → Pend ℓ W) (l : List ι) (nd : (l.map fun j => (pt j).1).Nodup) (o : ∀ p, P p → ∀ j, p.1 ≠ (pt j).1)
    (h : At Rel (fun p => P p ∨ ∃ j ∈ l, p = pt j) n a x) : Both w w' (l.mapM fun j => m.show (pt j).2.1 (pt j).1 (pt j).2.2)
      (l.mapM fun j => m'.show (pt j).2.1 (pt j).1 (pt j).2.2) x fun _ => At Rel P n a := by
  induction l generalizing x with
  | nil => exact .pure (h.mono H (fun _ => .inl) le_rfl)
  | cons b l ih =>
    rw [List.mapM_cons, List.mapM_cons]
    rw [List.map_cons, List.nodup_cons] at nd
    refine (both_show H (P' := fun p => P p ∨ ∃ j ∈ l, p = pt j) _ _ _ h (.inr ⟨b, by simp, rfl⟩) fun p i => ?_).bind
      fun _ y i => (ih nd.2 i).bind fun _ _ i => .pure i
    rcases i with i | ⟨j, hj, rfl⟩
    · exact ⟨.inl i, o p i b⟩
    · exact ⟨.inr ⟨j, by simp [hj], rfl⟩, fun e => nd.1 (List.mem_map.2 ⟨j, hj, e⟩)⟩
omit H

variable (C' : PieceSet (setting ℓ W)) (gid : Dig) (i : Parties ℓ)
def nsOf (o : Off ℓ) (p : Pend ℓ W) : Prop := ∃ k : Index ℓ, p = (o.no + 2 * k, ⟨.ns gid i k, (o.cell k).1⟩)
def csOf (o : Off ℓ) (p : Pend ℓ W) : Prop := ∃ k : Index ℓ, p = (o.no + 2 * k + 1, ⟨.cs gid i k, (o.cell k).2⟩)
def nsAt (k : Tok ℓ W) (j : Index ℓ) : Pend ℓ W :=
  (k.o.no + 2 * j, ⟨.ns gid i j, ((k.o.cell j).1.1, xorPair (k.pair j) (k.mask j))⟩)
def cmOf (k : Tok ℓ W) (p : Pend ℓ W) : Prop :=
  Hidden C' i k.S ∧ p = (k.no, ⟨.cm gid i k.S, (k.cm, fun j => k.sw j - (k.hv j).wrap)⟩)
def waits (s : Link ℓ W) (p : Pend ℓ W) : Prop := (∃ o ∈ s.offer, nsOf gid i o p ∨ csOf gid i o p) ∨
  ∃ k c, s.other = some (k, c) ∧ (csOf gid i k.o p ∨ c = none ∧ ((∃ j, p = nsAt gid i k j) ∨ cmOf C' gid i k p))
theorem mem_nums {o : Off ℓ} {n : ℕ} : n ∈ o.nums ↔ o.no ≤ n ∧ n < o.no + 2 * (ℓ.K + 4) := List.mem_range'_1
variable {C' gid i}
theorem nsOf.num {o : Off ℓ} {p : Pend ℓ W} (h : nsOf gid i o p) : p.1 ∈ o.nums := by
  obtain ⟨k, rfl⟩ := h; have := k.2; exact mem_nums.2 ⟨by simp only; omega, by simp only; omega⟩
theorem csOf.num {o : Off ℓ} {p : Pend ℓ W} (h : csOf gid i o p) : p.1 ∈ o.nums := by
  obtain ⟨k, rfl⟩ := h; have := k.2; exact mem_nums.2 ⟨by simp only; omega, by simp only; omega⟩
theorem nsAt_num (k : Tok ℓ W) (j) : (nsAt gid i k j).1 ∈ k.o.nums := by
  have := j.2; exact mem_nums.2 ⟨by simp only [nsAt]; omega, by simp only [nsAt]; omega⟩
theorem waits.num {s : Link ℓ W} {p : Pend ℓ W} (h : waits C' gid i s p) : p.1 ∈ s.nums := by
  rcases h with ⟨o, e, h⟩ | ⟨k, c, e, h⟩
  · rw [Option.mem_def] at e; rw [Link.nums, e]; exact List.mem_append_left _ (h.elim nsOf.num csOf.num)
  · rw [Link.nums, e]
    refine List.mem_append_right _ ?_
    rcases h with h | ⟨-, ⟨j, rfl⟩ | ⟨-, rfl⟩⟩
    · exact List.mem_cons_of_mem _ h.num
    · exact List.mem_cons_of_mem _ (nsAt_num k j)
    · exact List.mem_cons_self
theorem xorPair_twice (a b : Key × Dig) : xorPair (xorPair a b) b = a := Prod.ext (xor_invol b.1 a.1) (xor_invol b.2 a.2)
theorem unmask {β : Type} [AddCommGroup β] (d : Dig) (c v : ι → β) : (d, fun j => c j + v j - c j) = (d, v) := by
  simp only [add_sub_cancel_left]

variable (g : Group (setting ℓ W)) (sh : Share (setting ℓ W))
include H
theorem both_offer (h : At Rel P a a x) (c : a + 2 * (ℓ.K + 4) ≤ cap) : Both w w' (offer m g sh) (offer m' g sh) x fun o =>
    At Rel (fun p => P p ∨ nsOf g.gid sh.i o p ∨ csOf g.gid sh.i o p) (a + 2 * (ℓ.K + 4)) (a + 2 * (ℓ.K + 4)) := by
  unfold offer
  have e : m.seeds g.gid sh.i = up (sample (unif _)) := by rw [H.left]; rfl
  have e' : m'.seeds g.gid sh.i = up (sample (unif _)) := by rw [H.right]; rfl
  rw [e, e']
  refine (both_up H h (.sample _)).bind fun s y h => (both_number H _ h).bind fun no y ⟨e, h⟩ => ?_
  subst e
  refine (Both.each (fun n v => At Rel (fun p => P p ∨ ∃ (k : Fin n) (l : k.val < ℓ.K + 4),
    p = (no + 2 * k, ⟨.ns g.gid sh.i ⟨k, l⟩, (v k).1⟩) ∨ p = (no + 2 * k + 1, ⟨.cs g.gid sh.i ⟨k, l⟩, (v k).2⟩)) (no + 2 * n)
      (no + 2 * (ℓ.K + 4))) (fun k v y h => ?_) (h.mono H (fun p i => i.elim id fun ⟨k, _⟩ => k.elim0) le_rfl)).bind
    fun v y h => (both_look H _ h).bind fun u y h => .pure (h.mono H (fun p i => ?_) le_rfl)
  · have := k.2
    refine (both_close H _ _ _ h le_rfl (by omega)).bind fun b y h => (both_close H _ _ _ h le_rfl (by omega)).bind
      fun d y h => .pure (h.mono H (fun p i => ?_) (by omega))
    rcases i with i | ⟨j, l, i⟩
    · exact .inl (.inl (.inl i))
    · induction j using Fin.lastCases with
      | last => simp only [Fin.snoc_last] at i; exact i.elim (fun e => .inl (.inr e)) .inr
      | cast j => simp only [Fin.snoc_castSucc] at i; exact .inl (.inl (.inr ⟨j, l, i⟩))
  · exact i.imp id fun i => i.elim (fun ⟨k, e⟩ => ⟨k, k.2, .inl e⟩) fun ⟨k, e⟩ => ⟨k, k.2, .inr e⟩
theorem both_commit (o salt S) (h : At Rel P a a x) (c : a < cap) :
    Both w w' (commit m C' g sh o salt S) (commit m' C' g sh o salt S) x fun r y => r.elim (At Rel P a a y) fun k =>
      k.o = o ∧ (∀ j, xorPair (k.pair j) (k.mask j) = (o.cell j).1.2) ∧
        At Rel (fun p => P p ∨ cmOf C' g.gid sh.i k p) (a + 1) (a + 1) y := by
  unfold commit
  have e (tau) : m.coins sh.i tau = sample (unif _) := by rw [H.left]; rfl
  have e' (tau) : m'.coins sh.i tau = sample (unif _) := by rw [H.right]; rfl
  simp only [e, e']
  refine (both_look H _ h).bind fun tau y h => ?_
  refine (Both.keep (At Rel P a a) (fun k y h => both_ask H (.nonce tau k) h) h).bind fun mask y h => ?_
  refine (both_up H h (.sample (unif Coins))).bind fun cs y h => ?_
  obtain ⟨str, sd, rnd, coins⟩ := cs
  dsimp only
  split
  swap
  · exact .pure h
  refine (both_number H _ h).bind fun no y ⟨e, h⟩ => ?_
  subst e
  split
  · refine (both_close H _ _ _ h le_rfl c).bind fun v y h => .pure ⟨rfl, fun j => xorPair_twice _ _, h.mono H (fun p i => ?_) le_rfl⟩
    exact i.imp id fun i => i.2.trans (congrArg (fun v => (no, (⟨.cm g.gid sh.i S, v⟩ : (st : Stem ℓ W) × st.Ans))) (unmask ..))
  · exact (both_look H _ h).bind fun v y h => .pure ⟨rfl, fun j => xorPair_twice _ _,
      h.mono H (fun p i => i.elim id fun i => absurd i.1 ‹_›) (Nat.le_succ _)⟩
end Rime.Sess.Pair

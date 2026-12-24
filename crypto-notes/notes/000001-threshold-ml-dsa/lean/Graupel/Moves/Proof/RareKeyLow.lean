import Graupel.Moves.Proof.RareKeyGhost
/-! # Two states of the stores that differ by one hidden value -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare
open Classical Finset Common Common.Hop
open Function hiding eval
variable {E : Evaluator} {L : Line} {kem : Kem}

/-- The value of a target in the tables. -/
def keyed (g : Table L kem) : Aim L kem → Key
  | .inr (.own (.inr s)) => g (.own (.inr s))
  | .inr (.own (.inl (.inr h, .pair a b t lo hi))) => g (cell h (.pair a b t lo hi))
  | .inr (.own (.inl (.inr h, .stored r i j))) => g (cell h (.stored r i j))
  | _ => 0
/-- The tables differ at z alone, by δ. -/
structure Agree (z : Aim L kem) (δ : Key) (g g' : Table L kem) : Prop where
  off : ∀ p, .inr p ≠ z → g' p = g p
  hit : ∀ p, .inr p = z → keyed g' z = xor (keyed g z) δ
/-- Two events that differ in a key into which z may enter, or in a record. -/
def Close (z : Aim L kem) (e e' : Event L kem.CT) : Prop := e = e' ∨
  (∃ h k k' x, e = .used h k x true ∧ e' = .used h k' x true ∧ Names z h) ∨ ∃ y y', e = .recorded y ∧ e' = .recorded y'
variable {z : Aim L kem} {δ : Key} {g g' : Table L kem} {c : Cells L kem} {v v' : Vault L kem} {s : Seat L} {u : Under kem.CT}
  {k k' : Key} {x : PrfIn kem.CT} {h : Label L kem.CT} {N N' : List (Note L kem)}
theorem kin_events (r : List.Forall₂ (Kin z δ) N N') : List.Forall₂ (Close z) (events (N.map (·.1))) (events (N'.map (·.1))) := by
  induction r with
  | nil => exact .nil
  | cons r _ ih =>
    cases r with
    | claim h k x c n =>
      refine .cons ?_ ih
      by_cases o : z ∈ c; exacts [.inr (.inl ⟨h, _, _, x, rfl, rfl, n o⟩), .inl (by rw [shift, if_neg o, xor_zero])]
    | same e => cases e <;> first | exact ih | exact .cons (.inl rfl) ih
    | kept => exact ih
    | recorded => exact .cons (.inr (.inr ⟨_, _, rfl, rfl⟩)) ih
theorem kin_mem' (r : List.Forall₂ (Kin z δ) N N') {e : Mark L kem.CT} (m : e ∈ N.map (·.1))
    (o : ∃ s r me k tid d, e = .aimed s r me k tid d) : e ∈ N'.map (·.1) := by
  induction r with
  | nil => exact m
  | cons r _ ih =>
    refine List.mem_cons.2 ((List.mem_cons.1 m).imp (fun u => ?_) ih)
    cases r <;> first | exact u | (subst u; simp at o)
theorem Names.open (a : Names z h) : ¬ Sealed h := by
  unfold Names at a
  split at a
  · exact a ▸ id
  · subst a; split <;> exact id
  · obtain ⟨_, rfl⟩ := a; exact id
  · subst a; split <;> exact id
  · exact a.1 ▸ id
  · exact a.elim
variable (z δ c v v') in
/-- The stores agree, but for the shift of the keys into which z enters. The ends of z are honest. -/
structure Low : Prop where
  keys : v'.keys = v.keys
  fallen : v'.fallen = v.fallen
  dest : v'.dest = v.dest
  link : v'.link = v.link
  origin : v'.origin = v.origin
  marked : v'.inner = v.inner
  dk : ∀ a, (v'.ring a).dk = (v.ring a).dk
  sent : ∀ a, (v'.ring a).sent = (v.ring a).sent
  key : ∀ a u, keyAt (v'.ring a) u = xor (keyAt (v.ring a) u) (shift z δ (c a u))
  start : ∀ a, a ≠ (ends z).1 → a ≠ (ends z).2 → v'.start a = v.start a
namespace Low
variable (r : Low z δ c v v')
include r
theorem inner : v'.Inner = v.Inner := by funext o; simp only [Vault.Inner, r.marked]
theorem hidden : v'.Hidden = v.Hidden := by funext h; simp only [Vault.Hidden, r.fallen]
theorem stray : v'.Stray = v.Stray := by funext s j; simp only [Vault.Stray, r.origin]
end Low
variable (z δ c v v') in
/-- The same with the logs, while z is hidden. -/
structure Level : Prop extends Low z δ c v v' where
  log : List.Forall₂ (Close z) v.log v'.log
  shut : ∀ h, Names z h → v.Hidden h
  left : (ends z).1 ∉ v.fallen
  right : (ends z).2 ∉ v.fallen
  named : ∀ a u, z ∈ c a u → (∃ j, u = .held j ∧ v.Stray a j) ∨ ∃ h, v.label a u = some h ∧ Names z h
theorem findSome_close {β : Type} {l l' : List (Event L kem.CT)} (r : List.Forall₂ (Close z) l l') {f : Event L kem.CT → Option β}
    (a : ∀ h k x, Names z h → f (.used h k x true) = none) (b : ∀ y, f (.recorded y) = none) : l'.findSome? f = l.findSome? f := by
  induction r with
  | nil => rfl
  | cons r _ ih =>
    rw [List.findSome?_cons, List.findSome?_cons, ih]
    rcases r with rfl | ⟨_, _, _, _, rfl, rfl, n⟩ | ⟨_, _, rfl, rfl⟩
    · rfl
    · rw [a _ _ _ n, a _ _ _ n]
    · rw [b, b]
theorem spot_coin {I r a} (e : (spot I k x r).1 = (.own (.inr a) : Spot L kem.CT)) : r = some (.hk a) := by
  rcases r with _ | h'
  · cases e
  rcases place_cases I h' x with z | ⟨_, _, _, z⟩ | ⟨_, _, _, _, _, z⟩ | ⟨_, _, _, _, z⟩ | ⟨_, _, _, rfl, _, z⟩ <;>
    replace e := z.symm.trans e
  · cases e
  · exact absurd e (signed_ne.1 _)
  all_goals cases e
  rfl
namespace Level
variable (r : Level z δ c v v') (named : ∃ h, Names z h) (a : Agree z δ g g')
include r
theorem label : v'.label s u = v.label s u := by
  cases u <;> simp only [Vault.label, r.origin, r.dest, r.link]
  exact findSome_close r.log (fun _ _ _ _ => rfl) fun _ => rfl
theorem shown : v'.shown k x = v.shown k x := by
  simp only [Vault.shown, r.hidden]
  exact findSome_close r.log (fun h _ _ n => if_neg fun o => o.2.2 (r.shut h n)) fun _ => rfl
theorem shut' (ref) : v'.shut s ref = v.shut s ref := by simp only [Vault.shut, r.label, r.hidden]
theorem part (h') : part v' s u x h' = part v s u x h' := by simp only [Rare.part, r.label, r.hidden, r.inner]
/-- The value z does not enter a key that is known. -/
theorem known (n : ∀ j, u = .held j → ¬ v.Stray s j) (o : ∀ h ∈ v.label s u, ¬ v.Hidden h) : shift z δ (c s u) = 0 :=
  if_neg fun m => (r.named s u m).elim (fun ⟨j, e, p⟩ => n j e p) fun ⟨h, e, p⟩ => o h e (r.shut h p)
theorem sealed (o : ∀ h ∈ v.label s u, Sealed h) (n : ∀ j, u ≠ .held j) : z ∉ c s u :=
  fun m => (r.named s u m).elim (fun ⟨j, e, _⟩ => n j e) fun ⟨h, e, p⟩ => p.open (o h e)
include named a
theorem ask : worth g' v' k x (v.shown k x) = worth g v k x (v.shown k x) := by
  rw [worth, worth, r.inner]
  refine congrArg _ (a.off _ fun e => ?_)
  obtain ⟨h, n⟩ := named
  have l := r.left; have l' := r.right
  subst e
  generalize e : (spot v.Inner k x (v.shown k x)).1 = p at n l l'
  unfold Names at n
  split at n <;> first | exact n | skip
  all_goals rename_i q; cases q
  · exact (shown_spec (spot_coin e)).1 ⟨l, l⟩
  all_goals exact (shown_spec (spot_cell e).1).1 ⟨l, l'⟩
/-- A read gives the same value in both runs, unless it reads z. -/
theorem peek (o : k' = k ∨ ∃ h ∈ v.label s u, v.Hidden h) (n : ∀ h ∈ v.label s u, v.Hidden h → .inr (place v.Inner h x).1 ≠ z) :
    peek g' v' s u k' x = peek g v s u k x := by
  by_cases i : ∃ h ∈ v.label s u, v.Hidden h
  · obtain ⟨h, i, j⟩ := i
    rw [Rare.peek, Rare.peek, aim_shut i j, aim_shut (r.label.trans i) (r.hidden ▸ j), worth, worth, r.inner]
    exact congrArg _ (a.off _ (n h i j))
  · obtain rfl := o.resolve_right i
    have p : ∀ h ∈ v.label s u, ¬ v.Hidden h := fun h j j' => i ⟨h, j, j'⟩
    rw [Rare.peek, Rare.peek, aim_open p, aim_open (by rwa [r.label, r.hidden]), r.shown, r.ask named a]
omit named in
/-- A read of a key under a hidden name moves by δ if it reads z. -/
theorem moved (i : v.label s u = some h) (j : v.Hidden h) {x : PrfIn kem.CT} (f : x.Ans → Key) (h')
    (e : ∀ g : Table L kem, f ((place v.Inner h x).2 (g (place v.Inner h x).1)) = keyed g (.inr (place v.Inner h x).1))
    (n : .inr (place v.Inner h x).1 = z → ∃ h ∈ h', Names z h) :
    f (Rare.peek g' v' s u k' x) = xor (f (Rare.peek g v s u k x)) (shift z δ (Rare.part v s u x h')) := by
  rw [Rare.peek, Rare.peek, aim_shut i j, aim_shut (r.label.trans i) (r.hidden ▸ j), worth, worth, r.inner]
  simp only [shift, Rare.part, i, j, Option.filter, decide_true, if_true, Option.map_some, Option.toList_some, List.mem_filter,
    List.mem_singleton, decide_eq_true_eq]
  by_cases o : .inr (place v.Inner h x).1 = z
  · rw [if_pos ⟨o.symm, n o⟩]; exact (e g').trans (by rw [o, a.hit _ o, ← o, ← e g]; rfl)
  · rw [if_neg fun p => o p.1.symm, xor_zero]; exact congrArg _ (congrArg _ (a.off _ o))
theorem unmoved (o : ∀ h ∈ v.label s u, ¬ v.Hidden h) (f : x.Ans → Key) (h') :
    f (Rare.peek g' v' s u k x) = xor (f (Rare.peek g v s u k x)) (shift z δ (Rare.part v s u x h')) := by
  have : Rare.part v s u x h' = [] := by
    unfold Rare.part; cases e : v.label s u; · rfl
    simp [Option.filter, o _ e]
  rw [this, r.peek named a (.inl rfl) fun h i j => absurd j (o h i), shift, if_neg List.not_mem_nil, xor_zero]
omit named a in
/-- The notes of one read. -/
theorem marks (e : k' = xor k (shift z δ (c s u))) (n : ∀ j, u = .held j → ¬ v.Stray s j) (T : Mark L kem.CT → List (Aim L kem))
    (t : ∀ h k, z ∈ T (.event (.used h k x true)) ↔ z ∈ c s u) (t' : ∀ h k k', T (.event (.used h k x true)) = T (.event (.used h k' x true))) :
    List.Forall₂ (Kin z δ) ((marks v s u k x).map fun e => (.event e, T (.event e))) ((marks v' s u k' x).map fun e => (.event e, T (.event e))) := by
  by_cases i : ∃ h ∈ v.label s u, v.Hidden h
  · obtain ⟨h, i, j⟩ := i
    simp only [Rare.marks, r.label, r.hidden, show v.label s u = some h from i, j, if_true]
    split
    · exact .nil
    refine .cons ?_ .nil
    dsimp only
    rw [t' h k' k, e, shift, ← if_congr (t h k) rfl rfl]
    refine .claim _ _ _ _ fun m => (r.named s u ((t h k).1 m)).elim (fun ⟨j, e, p⟩ => absurd p (n j e)) fun ⟨h', e, p⟩ => ?_
    cases e.symm.trans i; exact p
  · have p : ∀ h ∈ v.label s u, ¬ v.Hidden h := fun h j j' => i ⟨h, j, j'⟩
    rw [r.known n p, xor_zero] at e; subst e
    simp only [Rare.marks, r.label, r.hidden]
    cases q : v.label s u
    · exact .cons (.same _ _ nofun) .nil
    · simp only [p _ q, if_false]; exact .cons (.same _ _ nofun) (.cons (.same _ _ nofun) .nil)
end Level
end Graupel.Reshare.Moves.Rare

import Mathlib
/-! Lemma 4, and the decryption of a chain in Section E. -/
namespace RegisteredEscrow
variable {n : ℕ} {I E K D : Type}

/-- non-node inputs of the wide hash W (domain separated) -/
inductive Lf (I E K : Type) | idx (i : I) (s : K) | key (e : E) (s : K) | empty
/-- all inputs of W; nodes have arity n -/
inductive WIn (n : ℕ) (I E K D : Type) | lf (y : Lf I E K) | node (c : Fin n → D)
/-- W-trees of any shape: hole a = a digest appended by consensus, lf y = the value W y -/
inductive Tree (n : ℕ) (I E K D : Type)
  | hole (a : D) | lf (y : Lf I E K) | node (c : Fin n → Tree n I E K D)

variable (W : WIn n I E K D → D)
def Tree.root : Tree n I E K D → D
  | .hole a => a
  | .lf y => W (.lf y)
  | .node c => W (.node fun j => (c j).root)
/-- the W-inputs evaluated when the tree is built -/
def Tree.calls : Tree n I E K D → WIn n I E K D → Prop
  | .hole _, _ => False
  | .lf y, x => x = .lf y
  | .node c, x => x = .node (fun j => (c j).root W) ∨ ∃ j, (c j).calls x
def Tree.hasHole : Tree n I E K D → D → Prop
  | .hole a, b => b = a
  | .lf _, _ => False
  | .node c, b => ∃ j, (c j).hasHole b
def Tree.hasLf : Tree n I E K D → Lf I E K → Prop
  | .hole _, _ => False
  | .lf y, z => z = y
  | .node c, z => ∃ j, (c j).hasLf z

/-- a path, top down, of ANY length: (position, all children) per level -/
abbrev Path (n : ℕ) (D : Type) := List (Fin n × (Fin n → D))
def Valid (y : Lf I E K) : Path n D → D → Prop
  | [], r => W (.lf y) = r
  | (j, c) :: p, r => W (.node c) = r ∧ Valid y p (c j)
/-- the W-inputs evaluated when a path is checked -/
def pcalls (y : Lf I E K) (p : Path n D) (x : WIn n I E K D) : Prop :=
  x = .lf y ∨ ∃ q ∈ p, x = .node q.2
/-- an explicit collision between two named sets of inputs -/
def Coll (A B : WIn n I E K D → Prop) : Prop := ∃ x x', A x ∧ B x' ∧ x ≠ x' ∧ W x = W x'

theorem Coll.mono {A B A' B' : WIn n I E K D → Prop} (h : Coll W A B)
    (hA : ∀ x, A x → A' x) (hB : ∀ x, B x → B' x) : Coll W A' B' := by
  obtain ⟨x, x', a, b, c⟩ := h; exact ⟨x, x', hA _ a, hB _ b, c⟩

theorem path_cases (y : Lf I E K) (t : Tree n I E K D) : ∀ p : Path n D, Valid W y p (t.root W) →
    Coll W (pcalls y p) (t.calls W) ∨ t.hasLf y ∨
      ∃ a p', t.hasHole a ∧ Valid W y p' a ∧ ∀ q ∈ p', q ∈ p := by
  induction t with
  | hole a => intro p h; exact Or.inr (Or.inr ⟨a, p, rfl, h, fun _ h => h⟩)
  | lf z =>
    intro p h
    cases p with
    | nil =>
      by_cases e : y = z
      · exact Or.inr (Or.inl e)
      · exact Or.inl ⟨.lf y, .lf z, Or.inl rfl, rfl, fun h => e (by injection h), h⟩
    | cons q p =>
      exact Or.inl ⟨.node q.2, .lf z, Or.inr ⟨q, by simp, rfl⟩, rfl, fun h => by injection h, h.1⟩
  | node c ih =>
    intro p h
    cases p with
    | nil => exact Or.inl ⟨.lf y, _, Or.inl rfl, Or.inl rfl, fun h => by injection h, h⟩
    | cons q p =>
      obtain ⟨j, d⟩ := q
      by_cases e : d = fun j => (c j).root W
      · subst e
        rcases ih j p h.2 with h1 | h1 | ⟨a, p', h1, h2, h3⟩
        · refine Or.inl (h1.mono W ?_ fun x hx => Or.inr ⟨j, hx⟩)
          rintro x (hx | ⟨q, hq, hx⟩)
          · exact Or.inl hx
          · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hx⟩
        · exact Or.inr (Or.inl ⟨j, h1⟩)
        · exact Or.inr (Or.inr ⟨a, p', ⟨j, h1⟩, h2, fun q hq => List.mem_cons_of_mem _ (h3 q hq)⟩)
      · exact Or.inl ⟨.node d, _, Or.inr ⟨(j, d), by simp, rfl⟩, Or.inl rfl,
          fun h => e (by injection h), h.1⟩

theorem path_lf (y : Lf I E K) (t : Tree n I E K D) (h : t.hasLf y) : ∃ p, Valid W y p (t.root W) := by
  induction t with
  | hole a => exact h.elim
  | lf z => exact ⟨[], by rw [show y = z from h]; rfl⟩
  | node c ih => obtain ⟨j, h⟩ := h; obtain ⟨p, hp⟩ := ih j h; exact ⟨(j, _) :: p, rfl, hp⟩

theorem path_hole (y : Lf I E K) (t : Tree n I E K D) {a p'} (h : t.hasHole a) (v : Valid W y p' a) :
    ∃ p, Valid W y p (t.root W) := by
  induction t with
  | hole b => exact ⟨p', by rw [show a = b from h] at v; exact v⟩
  | lf z => exact h.elim
  | node c ih => obtain ⟨j, h⟩ := h; obtain ⟨p, hp⟩ := ih j h; exact ⟨(j, _) :: p, rfl, hp⟩

/-- The hash W, the key s_e = chain s e of an era key s, and the tree era s whose root is its entry. -/
structure Prim (n : ℕ) (I E K D : Type) where
  W : WIn n I E K D → D
  chain : K → E → K
  era : K → Tree n I E K D
  era_nohole : ∀ s a, ¬ (era s).hasHole a
  era_lf : ∀ s e s', (era s).hasLf (.key e s') → s' = chain s e

variable (P : Prim n I E K D)

/-- Ok for an activation. An index i includes the salt, and dec i s' is v_i + pad'(s'). -/
def ActOk (a : D) (S : Set I) (ai : I → D) (dec : I → K → K) (z : I → K) : Prop :=
  ∀ i ∈ S, P.W (.lf (.idx i (z i))) = ai i ∧ (P.era (dec i (z i))).root P.W = a

/-- Lemma 4 for an activation: (i, s') is the refutation. -/
theorem act_refuted {a S ai dec z i s'} (hz : ActOk P a S ai dec z) (hi : i ∈ S)
    (h1 : P.W (.lf (.idx i s')) = ai i) (h2 : (P.era (dec i s')).root P.W ≠ a) :
    z i ≠ s' ∧ P.W (.lf (.idx i (z i))) = P.W (.lf (.idx i s')) :=
  ⟨fun e => h2 (e ▸ (hz i hi).2), (hz i hi).1.trans h1.symm⟩

/-- Lemma 4 for the other parts: the tree t and the listed keys are the refutation, and Ok includes a path.
The collision is between the calls of the path and those that rebuild the root from the listed keys. -/
theorem path_from_key (t : Tree n I E K D) (Keys : K → Prop) (e : E) (Ok : K → Prop) (path : K → Path n D)
    (hlf : ∀ y, t.hasLf y → y = .empty) (hh : ∀ a, t.hasHole a → ∃ s, Keys s ∧ (P.era s).root P.W = a)
    (hA : ∀ z, Ok z → Valid P.W (.key e z) (path z) (t.root P.W))
    (ng : ¬ ∃ s, Keys s ∧ Ok (P.chain s e)) (z : K) (hz : Ok z) :
    Coll P.W (pcalls (.key e z) (path z)) fun x => t.calls P.W x ∨ ∃ s, Keys s ∧ (P.era s).calls P.W x := by
  rcases path_cases P.W _ _ _ (hA z hz) with h | h | ⟨a, p', h1, h2, h3⟩
  · exact h.mono _ (fun _ h => h) fun x hx => Or.inl hx
  · cases hlf _ h
  · obtain ⟨s, hs, rfl⟩ := hh a h1
    rcases path_cases P.W _ _ p' h2 with h | h | ⟨b, _, h, _⟩
    · refine h.mono _ ?_ fun x hx => Or.inr ⟨s, hs, hx⟩
      rintro x (hx | ⟨q, hq, hx⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨q, h3 q hq, hx⟩
    · exact absurd ⟨s, hs, P.era_lf _ _ _ h ▸ hz⟩ ng
    · exact absurd h (P.era_nohole _ _)

/-- The public data (x, v) of a part. For an ordinary part or a renewal, Ok z is Ok(x, v, z) and path z is the path
that z decrypts. A renewal has next = some (a, f), with its new entry a and the era key f z that z decrypts. -/
inductive Part (n : ℕ) (I E K D : Type)
  | act (a : D) (S : Set I) (ai : I → D) (dec : I → K → K)
  | ord (e : E) (rt : D) (Ok : K → Prop) (path : K → Path n D) (next : Option (D × (K → K)))
def Part.entry : Part n I E K D → Option D
  | .act a .. => some a
  | .ord _ _ _ _ next => next.map (·.1)
def Part.Ok : Part n I E K D → (I → K) ⊕ K → Prop
  | .act a S ai dec, .inl z => ActOk P a S ai dec z
  | .ord _ _ Ok _ _, .inr z => Ok z
  | _, _ => False
/-- the inputs of W that the string z gives -/
def Part.calls : Part n I E K D → (I → K) ⊕ K → WIn n I E K D → Prop
  | .act _ S _ _, .inl z, x => ∃ i ∈ S, x = .lf (.idx i (z i))
  | .ord e _ _ path _, .inr z, x => pcalls (.key e z) (path z) x
  | _, _, _ => False

/-- A chain: its parts in order, the registry tree behind each root, and the secrets in the query log. -/
structure Hist where
  part : ℕ → Part n I E K D
  tree : ℕ → Tree n I E K D
  seen : I → K → Prop
  hole_ok : ∀ m a, (tree m).hasHole a → ∃ l < m, (part l).entry = some a
  lf_ok : ∀ m y, (tree m).hasLf y → y = .empty
  ord_ok : ∀ m e rt Ok path next, part m = .ord e rt Ok path next → (tree m).root P.W = rt ∧
    ∀ z, Ok z → Valid P.W (.key e z) (path z) rt ∧ ∀ a f, next = some (a, f) → (P.era (f z)).root P.W = a

variable {P} (H : Hist P) (st : ℕ → Option K)
/-- s is stored for an entry under the root of part m -/
def Under (m : ℕ) (s : K) : Prop :=
  ∃ l < m, ∃ b, st l = some s ∧ (H.part l).entry = some b ∧ (H.tree m).hasHole b
/-- the test of part m reads the era key s -/
def Reads (m : ℕ) (s : K) : Prop :=
  match H.part m with
  | .act a S ai dec => ∃ i ∈ S, ∃ s', H.seen i s' ∧ P.W (.lf (.idx i s')) = ai i ∧
      (P.era (dec i s')).root P.W = a ∧ s = dec i s'
  | .ord e _ Ok _ next => ∃ a f s0, next = some (a, f) ∧ Under H st m s0 ∧ Ok (P.chain s0 e) ∧ s = f (P.chain s0 e)
def Good (m : ℕ) : Prop :=
  match H.part m with
  | .act .. => ∃ s, Reads H st m s
  | .ord e _ Ok _ _ => ∃ s, Under H st m s ∧ Ok (P.chain s e)
/-- the main line stores one key for each part from which it reads one, and no other -/
def Stores : Prop := ∀ m, (∀ s, st m = some s → Reads H st m s) ∧ ((∃ s, Reads H st m s) → ∃ s, st m = some s)
/-- the registration of part m has a good index -/
def RegOK (m : ℕ) : Prop :=
  ∀ a S ai dec, H.part m = .act a S ai dec → ∃ i ∈ S, ∃ s', H.seen i s' ∧ P.W (.lf (.idx i s')) = ai i
/-- the inputs of W that the main line holds: logged secrets, the registry tree, and the trees of at most m stored keys -/
def held (m : ℕ) (x : WIn n I E K D) : Prop :=
  (∃ i s, H.seen i s ∧ x = .lf (.idx i s)) ∨ (H.tree m).calls P.W x ∨
    ∃ l < m, ∃ s, st l = some s ∧ (P.era s).calls P.W x

/-- A payment or renewal is Good exactly if a key stored for an earlier entry under its root satisfies Ok. -/
theorem good_ord {m e rt Ok path next} (h : H.part m = .ord e rt Ok path next) : Good H st m ↔
    ∃ l < m, ∃ s b, st l = some s ∧ (H.part l).entry = some b ∧ (H.tree m).hasHole b ∧ Ok (P.chain s e) := by
  unfold Good; rw [h]
  exact ⟨fun ⟨s, ⟨l, a, b, c, d, e⟩, f⟩ => ⟨l, a, s, b, c, d, e, f⟩, fun ⟨l, a, s, b, c, d, e, f⟩ => ⟨s, ⟨l, a, b, c, d, e⟩, f⟩⟩

theorem reads_congr {st st' : ℕ → Option K} {m} (h : ∀ l < m, st l = st' l) (s) (r : Reads H st m s) :
    Reads H st' m s := by
  unfold Reads at r ⊢
  cases e : H.part m with
  | act => rw [e] at r; exact r
  | ord =>
    rw [e] at r
    obtain ⟨a, f, s0, h1, ⟨l, hl, b, h2, h3⟩, h4⟩ := r
    exact ⟨a, f, s0, h1, ⟨l, hl, b, h l hl ▸ h2, h3⟩, h4⟩

open Classical in
theorem exists_store : ∃ st, Stores H st := by
  let F : ∀ m, (∀ l, l < m → Option K) → Option K := fun m ih =>
    if h : ∃ s, Reads H (fun l => if hl : l < m then ih l hl else none) m s then some h.choose else none
  let st := Nat.lt_wfRel.wf.fix F
  have e : ∀ m, st m = F m fun l _ => st l := fun m => Nat.lt_wfRel.wf.fix_eq F m
  have c : ∀ m, ∀ l < m, (fun l => if l < m then st l else none) l = st l := fun m l hl => if_pos hl
  refine ⟨st, fun m => ⟨fun s hs => ?_, fun ⟨s, hs⟩ => ?_⟩⟩
  · rw [e] at hs; simp only [F] at hs
    split_ifs at hs with h
    exact reads_congr H (c m) _ (Option.some.inj hs ▸ h.choose_spec)
  · rw [e]; simp only [F]
    exact ⟨_, dif_pos ⟨s, reads_congr H (fun l hl => (c m l hl).symm) _ hs⟩⟩

theorem good_entry (hs : Stores H st) {l b} (h : Good H st l) (hb : (H.part l).entry = some b) :
    ∃ s, st l = some s ∧ (P.era s).root P.W = b := by
  have h1 : ∃ s, Reads H st l s := by
    unfold Good at h; unfold Reads at h ⊢
    cases e : H.part l with
    | act => rw [e] at h; exact h
    | ord ep rt Ok path next =>
      rw [e] at h hb
      obtain ⟨⟨a, f⟩, h2, -⟩ := Option.map_eq_some_iff.1 hb
      obtain ⟨s, h3, h4⟩ := h
      exact ⟨_, a, f, s, h2, h3, h4, rfl⟩
  obtain ⟨s, h2⟩ := (hs l).2 h1
  refine ⟨s, h2, ?_⟩
  have r := (hs l).1 s h2
  unfold Reads at r
  cases e : H.part l with
  | act =>
    rw [e] at r hb
    obtain ⟨i, _, s', _, _, h3, rfl⟩ := r
    exact h3.trans (Option.some.inj hb)
  | ord ep rt Ok path next =>
    rw [e] at r hb
    obtain ⟨a, f, s0, rfl, _, h3, rfl⟩ := r
    exact (((H.ord_ok l _ _ _ _ _ e).2 _ h3).2 a f rfl).trans (Option.some.inj hb)

/-- At the named part, the first that is not Good, every string z with Ok gives a collision of W
between the inputs that z gives and those that the main line holds. -/
theorem named_collision (hs : Stores H st) {m : ℕ} (hreg : RegOK H m) (hp : ∀ l < m, Good H st l)
    (hn : ¬ Good H st m) (z) (hz : (H.part m).Ok P z) : Coll P.W ((H.part m).calls z) (held H st m) := by
  unfold Good Reads at hn
  cases e : H.part m with
  | act a S ai dec =>
    rw [e] at hn hz
    obtain z | z := z
    swap; exact hz.elim
    obtain ⟨i, hi, s', h0, h1⟩ := hreg _ _ _ _ e
    obtain ⟨c1, c2⟩ := act_refuted P hz hi h1 fun h => hn ⟨_, i, hi, s', h0, h1, h, rfl⟩
    exact ⟨_, _, ⟨i, hi, rfl⟩, Or.inl ⟨i, s', h0, rfl⟩, fun h => c1 (by injection h with h; injection h), c2⟩
  | ord ep rt Ok path next =>
    rw [e] at hn hz
    obtain z | z := z
    · exact hz.elim
    obtain ⟨r, o⟩ := H.ord_ok m _ _ _ _ _ e
    refine (path_from_key P (H.tree m) (Under H st m) ep Ok path (H.lf_ok m) (fun a ha => ?_)
      (fun z hz => r ▸ (o z hz).1) hn z hz).mono _ (fun _ h => h) ?_
    · obtain ⟨l, hl, he⟩ := H.hole_ok m a ha
      obtain ⟨s, h1, h2⟩ := good_entry H st hs (hp l hl) he
      exact ⟨s, ⟨l, hl, a, h1, he, ha⟩, h2⟩
    · rintro x (h | ⟨s, ⟨l, hl, _, h1, _⟩, h⟩)
      exacts [Or.inr (Or.inl h), Or.inr (Or.inr ⟨l, hl, s, h1, h⟩)]

theorem Tree.calls_finite (t : Tree n I E K D) : {x | t.calls W x}.Finite := by
  induction t with
  | hole => exact Set.finite_empty
  | lf y => exact Set.finite_singleton _
  | node c ih => exact ((Set.finite_iUnion ih).insert _).subset fun x h => h.imp id Set.mem_iUnion.2

/-- Both sets of inputs are finite, if the log and the set of unopened indices are. -/
theorem inputs_finite (hl : {p : I × K | H.seen p.1 p.2}.Finite) (m : ℕ) (z)
    (hS : ∀ a S ai dec, H.part m = .act a S ai dec → S.Finite) :
    {x | (H.part m).calls z x}.Finite ∧ {x | held H st m x}.Finite := by
  constructor
  · cases e : H.part m with
    | act a S ai dec =>
      obtain z | z := z
      · exact ((hS _ _ _ _ e).image fun i => .lf (.idx i (z i))).subset fun x ⟨i, h, q⟩ => ⟨i, h, q.symm⟩
      · exact Set.finite_empty
    | ord ep rt Ok path next =>
      obtain z | z := z
      · exact Set.finite_empty
      · exact (((path z).finite_toSet.image fun q => .node q.2).insert _).subset
          fun x h => h.imp id fun ⟨q, h, e⟩ => ⟨q, h, e.symm⟩
  · refine ((hl.image fun p => .lf (.idx p.1 p.2)).union (((H.tree m).calls_finite P.W).union
      ((Set.finite_lt_nat m).biUnion (t := fun l => {x | ∃ s, st l = some s ∧ (P.era s).calls P.W x})
        fun l _ => ?_))).subset ?_
    · cases st l with
      | none => simp
      | some s => simpa using (P.era s).calls_finite P.W
    · rintro x (⟨i, s, h, q⟩ | h | ⟨l, h, q⟩)
      exacts [Or.inl ⟨(i, s), h, q.symm⟩, Or.inr (Or.inl h), Or.inr (Or.inr (Set.mem_biUnion h q))]

/-- Under a hash with no collisions, a chain whose registrations all have a logged good index and whose parts all have an Ok string is decrypted whole. -/
theorem good_of_injective (hs : Stores H st) (hW : Function.Injective P.W) (hreg : ∀ m, RegOK H m)
    (hz : ∀ m, ∃ z, (H.part m).Ok P z) (m : ℕ) : Good H st m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_contra hn
    obtain ⟨z, h⟩ := hz m
    obtain ⟨x, x', _, _, h1, h2⟩ := named_collision H st hs (hreg m) ih hn z h
    exact h1 (hW h2)

/-- Keys come from the query log alone: if it holds no secret, nothing is stored and no part is Good. -/
theorem no_log (hs : Stores H st) (h : ∀ i s, ¬ H.seen i s) (m : ℕ) : st m = none ∧ ¬ Good H st m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have u : ∀ s, ¬ Under H st m s := fun s ⟨l, hl, _, h1, _⟩ => by rw [(ih l hl).1] at h1; cases h1
    have r : ∀ s, ¬ Reads H st m s := fun s r => by
      unfold Reads at r
      cases e : H.part m with
      | act => rw [e] at r; obtain ⟨i, _, s', h1, _⟩ := r; exact h i s' h1
      | ord => rw [e] at r; obtain ⟨_, _, s0, _, h1, _⟩ := r; exact u _ h1
    refine ⟨Option.eq_none_iff_forall_ne_some.2 fun s e => r s ((hs m).1 s e), fun g => ?_⟩
    unfold Good at g
    cases e : H.part m with
    | act => rw [e] at g; exact g.elim r
    | ord => rw [e] at g; obtain ⟨s, h1, _⟩ := g; exact u s h1

/-- the entry of Section C: the complete n-ary tree of depth d over the hashes W(e, s_e) of the keys that an era key expands to -/
def eraT (expand : K → ℕ → K) (s : K) : ℕ → ℕ → Tree n I ℕ K D
  | 0, e => .lf (.key e (expand s e))
  | d+1, e => .node fun j => eraT expand s d (e * n + j)
def epochTree (W : WIn n I ℕ K D → D) (expand : K → ℕ → K) (d : ℕ) : Prim n I ℕ K D where
  W := W
  chain := expand
  era := fun s => eraT expand s d 0
  era_nohole := fun s a => by
    generalize 0 = e
    induction d generalizing e with
    | zero => exact fun h => h
    | succ d ih => rintro ⟨j, h⟩; exact ih _ h
  era_lf := fun s e s' => by
    generalize 0 = f
    induction d generalizing f with
    | zero => intro h; injection h with h1 h2; rw [h1, h2]
    | succ d ih => rintro ⟨j, h⟩; exact ih _ h

end RegisteredEscrow

/-! A chain with the trees of Section C and a hash that never collides: an activation, a renewal, then payments. -/
namespace RegisteredEscrow.Example
inductive Tm | lf (y : Lf Unit ℕ ℕ) | node (a b : Tm)
def W : WIn 2 Unit ℕ ℕ Tm → Tm
  | .lf y => .lf y
  | .node c => .node (c 0) (c 1)
theorem W_inj : Function.Injective W := by
  rintro (y | c) (y' | c') h <;> simp only [W, Tm.lf.injEq, Tm.node.injEq, reduceCtorEq] at h
  · rw [h]
  · congr 1; funext j; fin_cases j; exacts [h.1, h.2]
def P : Prim 2 Unit ℕ ℕ Tm := epochTree W (· + ·) 7
/-- the registry of depth d with the one entry a, or with none -/
def reg : ℕ → Option Tm → Tree 2 Unit ℕ ℕ Tm
  | 0, a => a.elim (.lf .empty) .hole
  | d+1, a => .node fun j => reg d (if j = 0 then a else none)
theorem reg_hole (d a b) : (reg d a).hasHole b ↔ a = some b := by
  induction d generalizing a with
  | zero => cases a <;> simp [reg, Tree.hasHole, eq_comm]
  | succ d ih => simp [reg, Tree.hasHole, ih]
theorem reg_lf (d a y) (h : (reg d a).hasLf y) : y = .empty := by
  induction d generalizing a with
  | zero => cases a; exacts [h, h.elim]
  | succ d ih => obtain ⟨j, h⟩ := h; exact ih _ h
def entry (s : ℕ) : Tm := (P.era s).root W
def root (s : ℕ) : Tm := (reg 33 (some (entry s))).root W
theorem path (s e) (h : (P.era s).hasLf (.key e (s + e))) : ∃ p, Valid W (.key e (s + e)) p (root s) :=
  let ⟨_, v⟩ := path_lf W _ _ h
  path_hole W _ _ ((reg_hole 33 _ _).2 rfl) v
theorem p1 : ∃ p, Valid W (.key 127 (6 + 127)) p (root 6) := path 6 127 ⟨1, 1, 1, 1, 1, 1, 1, rfl⟩
theorem p2 : ∃ p, Valid W (.key 3 (9 + 3)) p (root 9) := path 9 3 ⟨0, 0, 0, 0, 0, 1, 1, rfl⟩
/-- The logged secret 1 decrypts the era key 6, whose spare key decrypts the era key 9. -/
noncomputable def chain : Hist P where
  part
    | 0 => .act (entry 6) Set.univ (fun _ => W (.lf (.idx () 1))) fun _ s => s + 5
    | 1 => .ord 127 (root 6) (fun z => Valid W (.key 127 z) p1.choose (root 6) ∧ entry (z - 124) = entry 9)
        (fun _ => p1.choose) (some (entry 9, (· - 124)))
    | _ => .ord 3 (root 9) (fun z => Valid W (.key 3 z) p2.choose (root 9)) (fun _ => p2.choose) none
  tree
    | 0 => reg 33 none
    | 1 => reg 33 (some (entry 6))
    | _ => reg 33 (some (entry 9))
  seen _ s := s = 1
  hole_ok
    | 0, a, h => by simp [reg_hole] at h
    | 1, a, h => ⟨0, by omega, (reg_hole _ _ _).1 h⟩
    | m+2, a, h => ⟨1, by omega, (reg_hole _ _ _).1 h⟩
  lf_ok
    | 0, y, h | 1, y, h | _+2, y, h => reg_lf _ _ y h
  ord_ok
    | 0, _, _, _, _, _, h => by cases h
    | 1, _, _, _, _, _, h => by cases h; exact ⟨rfl, fun z hz => ⟨hz.1, fun a f e => by cases e; exact hz.2⟩⟩
    | _+2, _, _, _, _, _, h => by cases h; exact ⟨rfl, fun z hz => ⟨hz, fun a f e => by cases e⟩⟩
theorem all_good : ∃ st, Stores chain st ∧ ∀ m, Good chain st m :=
  let ⟨st, hs⟩ := exists_store chain
  ⟨st, hs, good_of_injective chain st hs W_inj
    (fun | 0, _, _, _, _, h => by cases h; exact ⟨(), trivial, 1, rfl, rfl⟩
         | 1, _, _, _, _, h | _+2, _, _, _, _, h => by cases h)
    fun | 0 => ⟨.inl fun _ => 1, fun _ _ => ⟨rfl, rfl⟩⟩
        | 1 => ⟨.inr (6 + 127), p1.choose_spec, rfl⟩
        | _+2 => ⟨.inr (9 + 3), p2.choose_spec⟩⟩
end RegisteredEscrow.Example
#print axioms RegisteredEscrow.act_refuted
#print axioms RegisteredEscrow.path_from_key
#print axioms RegisteredEscrow.named_collision
#print axioms RegisteredEscrow.inputs_finite
#print axioms RegisteredEscrow.no_log
#print axioms RegisteredEscrow.Example.all_good

import MoulinHelped.Sealed.OnBytes.Keys.Proof.Nodes
/-! # With no collision among the strings that honest calls read, a hash fixes the task up to its key, the number of replies and the names of keys -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Keys.Guard
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Shared.Games Moulin.Proof
variable {G : Setup} {W : Wire G} {l l' : Seen G} {t t' : Task G} {v : Dig}

theorem raw_eq (h : RawApart l) {x y : Hashed G} (a : (Sum.inl x, v) ∈ l) (b : (Sum.inl y, v) ∈ l) : x.raw = y.raw := Sum.inl.inj (h _ a _ b rfl)
/-- The task without its key. -/
def bare : Task G → (Finset (Party G) × Size) ⊕ Task G | .batch S _ K => .inl (S, K) | t => .inr t
theorem bare_eq (e : bare t = bare t') : (isBatch t = isBatch t' ∧ t.parties = t'.parties ∧ ∀ d, tagging t d = tagging t' d) ∧ (¬ isBatch t → t = t') := by
  rcases t with _ | ⟨_, _, ⟨_, _ | _, _⟩⟩ | _ <;> cases t' <;> cases e <;>
    first | exact ⟨⟨rfl, rfl, fun _ => rfl⟩, fun _ => rfl⟩ | exact ⟨⟨rfl, rfl, fun _ => rfl⟩, fun u => (u rfl).elim⟩
variable (W) in
/-- The parts name the task up to its key. -/
def Titled (t : Task G) (parts : List Bytes) : Prop := ∃ x ∈ W.shape parts, bare x.1 = bare t
theorem Titled.eq {p} (h : Titled W t p) (h' : Titled W t' p) : bare t = bare t' := by
  obtain ⟨x, a, b⟩ := h; obtain ⟨x', a', b'⟩ := h'
  cases a.symm.trans a'; exact b.symm.trans b'
variable (W) in
/-- What a start reads from the shares under their names. -/
def heldIn (N : List (Bytes × Record G)) (t : Task G) (parts : List Bytes) : Option (Vals × Ring G) := Desk.holds W { named := N } t parts
variable {N : List (Bytes × Record G)} {p : List Bytes} {y y' : Vals × Ring G}
theorem held_cases (h : heldIn W N t p = some y) : (∃ ρ n, W.shape p = some (.keygen ρ, n) ∧ t = .keygen ρ ∧ y = (0, fun _ => none)) ∨
    ∃ S k K n z, W.shape p = some (.batch S k K, n) ∧ t = .batch S z.1 K ∧ N.lookup n = some z ∧ y = z.2 := by
  unfold heldIn Desk.holds at h
  split at h
  · rename_i e
    split_ifs at h with c
    cases h; subst c; exact .inl ⟨_, _, e, rfl, rfl⟩
  · rename_i e
    obtain ⟨z, a, b⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at b with c
    obtain ⟨rfl, rfl, rfl⟩ := c
    cases b; exact .inr ⟨_, _, _, _, z, e, rfl, a, rfl⟩
  · cases h
theorem held_titled (h : heldIn W N t p = some y) : Titled W t p := by
  obtain ⟨ρ, n, e, rfl, -⟩ | ⟨S, k, K, n, z, e, rfl, -⟩ := held_cases h <;> exact ⟨_, e, rfl⟩
theorem held_eq (h : heldIn W N t p = some y) (h' : heldIn W N t' p = some y') : y = y' := by
  obtain ⟨ρ, n, e, -, rfl⟩ | ⟨S, k, K, n, z, e, -, a, rfl⟩ := held_cases h <;> obtain ⟨ρ', n', e', -, rfl⟩ | ⟨S', k', K', n', z', e', -, a', rfl⟩ := held_cases h' <;>
    cases e.symm.trans e'
  · rfl
  · cases a.symm.trans a'; rfl
theorem held_append (h : heldIn W N t p = some y) (N') : heldIn W (N ++ N') t p = some y := by
  obtain ⟨ρ, n, e, rfl, rfl⟩ | ⟨S, k, K, n, z, e, rfl, a, rfl⟩ := held_cases h <;> simp only [heldIn, Desk.holds, e, if_true]
  rw [List.lookup_append, a]; simp

variable (W) in
/-- rid is the identifier of a run on the task t, whose parts name it. -/
def Root (l : Seen G) (t : Task G) (u : Nonces G) (rid : Dig) : Prop := (.inl (.rid t u), rid) ∈ l ∧ Titled W t u.parts
variable {u u' : Nonces G} {rid rid' first first' : Dig} {row row' : List Dig} {d d' : ℕ}
theorem Root.mono (h : Root W l t u rid) (s : l ⊆ l') : Root W l' t u rid := ⟨s h.1, h.2⟩
theorem Root.eq (A : RawApart l) (h : Root W l t u rid) (h' : Root W l t' u' rid) : bare t = bare t' ∧ u.parts = u'.parts ∧ u.row = u'.row :=
  let e := Raw.rid.inj (raw_eq A h.1 h'.1); ⟨h.2.eq (e.1 ▸ h'.2), e⟩
variable (W) in
/-- v is the hash of the run after d replies from round 2 on, and row is the list of the first reply. -/
inductive Rung (l : Seen G) (t : Task G) (u : Nonces G) (rid first : Dig) (row : List Dig) : ℕ → Dig → Prop
  | first {r} {list : Listing G} : Root W l t u rid → (.inl (.view rid r list), first) ∈ l → list.row = row → Rung l t u rid first row 0 first
  | next {d th r list v} : Rung l t u rid first row d th → (.inl (.view th r list), v) ∈ l → Rung l t u rid first row (d + 1) v
theorem Rung.mono (h : Rung W l t u rid first row d v) (s : l ⊆ l') : Rung W l' t u rid first row d v := by
  induction h with
  | first a b c => exact .first (a.mono s) (s b) c
  | next _ b ih => exact .next ih (s b)
theorem Rung.root (h : Rung W l t u rid first row d v) : Rung W l t u rid first row 0 first := by
  induction h with
  | first a b c => exact .first a b c
  | next _ _ ih => exact ih
theorem Rung.named (h : Rung W l t u rid first row d v) : Root W l t u rid := by cases h.root with | first a => exact a
theorem Rung.ne_rid (A : RawApart l) (h : Rung W l t u rid first row d v) (b : Root W l t' u' v) : False := by
  cases h with
  | first _ a => cases raw_eq A a b.1
  | next _ a => cases raw_eq A a b.1
theorem Rung.unique (A : RawApart l) (h : Rung W l t u rid first row d v) (h' : Rung W l t' u' rid' first' row' d' v) :
    (bare t = bare t' ∧ u.parts = u'.parts ∧ u.row = u'.row) ∧ row = row' ∧ d = d' := by
  induction h generalizing d' with
  | first a b c =>
    cases h' with
    | first a' b' c' => obtain ⟨rfl, -, e⟩ := Raw.view.inj (raw_eq A b b'); exact ⟨a.eq A a', c.symm.trans (e.trans c'), rfl⟩
    | next c b' => obtain rfl := (Raw.view.inj (raw_eq A b b')).1; exact (c.ne_rid A a).elim
  | next c b ih =>
    cases h' with
    | first a' b' => obtain rfl := (Raw.view.inj (raw_eq A b b')).1; exact (c.ne_rid A a').elim
    | next c' b' => obtain rfl := (Raw.view.inj (raw_eq A b b')).1; obtain ⟨e, e', rfl⟩ := ih c'; exact ⟨e, e', rfl⟩
/-- A node: what its hash covers, as far as the guard reads it. -/
structure Node (G : Setup) where (t : Task G) (u : Nonces G) (rid first : Dig) (row : List Dig) (d : ℕ)
variable (W) in
def At (l : Seen G) (v : Dig) (N : Node G) : Prop := Rung W l N.t N.u N.rid N.first N.row N.d v
variable (W) in
/-- x is the identifier or a hash of a batch (false) or of a key run (true). -/
def Kind (l : Seen G) (x : Dig) (keyRun : Bool) : Prop := ∃ t u, keyRun = !isBatch t ∧ (Root W l t u x ∨ ∃ rid first row d, Rung W l t u rid first row d x)
theorem Kind.mono {x b} (h : Kind W l x b) (s : l ⊆ l') : Kind W l' x b :=
  let ⟨t, n, e, c⟩ := h; ⟨t, n, e, c.imp (·.mono s) fun ⟨r, f, p, d, c⟩ => ⟨r, f, p, d, c.mono s⟩⟩
theorem Kind.unique (A : RawApart l) {x b b'} (h : Kind W l x b) (h' : Kind W l x b') : b = b' := by
  obtain ⟨t, n, rfl, c | ⟨_, _, _, _, c⟩⟩ := h <;> obtain ⟨t', n', rfl, c' | ⟨_, _, _, _, c'⟩⟩ := h'
  · rw [(bare_eq (c.eq A c').1).1.1]
  · exact (c'.ne_rid A c).elim
  · exact (c.ne_rid A c').elim
  · rw [(bare_eq (c.unique A c').1.1).1.1]

/-- The entry of party i in a row over all parties of the run. -/
def entryOf (t : Task G) (i : Party G) (row : List Dig) : Dig := row.getD (((everyone t).sort (· ≤ ·)).idxOf i) 0
variable (W) in
/-- κ holds the names of party i at a node, where ct gives the ciphertexts of each draw. -/
def Ringed (l : Seen G) (ct : Task G → Source → Party G → Ct) (N : List (Bytes × Record G)) (i : Party G) (t : Task G) (u : Nonces G) (row : List Dig) (κ : Ring G) : Prop :=
  ∃ y, heldIn W N t u.parts = some y ∧ (isBatch t ∧ κ = y.2 ∨ ¬ isBatch t ∧ ∃ s cts own, (.inr (.inl (i, s)), entryOf t i u.row) ∈ l ∧
    (.inr (.inr ⟨only (mates i t) cts, i, t, own⟩), entryOf t i row) ∈ l ∧ W.cts t i own = some cts ∧ κ = ringAfter i t y.2 (ct t s) cts)
variable {ct : Task G → Source → Party G → Ct} {i : Party G} {κ κ' : Ring G}
theorem Ringed.mono (h : Ringed W l ct N i t u row κ) (s : l ⊆ l') (N') : Ringed W l' ct (N ++ N') i t u row κ := by
  obtain ⟨y, a, b⟩ := h
  exact ⟨y, held_append a N', b.imp_right fun ⟨c, z, k, o, x, y, w⟩ => ⟨c, z, k, o, s x, s y, w⟩⟩
/-- A node fixes the names of each party's keys. -/
theorem Ringed.unique (A : RawApart l) (e : bare t = bare t' ∧ u.parts = u'.parts ∧ u.row = u'.row) (h : Ringed W l ct N i t u row κ)
    (h' : Ringed W l ct N i t' u' row κ') : κ = κ' := by
  obtain ⟨y, a, b⟩ := h; obtain ⟨y', a', b'⟩ := h'
  rw [← e.2.1] at a'
  cases held_eq a a'
  have k := bare_eq e.1
  obtain ⟨c, rfl⟩ | ⟨c, s, x, o, p, q, r, rfl⟩ := b <;> obtain ⟨c', rfl⟩ | ⟨c', s', x', o', p', q', r', rfl⟩ := b'
  · rfl
  · exact (c' (k.1.1 ▸ c)).elim
  · exact (c (k.1.1 ▸ c')).elim
  · obtain rfl := k.2 c
    rw [← e.2.2] at p'
    obtain rfl : s = s' := (Prod.mk.inj (Sum.inr.inj (A _ p _ p' rfl))).2
    obtain rfl : o = o' := Raw.part.inj (Sum.inl.inj (A _ q _ q' rfl))
    cases r.symm.trans r'; rfl
theorem entry_map (m : i ∈ everyone t) (f : Party G → Dig) : entryOf t i (((everyone t).sort (· ≤ ·)).map f) = f i := by
  have : i ∈ (everyone t).sort (· ≤ ·) := (mem_sort _).2 m
  simp [entryOf, List.getD, List.getElem?_map, List.getElem?_idxOf this]
theorem bare_signers (e : bare t = bare t') : t.signers = t'.signers := by
  rcases t with _ | ⟨_, _, ⟨_, _ | _, _⟩⟩ | _ <;> cases t' <;> cases e <;> rfl
/-- v is the context of round d + 1 of a four-round phase on the hash th and the attempts ts, of which n have a challenge. -/
inductive Loop (l : Seen G) (th : Dig) (ts : List ℕ) : ℕ → ℕ → Dig → Prop
  | first {msg v} : (.inl (.opening th true ts msg), v) ∈ l → Loop l th ts 0 0 v
  | next {d n u s m y z v} : Loop l th ts d n u → (.inl (.context u s m y z), v) ∈ l → Loop l th ts (d + 1) z.live v
variable {th th' : Dig} {ts ts' : List ℕ} {n n' : ℕ}
theorem Loop.mono (h : Loop l th ts d n v) (u : l ⊆ l') : Loop l' th ts d n v := by
  induction h with
  | first a => exact .first (u a)
  | next _ b ih => exact .next ih (u b)
theorem Loop.ne_deposit (A : RawApart l) (h : Loop l th ts d n v) {m} (b : (.inl (.deposit rid m), v) ∈ l) : False := by
  cases h with
  | first a => cases raw_eq A a b
  | next _ a => cases raw_eq A a b
theorem Loop.unique (A : RawApart l) (h : Loop l th ts d n v) (h' : Loop l th' ts' d' n' v) : th = th' ∧ ts = ts' ∧ d = d' ∧ n = n' := by
  induction h generalizing d' n' with
  | first a =>
    cases h' with
    | first a' => obtain ⟨rfl, -, rfl, -⟩ := Raw.opening.inj (raw_eq A a a'); exact ⟨rfl, rfl, rfl, rfl⟩
    | next _ b' => cases raw_eq A a b'
  | next c b ih =>
    cases h' with
    | first a' => cases raw_eq A b a'
    | next c' b' => obtain ⟨rfl, rfl⟩ := Raw.context.inj (raw_eq A b b'); obtain ⟨e, e', rfl, -⟩ := ih c'; exact ⟨e, e', rfl, rfl⟩
/-- An identifier or a hash of a run was read from the parts of a task or from a common part. -/
theorem Kind.read {x b} (h : Kind W l x b) : ∃ y : Hashed G, (.inl y, x) ∈ l ∧ (y.raw matches .rid .. | .view ..) := by
  obtain ⟨t, u, -, c | ⟨_, _, _, _, c⟩⟩ := h
  · exact ⟨_, c.1, rfl⟩
  · cases c with
    | first _ a => exact ⟨_, a, rfl⟩
    | next _ a => exact ⟨_, a, rfl⟩
end MoulinHelped.Sealed.OnBytes.Keys.Guard

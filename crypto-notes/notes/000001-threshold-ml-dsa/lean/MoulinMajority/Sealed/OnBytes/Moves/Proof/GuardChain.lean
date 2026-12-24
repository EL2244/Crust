import MoulinMajority.Sealed.OnBytes.Moves.Proof.Nodes
import MoulinMajority.Sealed.OnBytes.Proof.NodesRounds
/-! # With no collision among the strings that honest calls read, a hash fixes the task up to its key, the number of replies and the names of keys -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Guard
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves
open Shared.Games Moulin.Proof
variable {G : Setup} {W : Wire G} {l l' : Seen G} {t t' : Task G} {v : Dig}

theorem raw_eq (h : RawApart l) {x y : Hashed G} (a : (Sum.inl x, v) ∈ l) (b : (Sum.inl y, v) ∈ l) : x.raw = y.raw := Sum.inl.inj (h _ a _ b rfl)
def isMove : Task G → Bool | .reshare .. => true | _ => false
/-- What two tasks share that differ in the key alone. -/
structure Twins (t t' : Task G) : Prop where
  (batch : isBatch t = isBatch t') (move : isMove t = isMove t') (parties : t.parties = t'.parties) (receivers : t.receivers = t'.receivers)
  (tagging : ∀ d, tagging t d = tagging t' d) (everyone : everyone t = everyone t') (mates : ∀ i, mates i t = mates i t') (placed : ∀ s, placed t s = placed t' s)
  (committee : t.committee = t'.committee) (target : target t = target t') (keyed : (keyIn t).isSome = (keyIn t').isSome)
theorem twins_bare (t : Task G) : Twins (bare t) t := by
  rcases t with _ | ⟨_, _, ⟨_, _ | _, _⟩⟩ | _ <;> exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩
theorem bare_eq (e : bare t = bare t') : Twins t t' :=
  let a := twins_bare t; let b := twins_bare t'
  ⟨by rw [← a.batch, e, b.batch], by rw [← a.move, e, b.move], by rw [← a.parties, e, b.parties], by rw [← a.receivers, e, b.receivers],
    fun d => by rw [← a.tagging, e, b.tagging], by rw [← a.everyone, e, b.everyone], fun i => by rw [← a.mates, e, b.mates], fun s => by rw [← a.placed, e, b.placed],
    by rw [← a.committee, e, b.committee], by rw [← a.target, e, b.target], by rw [← a.keyed, e, b.keyed]⟩
/-- The parts hold the hashes of the committees of the task, and its kind. -/
def Hashes (l : Seen G) (t : Task G) (parts : List Bytes) : Prop := (∃ v, (.inl (cohort t.committee), v) ∈ l ∧ parts.getD 3 [] = List.ofFn v) ∧
  if isMove t then parts.getD 1 [] = [3] ∧ ∃ v, (.inl (cohort (target t)), v) ∈ l ∧ parts.getD 6 [] = List.ofFn v else parts.getD 1 [] ≠ [3]
theorem Hashes.mono {p} (h : Hashes l t p) (s : l ⊆ l') : Hashes l' t p := by
  obtain ⟨⟨v, a, b⟩, c⟩ := h
  refine ⟨⟨v, s a, b⟩, ?_⟩
  split_ifs at c ⊢
  exacts [⟨c.1, c.2.imp fun _ u => ⟨s u.1, u.2⟩⟩, c]
theorem cohort_eq (A : RawApart l) {ρ ρ' : ℕ} {v v' : Dig} (a : (Sum.inl (cohort ρ), v) ∈ l) (b : (Sum.inl (cohort ρ'), v') ∈ l) (e : List.ofFn v = List.ofFn v') : ρ = ρ' := by
  cases List.ofFn_injective e
  simpa using congrArg (fun p => (p.headD []).length) (Raw.rid.inj (raw_eq A a b)).1
theorem target_still (h : ¬ isMove t) : target t = t.committee := by cases t <;> first | rfl | exact (h rfl).elim
theorem Hashes.eq (A : RawApart l) {p} (h : Hashes l t p) (h' : Hashes l t' p) : t.committee = t'.committee ∧ target t = target t' := by
  obtain ⟨⟨v, a, b⟩, c⟩ := h; obtain ⟨⟨v', a', b'⟩, c'⟩ := h'
  have e := cohort_eq A a a' (b.symm.trans b')
  refine ⟨e, ?_⟩
  split_ifs at c c' with m m' m'
  · obtain ⟨-, u, x, y⟩ := c; obtain ⟨-, u', x', y'⟩ := c'; exact cohort_eq A x x' (y.symm.trans y')
  · exact (c' c.1).elim
  · exact (c c'.1).elim
  · rw [target_still m, target_still m', e]
variable (W) in
/-- The parts name the task up to its key, and the task is admitted. -/
def Titled (l : Seen G) (t : Task G) (parts : List Bytes) : Prop := (∃ n, W.shape parts t.committee (target t) = some (bare t, n)) ∧ Hashes l t parts ∧ t.Ok
theorem Titled.mono {p} (h : Titled W l t p) (s : l ⊆ l') : Titled W l' t p := ⟨h.1, h.2.1.mono s, h.2.2⟩
theorem Titled.eq (A : RawApart l) {p} (h : Titled W l t p) (h' : Titled W l t' p) : bare t = bare t' := by
  obtain ⟨⟨x, a⟩, b, -⟩ := h; obtain ⟨⟨x', a'⟩, b', -⟩ := h'
  have e := b.eq A b'
  rw [e.1, e.2] at a
  exact (Prod.mk.inj (Option.some.inj (a.symm.trans a'))).1
variable (W) in
/-- What a start reads from the shares under their names. -/
def heldIn (N : List (Bytes × Record G)) (i : Party G) (t : Task G) (parts : List Bytes) : Option (Vals × Ring G) := Desk.holds i W { named := N } t parts
variable {N : List (Bytes × Record G)} {p : List Bytes} {y y' : Vals × Ring G} {i : Party G}
theorem held_cases (h : heldIn W N i t p = some y) : ∃ n, W.shape p t.committee (target t) = some (bare t, n) ∧
    ((keyIn t).isSome ∧ i ∈ t.parties ∧ (∃ z, N.lookup n = some z ∧ keyIn t = some z.1 ∧ y = (z.2.1, ⟨z.2.2, t.receivers⟩)) ∨
      ¬ ((keyIn t).isSome ∧ i ∈ t.parties) ∧ y = (0, ⟨fun _ => none, t.receivers⟩)) := by
  unfold heldIn Desk.holds at h
  obtain ⟨⟨x, n⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
  by_cases c : x = bare t
  swap; · rw [if_neg c] at h; cases h
  rw [if_pos c] at h; subst c
  refine ⟨n, e, ?_⟩
  split at h
  · rename_i key k
    split_ifs at h with m
    · obtain ⟨z, a, b⟩ := Option.bind_eq_some_iff.1 h
      split_ifs at b with c
      cases b; exact .inl ⟨by rw [k]; rfl, m, z, a, c ▸ k, rfl⟩
    · cases h; exact .inr ⟨fun u => m u.2, rfl⟩
  · rename_i k
    cases h; exact .inr ⟨fun u => (by rw [k] at u; cases u.1), by cases t <;> first | rfl | cases k⟩
theorem held_new (h : heldIn W N i t p = some y) : y.2.new = t.receivers := by
  obtain ⟨n, -, ⟨-, -, z, -, -, rfl⟩ | ⟨-, rfl⟩⟩ := held_cases h <;> rfl
theorem held_eq (e : bare t = bare t') (h : heldIn W N i t p = some y) (h' : heldIn W N i t' p = some y') : y = y' := by
  have k := bare_eq e
  obtain ⟨n, a, b⟩ := held_cases h; obtain ⟨n', a', b'⟩ := held_cases h'
  rw [k.committee, k.target] at a
  obtain rfl : n = n' := (Prod.mk.inj (Option.some.inj (a.symm.trans a'))).2
  obtain ⟨c, d, z, u, -, rfl⟩ | ⟨c, rfl⟩ := b <;> obtain ⟨c', d', z', u', -, rfl⟩ | ⟨c', rfl⟩ := b'
  · cases u.symm.trans u'; rw [k.receivers]
  · exact (c' ⟨k.keyed ▸ c, k.parties ▸ d⟩).elim
  · exact (c ⟨k.keyed ▸ c', k.parties ▸ d'⟩).elim
  · rw [k.receivers]
theorem held_append (h : heldIn W N i t p = some y) (N') : heldIn W (N ++ N') i t p = some y := by
  unfold heldIn Desk.holds at h ⊢
  obtain ⟨x, e, h⟩ := Option.bind_eq_some_iff.1 h
  refine Option.bind_eq_some_iff.2 ⟨x, e, ?_⟩
  by_cases c : x.1 = bare t
  swap; · rw [if_neg c] at h; cases h
  rw [if_pos c] at h ⊢
  split at h
  · split_ifs at h ⊢
    · obtain ⟨z, a, b⟩ := Option.bind_eq_some_iff.1 h
      exact Option.bind_eq_some_iff.2 ⟨z, List.lookup_append.trans (by rw [show List.lookup _ N = some z from a]; rfl), b⟩
    · exact h
  · exact h
/-- The numbers of the parties of a run differ. -/
theorem numbers_apart (hG : G.Ok) (ok : t.Ok) : Set.InjOn (number t.receivers) (everyone t) := by
  have one {ρ} {a b : Party G} (x : a ∈ G.members ρ) (y : b ∈ G.members ρ) (e : G.point a = G.point b) : a = b := (hG.2 ρ).1.injOn x y e
  have new {a} (x : a ∈ t.receivers) : a ∈ G.members (target t) := by cases t <;> first | exact x | cases x
  intro a ma b mb e
  have pa := hG.1 a; have pb := hG.1 b
  unfold number at e
  by_cases x : a ∈ t.receivers <;> by_cases y : b ∈ t.receivers <;> simp only [x, y, if_true, if_false] at e
  · exact one (new x) (new y) (by omega)
  · omega
  · omega
  · exact one (ok.1 ((mem_union.1 ma).resolve_right x)) (ok.1 ((mem_union.1 mb).resolve_right y)) (by omega)
theorem tagging_sub (t : Task G) (d) : tagging t d ⊆ everyone t := by
  have p : ∀ d, taggers t d ⊆ everyone t := fun d => by
    unfold taggers; split
    exacts [signers_sub.trans subset_union_left, subset_union_left]
  cases t with
  | reshare => unfold tagging; dsimp only; split; exacts [subset_union_right, subset_rfl]
  | _ => exact p d

variable (W) in
/-- rid is the identifier of a run on the task t, whose parts name it. -/
def Root (l : Seen G) (t : Task G) (u : Nonces G) (rid : Dig) : Prop := (.inl (.rid t u), rid) ∈ l ∧ Titled W l t u.parts
variable {u u' : Nonces G} {rid rid' first first' : Dig} {row row' : List Dig} {d d' : ℕ}
theorem Root.mono (h : Root W l t u rid) (s : l ⊆ l') : Root W l' t u rid := ⟨s h.1, h.2.mono s⟩
theorem Root.eq (A : RawApart l) (h : Root W l t u rid) (h' : Root W l t' u' rid) : bare t = bare t' ∧ u.parts = u'.parts ∧ u.row = u'.row :=
  let e := Raw.rid.inj (raw_eq A h.1 h'.1); ⟨h.2.eq A (e.1 ▸ h'.2), e⟩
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
  · rw [(bare_eq (c.eq A c').1).batch]
  · exact (c'.ne_rid A c).elim
  · exact (c.ne_rid A c').elim
  · rw [(bare_eq (c.unique A c').1.1).batch]

variable (W) in
/-- R holds the new parties of the run with the identifier x. -/
def Role (l : Seen G) (x : Dig) (R : Finset (Party G)) : Prop := ∃ t u, Root W l t u x ∧ R = t.receivers
theorem Role.mono {x R} (h : Role W l x R) (s : l ⊆ l') : Role W l' x R := let ⟨t, u, a, b⟩ := h; ⟨t, u, a.mono s, b⟩
theorem Role.unique (A : RawApart l) {x R R'} (h : Role W l x R) (h' : Role W l x R') : R = R' := by
  obtain ⟨t, u, a, rfl⟩ := h; obtain ⟨t', u', a', rfl⟩ := h'; exact (bare_eq (a.eq A a').1).receivers

/-- The entry of party i in a row over all parties of the run. -/
def entryOf (t : Task G) (i : Party G) (row : List Dig) : Dig := row.getD ((placed t (everyone t)).idxOf i) 0
/-- The names after round 1 of a key run. -/
def joined (i : Party G) (t : Task G) (κ : Ring G) (x : Made) (sent cts : Party G → Ct) : Ring G :=
  ⟨fun j => if j ∈ mates i t then some (if i < j then (x, sent j, cts j) else (x, cts j, sent j)) else κ j, κ.new⟩
theorem joined_congr {κ x} {sent sent' cts : Party G → Ct} (h : ∀ j ∈ mates i t, sent j = sent' j) : joined i t κ x sent cts = joined i t κ x sent' cts := by
  unfold joined; congr 1; funext j; split
  · rename_i m; rw [h j m]
  · rfl
variable (W) in
/-- κ holds the names of party i at a node, where ct gives the ciphertexts of each draw and cx the run that a key names. -/
def Ringed (l : Seen G) (ct : Deal G → Source → Party G → Ct) (cx : Deal G → Made) (N : List (Bytes × Record G)) (i : Party G) (t : Task G) (u : Nonces G) (row : List Dig)
    (κ : Ring G) : Prop :=
  ∃ y, heldIn W N i t u.parts = some y ∧ (isBatch t ∧ κ = y.2 ∨ ¬ isBatch t ∧ ∃ s cts own, (.inr (.inl (i, s)), entryOf t i u.row) ∈ l ∧
    (.inr (.inr ⟨only (mates i t) cts, i, t, own⟩), entryOf t i row) ∈ l ∧ W.cts (bare t) i own = some cts ∧
    κ = joined i t y.2 (cx ⟨bare t, u.parts⟩) (ct ⟨bare t, u.parts⟩ s) cts)
variable {ct : Deal G → Source → Party G → Ct} {cx : Deal G → Made} {κ κ' : Ring G}
theorem Ringed.mono (h : Ringed W l ct cx N i t u row κ) (s : l ⊆ l') (N') : Ringed W l' ct cx (N ++ N') i t u row κ := by
  obtain ⟨y, a, b⟩ := h
  exact ⟨y, held_append a N', b.imp_right fun ⟨c, z, k, o, x, y, w⟩ => ⟨c, z, k, o, s x, s y, w⟩⟩
theorem Ringed.new (h : Ringed W l ct cx N i t u row κ) : κ.new = t.receivers := by
  obtain ⟨y, a, ⟨-, rfl⟩ | ⟨-, _, _, _, -, -, -, rfl⟩⟩ := h <;> exact held_new a
/-- A node fixes the names of each party's keys. -/
theorem Ringed.unique (A : RawApart l) (e : bare t = bare t' ∧ u.parts = u'.parts ∧ u.row = u'.row) (h : Ringed W l ct cx N i t u row κ)
    (h' : Ringed W l ct cx N i t' u' row κ') : κ = κ' := by
  obtain ⟨y, a, b⟩ := h; obtain ⟨y', a', b'⟩ := h'
  rw [← e.2.1] at a'
  cases held_eq e.1 a a'
  have k := bare_eq e.1
  obtain ⟨c, rfl⟩ | ⟨c, s, x, o, p, q, r, rfl⟩ := b <;> obtain ⟨c', rfl⟩ | ⟨c', s', x', o', p', q', r', rfl⟩ := b'
  · rfl
  · exact (c' (k.batch ▸ c)).elim
  · exact (c (k.batch ▸ c')).elim
  · have en (z) : entryOf t' i z = entryOf t i z := by rw [entryOf, entryOf, k.everyone, k.placed]
    rw [← e.2.2, en] at p'; rw [en] at q'; rw [← e.1] at r'
    obtain rfl : s = s' := (Prod.mk.inj (Sum.inr.inj (A _ p _ p' rfl))).2
    obtain rfl : o = o' := Raw.part.inj (Sum.inl.inj (A _ q _ q' rfl))
    cases r.symm.trans r'
    rw [← e.1, ← e.2.1, joined, joined, k.mates]
theorem mem_placed {s : Finset (Party G)} : i ∈ placed t s ↔ i ∈ s := by
  simp only [placed, List.mem_append, mem_sort, mem_sdiff, mem_inter]; tauto
theorem entry_map (m : i ∈ everyone t) (f : Party G → Dig) : entryOf t i ((placed t (everyone t)).map f) = f i := by
  have : i ∈ placed t (everyone t) := mem_placed.2 m
  simp [entryOf, List.getD, List.getElem?_map, List.getElem?_idxOf this]
end MoulinMajority.Sealed.OnBytes.Moves.Guard

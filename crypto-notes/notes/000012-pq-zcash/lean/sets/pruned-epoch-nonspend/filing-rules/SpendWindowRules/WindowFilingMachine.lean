/-! Window-and-filing rules: one parametric family as a small-step machine. A chain is a list of operations;
a branch of a block tree is one such list. -/
set_option linter.unusedSectionVars false
namespace SpendWindowRules

/-- A version has an anchor height h and an index x = idx h; it shows g0 under word x and g1 under word x + 1.
A filing (x, t) has a position; file k lists the tags of word k at positions low k ≤ p < high k. -/
structure Rule where
  idx : Nat → Nat
  exp : Nat → Nat               -- last height at which index x is accepted
  hold : Nat → Nat → Bool → Nat -- x, t, slot: last height at which the entry is probed
  pos : Nat → Nat → Nat
  born : Nat → Nat              -- gate of a note filed at height t0
  need : Nat → Nat              -- index x owes evidence for positions below need x
  low : Nat → Nat
  high : Nat → Nat
  cl : Nat → Nat                -- file k is cut at the end of block cl k
  req : Nat → List Nat          -- slots of index x

def Rule.Val (S : Rule) (x t : Nat) : Prop := (∃ h, h < t ∧ S.idx h = x) ∧ t ≤ S.exp x

structure Rule.OK (S : Rule) : Prop where
  born_le : ∀ {t0 h t}, t0 ≤ h → h < t → t ≤ S.exp (S.idx h) → S.born t0 ≤ S.pos (S.idx h) t
  file : ∀ {x t k}, S.Val x t → S.low k ≤ S.pos x t → S.pos x t < S.high k →
    (k = x ∧ S.cl k ≤ S.hold x t false) ∨ (k = x + 1 ∧ S.cl k ≤ S.hold x t true)
  shut : ∀ {x t k}, S.Val x t → S.pos x t < S.high k → t ≤ S.cl k
  win : ∀ {x t x' t'}, S.Val x t → S.Val x' t' → t ≤ t' → S.need x' ≤ S.pos x t →
    ((x = x' ∨ x = x' + 1) ∧ t' ≤ S.hold x t false) ∨ ((x + 1 = x' ∨ x = x') ∧ t' ≤ S.hold x t true)
  cl_lt : ∀ k, S.cl k < S.cl (k+1)
  cover : ∀ {x p}, p < S.need x → ∃ k ∈ S.req x, S.low k ≤ p ∧ p < S.high k
  avail : ∀ {h k}, k ∈ S.req (S.idx h) → S.cl k ≤ h

theorem Rule.OK.cl_strict {S : Rule} (h : S.OK) {a b : Nat} (hab : a < b) : S.cl a < S.cl b := by
  induction hab with
  | refl => exact h.cl_lt _
  | step _ ih => exact Nat.lt_trans ih (h.cl_lt _)

structure Act (W : Type) where
  h : Nat
  g0 : W
  g1 : W
  deriving DecidableEq, Repr

structure Ent (W : Type) where
  t : Nat        -- height of filing
  x : Nat        -- index of the version
  fwd : Bool     -- g1 or g0
  v : W
  deriving DecidableEq, Repr

def Ent.w {W : Type} (e : Ent W) : Nat := if e.fwd then e.x + 1 else e.x

inductive Op (W : Type) where
  | act (a : Act W)
  | tick    -- end of the block
  deriving Repr

structure St (W Rec : Type) where
  ht : Nat
  store : List (Ent W)
  recs : List Rec

variable {W Rec : Type} [DecidableEq W]

def hit (S : Rule) (t : Nat) (a : Act W) (e : Ent W) : Bool :=
  decide (t ≤ S.hold e.x e.t e.fwd) &&
  ((decide (e.w = S.idx a.h) && decide (e.v = a.g0)) || (decide (e.w = S.idx a.h + 1) && decide (e.v = a.g1)))

def inFile (S : Rule) (k : Nat) (e : Ent W) : Bool :=
  decide (e.w = k) && decide (S.low k ≤ S.pos e.x e.t) && decide (S.pos e.x e.t < S.high k)
def file (S : Rule) (st : List (Ent W)) (k : Nat) : List W := (st.filter (inFile S k)).map (·.v)

def ents (S : Rule) (t : Nat) (a : Act W) : List (Ent W) :=
  [⟨t, S.idx a.h, false, a.g0⟩, ⟨t, S.idx a.h, true, a.g1⟩]

/-- One step of the machine; mk w tags hashes the record of file w (format, late key and cap). -/
def step (S : Rule) (mk : Nat → List W → Rec) (s : St W Rec) : Op W → Option (St W Rec)
  | .act a => if a.h < s.ht ∧ s.ht ≤ S.exp (S.idx a.h) ∧ s.store.any (hit S s.ht a) = false
      then some { s with store := ents S s.ht a ++ s.store } else none
  | .tick => some ⟨s.ht + 1, s.store,
      if s.ht = S.cl s.recs.length then s.recs ++ [mk s.recs.length (file S s.store s.recs.length)] else s.recs⟩

def run (S : Rule) (mk : Nat → List W → Rec) : St W Rec → List (Op W) → Option (St W Rec)
  | s, [] => some s
  | s, o :: r => (step S mk s o).bind fun s' => run S mk s' r

def init : St W Rec := ⟨0, [], []⟩

theorem run_append (S : Rule) (mk : Nat → List W → Rec) :
    ∀ (p q : List (Op W)) (s : St W Rec), run S mk s (p ++ q) = (run S mk s p).bind fun s' => run S mk s' q
  | [], _, _ => rfl
  | o :: p, q, s => by
    simp only [List.cons_append, run]
    cases step S mk s o with
    | none => rfl
    | some s' => simp [run_append S mk p q s']

theorem step_act {S : Rule} {mk : Nat → List W → Rec} {s s' : St W Rec} {a : Act W}
    (h : step S mk s (.act a) = some s') :
    a.h < s.ht ∧ s.ht ≤ S.exp (S.idx a.h) ∧ (∀ e ∈ s.store, hit S s.ht a e = false) ∧
      s' = { s with store := ents S s.ht a ++ s.store } := by
  simp only [step] at h
  split at h
  · rename_i c
    refine ⟨c.1, c.2.1, ?_, by simpa using h.symm⟩
    simpa using c.2.2
  · simp at h

theorem step_isSome {S : Rule} {mk : Nat → List W → Rec} {s : St W Rec} {a : Act W} :
    (step S mk s (.act a)).isSome = true ↔ a.h < s.ht ∧ s.ht ≤ S.exp (S.idx a.h) ∧ ∀ e ∈ s.store, s.ht ≤ S.hold e.x e.t e.fwd →
      ¬ (e.w = S.idx a.h ∧ e.v = a.g0) ∧ ¬ (e.w = S.idx a.h + 1 ∧ e.v = a.g1) := by
  have : s.store.any (hit S s.ht a) = false ↔ ∀ e ∈ s.store, s.ht ≤ S.hold e.x e.t e.fwd →
      ¬ (e.w = S.idx a.h ∧ e.v = a.g0) ∧ ¬ (e.w = S.idx a.h + 1 ∧ e.v = a.g1) := by
    simp only [List.any_eq_false, hit, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, not_and, not_or]
  rw [← this]; simp only [step]; split
  · next c => exact iff_of_true rfl c
  · next c => exact iff_of_false nofun c

/-- Induction along runs. -/
theorem run_ind {S : Rule} {mk : Nat → List W → Rec} (P : St W Rec → Prop)
    (hs : ∀ s o s', P s → step S mk s o = some s' → P s') :
    ∀ (q : List (Op W)) (s s' : St W Rec), P s → run S mk s q = some s' → P s'
  | [], s, s', h, e => by simp [run] at e; exact e ▸ h
  | o :: q, s, s', h, e => by
    simp only [run] at e
    cases e1 : step S mk s o with
    | none => simp [e1] at e
    | some s1 => rw [e1] at e; exact run_ind P hs q s1 s' (hs s o s1 h e1) e

structure Inv (S : Rule) (mk : Nat → List W → Rec) (s : St W Rec) : Prop where
  ent : ∀ e ∈ s.store, e.t ≤ s.ht ∧ S.Val e.x e.t
  len : ∀ w, w < s.recs.length ↔ S.cl w < s.ht
  rcd : ∀ w r, s.recs[w]? = some r → r = mk w (file S s.store w)

theorem inv_init (S : Rule) (mk : Nat → List W → Rec) : Inv S mk init :=
  ⟨by simp [init], by simp [init], by simp [init]⟩

/-- A closed file never changes. -/
theorem file_stable {S : Rule} (ok : S.OK) {t k : Nat} {a : Act W} (st : List (Ent W))
    (v : S.Val (S.idx a.h) t) (h2 : S.cl k < t) : file S (ents S t a ++ st) k = file S st k := by
  have : ¬ S.pos (S.idx a.h) t < S.high k := fun h => by have := ok.shut v h; omega
  simp [file, ents, inFile, this]

theorem inv_step {S : Rule} (ok : S.OK) {mk : Nat → List W → Rec} (s : St W Rec) (o : Op W) (s' : St W Rec)
    (I : Inv S mk s) (h : step S mk s o = some s') : Inv S mk s' := by
  cases o with
  | act a =>
    obtain ⟨h1, h2, _, rfl⟩ := step_act h
    refine ⟨?_, I.len, ?_⟩
    · intro e he
      simp only [ents, List.cons_append, List.nil_append, List.mem_cons] at he
      rcases he with rfl | rfl | he
      · exact ⟨Nat.le_refl _, ⟨a.h, h1, rfl⟩, h2⟩
      · exact ⟨Nat.le_refl _, ⟨a.h, h1, rfl⟩, h2⟩
      · exact I.ent e he
    · intro w r hr
      have hw : w < s.recs.length := (List.getElem?_eq_some_iff.1 hr).1
      simp only [file_stable ok s.store ⟨⟨a.h, h1, rfl⟩, h2⟩ ((I.len w).1 hw)]
      exact I.rcd w r hr
  | tick =>
    simp only [step, Option.some.injEq] at h
    subst h
    have hl := I.len s.recs.length
    refine ⟨fun e he => ⟨Nat.le_succ_of_le (I.ent e he).1, (I.ent e he).2⟩, ?_, ?_⟩
    · intro w
      have := I.len w
      simp only
      rcases Nat.lt_trichotomy w s.recs.length with c | c | c
      · split <;> (try simp) <;> omega
      · subst c; split <;> simp <;> omega
      · have := ok.cl_strict c; split <;> (try simp) <;> omega
    · intro w r hr
      simp only at hr
      split at hr
      · rcases Nat.lt_trichotomy w s.recs.length with c | c | c
        · rw [List.getElem?_append_left c] at hr; exact I.rcd w r hr
        · subst c; simp at hr; exact hr.symm
        · rw [List.getElem?_eq_none (by simp; omega)] at hr; simp at hr
      · exact I.rcd w r hr

theorem inv_run {S : Rule} (ok : S.OK) {mk : Nat → List W → Rec} {q : List (Op W)} {s : St W Rec}
    (h : run S mk init q = some s) : Inv S mk s :=
  run_ind (Inv S mk) (inv_step ok) q init s (inv_init S mk) h

/-- The action shows the pair of the tag sequence nf. -/
def Shows (S : Rule) (nf : Nat → W) (a : Act W) : Prop := a.g0 = nf (S.idx a.h) ∧ a.g1 = nf (S.idx a.h + 1)

/-- The pair of nf was filed by a version of index x at height t. -/
def Filed (nf : Nat → W) (x t : Nat) (st : List (Ent W)) : Prop :=
  ⟨t, x, false, nf x⟩ ∈ st ∧ ⟨t, x, true, nf (x+1)⟩ ∈ st

/-- No accepted action at a position in [lo, hi) shows the pair. -/
def Clear (S : Rule) (nf : Nat → W) (lo hi : Nat) (st : List (Ent W)) : Prop :=
  ∀ x t, lo ≤ S.pos x t → S.pos x t < hi → ¬ Filed nf x t st

theorem Clear.join {S : Rule} {nf : Nat → W} {a b c d : Nat} {st : List (Ent W)} (h1 : Clear S nf a b st)
    (h2 : Clear S nf c d st) (h : c ≤ b) : Clear S nf a d st := fun x t hx hd =>
  if hb : S.pos x t < b then h1 x t hx hb else h2 x t (by omega) hd

theorem clear_of_notMem {S : Rule} (ok : S.OK) {nf : Nat → W} {k : Nat} {st : List (Ent W)}
    (v : ∀ e ∈ st, S.Val e.x e.t) (h : nf (k) ∉ file S st k) : Clear S nf (S.low k) (S.high k) st := by
  rintro x t h1 h2 ⟨m0, m1⟩
  apply h
  simp only [file, List.mem_map, List.mem_filter]
  rcases ok.file (v _ m0) h1 h2 with ⟨c, _⟩ | ⟨c, _⟩
  · exact ⟨_, ⟨m0, by simp_all [inFile, Ent.w]⟩, by simp_all⟩
  · exact ⟨_, ⟨m1, by simp_all [inFile, Ent.w]⟩, by simp_all⟩

theorem store_mono {S : Rule} {mk : Nat → List W → Rec} {q : List (Op W)} {s s' : St W Rec}
    (h : run S mk s q = some s') : s.ht ≤ s'.ht ∧ ∀ e ∈ s.store, e ∈ s'.store := by
  refine run_ind (fun u => s.ht ≤ u.ht ∧ ∀ e ∈ s.store, e ∈ u.store) ?_ q s s' ⟨Nat.le_refl _, fun _ h => h⟩ h
  intro u o u' ⟨h1, h2⟩ e
  cases o with
  | act a => obtain ⟨_, _, _, rfl⟩ := step_act e; exact ⟨h1, fun e he => List.mem_append_right _ (h2 e he)⟩
  | tick => simp only [step, Option.some.injEq] at e; subst e; exact ⟨Nat.le_succ_of_le h1, h2⟩

/-- The window: an accepted action showing nf meets no filing of nf at a position at or above need (idx a.h). -/
theorem window {S : Rule} (ok : S.OK) {mk : Nat → List W → Rec} {s s' : St W Rec} (I : Inv S mk s)
    {nf : Nat → W} {a : Act W} (h : step S mk s (.act a) = some s') (sh : Shows S nf a)
    {x t : Nat} (hx : S.need (S.idx a.h) ≤ S.pos x t) : ¬ Filed nf x t s.store := by
  rintro ⟨m0, m1⟩
  obtain ⟨e1, e2, e3, _⟩ := step_act h
  obtain ⟨i1, i2⟩ := I.ent _ m0
  have k0 := e3 _ m0
  have k1 := e3 _ m1
  obtain ⟨s0, s1⟩ := sh
  rcases ok.win i2 ⟨⟨a.h, e1, rfl⟩, e2⟩ i1 hx with ⟨c | c, l⟩ | ⟨c | c, l⟩ <;> simp only at c l
  · simp [hit, l, Ent.w, ← c, s0] at k0
  · simp [hit, l, Ent.w, ← c, s1] at k0
  · simp [hit, l, Ent.w, ← c, s0] at k1
  · simp [hit, l, Ent.w, ← c, s1] at k1

/-- SINGLE SPEND on any branch. a1 is accepted, later a2; both show nf; the note was filed
at t0, under a1's anchor. Then Clear is false for a2. -/
theorem single_spend {S : Rule} (ok : S.OK) {mk : Nat → List W → Rec} {p q : List (Op W)}
    {a1 a2 : Act W} {s s' : St W Rec} {nf : Nat → W} {t0 : Nat}
    (h : run S mk init (p ++ .act a1 :: q) = some s) (h2 : step S mk s (.act a2) = some s')
    (s1 : Shows S nf a1) (s2 : Shows S nf a2) (inc : t0 ≤ a1.h) :
    ¬ Clear S nf (S.born t0) (S.need (S.idx a2.h)) s.store := by
  intro c
  have I := inv_run ok h
  rw [run_append] at h
  cases e0 : run S mk init p with
  | none => simp [e0] at h
  | some u =>
    simp only [e0, Option.bind_some, run] at h
    cases e1 : step S mk u (.act a1) with
    | none => simp [e1] at h
    | some u' =>
      simp only [e1, Option.bind_some] at h
      obtain ⟨v1, v2, _, rfl⟩ := step_act e1
      have m := (store_mono h).2
      have F : Filed nf (S.idx a1.h) u.ht s.store := ⟨m _ (by simp [ents, s1.1]), m _ (by simp [ents, s1.2])⟩
      rcases Nat.lt_or_ge (S.pos (S.idx a1.h) u.ht) (S.need (S.idx a2.h)) with l | l
      · exact c _ _ (ok.born_le inc v1 v2) l F
      · exact window ok I h2 s2 l F

/-- A version is refused only outside its life or on a tag already shown under that word. -/
theorem accept {S : Rule} {mk : Nat → List W → Rec} {s : St W Rec} {a : Act W}
    (h1 : a.h < s.ht) (h2 : s.ht ≤ S.exp (S.idx a.h))
    (h3 : ∀ e ∈ s.store, (e.w = S.idx a.h → e.v ≠ a.g0) ∧ (e.w = S.idx a.h + 1 → e.v ≠ a.g1)) :
    (step S mk s (.act a)).isSome = true := by
  have : s.store.any (hit S s.ht a) = false := by
    simp only [List.any_eq_false]
    intro e he
    have := h3 e he
    simp only [hit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨_, ⟨x, y⟩ | ⟨x, y⟩⟩
    · exact this.1 x y
    · exact this.2 x y
  simp [step, h1, h2, this]

/-- Every stored word, so every word of a file, was shown under that word by an accepted action of the branch.
If only the owner can show a tag, nobody else can file a note's tag. -/
theorem store_shown {W Rec : Type} [DecidableEq W] {S : Rule} {mk : Nat → List W → Rec} :
    ∀ (q : List (Op W)) (s s' : St W Rec), run S mk s q = some s' → ∀ e ∈ s'.store, e ∈ s.store ∨
      ∃ a, Op.act a ∈ q ∧ ((e.w = S.idx a.h ∧ e.v = a.g0) ∨ (e.w = S.idx a.h + 1 ∧ e.v = a.g1))
  | [], s, s', h, e, m => by simp [run] at h; exact Or.inl (h ▸ m)
  | o :: q, s, s', h, e, m => by
    simp only [run] at h
    cases k : step S mk s o with
    | none => simp [k] at h
    | some u =>
      rw [k] at h
      rcases store_shown q u s' h e m with m | ⟨a, ma, v⟩
      · cases o with
        | act a =>
          obtain ⟨_, _, _, rfl⟩ := step_act k
          simp only [ents, List.cons_append, List.nil_append, List.mem_cons] at m
          rcases m with rfl | rfl | m
          · exact Or.inr ⟨a, by simp, Or.inl ⟨rfl, rfl⟩⟩
          · exact Or.inr ⟨a, by simp, Or.inr ⟨rfl, rfl⟩⟩
          · exact Or.inl m
        | tick => simp only [step, Option.some.injEq] at k; subst k; exact Or.inl m
      · exact Or.inr ⟨a, List.mem_cons_of_mem _ ma, v⟩
theorem file_shown {W Rec : Type} [DecidableEq W] {S : Rule} {mk : Nat → List W → Rec} {q : List (Op W)} {s : St W Rec}
    (h : run S mk init q = some s) {k : Nat} {g : W} (m : g ∈ file S s.store k) :
    ∃ a, Op.act a ∈ q ∧ ((k = S.idx a.h ∧ g = a.g0) ∨ (k = S.idx a.h + 1 ∧ g = a.g1)) := by
  simp only [file, List.mem_map, List.mem_filter, inFile, Bool.and_eq_true, decide_eq_true_eq] at m
  obtain ⟨e, ⟨m, ⟨w, _⟩, _⟩, rfl⟩ := m
  rcases store_shown q _ _ h e m with m | v
  · simp [init] at m
  · exact w ▸ v

end SpendWindowRules

import Sylvanite.Proof.Math.Passwords.Aided.ShadowDefs
/-! How the functionality with the layer's sessions relates to the one without. -/
namespace Sylvanite.Pw.Behind
open Final.Uc hiding Call
open Final (Bytes Load)

def bareS (s : Session) : Session := { s with inputs := s.inputs.map fun _ => [] }
def bare (f : Fn) : Fn := { f with sessions := f.sessions.map (Option.map bareS) }
abbrev tix (f : Fn) (τ : ℕ → Bytes → ℕ) : Fn := { f with tickets := τ }

variable (pre : Bytes → Bytes)

theorem bare_at (f : Fn) (j : ℕ) : (bare f).sessions[j]?.join = f.sessions[j]?.join.map bareS := by
  simp only [bare, List.getElem?_map]; rcases f.sessions[j]? with _ | _ | _ <;> rfl
theorem bare_started (f : Fn) : (bare f).started pre = f.started pre := by
  funext r t p
  simp only [Fn.started, bare, List.any_map]
  congr 1; funext s; cases s <;> rfl
theorem bare_fresh (f : Fn) : (bare f).fresh pre = f.fresh pre := by
  funext r t p; simp only [Fn.fresh, bare_started]; rfl
theorem bare_spend (f : Fn) (i t n) : (bare f).spend i t n = (f.spend i t n).map bare := by
  by_cases a : i ∈ f.corrupt <;> by_cases b : f.tickets i t < n <;> simp [Fn.spend, bare, a, b]
theorem bare_grant (f : Fn) (n i t r) : (bare f).grant pre n i t r = bare (f.grant pre n i t r) := by
  unfold Fn.grant; rw [bare_started]
  show (if (f.served pre i t (pre r) || (f.keys[i]?.join.any fun x => f.started pre x t (pre r))) = true then _ else _) = _
  split <;> rfl

/-- The labels that `settle` takes. -/
def labels (f : Fn) (s : Session) (resp : Bytes) (v : Option (List (Option Bytes))) : Option (List (Option Bytes)) :=
  if (f.owner s.ref).any fun i => ((i, s.tag, s.req), resp) ∈ f.answers then some (s.inputs.map fun _ => none) else v
def pays (f : Fn) (s : Session) (n : ℕ) : Option Fn :=
  (f.owner s.ref).elim (some f) fun i => if f.served pre i s.tag (pre s.req) then some f else f.spend i s.tag n

theorem settle_eq (f : Fn) (ver s resp v) : f.settle pre ver s resp v = (labels f s resp v).bind fun ls =>
    if ls.length = s.inputs.length ∧ (ver → ls.all (· = none)) then
      (pays pre f s (ls.count none)).map (ls.map (f.index s.ref), ·) else none := by
  unfold Fn.settle labels pays
  dsimp only
  split <;> simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  all_goals first | refine congrArg _ (funext fun ls => ?_) | skip
  all_goals
    simp only [guard]
    split
    · cases f.owner s.ref
      · rfl
      · simp only [Option.pure_def, Option.bind_some, Option.elim_some]
        split
        · rfl
        · cases Fn.spend .. <;> rfl
    · rfl

theorem bare_settle (f : Fn) (ver s resp v) :
    (bare f).settle pre ver (bareS s) resp v = (f.settle pre ver s resp v).map (Prod.map id bare) := by
  have l : labels (bare f) (bareS s) resp v = labels f s resp v := by simp only [labels, bareS, List.map_map]; rfl
  have p n : pays pre (bare f) (bareS s) n = (pays pre f s n).map bare := by
    unfold pays
    show (f.owner s.ref).elim _ _ = _
    cases f.owner s.ref
    · rfl
    · show (if f.served pre _ s.tag (pre s.req) = true then _ else _) = _
      dsimp only [Option.elim]; split
      exacts [rfl, bare_spend ..]
  simp only [settle_eq, l, p, Option.map_bind, Function.comp_def, show (bareS s).inputs.length = s.inputs.length by simp [bareS]]
  refine congrArg _ (funext fun ls => ?_)
  split
  · cases pays pre f s _ <;> rfl
  · rfl

/-- An open session of the layer that key `i` has served. -/
def Res (xs : List (ℕ × Bytes)) (f : Fn) (i : ℕ) (t : Bytes) (j : ℕ) : Prop :=
  (xs.lookup j).isSome ∧ ∃ s, f.sessions[j]?.join = some s ∧ s.isOpen ∧ f.owner s.ref = some i ∧ s.tag = t ∧
    f.served pre i t (pre s.req)

/-- At keys outside `c`, `τ'` has at least one ticket more than `τ` for each member of `D`. -/
def Gap (c : List ℕ) (D : ℕ → Bytes → ℕ → Prop) (τ τ' : ℕ → Bytes → ℕ) : Prop :=
  ∀ i t (J : Finset ℕ), i ∉ c → (∀ j ∈ J, D i t j) → τ i t + J.card ≤ τ' i t

theorem Gap.spend {f f' : Fn} {D i t n g} (e : f'.corrupt = f.corrupt) (c : Gap f.corrupt D f.tickets f'.tickets)
    (h : f.spend i t n = some g) :
    ∃ τ τ', g = tix f τ ∧ f'.spend i t n = some (tix f' τ') ∧ Gap f.corrupt D τ τ' := by
  unfold Fn.spend at h ⊢
  simp only [show (i ∈ f'.corrupt) = (i ∈ f.corrupt) by rw [e]]
  split_ifs at h ⊢ with a b d <;> cases h
  · exact ⟨_, _, rfl, rfl, c⟩
  · have := c i t ∅ a (by simp); omega
  · refine ⟨_, _, rfl, rfl, fun j u J x y => ?_⟩
    have := c j u J x y
    dsimp only
    split
    · rename_i e; cases e; omega
    · omega

structure Core (T : Tab ℕ Tagged ℕ) (xs : List (ℕ × Bytes)) (ks js : List ℕ) (f f' : Fn) : Prop where
  keys : f'.keys = f.keys
  corrupt : f'.corrupt = f.corrupt
  answers : f'.answers = f.answers
  held : ∀ r, some r ∈ f'.held → some r ∈ f.held
  named : ∀ pk r, f'.named.lookup pk = some r → f.named.lookup pk = some r
  nk : T.sks.length = f.keys.length
  sk : ∀ i j, T.IsSK i j → i = j ∧ f.keys[j]?.join ≠ none
  nl : T.ks.length = f'.held.length ∧ ks.length = f'.held.length
  k : ∀ k k', T.IsK k k' → ks.getD k' 0 = k ∧ ∃ r, f'.held[k']?.join = some r ∧ f.held[k]?.join = some r
  ns : T.sts.length = f'.sessions.length ∧ js.length = f'.sessions.length
  st : ∀ st j, T.IsSt st j → js.getD j 0 = st.1 ∧ xs.lookup st.1 = none ∧
    ∃ s, f'.sessions[j]?.join = some s ∧ f.sessions[st.1]?.join = some s
  inj : ∀ st j st' j', T.IsSt st j → T.IsSt st' j' → st.1 = st'.1 → j = j'
  started : ∀ r t p, f'.started pre r t p → f.started pre r t p
  own : ∀ j x, xs.lookup j = some x → j < f.sessions.length ∧ ∀ s, f.sessions[j]?.join = some s →
    s.inputs = [x] ∧ some s.ref ∈ f.held ∧ ¬ f'.started pre s.ref s.tag (pre s.req)
  apart : ∀ j j' s s', (xs.lookup j).isSome → (xs.lookup j').isSome → f.sessions[j]?.join = some s →
    f.sessions[j']?.join = some s' → (s.ref, s.tag, pre s.req) = (s'.ref, s'.tag, pre s'.req) → j = j'
  gap : Gap f.corrupt (Res pre xs f) f.tickets f'.tickets

variable {pre} {T : Tab ℕ Tagged ℕ} {xs : List (ℕ × Bytes)} {ks js : List ℕ} {f f' : Fn}

theorem join_append {α} {l : List (Option α)} {o} {j : ℕ} {a} (h : l[j]?.join = some a) : (l ++ [o])[j]?.join = some a := by
  have : j < l.length := by
    by_contra c; rw [List.getElem?_eq_none (by omega)] at h; cases h
  rwa [List.getElem?_append_left this]
theorem join_append' {α} {l : List (Option α)} {o} {j : ℕ} {a} (h : (l ++ [o])[j]?.join = some a) :
    l[j]?.join = some a ∨ j = l.length ∧ o = some a := by
  rcases lt_trichotomy j l.length with c | c | c
  · rw [List.getElem?_append_left c] at h; exact .inl h
  · subst c; simp at h; exact .inr ⟨rfl, h⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h
theorem join_lt {α} {l : List (Option α)} {j : ℕ} {a} (h : l[j]?.join = some a) : j < l.length := by
  by_contra c; rw [List.getElem?_eq_none (by omega)] at h; cases h
theorem at_append {α} {l : List (Option α)} {o : Option α} {j : ℕ} {a : α} (h : (l ++ [o])[j]? = some (some a)) :
    l[j]? = some (some a) ∨ j = l.length ∧ o = some a := by
  rcases join_append' (l := l) (o := o) (j := j) (a := a) (by rw [h]; rfl) with c | c
  · exact .inl (by rw [List.getElem?_append_left (join_lt c)] at h; exact h)
  · exact .inr c
theorem getD_append {l : List ℕ} {j n} (h : j < l.length) : (l ++ [n]).getD j 0 = l.getD j 0 := by
  simp [List.getD, List.getElem?_append_left h]
theorem started_iff {r t p} : f.started pre r t p ↔ ∃ j : ℕ, ∃ s, f.sessions[j]?.join = some s ∧ (s.ref, s.tag, pre s.req) = (r, t, p) := by
  simp only [Fn.started, List.any_eq_true, Option.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h, s, rfl, e⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem h
    exact ⟨j, s, by rw [hj]; rfl, e⟩
  · rintro ⟨j, s, h, e⟩
    exact ⟨_, List.mem_of_getElem? (Option.join_eq_some_iff.1 h), s, rfl, e⟩

namespace Core
variable (c : Core pre T xs ks js f f')
include c

theorem owner : f'.owner = f.owner := by funext r; simp only [Fn.owner, c.keys]
theorem index : f'.index = f.index := by funext r l; cases l <;> simp only [Fn.index, c.owner]
theorem served : f'.served pre = f.served pre := by funext i t p; simp only [Fn.served, c.answers]
theorem tickets {τ τ'} (h : Gap f.corrupt (Res pre xs f) τ τ') :
    Core pre T xs ks js (tix f τ) (tix f' τ') := { c with gap := h }

theorem key (k : Option (Bytes × Bytes)) (h : ∀ x ∈ k, some x.2 ∉ f.held) :
    Core pre (T.addSK (k.map fun _ => f.keys.length)) xs ks js
      { f with keys := f.keys ++ [k.map Prod.snd], named := k.toList ++ f.named }
      { f' with keys := f'.keys ++ [k.map Prod.snd], named := k.toList ++ f'.named } :=
  { c with
    keys := by rw [c.keys]
    named := fun pk r e => by
      rcases k with _ | ⟨a, b⟩
      · exact c.named _ _ e
      · simp only [Option.toList_some, List.singleton_append, List.lookup_cons] at e ⊢
        split at e
        exacts [e, c.named _ _ e]
    nk := by simp [Tab.addSK, c.nk]
    sk := fun i j e₀ => by
      rcases at_append e₀ with e | ⟨rfl, e⟩
      · obtain ⟨x, y⟩ := c.sk i j e
        obtain ⟨_, z⟩ := Option.ne_none_iff_exists'.1 y
        exact ⟨x, by rw [join_append z]; nofun⟩
      · obtain ⟨_, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
        simp [c.nk]
    gap := fun i t J x y => c.gap i t J x fun j hj => by
      obtain ⟨a, s, e, o, w, z⟩ := y j hj
      refine ⟨a, s, e, o, ?_, z⟩
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 a
      have m := ((c.own j v hv).2 s e).2.1
      simp only [Fn.owner, List.idxOf?, List.findIdx?_append] at w ⊢
      cases hw : List.findIdx? (· == some s.ref) f.keys with
      | some _ => simpa [hw] using w
      | none =>
        rcases k with _ | k
        · simp [hw] at w
        · have : k.2 ≠ s.ref := fun e => h k rfl (e ▸ m)
          simp [hw, this] at w }

theorem spoil (i : ℕ) : Core pre T xs ks js { f with corrupt := i :: f.corrupt } { f' with corrupt := i :: f'.corrupt } :=
  { c with
    corrupt := by rw [c.corrupt]
    gap := fun j t J x y => c.gap j t J (fun e => x (.tail _ e)) y }

theorem wanted {ld r} (h : (f.wanted ld).all (· = r)) : (f'.wanted ld).all (· = r) := by
  cases ld with
  | short => exact h
  | full pk ref =>
    simp only [Fn.wanted, List.all_append, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    cases e : f'.named.lookup pk with
    | none => rfl
    | some x => rw [c.named _ _ e] at h; exact h.2

omit c in
theorem naming_le {ld r} (h : ∀ x ∈ r, (f.wanted ld).all (· = x)) (pk x) (e : f.named.lookup pk = some x) :
    (naming ld r ++ f.named).lookup pk = some x := by
  rcases ld with ⟨a, ref⟩ | _ <;> rcases r with _ | r <;> try exact e
  simp only [naming, List.singleton_append, List.lookup_cons]
  split
  · rename_i z
    obtain rfl : pk = a := by simpa using z
    have := h r rfl
    simp [Fn.wanted, e] at this
    rw [this.2]
  · exact e

/-- A load of the game. -/
theorem load (ld) (r : Option Bytes) :
    Core pre (T.addK (r.map fun _ => f.held.length)) xs (ks ++ [f.held.length]) js
      { f with held := f.held ++ [r], named := naming ld r ++ f.named }
      { f' with held := f'.held ++ [r], named := naming ld r ++ f'.named } :=
  { c with
    held := fun x e => by simp only [List.mem_append] at e ⊢; exact e.imp_left (c.held x)
    named := fun pk x e => by
      rw [List.lookup_append] at e ⊢
      cases z : (naming ld r).lookup pk <;> rw [z] at e
      exacts [c.named _ _ e, e]
    nl := by simp [Tab.addK, c.nl]
    k := fun k k' e₀ => by
      rcases at_append e₀ with e | ⟨rfl, e⟩
      · obtain ⟨x, y, a, b⟩ := c.k k k' e
        exact ⟨(getD_append (c.nl.2 ▸ join_lt a)).trans x, y, join_append a, join_append b⟩
      · obtain ⟨y, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
        refine ⟨by simp [c.nl.1, ← c.nl.2], y, by simp [c.nl.1], by simp⟩
    own := fun j x e => ⟨(c.own j x e).1, fun s z => have := (c.own j x e).2 s z
      ⟨this.1, List.mem_append_left _ this.2.1, this.2.2⟩⟩ }

/-- The load that carries a job. -/
theorem junk : Core pre (T.addK none) xs (ks ++ [0]) js f { f' with held := f'.held ++ [none] } :=
  { c with
    held := fun x e => c.held x (by simpa using e)
    nl := by simp [Tab.addK, c.nl]
    k := fun k k' e₀ => by
      rcases at_append e₀ with e | ⟨_, ⟨⟩⟩
      obtain ⟨x, y, a, b⟩ := c.k k k' e
      exact ⟨(getD_append (c.nl.2 ▸ join_lt a)).trans x, y, join_append a, b⟩ }

/-- A load of the layer. -/
theorem loadOwn {ld} {r : Option Bytes} (h : ∀ x ∈ r, (f.wanted ld).all (· = x)) :
    Core pre T xs ks js { f with held := f.held ++ [r], named := naming ld r ++ f.named } f' :=
  { c with
    held := fun x e => List.mem_append_left _ (c.held x e)
    named := fun _ _ e => naming_le h _ _ (c.named _ _ e)
    k := fun k k' e => have ⟨x, y, a, b⟩ := c.k k k' e; ⟨x, y, a, join_append b⟩
    own := fun j x e => ⟨(c.own j x e).1, fun s z => have := (c.own j x e).2 s z
      ⟨this.1, List.mem_append_left _ this.2.1, this.2.2⟩⟩ }

theorem fresh {r t q} (h : f.fresh pre r t q) : f'.fresh pre r t q := by
  simp only [Fn.fresh, Bool.and_eq_true, Bool.not_eq_true', c.owner, c.served] at h ⊢
  exact ⟨Bool.eq_false_iff.2 fun e => by simp [c.started _ _ _ e] at h, h.2⟩

/-- A session of the game. -/
theorem start (o : Option Session) (h : ∀ s ∈ o, ¬ f.started pre s.ref s.tag (pre s.req)) :
    Core pre (T.addSt (o.map fun _ => (f.sessions.length, false))) xs ks (js ++ [f.sessions.length])
      { f with sessions := f.sessions ++ [o] } { f' with sessions := f'.sessions ++ [o] } := by
  have back : ∀ {j s}, (xs.lookup j).isSome → (f.sessions ++ [o])[j]?.join = some s → f.sessions[j]?.join = some s :=
    fun a e => by
      obtain ⟨x, a⟩ := Option.isSome_iff_exists.1 a
      rwa [List.getElem?_append_left (c.own _ _ a).1] at e
  exact { c with
    ns := by simp [Tab.addSt, c.ns]
    st := fun st j e₀ => by
      rcases at_append e₀ with e | ⟨rfl, e⟩
      · obtain ⟨x, y, s, a, b⟩ := c.st st j e
        exact ⟨(getD_append (c.ns.2 ▸ join_lt a)).trans x, y, s, join_append a, join_append b⟩
      · obtain ⟨s, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
        refine ⟨by simp [c.ns.1, ← c.ns.2], ?_, s, by simp [c.ns.1], by simp⟩
        cases z : xs.lookup f.sessions.length
        exacts [rfl, absurd (c.own _ _ z).1 (lt_irrefl _)]
    inj := fun st j st' j' e₀ e₁ x => by
      have lt : ∀ {st j}, T.IsSt st j → st.1 < f.sessions.length := fun e => have ⟨_, _, _, _, b⟩ := c.st _ _ e; join_lt b
      rcases at_append e₀ with e | ⟨rfl, e⟩ <;> rcases at_append e₁ with e' | ⟨rfl, e'⟩
      · exact c.inj _ _ _ _ e e' x
      · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e'; exact absurd x (lt e).ne
      · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact absurd x.symm (lt e').ne
      · rfl
    started := fun r t p e => by
      simp only [Fn.started, List.any_append, Bool.or_eq_true] at e ⊢
      exact e.imp_left (c.started r t p)
    own := fun j x e => ⟨by simpa using (c.own j x e).1.le, fun s z => by
      have z := back (by rw [e]; rfl) z
      have := (c.own j x e).2 s z
      refine ⟨this.1, this.2.1, fun y => ?_⟩
      obtain ⟨i, u, a, b⟩ := started_iff.1 y
      rcases join_append' a with a | ⟨-, a⟩
      · exact this.2.2 (started_iff.2 ⟨i, u, a, b⟩)
      · exact h u a (started_iff.2 ⟨j, s, z, b.symm⟩)⟩
    apart := fun j j' s s' a a' e e' => c.apart j j' s s' a a' (back a e) (back a' e')
    gap := fun i t J x y => c.gap i t J x fun j hj => have ⟨a, s, e, z⟩ := y j hj; ⟨a, s, back a e, z⟩ }

/-- A session of the layer. -/
theorem startOwn (x : Bytes) (o : Option Session)
    (h : ∀ s ∈ o, f.fresh pre s.ref s.tag s.req ∧ s.inputs = [x] ∧ some s.ref ∈ f.held) :
    Core pre T ((f.sessions.length, x) :: xs) ks js { f with sessions := f.sessions ++ [o] } f' := by
  have look : ∀ {j}, j ≠ f.sessions.length → List.lookup j ((f.sessions.length, x) :: xs) = xs.lookup j := fun e => by
    simp [List.lookup_cons, beq_false_of_ne e]
  have split : ∀ {j s}, (List.lookup j ((f.sessions.length, x) :: xs)).isSome → (f.sessions ++ [o])[j]?.join = some s →
      (xs.lookup j).isSome ∧ f.sessions[j]?.join = some s ∨ j = f.sessions.length ∧ o = some s := fun a e =>
    (join_append' e).imp_left fun e => ⟨look (join_lt e).ne ▸ a, e⟩
  have new : ∀ {s}, o = some s → ¬ f.started pre s.ref s.tag (pre s.req) := fun e y => by
    have := (h _ e).1; simp [Fn.fresh, y] at this
  exact { c with
    st := fun st j e => have ⟨a, b, s, d, z⟩ := c.st st j e
      ⟨a, (look (join_lt z).ne).trans b, s, d, join_append z⟩
    started := fun r t p e => by
      have := c.started r t p e
      simp only [Fn.started, List.any_append, Bool.or_eq_true] at this ⊢
      exact .inl this
    own := fun j y e => by
      by_cases z : j = f.sessions.length
      · subst z
        obtain rfl : x = y := by simpa using e
        refine ⟨by simp, fun s a => ?_⟩
        have a : o = some s := by simpa using a
        exact ⟨(h s a).2.1, (h s a).2.2, fun b => new a (c.started _ _ _ b)⟩
      · rw [look z] at e
        have := c.own j y e
        exact ⟨by simpa using this.1.le, fun s a => this.2 s (by rwa [List.getElem?_append_left this.1] at a)⟩
    apart := fun j j' s s' a₀ a₁ e₀ e₁ z => by
      rcases split a₀ e₀ with ⟨a, e⟩ | ⟨rfl, e⟩ <;> rcases split a₁ e₁ with ⟨a', e'⟩ | ⟨rfl, e'⟩
      · exact c.apart _ _ _ _ a a' e e' z
      · exact (new e' (started_iff.2 ⟨_, _, e, z⟩)).elim
      · exact (new e (started_iff.2 ⟨_, _, e', z.symm⟩)).elim
      · rfl
    gap := fun i t J a y => c.gap i t J a fun j hj => by
      obtain ⟨b, s, e, u, w, rfl, z⟩ := y j hj
      rcases split b e with ⟨b, e⟩ | ⟨-, e⟩
      · exact ⟨b, s, e, u, w, rfl, z⟩
      · have := (h s e).1
        have w : f.owner s.ref = some i := w
        have z : f.served pre i s.tag (pre s.req) := z
        simp [Fn.fresh, w, z] at this }

theorem answer (a) {τ τ'} (h : Gap f.corrupt (Res pre xs { f with answers := a :: f.answers }) τ τ') :
    Core pre T xs ks js { tix f τ with answers := a :: f.answers } { tix f' τ' with answers := a :: f'.answers } :=
  { c with answers := by rw [c.answers], gap := h }

/-- The ticket of a request of the layer is kept for its session. -/
theorem grant (i t r y) : Gap f.corrupt (Res pre xs { f with answers := ((i, t, r), y) :: f.answers })
    (f.grant pre 1 i t r).tickets (f'.grant pre 1 i t r).tickets := by
  classical
  intro i' t' J a h
  have old : ∀ j ∈ J, Res pre xs f i' t' j ∨ (i', t') = (i, t) ∧ ¬ f.served pre i t (pre r) ∧ (xs.lookup j).isSome ∧
      ∃ s, f.sessions[j]?.join = some s ∧ f.owner s.ref = some i ∧ s.tag = t ∧ pre s.req = pre r := fun j hj => by
    obtain ⟨b, s, e, o, w, z, v⟩ := h j hj
    by_cases d : f.served pre i' t' (pre s.req)
    · exact .inl ⟨b, s, e, o, w, z, d⟩
    · replace v : (i, t, pre r) = (i', t', pre s.req) := by
        simp only [Fn.served, List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at v d
        exact v.resolve_right d
      simp only [Prod.mk.injEq] at v
      obtain ⟨rfl, rfl, v⟩ := v
      exact .inr ⟨rfl, v ▸ d, b, s, e, w, z, v.symm⟩
  have key {s : Session} (w : f.owner s.ref = some i) : f.keys[i]?.join = some s.ref := by
    obtain ⟨_, e, -⟩ := List.idxOf?_eq_some_iff.1 w
    rw [List.getElem?_eq_getElem ‹_›, e]; rfl
  by_cases n : ∃ j ∈ J, ¬ Res pre xs f i' t' j
  · obtain ⟨j, hj, n⟩ := n
    obtain ⟨⟨⟩, ns, b, s, e, w, z, v⟩ := (old j hj).resolve_left n
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 b
    have g := c.gap i t (J.erase j) a fun k hk => (old k (Finset.mem_of_mem_erase hk)).resolve_right fun ⟨_, _, b', s', e', w', z', v'⟩ =>
      Finset.ne_of_mem_erase hk (c.apart _ _ _ _ b' b e' e (by
        rw [z, z', v, v', Option.some.inj ((key w').symm.trans (key w))]))
    have := Finset.card_erase_add_one hj
    have p : f.started pre s.ref t (pre r) := started_iff.2 ⟨j, s, e, by rw [z, v]⟩
    have p' : ¬ f'.started pre s.ref t (pre r) := z ▸ v ▸ ((c.own j x hx).2 s e).2.2
    simp only [Fn.grant, c.served, c.keys, key w, Option.any_some, p, p', ns]
    simp; omega
  · have g := c.gap i' t' J a fun j hj => by_contra fun x => n ⟨j, hj, x⟩
    simp only [Fn.grant, c.served, c.keys]
    split_ifs with u u' u' <;> try dsimp only
    · exact g
    · omega
    · refine (u ?_).elim
      simp only [Bool.or_eq_true, Option.any_eq_true] at u' ⊢
      exact u'.imp_right fun ⟨x, e, y⟩ => ⟨x, e, c.started _ _ _ y⟩
    · omega

omit c in
theorem set_join {l : List (Option Session)} {j k : ℕ} {s u : Session} (e : l[j]?.join = some s)
    (h : (l.set j (some { s with isOpen := false }))[k]?.join = some u) :
    k ≠ j ∧ l[k]?.join = some u ∨ k = j ∧ u = { s with isOpen := false } := by
  by_cases x : k = j
  · subst x; rw [List.getElem?_set_self (join_lt e)] at h; cases h; exact .inr ⟨rfl, rfl⟩
  · rw [List.getElem?_set_ne (Ne.symm x)] at h; exact .inl ⟨x, h⟩

omit c in
theorem started_set {j : ℕ} {s} (e : f.sessions[j]?.join = some s) :
    Fn.started pre { f with sessions := f.sessions.set j (some { s with isOpen := false }) } = f.started pre := by
  funext r t p
  refine Bool.eq_iff_iff.2 (started_iff.trans (Iff.trans ⟨?_, ?_⟩ started_iff.symm))
  · rintro ⟨k, u, a, b⟩
    rcases set_join e a with ⟨-, a⟩ | ⟨rfl, rfl⟩
    exacts [⟨k, u, a, b⟩, ⟨k, s, e, b⟩]
  · rintro ⟨k, u, a, b⟩
    by_cases x : k = j
    · subst x; cases e.symm.trans a
      exact ⟨k, { s with isOpen := false }, by dsimp only; rw [List.getElem?_set_self (join_lt e)]; rfl, b⟩
    · exact ⟨k, u, by dsimp only; rwa [List.getElem?_set_ne (Ne.symm x)], b⟩

/-- Closing a session in the copy, when the table does not hold it. -/
theorem closeLeft {j : ℕ} {s} (e : f.sessions[j]?.join = some s) (h : ∀ st k, T.IsSt st k → st.1 ≠ j) :
    Core pre T xs ks js { f with sessions := f.sessions.set j (some { s with isOpen := false }) } f' :=
  { c with
    st := fun st k a => have ⟨x, y, u, z, w⟩ := c.st st k a
      ⟨x, y, u, z, by dsimp only; rwa [List.getElem?_set_ne (h st k a).symm]⟩
    started := fun r t p a => by rw [started_set e]; exact c.started r t p a
    own := fun k x a => ⟨by simpa using (c.own k x a).1, fun u z => by
      rcases set_join e z with ⟨-, z⟩ | ⟨rfl, rfl⟩
      exacts [(c.own k x a).2 u z, (c.own k x a).2 s e]⟩
    apart := fun k k' u u' a a' z z' w => by
      rcases set_join e z with ⟨-, z⟩ | ⟨rfl, rfl⟩ <;> rcases set_join e z' with ⟨-, z'⟩ | ⟨x, rfl⟩
      exacts [c.apart _ _ _ _ a a' z z' w, c.apart _ _ _ s a a' z (x ▸ e) w, c.apart _ _ s _ a a' e z' w, x.symm]
    gap := fun i t J a y => c.gap i t J a fun k hk => by
      obtain ⟨b, u, z, o, w⟩ := y k hk
      rcases set_join e z with ⟨-, z⟩ | ⟨rfl, rfl⟩
      exacts [⟨b, u, z, o, w⟩, nomatch o] }

/-- Closing a session of the game. -/
theorem close {st j s} (h : T.IsSt st j) (e' : f'.sessions[j]?.join = some s) (e : f.sessions[st.1]?.join = some s) :
    Core pre (T.close j) xs ks js { f with sessions := f.sessions.set st.1 (some { s with isOpen := false }) }
      { f' with sessions := f'.sessions.set j (some { s with isOpen := false }) } := by
  have back : ∀ {u k}, (T.close j).IsSt u k → k ≠ j ∧ T.IsSt u k := fun {u k} a => by
    by_cases x : k = j
    · subst x
      have : k < T.sts.length := c.ns.1 ▸ join_lt e'
      simp [Tab.IsSt, Tab.close, this] at a
    · exact ⟨x, by rwa [Tab.IsSt, Tab.close, List.getElem?_set_ne (Ne.symm x)] at a⟩
  have d : Core pre (T.close j) xs ks js f { f' with sessions := f'.sessions.set j (some { s with isOpen := false }) } :=
    { c with
      ns := by simpa [Tab.close] using c.ns
      st := fun u k a => have ⟨x, y, v, z, w⟩ := c.st u k (back a).2
        ⟨x, y, v, by dsimp only; rwa [List.getElem?_set_ne (back a).1.symm], w⟩
      inj := fun _ _ _ _ a a' => c.inj _ _ _ _ (back a).2 (back a').2
      started := fun r t p a => c.started r t p (by rwa [started_set e'] at a)
      own := fun k x a => ⟨(c.own k x a).1, fun u z => by rw [started_set e']; exact (c.own k x a).2 u z⟩ }
  exact d.closeLeft e fun u k a x => (back a).1 (c.inj _ _ _ _ (back a).2 h x)

theorem rejected (n n') : Core pre T xs ks js { f with rejected := n } { f' with rejected := n' } := { c with }

theorem settle_some {ver s resp v is g} (h : f.settle pre ver s resp v = some (is, g)) :
    ∃ g', f'.settle pre ver s resp v = some (is, g') ∧ Core pre T xs ks js g g' := by
  rw [settle_eq] at h ⊢
  obtain ⟨ls, a, h⟩ := Option.bind_eq_some_iff.1 h
  rw [show labels f' s resp v = some ls by rw [← a]; simp only [labels, c.owner, c.answers], Option.bind_some]
  split_ifs at h ⊢
  obtain ⟨_, p, ⟨⟩⟩ := Option.map_eq_some_iff.1 h
  simp only [pays, c.owner, c.served, c.index] at p ⊢
  cases o : f.owner s.ref <;> simp only [o, Option.elim] at p ⊢
  · cases p; exact ⟨_, rfl, c⟩
  split_ifs at p ⊢
  · cases p; exact ⟨_, rfl, c⟩
  · obtain ⟨τ, τ', rfl, x, y⟩ := c.gap.spend c.corrupt p
    exact ⟨_, by rw [x]; rfl, c.tickets y⟩

theorem settle_none {ver s resp v} (h : f.settle pre ver s resp v = none) : f'.settle pre ver s resp none = none := by
  rw [settle_eq] at h ⊢
  simp only [labels, c.owner, c.answers] at h ⊢
  split_ifs at h ⊢ with a
  swap; · rfl
  obtain ⟨i, o, a⟩ := (Option.any_eq_true ..).1 a
  have : f.served pre i s.tag (pre s.req) := List.any_eq_true.2 ⟨_, of_decide_eq_true a, by simp⟩
  simp [pays, o, this] at h

/-- The layer's session is paid for outside too. -/
theorem settle_own {ver j x s resp v is g} (a : xs.lookup j = some x) (e : f.sessions[j]?.join = some s) (o : s.isOpen)
    (h : Fn.settle pre { f with sessions := f.sessions.set j (some { s with isOpen := false }) } ver s resp v = some (is, g)) :
    s.inputs = [x] ∧ ∃ y, is = [y] ∧ match y with
      | .own i => ∃ g', f'.spend i s.tag 1 = some g' ∧ Core pre T xs ks js g g'
      | _ => Core pre T xs ks js g f' := by
  classical
  have d := c.closeLeft e fun st k b z => by have := (c.st st k b).2.1; rw [z, a] at this; cases this
  have one := ((c.own j x a).2 s e).1
  refine ⟨one, ?_⟩
  rw [settle_eq] at h
  obtain ⟨ls, -, h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h with hl
  obtain ⟨l, rfl⟩ : ∃ l, ls = [l] := List.length_eq_one_iff.1 (by rw [hl.1, one]; rfl)
  clear hl
  obtain ⟨_, p, ⟨⟩⟩ := Option.map_eq_some_iff.1 h
  refine ⟨_, rfl, ?_⟩
  simp only [pays] at p
  generalize hf : ({ f with sessions := f.sessions.set j (some { s with isOpen := false }) } : Fn) = u at p d ⊢
  have uo : u.owner = f.owner := hf ▸ rfl
  rcases w : u.owner s.ref with _ | i <;> simp only [w, Option.elim] at p
  · cases p
    cases l <;> simp only [Fn.index, w, Option.elim] <;> exact d
  rcases l with _ | l
  · simp only [Fn.index, w, Option.elim]
    split_ifs at p with sv
    · cases p
      by_cases cor : i ∈ f'.corrupt
      · exact ⟨f', if_pos cor, d⟩
      have cor' : i ∉ f.corrupt := c.corrupt ▸ cor
      have mine : Res pre xs f i s.tag j := ⟨by rw [a]; rfl, s, e, o, uo ▸ w, rfl, by subst hf; exact sv⟩
      have pos := c.gap i s.tag {j} cor' (by simpa using mine)
      refine ⟨_, (if_neg cor).trans (if_neg (by simp at pos; omega)), d.tickets (τ := g.tickets) fun i' t' J b y => ?_⟩
      subst hf
      have old : ∀ k ∈ J, k ≠ j ∧ Res pre xs f i' t' k := fun k hk => by
        obtain ⟨b, z, q, r, rest⟩ := y k hk
        rcases set_join e q with ⟨n, q⟩ | ⟨rfl, rfl⟩
        exacts [⟨n, b, z, q, r, rest⟩, nomatch r]
      split
      · rename_i z; cases z
        have := c.gap i s.tag (insert j J) cor' (by simpa using ⟨mine, fun k hk => (old k hk).2⟩)
        rw [Finset.card_insert_of_notMem fun z => (old j z).1 rfl] at this
        dsimp only; omega
      · exact c.gap i' t' J b fun k hk => (old k hk).2
    · obtain ⟨τ, τ', rfl, x, y⟩ := d.gap.spend d.corrupt p
      exact ⟨_, x, d.tickets y⟩
  · simp only [Fn.index]
    split_ifs at p
    · cases p; exact d
    · have : u.spend i s.tag 0 = some u := by simp [Fn.spend]
      cases this.symm.trans p; exact d
end Core

end Sylvanite.Pw.Behind

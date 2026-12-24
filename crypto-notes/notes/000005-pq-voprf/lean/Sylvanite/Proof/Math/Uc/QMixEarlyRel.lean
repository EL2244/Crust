import Sylvanite.Proof.Math.Uc.QMixEarlyDefs
/-! The two sides of the wrapper agree until a reference is named early. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc.Early
open Quantum Model Scheme
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak α τ : Type} {free : Q → Prop} {S : Scheme Q R Leak}
  [DecidableEq Q] {H : ∀ q, R q}

/-- The entry that a number outside, or a value inside, stands for. -/
def dec {A B : Type} (f : A → B) (l : List (Option A)) (h : Option (ℕ ⊕ B)) : Option B :=
  h.bind (Sum.elim (fun j => l[j]?.join.map f) some)

/-- The numbers outside are in use. -/
def Used {A B : Type} (l : List (Option A)) (hs : List (Option (ℕ ⊕ B))) : Prop :=
  ∀ j, some (.inl j) ∈ hs → l[j]?.join.isSome

section lists
variable {A B : Type} {f : A → B} {l : List (Option A)} {hs : List (Option (ℕ ⊕ B))}

theorem lt_of_join {j} (h : l[j]?.join.isSome) : j < l.length := by
  by_contra e; rw [List.getElem?_eq_none (by omega)] at h; cases h

theorem Used.map_append (h : Used l hs) (x) : hs.map (dec f (l ++ [x])) = hs.map (dec f l) :=
  List.map_congr_left fun y hy => by
    rcases y with _ | j | b <;> try rfl
    simp [dec, List.getElem?_append_left (lt_of_join (h j hy))]

theorem Used.out (h : Used l hs) (x : Option A) {γ} (y : Option γ) (e : y.isSome = x.isSome) :
    Used (l ++ [x]) (hs ++ [y.map fun _ => .inl l.length]) := fun j hj => by
  rcases List.mem_append.1 hj with hj | hj
  · rw [List.getElem?_append_left (lt_of_join (h j hj))]; exact h j hj
  · cases y <;> cases x <;> simp_all

theorem dec_out (x : Option A) {γ} (y : Option γ) (e : y.isSome = x.isSome) :
    dec f (l ++ [x]) (y.map fun _ => .inl l.length) = x.map f := by
  cases y <;> cases x <;> simp_all [dec]

theorem Used.inside (h : Used l hs) (y : Option B) : Used l (hs ++ [y.map .inr]) := fun j hj => by
  rcases List.mem_append.1 hj with hj | hj
  · exact h j hj
  · cases y <;> simp at hj

theorem dec_inside (y : Option B) : dec f l (y.map .inr) = y := by cases y <;> rfl

theorem get_dec {l' : List (Option B)} (e : l' = hs.map (dec f l)) (k : ℕ) :
    l'[k]?.join = dec f l hs[k]?.join := by
  subst e; rw [List.getElem?_map]; rcases hs[k]? with _ | _ | _ <;> rfl

theorem mem_of_join {γ} {hs : List (Option γ)} {k : ℕ} {x} (h : hs[k]?.join = some x) :
    hs[k]? = some (some x) := by
  rcases e : hs[k]? with _ | _ | _ <;> simp_all

variable {l' : List (Option B)}

theorem snoc_inside (e : l' = hs.map (dec f l)) (y : Option B) :
    l' ++ [y] = (hs ++ [y.map Sum.inr]).map (dec f l) := by simp [e, dec_inside]

theorem snoc_out (e : l' = hs.map (dec f l)) (h : Used l hs) (x : Option A) {γ} (y : Option γ)
    (a : y.isSome = x.isSome) {n} (hn : n = l.length) :
    l' ++ [x.map f] = (hs ++ [y.map fun _ => Sum.inl n]).map (dec f (l ++ [x])) := by
  rw [List.map_append, h.map_append, e, hn, List.map_singleton, dec_out _ _ a]

theorem set_inside (e : l' = hs.map (dec f l)) (j : ℕ) (y : B) :
    l'.set j (some y) = (hs.set j (some (.inr y))).map (dec f l) := by rw [List.map_set, e]; rfl

theorem set_out (e : l' = hs.map (dec f l)) {j j' : ℕ} (hj : hs[j]?.join = some (.inl j'))
    (lt : j' < l.length) (inj : ∀ i : ℕ, hs[i]? = some (some (.inl j')) → j = i) (x : A) :
    l'.set j (some (f x)) = hs.map (dec f (l.set j' (some x))) := by
  rw [e]
  refine List.ext_getElem? fun i => ?_
  by_cases ij : j = i
  · subst ij
    rw [List.getElem?_set_self (by simpa using lt_of_join (Option.isSome_iff_exists.2 ⟨_, hj⟩)),
      List.getElem?_map, mem_of_join hj]
    simp [dec, lt]
  · rw [List.getElem?_set_ne ij, List.getElem?_map, List.getElem?_map]
    rcases e' : hs[i]? with _ | _ | i' | b <;> try rfl
    have : j' ≠ i' := fun a => ij (inj _ (a ▸ e'))
    simp [dec, List.getElem?_set_ne this]

theorem of_set_inside {j i i' : ℕ} {y : B} (a : (hs.set j (some (.inr y)))[i]? = some (some (.inl i'))) :
    hs[i]? = some (some (.inl i')) := by
  rw [List.getElem?_set] at a
  split_ifs at a <;> simp_all
end lists

structure Rel (ks : List S.Minted) (l : Left S) (r : Right S) : Prop where
  keys : r.2.1.keys = ks.map Prod.snd
  early : r.1.early = false
  live : r.1.live = l.2.keys.map (·.map fun k => (k.2, S.ref k.1))
  ghost : l.1.2.1 = l.2.keys.map Option.isSome
  labels : ∀ x, x ∈ r.1.labels ↔ x ∈ l.2.labels
  same : ∀ (i : ℕ) k, l.2.keys[i]? = some (some k) → r.2.1.keys[i]? = some (some k)
  loads : r.1.loads = r.2.2.keys.length
  starts : r.1.starts = r.2.2.sessions.length
  held : l.1.1.keys = r.1.held.map (dec id r.2.2.keys)
  heldU : Used r.2.2.keys r.1.held
  sess : l.1.1.sessions.map (·.map Prod.snd) = r.1.sessions.map (dec Prod.snd r.2.2.sessions)
  sessU : Used r.2.2.sessions r.1.sessions
  inj : ∀ (j₁ j₂ j : ℕ), r.1.sessions[j₁]? = some (some (.inl j)) →
    r.1.sessions[j₂]? = some (some (.inl j)) → j₁ = j₂
  rejected : r.1.rejected = l.1.1.rejected
  valid : ∀ x, x ∈ l.1.1.valid.map Prod.fst ↔
    if x ∈ Inside.refs (shown S ks) then x ∈ r.2.2.valid.map Prod.fst else x ∈ r.1.valid

variable {u : ℕ} {ks : List S.Minted} {lim : ℕ∞}

variable (S) in
/-- pre, at the type of the servers of S. -/
noncomputable def pre' (ks : List S.Minted) :
    ∀ q : Srv, S.Servers → Comp Q R (q.Ans Leak × S.Servers) := pre S ks

theorem pre'_of {q : Srv} (h : q.wKey + q.wSession + q.wFinish = 0) (s) :
    pre' S ks q s = S.servers q s := by
  obtain ⟨l, _, _, _⟩ := s
  cases q with
  | corrupt i | upkeep i | eval i | value i | check i =>
    delta pre' pre
    unfold preset servers onKey
    dsimp only
    rcases e : l[i]? with _ | _ | _ <;> erw [e] <;> rfl
  | _ => simp [Srv.wKey, Srv.wSession, Srv.wFinish] at h

theorem bad_stays (q : Call free) (s : Left S) (h : Bad S u ks s) :
    ∀ o ∈ ((left S (pre' S ks) lim q s).eval H).support, Bad S u ks o.2 := by
  have sv : ∀ (q : Srv) o, o ∈ ((pre' S ks q s.2).eval H).support → s.2.keys.length ≤ o.2.keys.length :=
    fun q o ho => by exact (Nat.le_add_right ..).trans (early_length (S := S.fresh) ho).ge
  intro o ho
  cases q <;> simp only [left, eval_map, PMF.mem_support_map_iff] at ho <;> obtain ⟨x, hx, rfl⟩ := ho
  case hash => exact h
  case cli c =>
    refine h.imp id fun ⟨i, x, k, a, b, e, he, d⟩ => ⟨i, x, k, a, b, e, ?_, d⟩
    cases c <;> simp [note, he]
  all_goals exact h.imp (·.trans_le (sv _ _ hx)) id

/-- The goal of one call. -/
abbrev Goal (u : ℕ) (ks : List S.Minted) {γ} (o : γ × Left S) (o' : γ × Right S) : Prop :=
  Bad S u ks o.2 ∨ False ∨ (o.1 = o'.1 ∧ Rel ks o.2 o'.2)

theorem good {γ} {o : γ × Left S} {o' : γ × Right S} (h : o.1 = o'.1 ∧ Rel ks o.2 o'.2) :
    Lift (Goal u ks) 0 (PMF.pure o) (PMF.pure o') := Lift.pure (Φ := Goal u ks) (.inr (.inr h))

theorem bad {γ} {o : γ × Left S} {o' : γ × Right S}
    (h : ∃ i x k, ks[i]? = some x ∧ x.2 = some k ∧ Named i (S.ref k.1) o.2.1.2) :
    Lift (Goal u ks) 0 (PMF.pure o) (PMF.pure o') := Lift.pure (Φ := Goal u ks) (.inl (.inr h))

variable {l : Left S} {r : Right S}

theorem on_key (h : Rel ks l r) {γ} (i : ℕ) (d : γ) (c : S.SK → Bytes → Comp Q R γ) :
    Lift (Goal u ks) 0 (((fun o => (o.1, l.1, o.2)) <$> S.onKey l.2 i d c).eval H)
      ((if (r.1.live.getD i none).isSome then
        (fun o => (o.1, r.1, o.2, r.2.2)) <$> S.onKey r.2.1 i d c else pure (d, r)).eval H) := by
  unfold onKey
  rw [h.live]
  rcases e : l.2.keys[i]? with _ | _ | k
  · simp [List.getD, e, PMF.pure_map]; exact good (o := (d, l)) (o' := (d, r)) ⟨rfl, h⟩
  · simp [List.getD, e, PMF.pure_map]; exact good (o := (d, l)) (o' := (d, r)) ⟨rfl, h⟩
  · simp only [List.getD, List.getElem?_map, e, h.same _ _ e, Option.map_some, Option.getD_some,
      Option.isSome_some, if_true, Functor.map_map, eval_map]
    exact .of_map _ _ _ fun _ _ => .inr (.inr ⟨rfl, h⟩)

theorem preset_key {ks : ℕ → Option S.Minted} {src s m x} (hm : ks s.keys.length = some m)
    (hx : x ∈ ((S.preset ks (.key src) s).eval H).support) :
    (src.any (· ∈ s.labels) ∧ x = (([], none), { s with keys := s.keys ++ [none] })) ∨
    (¬ src.any (· ∈ s.labels) ∧ ∃ ms, x = (([m.1], m.2.map fun k => (k.2, S.ref k.1)),
      { s with keys := s.keys ++ [m.2], masters := ms, labels := src.toList ++ s.labels })) := by
  rcases src with _ | ⟨j, lb⟩
  · simp [preset, newSeed, hm] at hx
    obtain ⟨_, -, rfl⟩ := hx
    exact .inr ⟨by simp, _, rfl⟩
  · by_cases e : (j, lb) ∈ s.labels
    · simp [preset, newSeed, e] at hx
      exact .inl ⟨by simpa using e, hx⟩
    · simp [preset, newSeed, e, hm] at hx
      obtain ⟨_, _, -, _, -, rfl⟩ := hx
      exact .inr ⟨by simpa using e, _, rfl⟩

theorem step_key (h : Rel ks l r) (hk : ks.length = u) (src) :
    Lift (Goal u ks) 0 ((left S (free := free) (pre' S ks) lim (.key src) l).eval H)
      ((right S (free := free) (shown S ks) lim (.key src) r).eval H) := by
  simp only [right, pure_def, eval_pure]
  rw [← PMF.bind_const ((left S (free := free) (pre' S ks) lim (.key src) l).eval H) (PMF.pure _),
    ← PMF.bind_pure ((left S (free := free) (pre' S ks) lim (.key src) l).eval H), PMF.bind_bind]
  simp only [PMF.pure_bind]
  refine Lift.bind_same _ fun o ho => .pure ?_
  simp only [left, eval_map, PMF.mem_support_map_iff] at ho
  obtain ⟨x, hx, rfl⟩ := ho
  by_cases hu : u ≤ l.2.keys.length
  · refine .inl (.inl ?_)
    exact (Nat.lt_succ_of_le hu).trans_le (early_length (S := S.fresh) hx).ge
  have len : r.1.live.length = l.2.keys.length := by rw [h.live, List.length_map]
  obtain ⟨m, hm⟩ : ∃ m, ks[l.2.keys.length]? = some m := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have fin : ∀ (k : Option (S.SK × Bytes)) (sv : S.Servers), (k = none ∨ k = m.2) →
      sv.keys = l.2.keys ++ [k] → (∀ y, y ∈ src.toList ++ r.1.labels ↔ y ∈ sv.labels) →
      Rel ks ((l.1.1, l.1.2.1 ++ [(k.map fun k => (k.2, S.ref k.1)).isSome], l.1.2.2), sv)
        ({ r.1 with live := r.1.live ++ [k.map fun k => (k.2, S.ref k.1)]
                    labels := src.toList ++ r.1.labels }, r.2) := fun k sv a b c =>
    { h with
      live := by simp [b, h.live]
      ghost := by simp [b, h.ghost]
      labels := c
      same := fun i y e => by
        rw [b] at e
        rcases Nat.lt_trichotomy i l.2.keys.length with g | rfl | g
        · rw [List.getElem?_append_left g] at e; exact h.same _ _ e
        · simp only [List.getElem?_concat_length, Option.some.injEq] at e
          rw [h.keys, List.getElem?_map, hm]
          rcases a with rfl | rfl
          · cases e
          · simp [e]
        · rw [List.getElem?_eq_none (by simp; omega)] at e; cases e }
  have gd : (shown S ks).getD r.1.live.length ([], none) = ([m.1], m.2.map fun k => (k.2, S.ref k.1)) := by
    simp [shown, List.getD, len, hm]
  refine .inr (.inr ?_)
  have eq : src.any (· ∈ r.1.labels) = src.any (· ∈ l.2.labels) := by simp only [h.labels]
  rcases preset_key (S := S.fresh) hm hx with ⟨e, rfl⟩ | ⟨e, ms, rfl⟩
  · rw [if_pos (eq.trans e)]
    refine ⟨rfl, fin none _ (.inl rfl) rfl fun y => ?_⟩
    rw [List.mem_append, h.labels]
    refine or_iff_right_of_imp fun a => ?_
    obtain rfl : src = some y := by simpa using a
    exact of_decide_eq_true e
  · rw [if_neg (fun a => e (eq.symm.trans a)), gd]
    exact ⟨rfl, fin m.2 _ (.inr rfl) rfl fun y => by rw [List.mem_append, h.labels]; exact List.mem_append.symm⟩

theorem step_full (hL : Laws S H) (h : Rel ks l r) (pk ref) :
    Lift (Goal u ks) 0 ((left S (free := free) (pre' S ks) lim (.cli (.load (.full pk ref))) l).eval H)
      ((right S (free := free) (shown S ks) lim (.cli (.load (.full pk ref))) r).eval H) := by
  obtain ⟨⟨lk, o⟩, ho⟩ := hL.validate pk ref
  simp only [left, right, Scheme.clients, eval_map, eval_bind, show (S.validate pk ref).eval H = _ from ho,
    PMF.pure_bind, pure_def, eval_pure, PMF.pure_map]
  rcases o with _ | ck
  · exact good (⟨rfl, { h with
      held := by simp [h.held, dec]
      heldU := h.heldU.inside none
      valid := by simpa using h.valid }⟩)
  dsimp only
  split_ifs with a b
  · have := hL.repin _ _ _ _ ho
    simp only [pass, fwd, parties, Scheme.clients, eval_map, eval_bind,
      show (S.validate pk (some (S.cref ck))).eval H = _ from this,
      PMF.pure_bind, pure_def, eval_pure, PMF.pure_map]
    refine good (⟨rfl, { h with
      loads := by simp [h.loads]
      held := ?_
      heldU := h.loads ▸ h.heldU.out (some ck) (some (S.cref ck)) rfl
      valid := fun x => ?_ }⟩)
    · simp only [List.map_append, h.heldU.map_append, h.held, h.loads, List.map_singleton]
      simp [dec]
    · have := h.valid x
      split_ifs at this ⊢ with c
      · simp only [List.map_append, List.mem_append, this]
      · simp only [List.map_append, List.mem_append, this]
        exact or_iff_left fun e => c (by simp at e; exact e ▸ a)
  · refine bad ?_
    simp only [Inside.refs, shown, List.mem_filterMap, List.mem_map] at a
    obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := a
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
    rcases e' : x.2 with _ | k <;> simp [e'] at e
    refine ⟨i, x, k, hi, e', (S.cref ck, l.1.2.1), by simp [note], e.symm, fun g => b ?_⟩
    rw [h.ghost, List.getElem?_map] at g
    rcases e₂ : l.2.keys[i]? with _ | _ | k' <;> simp [e₂] at g
    have := h.same _ _ e₂
    rw [h.keys, List.getElem?_map, hi] at this
    simp only [Option.map_some, e', Option.some.injEq] at this
    subst this
    rw [h.live, List.any_map, List.any_eq_true]
    exact ⟨_, List.mem_of_getElem? e₂, by simp [e]⟩
  · refine good (⟨rfl, { h with
      held := by simp [h.held, dec]
      heldU := h.heldU.inside (some ck)
      valid := fun x => ?_ }⟩)
    have := h.valid x
    split_ifs at this ⊢ with c
    · simp only [List.map_append, List.mem_append, this]
      exact or_iff_left fun e => a (by simp at e; exact e ▸ c)
    · simp only [List.map_append, List.mem_append, this]; simp [or_comm]

theorem step_short (h : Rel ks l r) (sh ref) :
    Lift (Goal u ks) 0 ((left S (free := free) (pre' S ks) lim (.cli (.load (.short sh ref))) l).eval H)
      ((right S (free := free) (shown S ks) lim (.cli (.load (.short sh ref))) r).eval H) := by
  have v := h.valid ref
  have out : ∀ o : Option S.CK, l.1.1.keys ++ [o] = (r.1.held ++
      [(o.map S.cref).map fun _ => Sum.inl r.1.loads]).map (dec id (r.2.2.keys ++ [o])) := fun o => by
    rw [List.map_append, h.heldU.map_append, h.held, h.loads, List.map_singleton,
      dec_out _ _ (by simp), Option.map_id_fun, id]
  simp only [left, right, pass, fwd, parties, Scheme.clients]
  by_cases a : ref ∈ Inside.refs (shown S ks) <;> simp only [a, if_true, if_false] at v ⊢
  · by_cases b : ref ∈ l.1.1.valid.map Prod.fst
    · simp only [b, v.1 b, not_true, if_false, eval_map, eval_bind, pure_def, eval_pure, PMF.map_bind,
        PMF.pure_map]
      exact .bind_same _ fun o _ => good (⟨rfl, { h with
        loads := by simp [h.loads]
        held := out o.2
        heldU := h.loads ▸ h.heldU.out o.2 _ (by simp) }⟩)
    · simp only [b, v.not.1 b, not_false_iff, if_true, eval_map, pure_def, eval_pure, PMF.pure_map]
      exact good (⟨rfl, { h with
        loads := by simp [h.loads]
        held := out none
        heldU := h.loads ▸ h.heldU.out none (none : Option Bytes) rfl }⟩)
  · by_cases b : ref ∈ l.1.1.valid.map Prod.fst
    · simp only [b, v.1 b, not_true, if_false, map_def, eval_bind, pure_def, eval_pure, PMF.bind_bind,
        PMF.pure_bind]
      exact .bind_same _ fun o _ => good (⟨rfl, { h with
        held := by simp [h.held, dec_inside]
        heldU := h.heldU.inside o.2 }⟩)
    · simp only [b, v.not.1 b, not_false_iff, if_true, eval_map, pure_def, eval_pure, PMF.pure_map]
      exact good (⟨rfl, { h with
        held := by simp [h.held, dec]
        heldU := h.heldU.inside none }⟩)

theorem inj_append {B} {hs : List (Option (ℕ ⊕ B))} {y}
    (h : ∀ j₁ j₂ j : ℕ, hs[j₁]? = some (some (.inl j)) → hs[j₂]? = some (some (.inl j)) → j₁ = j₂)
    (hy : ∀ j, y = some (.inl j) → some (.inl j) ∉ hs) (j₁ j₂ j : ℕ)
    (a : (hs ++ [y])[j₁]? = some (some (.inl j))) (b : (hs ++ [y])[j₂]? = some (some (.inl j))) :
    j₁ = j₂ := by
  have c : ∀ i : ℕ, (hs ++ [y])[i]? = some (some (.inl j)) →
      hs[i]? = some (some (.inl j)) ∨ (i = hs.length ∧ y = some (.inl j)) := fun i e => by
    rcases Nat.lt_trichotomy i hs.length with g | rfl | g
    · rw [List.getElem?_append_left g] at e; exact .inl e
    · exact .inr ⟨rfl, by simpa using e⟩
    · rw [List.getElem?_eq_none (by simp; omega)] at e; cases e
  rcases c _ a with a | a <;> rcases c _ b with b | b
  · exact h _ _ _ a b
  · exact absurd (List.mem_of_getElem? a) (hy _ b.2)
  · exact absurd (List.mem_of_getElem? b) (hy _ a.2)
  · rw [a.1, b.1]

theorem step_start (h : Rel ks l r) (k t xs) :
    Lift (Goal u ks) 0 ((left S (free := free) (pre' S ks) lim (.cli (.start k t xs)) l).eval H)
      ((right S (free := free) (shown S ks) lim (.cli (.start k t xs)) r).eval H) := by
  have g := get_dec h.held k
  simp only [left, right, fwd, parties, Scheme.clients]
  rcases e : r.1.held[k]?.join with _ | k' | ck <;> rw [e] at g
  · have : ∀ ck, l.1.1.keys[k]? ≠ some (some ck) := fun ck a => by rw [a] at g; cases g
    split
    · exact absurd ‹_› (this _)
    simp only [eval_map, pure_def, eval_pure, PMF.pure_map]
    exact good (⟨rfl, { h with
      sess := List.map_append.trans (snoc_inside h.sess none)
      sessU := h.sessU.inside none
      inj := inj_append h.inj (by simp) }⟩)
  · obtain ⟨ck, c⟩ := Option.isSome_iff_exists.1 (h.heldU k' (List.mem_of_getElem? (mem_of_join e)))
    simp only [dec, Option.bind_some, Sum.elim_inl, c, Option.map_some, id] at g
    simp only [mem_of_join g, mem_of_join c, map_def, eval_bind, pure_def, eval_pure, PMF.bind_bind,
      PMF.pure_bind]
    refine .bind_same _ fun o _ => good (⟨rfl, { h with
      starts := by simp [h.starts]
      sess := ?_
      sessU := h.starts ▸ h.sessU.out _ _ (by simp)
      inj := inj_append h.inj fun j a b => ?_ }⟩)
    · exact List.map_append.trans (snoc_out h.sess h.sessU _ _ (by simp) h.starts)
    · have := lt_of_join (h.sessU j b)
      rcases o with ⟨_, _ | _⟩ <;> simp [h.starts] at a
      omega
  · simp only [mem_of_join (show _ = some ck from g), map_def, eval_bind, pure_def, eval_pure,
      PMF.bind_bind, PMF.pure_bind]
    refine .bind_same _ fun o _ => good (⟨rfl, { h with
      sess := ?_
      sessU := ?_
      inj := inj_append h.inj fun j a => ?_ }⟩)
    all_goals rcases o with ⟨_, _ | o⟩
    · exact List.map_append.trans (snoc_inside h.sess none)
    · exact List.map_append.trans (snoc_inside h.sess (some o.2))
    · exact h.sessU.inside none
    · exact h.sessU.inside (some o.2)
    · cases a
    · cases a

theorem step_finish (h : Rel ks l r) (j resp) :
    Lift (Goal u ks) 0 ((left S (free := free) (pre' S ks) lim (.cli (.finish j resp)) l).eval H)
      ((right S (free := free) (shown S ks) lim (.cli (.finish j resp)) r).eval H) := by
  have g := get_dec h.sess j
  have un : ∀ st, (l.1.1.sessions.map (·.map Prod.snd))[j]?.join = some st →
      ∃ a, l.1.1.sessions[j]? = some (some (a, st)) := fun st e => by
    rw [List.getElem?_map] at e
    rcases e' : l.1.1.sessions[j]? with _ | _ | x <;> simp [e'] at e
    exact ⟨x.1, by rw [← e]⟩
  simp only [left, right, fwd, parties, Scheme.clients]
  rcases e : r.1.sessions[j]?.join with _ | j' | st <;> replace g := g.trans (congrArg _ e)
  · have : ∀ a, l.1.1.sessions[j]? ≠ some (some a) := fun ck a => by
      simp only [List.getElem?_map, a] at g; cases g
    split
    · exact absurd ‹_› (this _)
    simp only [eval_map, pure_def, eval_pure, PMF.pure_map]
    exact good (⟨rfl, h⟩)
  · obtain ⟨⟨a', st⟩, c⟩ :=
      Option.isSome_iff_exists.1 (h.sessU j' (List.mem_of_getElem? (mem_of_join e)))
    obtain ⟨a, g⟩ := un st (g.trans (congrArg (Option.map Prod.snd) c))
    simp only [g, mem_of_join c, h.rejected, top_le_iff, ENat.natCast_ne_top, if_false]
    split_ifs
    · simp only [eval_map, pure_def, eval_pure, PMF.pure_map]
      exact good (⟨rfl, h⟩)
    simp only [map_def, eval_bind, pure_def, eval_pure, PMF.bind_bind, PMF.pure_bind]
    have lt := lt_of_join (Option.isSome_iff_exists.2 ⟨_, c⟩)
    refine .bind_same _ fun o _ => good (⟨rfl, { h with
      starts := by simp [h.starts]
      sess := ?_
      sessU := fun i hi => ?_
      rejected := rfl }⟩)
    · exact List.map_set.trans (set_out h.sess e lt (fun i => h.inj _ _ _ (mem_of_join e)) (a', o.2))
    · dsimp only
      by_cases ij : j' = i
      · subst ij; simp [lt]
      · rw [List.getElem?_set_ne ij]; exact h.sessU i hi
  · obtain ⟨a, g⟩ := un _ g
    simp only [g, h.rejected]
    split_ifs
    · simp only [eval_map, pure_def, eval_pure, PMF.pure_map]
      exact good (⟨rfl, h⟩)
    simp only [map_def, eval_bind, pure_def, eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine .bind_same _ fun o _ => good (⟨rfl, { h with
      sess := List.map_set.trans (set_inside h.sess j o.2)
      sessU := fun i hi => ?_
      inj := fun a b c x y => h.inj a b c (of_set_inside x) (of_set_inside y)
      rejected := rfl }⟩)
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hi
    exact h.sessU i (List.mem_of_getElem? (of_set_inside hn))

variable {M : Model Q R} (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ)

theorem left_right (h : Laws S H) {u : ℕ} {ks : List S.Minted} (hk : ks.length = u) (lim : ℕ∞)
    (Z : Env M free Leak α) :
    Lift (fun o o' => Bad S u ks o.2 ∨ (o.1 = o'.1 ∧ o'.2.1.early = false)) 0
      ((M.at H e t).run (serve (left S (pre S ks) lim) Z (({}, [], []), {})))
      ((M.at H e t).run (serve (right S (shown S ks) lim) Z ({}, { keys := ks.map Prod.snd }, {}))) := by
  refine (serve_until_bad e t (h := left S (pre' S ks) lim) (Rel ks) (Bad S u ks) (fun _ => False) bad_stays (by simp)
    (fun q l r a _ _ => ?_) Z ?_).mono
    (fun _ _ x => x.imp_right fun y => (y.resolve_left id).imp_right (·.early)) le_rfl
  · rcases q with q | src | i | i | i | i | i | (_ | _) | _ | _
    · simp only [left, right, eval_map]
      exact .of_map _ _ _ fun _ _ => .inr (.inr ⟨rfl, a⟩)
    · exact step_key a hk src
    iterate 5
      simp only [left, right, live, fwd, parties, Functor.map_map]
      rw [pre'_of rfl]
      simp only [servers]
      exact on_key a i _ _
    exacts [step_full h a _ _, step_short a _ _, step_start a _ _ _, step_finish a _ _]
  · constructor <;> first | rfl | simp [Used]

end Sylvanite.Final.Uc.Early

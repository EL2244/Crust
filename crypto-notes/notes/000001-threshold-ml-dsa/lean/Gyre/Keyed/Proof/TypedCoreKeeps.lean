import Gyre.Keyed.Proof.TypedCoreApart
/-! # The record keeps its form through each small step -/
noncomputable section
namespace Gyre.Keyed.Typed
open Common Gyre.Circuit Gyre.Engine Classical Finset Typed.Core
variable {p : Setup} {π : Primitives} {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
  {c : Core p π} {γ γ' : Party p → Ext Fq}

/-! ## Two inputs with one meaning -/
theorem sized_length (c : Core p π) (k : ℕ) : (c.sized k).seen.length = k := List.length_replicate
theorem number_some {task i m n} (hi : i ∉ p.C) (h : c.number task i m = some n) : c.get m.1 = some (.nonce n i task m.2) := by
  obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 ((if_neg hi).symm.trans h)
  cases y <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at e
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := e; exact hy
/-- The kind of meaning that an input can have, and the kind of a meaning. -/
def kindIn : In p π → ℕ
  | .hash (.parcel _) => 0 | .hash (.list ..) => 1 | .hash (.first ..) => 2 | .hash (.next ..) => 3 | .hash (.name ..) => 4
  | .hash (.body _) => 5 | .hash (.matrix _) => 6 | .hash (.key ..) => 7 | .hash (.task ..) => 8 | .hash (.gamma ..) => 9
  | .hash (.statement ..) => 10 | .hash (.group ..) => 11 | _ => 12
def kindOut : Meaning p π → ℕ
  | .parcel _ => 0 | .batch .. => 1 | .script _ V => if V.rest = [] then 2 else 3 | .label _ => 4 | .body _ => 5 | .matrix _ => 6
  | .key .. => 7 | .task _ => 8 | .dealing .. => 9 | .claim .. => 10 | .group .. => 11 | .nonce .. => 12
theorem Core.Meant.kind {x : In p π} {m} (h : c.Meant mat Γ H E γ x m) : kindIn x = kindOut m := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | y | _
  case nonce => obtain ⟨_, rfl⟩ := h; rfl
  case hash =>
    cases y <;> simp only [Core.Meant] at h
    case task => obtain ⟨_, rfl⟩ := h; rfl
    case list => obtain ⟨_, _, rfl⟩ := h; rfl
    case gamma => obtain ⟨_, _, _, _, rfl⟩ := h; rfl
    case first => obtain ⟨_, _, _, _, rfl⟩ := h; rfl
    case next => obtain ⟨_, _, _, rfl⟩ := h; simp [kindIn, kindOut, Script.push]
    case group => obtain ⟨_, _, _, rfl⟩ := h; rfl
    case name => obtain ⟨_, _, _, _, _, _, _, rfl⟩ := h; rfl
    case statement => obtain ⟨_, _, _, rfl, _⟩ := h; rfl
    all_goals subst h; rfl
  all_goals exact h.elim
theorem Core.Meant.nonce {x : In p π} {n i task ek} (h : c.Meant mat Γ H E γ x (.nonce n i task ek)) :
    x = .nonce n i task ek ∧ ∀ y ∈ c.means, ∀ i task ek, y.2 ≠ .nonce n i task ek := by
  have k := h.kind
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | y | _
  case nonce => obtain ⟨a, e⟩ := h; cases e; exact ⟨rfl, a⟩
  case hash => cases y <;> first | exact h.elim | simp [kindIn, kindOut] at k
  all_goals exact h.elim
theorem Core.Meant.batch {x : In p π} {b o} (h : c.Meant mat Γ H E γ x (.batch b o)) :
    ∃ task M, x = .hash (.list task M o) ∧ c.members task M o = some b.2 := by
  have k := h.kind
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | y | _
  case hash =>
    cases y <;> simp only [kindIn, kindOut, OfNat.ofNat_ne_one, zero_ne_one] at k
    obtain ⟨_, a, e⟩ := h; cases e; exact ⟨_, _, rfl, a⟩
  all_goals simp [kindIn, kindOut] at k

variable [Inhabited π.kem.CT]
/-- A list with a corrupt member carries its number. One with honest members alone is read off their nonces. -/
theorem Apart.members (A : Apart c) {task task'} {M M' : Hellos p π} {o o' k k' b} (h : (c.sized k).members task M o = some b)
    (h' : (c.sized k').members task' M' o' = some b) : In.hash (.list task M o) = .hash (.list task' M' o') ∨ k = k' := by
  simp only [members_eq, Option.ite_none_right_eq_some, Option.some.injEq] at h h'
  obtain ⟨⟨⟨i₀, some₀⟩, free, all⟩, rfl⟩ := h
  obtain ⟨⟨-, free', all'⟩, e⟩ := h'
  have twin : ∀ i, (∀ m ∈ M i, ∃ m' ∈ M' i, (c.sized k).number task i m = (c.sized k').number task' i m') ∧ (M i = none → M' i = none) := by
    intro i
    have ei := congrFun e i
    rcases a : M i with _ | m <;> rcases a' : M' i with _ | m' <;> simp only [a, a', Option.bind_none, Option.bind_some] at ei
    · simp
    · simpa [ei] using all' i m' a'
    · simpa [← ei] using all i m a
    · simpa using ei.symm
  by_cases hC : ∃ i ∈ p.C, (M i).isSome
  · obtain ⟨i, hi, a⟩ := hC
    obtain ⟨m, a⟩ := Option.isSome_iff_exists.1 a
    obtain ⟨m', -, e⟩ := (twin i).1 m a
    exact .inr (by simpa [Core.number, hi, sized_length] using e)
  have same : ∀ i, ∀ m ∈ M i, M' i = some m ∧ task = task' := fun i m a => by
    have hi : i ∉ p.C := fun hi => hC ⟨i, hi, by simp [Option.mem_def.1 a]⟩
    obtain ⟨m', a', e⟩ := (twin i).1 m a
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (all i m a)
    have g : c.get m.1 = _ := number_some (c := c.sized k) hi hn
    have g' : c.get m'.1 = _ := number_some (c := c.sized k') hi (e ▸ hn)
    have := A.number _ _ _ _ _ _ _ _ _ g g'
    obtain ⟨-, -, t, ek⟩ := Meaning.nonce.inj (Option.some.inj (g.symm.trans (this ▸ g')))
    exact ⟨a'.trans (congrArg some (Prod.ext this.symm ek.symm)), t⟩
  obtain ⟨m₀, a₀⟩ := Option.isSome_iff_exists.1 some₀
  obtain rfl : M = M' := funext fun i => by
    rcases a : M i with _ | m
    · exact ((twin i).2 a).symm
    · exact (same i m a).1.symm
  exact .inl (by rw [(same i₀ m₀ a₀).2, free.resolve_right hC, free'.resolve_right hC])

/-- Two hashed inputs with one meaning other than a task are one input, or lists with one number. -/
theorem Apart.meant (A : Apart c) {y : Node p π} {x' : In p π} {k k' m} (u : m.unique)
    (s : (c.sized k).Meant mat Γ H E γ (.hash y) m) (s' : (c.sized k').Meant mat Γ H E γ' x' m) : .hash y = x' ∨ k = k' := by
  have kind := s.kind.trans s'.kind.symm
  obtain ⟨y', rfl⟩ : ∃ y', x' = .hash y' := by
    cases x' <;> first | exact ⟨_, rfl⟩ | exact s'.elim | skip
    obtain ⟨_, rfl⟩ := s'; cases s.nonce.1
  have inj {d d' m} (u : m.unique) (g : (c.sized k).get d = some m) (g' : (c.sized k').get d' = some m) := A.inj d d' m u g g'
  have batch {d d' b} (g : (c.sized k).batch d = some b) (g' : (c.sized k').batch d' = some b) := A.batch d d' b g g'
  cases y <;> (try exact s.elim) <;> cases y' <;> (try exact s'.elim) <;> simp only [kindIn, Nat.reduceEqDiff, OfNat.zero_ne_ofNat,
    OfNat.ofNat_ne_zero, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, zero_ne_one, one_ne_zero] at kind
  case task.task => obtain ⟨_, rfl⟩ := s; exact u.elim
  case list.list => obtain ⟨_, a, rfl⟩ := s; obtain ⟨_, a', e⟩ := s'; cases e; exact A.members a a'
  all_goals left
  case gamma.gamma =>
    obtain ⟨_, _, hb, hw, rfl⟩ := s; obtain ⟨_, _, hb', hw', e⟩ := s'; cases e
    obtain rfl := batch hb hb'
    rw [A.wires hw hw']
  case first.first sid D h a sid' D' h' a' =>
    obtain ⟨b, hb, all, mx, rfl⟩ := s; obtain ⟨b', hb', all', mx', e⟩ := s'
    simp only [Meaning.script.injEq, Script.mk.injEq, and_true] at e
    obtain ⟨rfl, rfl, e⟩ := e
    obtain rfl := batch hb hb'
    obtain rfl : a = a' := by
      rcases b with ⟨_ | _, _⟩
      · exact mx.trans mx'.symm
      · obtain ⟨d, hd, g⟩ := mx; obtain ⟨d', hd', g'⟩ := mx'
        rw [Option.mem_def.1 hd, Option.mem_def.1 hd', inj (m := .matrix _) trivial g g']
    refine congrArg (fun h => In.hash (.first sid D h a)) (funext fun i => ?_)
    have ei := congrFun e i
    rcases hk : h i with _ | z <;> rcases hk' : h' i with _ | z'
    · rfl
    · obtain ⟨w, ew⟩ := Option.isSome_iff_exists.1 (all' i z' hk').1
      simp [heads, hk, hk', ew] at ei
    · obtain ⟨w, ew⟩ := Option.isSome_iff_exists.1 (all i z hk).1
      simp [heads, hk, hk', ew] at ei
    · obtain ⟨w, ew⟩ := Option.isSome_iff_exists.1 (all i z hk).1
      obtain ⟨w', ew'⟩ := Option.isSome_iff_exists.1 (all' i z' hk').1
      simp only [heads, hk, hk', ew, ew', Option.bind_some, Option.map_some, Option.some.injEq, Keyed.Head.mk.injEq] at ei
      obtain ⟨rfl, es, -⟩ := ei
      have ed := A.wires ew ew'
      have sums := (all i z hk).2.symm.trans (es ▸ (all' i z' hk').2)
      cases z; cases z'; cases ed; cases sums; rfl
  case next.next =>
    obtain ⟨_, ⟨_, _, _⟩, g, rfl⟩ := s; obtain ⟨_, ⟨_, _, _⟩, g', e⟩ := s'
    simp only [Script.push, Meaning.script.injEq, Script.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, er⟩ := e
    obtain ⟨rfl, ee⟩ := List.append_inj' er rfl
    cases ee
    rw [inj (m := .script ..) trivial g g']
  case group.group =>
    obtain ⟨_, _, g, rfl⟩ := s; obtain ⟨_, _, g', e⟩ := s'; cases e
    rw [inj (m := .script ..) trivial g g']
  case name.name =>
    obtain ⟨_, _, _, _, hb, g, a, rfl⟩ := s; obtain ⟨_, _, _, _, hb', g', a', e⟩ := s'; cases e
    rw [batch hb hb', inj (m := .script ..) trivial g g', inj (m := .key ..) trivial a a']
  case statement.statement =>
    obtain ⟨_, z, hb, rfl, a⟩ := s; obtain ⟨_, _, hb', e, a'⟩ := s'; cases e
    obtain rfl := batch hb hb'
    cases z
    · rw [inj (m := .script ..) trivial a.1 a'.1, a.2.1, a'.2.1, a.2.2, a'.2.2]
    · rw [inj (m := .script ..) trivial a.1 a'.1, inj (m := .body _) trivial a.2.1 a'.2.1, a.2.2, a'.2.2]
    · rw [a.1, a'.1, a.2.1, a'.2.1, a.2.2, a'.2.2]
  all_goals cases s; cases s'; rfl

/-! ## Before a step -/
theorem before_eq (c : Core p π) (x : In p π) : c.before x = c ∨ ∃ sid i d, x = .hash (.gamma sid i d) ∧ i ∈ p.C ∧ c.wires sid i d = none ∧
    c.before x = { c with entries := c.entries ++ [((sid, i, d), fun l =>
      if l = i then some (counter c.entries.length) else if l ∈ p.C then none else c.wire sid i d l)] } := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | y | _ <;> try exact .inl rfl
  cases y <;> try exact .inl rfl
  rename_i sid i d
  by_cases h : i ∈ p.C ∧ (c.wires sid i d).isNone
  · exact .inr ⟨sid, i, d, rfl, h.1, Option.isNone_iff_eq_none.1 h.2, if_pos h⟩
  · exact .inl (if_neg h)
theorem before_seen (c : Core p π) (x) : (c.before x).seen = c.seen := by
  rcases before_eq c x with e | ⟨_, _, _, _, _, _, e⟩ <;> rw [e]
theorem means_before (c : Core p π) (x) : (c.before x).means = c.means := by
  rcases before_eq c x with e | ⟨_, _, _, _, _, _, e⟩ <;> rw [e]
theorem get_before (c : Core p π) (x d) : (c.before x).get d = c.get d := by rw [Core.get, means_before]; rfl
theorem before_length (c : Core p π) (x) : (c.before x).entries.length ≤ c.entries.length + 1 := by
  rcases before_eq c x with e | ⟨_, _, _, _, _, _, e⟩ <;> simp [e]
theorem before_wires (c : Core p π) (x) {sid i d w} (hi : i ∈ p.C) (h : c.wires sid i d = some w) : (c.before x).wires sid i d = some w := by
  rcases before_eq c x with e | ⟨_, _, _, _, _, _, e⟩ <;> rw [e]
  · exact h
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 (wires_C hi ▸ h)
    rw [wires_C hi, List.find?_append, hy]; rfl
theorem before_same (c : Core p π) (x) {sid i d} (hi : i ∈ p.C) (h : (c.wires sid i d).isSome) :
    c.wires sid i d = (c.before x).wires sid i d := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h
  rw [hw, before_wires c x hi hw]
theorem before_gamma (c : Core p π) {sid i d} (hi : i ∈ p.C) : ((c.before (.hash (.gamma sid i d))).wires sid i d).isSome := by
  rw [Core.before, sight]
  split_ifs with h
  · simp [wires_C hi, List.find?_append]
  · simpa [hi, Option.isSome_iff_ne_none] using h

/-! ## A step -/
variable {G : Ghost p π} {x : In p π} {v : x.Out}
theorem after_cases (r : Rec p π) (x : In p π) (γ v) :
    ((∀ d ∈ x.digest v, x ∈ r.1.seen) ∧ r.after mat Γ H E x γ v = (r.1.before x, r.2)) ∨ ∃ d ∈ x.digest v, x ∉ r.1.seen ∧
    r.after mat Γ H E x γ v = (⟨x :: r.1.seen, r.1.means ++ (((r.1.before x).meaning mat Γ H E γ x).map (d, ·)).toList, (r.1.before x).entries⟩,
      ⟨insert d (r.2.named ∪ x.names), (x, d, r.1.seen.length) :: r.2.log,
        r.2.bad ∨ 2 ^ 300 ≤ (r.1.before x).entries.length ∨ d ∈ r.2.named ∪ x.names⟩) := by
  rcases hd : x.digest v with _ | d
  · exact .inl ⟨nofun, by simp only [Rec.after, Core.after, Ghost.step, hd]⟩
  by_cases hx : x ∈ r.1.seen
  · exact .inl ⟨fun _ _ => hx, by simp only [Rec.after, Core.after, Ghost.step, hd, before_seen, if_pos hx]⟩
  · exact .inr ⟨d, rfl, hx, by simp only [Rec.after, Core.after, Ghost.step, hd, before_seen, means_before, if_neg hx]⟩
theorem before_old (w : Wf mat Γ H E c G) (old : ∀ d ∈ x.digest v, x ∈ c.seen) : c.before x = c := by
  rcases before_eq c x with e | ⟨sid, i, d, rfl, hi, no, -⟩
  · exact e
  · obtain ⟨e, k, log⟩ := (w.seen _).1 (old _ rfl)
    simpa [no] using w.sighted sid i d e k log hi

/-- A new input with a digest that was not named keeps the record well formed. -/
theorem Wf.add {c' : Core p π} (w : Wf mat Γ H E c G) (ready : Ready c x) {d : Digest} (hd : x.digest v = some d) (new : x ∉ c.seen)
    (fresh : d ∉ G.named ∪ x.names) (short : (c.before x).entries.length < 2 ^ 300) (seen : c'.seen = x :: c.seen)
    (means : c'.means = c.means ++ (((c.before x).meaning mat Γ H E γ x).map (d, ·)).toList)
    (entries : c'.entries = (c.before x).entries) (bad : Prop) :
    Wf mat Γ H E c' ⟨insert d (G.named ∪ x.names), (x, d, c.seen.length) :: G.log, bad⟩ := by
  have named : ∀ y ∈ c.means, y.1 ∈ G.named := fun y hy => let ⟨_, k, h⟩ := (w.source y hy).2; (w.lt _ _ k h).2.1
  have other : ∀ e, d ≠ e → c'.get e = c.get e := fun e he => by rw [get_add means, if_neg he, Option.or_none]
  have kept : ∀ e ∈ G.named ∪ x.names, c'.get e = c.get e := fun e he => other e fun k => fresh (k ▸ he)
  have own : c'.get d = (c.before x).meaning mat Γ H E γ x := by
    rw [get_add means, if_pos rfl, get_none.2 fun y hy (e : y.1 = d) => fresh (mem_union_left _ (e ▸ named y hy)), Option.none_or]
  have wiresC : ∀ sid i a, i ∈ p.C → c'.wires sid i a = (c.before x).wires sid i a := fun _ _ _ hi => by
    rw [wires_C hi, wires_C hi, entries]
  have entry : ∀ k sid i a u, (c.before x).entries[k]? = some ((sid, i, a), u) → i ∈ p.C ∧ In.hash (.gamma sid i a) ∈ x :: c.seen ∧
      (c.before x).wires sid i a = some u ∧ u = fun l => if l = i then some (counter k) else if l ∈ p.C then none else c.wire sid i a l := by
    intro k sid i a u hk
    have old : c.entries[k]? = some ((sid, i, a), u) → _ := fun hk => let ⟨h1, h2, h3, h4⟩ := w.entry k sid i a u hk
      (⟨h1, List.mem_cons_of_mem x h2, before_wires c x h1 h3, h4⟩ : _ ∧ _ ∧ _ ∧ _)
    rcases before_eq c x with e | ⟨sid', i', a', rfl, hi, no, e⟩
    · exact old (e ▸ hk)
    rw [e] at hk
    rcases lt_or_ge k c.entries.length with lt | ge
    · exact old (List.getElem?_append_left lt ▸ hk)
    rw [List.getElem?_append_right ge, List.getElem?_singleton] at hk
    split_ifs at hk with z
    cases hk
    obtain rfl : k = c.entries.length := by omega
    refine ⟨hi, List.mem_cons_self, ?_, rfl⟩
    rw [wires_C hi, Option.map_eq_none_iff] at no
    simp [e, wires_C hi, List.find?_append, no]
  have A : Apart (c.before x) := ⟨by simpa only [get_before] using w.inj, by simpa only [get_batch, get_before] using w.batch,
    by simpa only [get_before] using w.number, fun k sid i a u e => by rw [(entry k sid i a u e).2.2.2]; exact if_pos rfl, short.le⟩
  -- the meaning of a logged input, read before the step and after it
  have ahead : ∀ y e k γ', (y, e, k) ∈ G.log → (c.sized k).meaning mat Γ H E γ' y = ((c.before x).sized k).meaning mat Γ H E γ' y :=
    fun y e k γ' log => meaning_congr mat Γ H E γ' (fun a _ => (get_before c x a).symm) rfl
      (fun sid i a z hi => before_same c x hi (w.sighted sid i a e k (z ▸ log) hi))
      (fun sid D h m z i hi a ha => before_same c x hi (w.before sid D h m e k (z ▸ log) i hi a ha)) fun _ _ _ _ _ => (means_before c x).symm
  have later : ∀ (y : In p π) k γ', y.names ⊆ G.named ∪ x.names → (∀ n i t ek, y ≠ .nonce n i t ek) →
      ((c.before x).sized k).meaning mat Γ H E γ' y = (c'.sized k).meaning mat Γ H E γ' y := fun y k γ' names plain =>
    meaning_congr mat Γ H E γ' (fun a ha => (get_before c x a).trans (kept a (names ha)).symm) rfl
      (fun sid i a _ hi => (wiresC sid i a hi).symm) (fun sid _ _ _ _ i hi a _ => (wiresC sid i _ hi).symm)
      fun n i t ek e => absurd e (plain n i t ek)
  have sized : (c.before x).meaning mat Γ H E γ x = ((c.before x).sized c.seen.length).meaning mat Γ H E γ x :=
    meaning_congr mat Γ H E γ (fun _ _ => rfl) (by rw [sized_length, before_seen]) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ => rfl)
      fun _ _ _ _ _ => rfl
  -- each old meaning comes from a logged input, which is not the new one and has a smaller number
  have source : ∀ e m, c.get e = some m → (∃ n i t ek, m = .nonce n i t ek) ∨
      ∃ y k γ', ((c.before x).sized k).Meant mat Γ H E γ' y m ∧ ¬ (x = y ∨ c.seen.length = k) := fun e m g => by
    obtain ⟨y, k, log⟩ := (w.source _ (get_mem g)).2
    rcases w.spec y e k log with ⟨γ', s⟩ | ⟨n, i, t, ek, -, s⟩
    · exact .inr ⟨y, k, γ', meant (by rw [← ahead y e k γ' log, ← s, g]), not_or.2
        ⟨fun z => new (z ▸ (w.seen y).2 ⟨e, k, log⟩), (w.lt y e k log).1.ne'⟩⟩
    · exact .inl ⟨n, i, t, ek, s m g⟩
  have mine : ∀ m, c'.get d = some m → ((c.before x).sized c.seen.length).Meant mat Γ H E γ x m := fun m g => meant (by rw [← sized, ← own, g])
  have nonce : ∀ e n i t ek i' t' ek', c'.get d = some (.nonce n i t ek) → c.get e ≠ some (.nonce n i' t' ek') :=
    fun e n i t ek i' t' ek' g g' => (mine _ g).nonce.2 _ (means_before c x ▸ get_mem g') i' t' ek' rfl
  have unique : ∀ e m, m.unique → c'.get d = some m → c.get e ≠ some m := fun e m u g g' => by
    rcases source e m g' with ⟨n, i, t, ek, rfl⟩ | ⟨y, k, γ', s, ne⟩
    · exact nonce e n i t ek i t ek g g'
    cases x <;> try cases hd
    · exact ne (A.meant u (mine m g) s)
    · obtain ⟨-, rfl⟩ := mine m g; exact nonce e _ _ _ _ _ _ _ g g'
  have listing : ∀ e b o o', c'.get d = some (.batch b o) → c.get e ≠ some (.batch b o') := fun e b o o' g g' => by
    rcases source e _ g' with ⟨_, _, _, _, z⟩ | ⟨y, k, γ', s, ne⟩
    · cases z
    obtain ⟨t, M, rfl, a⟩ := (mine _ g).batch
    obtain ⟨t', M', rfl, a'⟩ := s.batch
    exact ne (A.members a a')
  have two {P : Option (Meaning p π) → Prop} {P' : Option (Meaning p π) → Prop} {e e'} (old : P (c.get e) → P' (c.get e') → e = e')
      (l : P (c'.get d) → ¬ P' (c.get e')) (r : P' (c'.get d) → ¬ P (c.get e)) (a : P (c'.get e)) (b : P' (c'.get e')) : e = e' := by
    by_cases z : d = e <;> by_cases z' : d = e'
    · exact z.symm.trans z'
    · exact absurd (other e' z' ▸ b) (l (z ▸ a))
    · exact absurd (other e z ▸ a) (r (z' ▸ b))
    · exact old (other e z ▸ a) (other e' z' ▸ b)
  have grow : G.named ⊆ insert d (G.named ∪ x.names) := subset_union_left.trans (subset_insert ..)
  refine ⟨fun y => ?_, fun y a k a' k' h h' => ?_, fun y a k h => ?_, grow w.zero, fun y a k y' k' h h' => ?_, fun y a k h => ?_,
    fun y hy => ?_, fun e e' m u => ?_, fun e e' b h h' => ?_, fun e e' n i t ek i' t' ek' => ?_, fun sid i a e k h hi => ?_,
    fun sid D h m e k log i hi a ha => ?_, fun k sid i a u hk => ?_, entries ▸ short.le⟩
  · simp only [seen, List.mem_cons, w.seen, Prod.mk.injEq, exists_or, exists_and_left, exists_eq, and_true]
  · rcases List.mem_cons.1 h with h | h <;> rcases List.mem_cons.1 h' with h' | h'
    · cases h; cases h'; exact ⟨rfl, rfl⟩
    · cases h; exact absurd ((w.seen _).2 ⟨_, _, h'⟩) new
    · cases h'; exact absurd ((w.seen _).2 ⟨_, _, h⟩) new
    · exact w.one _ _ _ _ _ h h'
  · rw [seen]
    rcases List.mem_cons.1 h with h | h
    · cases h
      exact ⟨Nat.lt_succ_self _, mem_insert_self .., fun z => fresh (mem_union_left _ (z ▸ w.zero)), subset_union_right.trans (subset_insert ..)⟩
    · obtain ⟨h1, h2, h3, h4⟩ := w.lt y a k h; exact ⟨Nat.lt_succ_of_lt h1, grow h2, h3, h4.trans grow⟩
  · rcases List.mem_cons.1 h with h | h <;> rcases List.mem_cons.1 h' with h' | h'
    · cases h; cases h'; rfl
    · cases h; exact absurd (mem_union_left _ (w.lt _ _ _ h').2.1) fresh
    · cases h'; exact absurd (mem_union_left _ (w.lt _ _ _ h).2.1) fresh
    · exact w.apart _ _ _ _ _ h h'
  · by_cases plain : ∃ n i t ek, y = .nonce n i t ek
    · obtain ⟨n, i, t, ek, rfl⟩ := plain
      refine .inr ⟨n, i, t, ek, rfl, fun m g => ?_⟩
      rcases List.mem_cons.1 h with h | h
      · cases h; exact (mine m g).2
      rw [kept a (mem_union_left _ (w.lt _ _ _ h).2.1)] at g
      rcases w.spec _ a k h with ⟨γ', s⟩ | ⟨_, _, _, _, z, s⟩
      · exact (meant (s.symm.trans g)).2
      · cases z; exact s m g
    simp only [not_exists] at plain
    rcases List.mem_cons.1 h with h | h
    · cases h; exact .inl ⟨γ, by rw [own, sized, later _ _ _ subset_union_right plain]⟩
    obtain ⟨-, h2, -, h4⟩ := w.lt y a k h
    obtain ⟨γ', s⟩ := (w.spec y a k h).resolve_right fun ⟨n, i, t, ek, z, _⟩ => plain n i t ek z
    exact .inl ⟨γ', by rw [kept a (mem_union_left _ h2), s, ahead y a k γ' h, later _ _ _ (h4.trans subset_union_left) plain]⟩
  · rcases List.mem_append.1 (means ▸ hy) with hy | hy
    · obtain ⟨g, z, k, log⟩ := w.source y hy
      exact ⟨by rw [kept _ (mem_union_left _ (named y hy)), g], z, k, List.mem_cons_of_mem _ log⟩
    · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hy)
      exact ⟨own.trans hm, x, _, List.mem_cons_self⟩
  · exact two (P := (· = some m)) (P' := (· = some m)) (w.inj e e' m u) (unique e' m u) (unique e m u)
  · exact two (P := fun g => ∃ o, g = some (.batch b o)) (P' := fun g => ∃ o, g = some (.batch b o))
      (fun a a' => w.batch e e' b (get_batch.2 a) (get_batch.2 a')) (fun ⟨o, g⟩ ⟨o', g'⟩ => listing e' b o o' g g')
      (fun ⟨o, g⟩ ⟨o', g'⟩ => listing e b o o' g g') (get_batch.1 h) (get_batch.1 h')
  · exact two (P := (· = some (.nonce n i t ek))) (P' := (· = some (.nonce n i' t' ek'))) (w.number e e' n i t ek i' t' ek')
      (nonce e' n i t ek i' t' ek') (nonce e n i' t' ek' i t ek)
  · rw [wiresC _ _ _ hi]
    rcases List.mem_cons.1 h with h | h
    · cases h; exact before_gamma c hi
    · have := w.sighted sid i a e k h hi
      rwa [← before_same c x hi this]
  · have : (c.wires sid i a.digests).isSome := (List.mem_cons.1 log).elim (fun z => by cases z; exact ready i hi a ha)
      fun log => w.before sid D h m e k log i hi a ha
    rwa [wiresC _ _ _ hi, ← before_same c x hi this]
  · obtain ⟨hi, mem, h3, h4⟩ := entry k sid i a u (entries ▸ hk)
    have names : (In.hash (.gamma sid i a)).names ⊆ G.named ∪ x.names := (List.mem_cons.1 mem).elim (fun z => z ▸ subset_union_right)
      fun z => let ⟨_, _, log⟩ := (w.seen _).1 z; (w.lt _ _ _ log).2.2.2.trans subset_union_left
    refine ⟨hi, seen ▸ mem, (wiresC _ _ _ hi).trans h3, h4.trans ?_⟩
    simp only [wire_congr (c := c') (c' := c) (kept sid (names (mem_insert_self ..)))
      fun j hj e he => kept e (names (mem_insert_of_mem (mem_take hj he)))]

theorem keeps : Keeps := by
  intro p π _ mat Γ H E r x γ v _ r'
  rcases after_cases (mat := mat) (Γ := Γ) (H := H) (E := E) r x γ v with ⟨old, e⟩ | ⟨d, hd, new, e⟩ <;> simp only [r', e]
  · exact ⟨⟨fun d m g => (get_before ..).trans g, fun _ _ _ hi _ => before_wires _ x hi, Subset.rfl, fun _ => id, id⟩,
      fun w _ _ => (before_old w old).symm ▸ w, fun y _ => route_congr fun d _ => (get_before ..).symm⟩
  · refine ⟨⟨fun e m g => by rw [get_add rfl, Option.mem_def.1 g]; rfl, fun _ _ _ hi _ h => by
      simpa only [wires_C hi] using before_wires _ x hi h, subset_union_left.trans (subset_insert ..), fun _ => List.mem_cons_of_mem _, .inl⟩,
      fun w ready good => w.add (γ := γ) ready hd new (fun m => good (.inr (.inr m))) (not_le.1 fun m => good (.inr (.inl m)))
        (by rfl) (by rfl) (by rfl) _,
      fun y hy => route_congr fun a ha => ?_⟩
    exact ((get_add (c := r.1) rfl a).trans (by rw [if_neg fun (z : d = a) => hy d hd new (z ▸ ha), Option.or_none])).symm
end Gyre.Keyed.Typed

import Gyre.Records.Proof.TypedCoreBack
/-! # The record keeps its form through each small step -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset Typed.Core
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
set_option linter.unusedSectionVars false
variable {p : Setup} {π : Primitives} {pub : Public p.N π} {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
  {c : Core p π} {γ γ' : ℕ → Ext Fq}

/-! ## Two inputs with one meaning -/
variable [Inhabited π.kem.CT] [Inhabited π.kem.EK]
/-- A list with a corrupt member carries its number. One with honest members alone is read off their nonces. -/
theorem Apart.members (A : Apart c) {task task'} {M M' : Hellos p π} {o o' k k' b} (h : (c.sized k).members task M o = some b)
    (h' : (c.sized k').members task' M' o' = some b) : task = task' ∧ M = M' ∧ o = o' ∨ k = k' := by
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
  exact .inl ⟨(same i₀ m₀ a₀).2, rfl, (free.resolve_right hC).trans (free'.resolve_right hC).symm⟩

/-- Two hashed inputs with one meaning are one input, or lists or purposes with one number. -/
theorem Apart.meant (hc : Countable π.sig.PK) (A : Apart c) (fits : ∀ d u R, c.record d = some (u, R) → u.2 = (R.label, R.com)) {y : Node p π} {x' : In p π} {k k' m}
    (s : (c.sized k).Meant pub mat Γ H E γ (.hash y) m) (s' : (c.sized k').Meant pub mat Γ H E γ' x' m) : .hash y = x' ∨ k = k' := by
  have kind := s.kind.trans s'.kind.symm
  obtain ⟨y', rfl⟩ : ∃ y', x' = .hash y' := by
    cases x' <;> first | exact ⟨_, rfl⟩ | exact s'.elim | skip
    obtain ⟨_, rfl⟩ := s'; cases s.nonce.1
  have inj {d d' m} (g : (c.sized k).get d = some m) (g' : (c.sized k').get d' = some m) := A.inj d d' m trivial g g'
  have record {d d' y} (g : (c.sized k).record d = some y) (g' : (c.sized k').record d' = some y) := inj (get_record.1 g) (get_record.1 g')
  have fresh {d d' u u' R} (g : (c.sized k).record d = some (u, R)) (g' : (c.sized k').record d' = some (u', R)) (e : u.1 = u'.1) : d = d' :=
    record g ((Prod.ext e ((fits _ _ _ g).trans (fits _ _ _ g').symm) : u = u') ▸ g')
  have held {a b d a' b' d' y} (g : (c.sized k).held a b d = some y) (g' : (c.sized k').held a' b' d' = some y) : a = a' ∧ b = b' ∧ d = d' :=
    let ⟨h1, h2, h3⟩ := held_some.1 g; let ⟨h1', h2', h3'⟩ := held_some.1 g'
    ⟨inj (get_label.1 h1) (get_label.1 h1'), record h2 h2', inj h3 h3'⟩
  have batch {d d' b} (g : (c.sized k).batch d = some b) (g' : (c.sized k').batch d' = some b) := A.batch d d' b g g'
  cases y <;> (try exact s.elim) <;> cases y' <;> (try exact s'.elim) <;> simp only [kindIn, Nat.reduceEqDiff, OfNat.zero_ne_ofNat,
    OfNat.ofNat_ne_zero, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, zero_ne_one, one_ne_zero] at kind
  case list.list =>
    obtain ⟨_, _, _, -, -, rfl, rfl, a, rfl⟩ := s; obtain ⟨_, _, _, -, -, rfl, rfl, a', e⟩ := s'; cases e
    exact (A.members a a').imp_left fun ⟨e₁, e₂, _⟩ => by rw [e₁, e₂]
  case purpose.purpose n o a f T ids n' o' a' f' T' ids' =>
    have e := Meaning.purpose.inj (Eq.trans (Eq.symm s) s')
    have com := (aim_com ..).symm.trans ((congrArg (·.2.2) e).trans (aim_com ..))
    obtain rfl : f = f' := congrArg Committee.f com
    obtain rfl : T = T' := congrArg Committee.T com
    rcases (c.sized k).aim_cases (mark n ids) o a (seats pub f T ids) with ⟨rfl, rfl, z⟩ | ⟨l, hl, hr, z⟩ | z <;>
      rcases (c.sized k').aim_cases (mark n' ids') o' a' (seats pub f T ids') with ⟨rfl, rfl, z'⟩ | ⟨l', hl', hr', z'⟩ | z' <;> rw [z, z'] at e <;>
      simp only [Prod.mk.injEq, sized_length, Option.some.injEq, reduceCtorEq, false_and] at e <;> obtain ⟨e₁, e₂, -⟩ := e <;> try omega
    · obtain ⟨rfl, rfl⟩ := mark_inj hc (show mark n ids = mark n' ids' by omega); exact .inl rfl
    · obtain ⟨rfl, rfl⟩ := mark_inj hc (show mark n ids = mark n' ids' by omega)
      subst e₁; exact .inl (by rw [inj (get_label.1 hl) (get_label.1 hl'), record hr hr'])
  all_goals left
  case record.record =>
    obtain ⟨_, g, ⟨a, -, rfl⟩ | rfl⟩ := s <;> obtain ⟨_, g', ⟨a', -, e⟩ | e⟩ := s'
    · injection e with e₁ e₂
      subst e₁
      rw [inj (get_purpose.1 g) (get_purpose.1 g'), ← a, ← a', show readKeys _ _ = readKeys _ _ from congrArg Records.Record.keys e₂]
    · cases e
    · cases e
    · cases e; rw [inj (get_purpose.1 g) (get_purpose.1 g')]
  case task.task job _ _ _ job' _ _ _ =>
    obtain ⟨_, a, rfl⟩ := s; obtain ⟨_, a', e⟩ := s'; cases e
    rcases job with n | _ | ⟨_, n⟩
    · obtain ⟨rfl, rfl, u, R, g, o, -, rfl⟩ := a
      rcases job' with n' | _ | _
      · obtain ⟨rfl, rfl, u', _, g', o', -, e⟩ := a'; injection e with e e₂; subst e
        obtain rfl : n = n' := unread_inj e₂
        rw [fresh g g' (o.trans o'.symm)]
      · obtain ⟨-, _, _, -, -, e⟩ := a'; cases e
      · obtain ⟨_, _, _, _, _, -, -, -, -, -, -, e⟩ := a'; cases e
    · obtain ⟨rfl, _, _, rfl, g, rfl⟩ := a
      rcases job' with _ | _ | _
      · obtain ⟨-, -, _, _, -, -, -, e⟩ := a'; cases e
      · obtain ⟨rfl, _, _, rfl, g', e⟩ := a'; injection e with e₁ e₂ e₃; subst e₁ e₂ e₃
        obtain ⟨rfl, rfl, rfl⟩ := held g g'; rfl
      · obtain ⟨_, _, _, _, _, -, -, -, -, -, -, e⟩ := a'; cases e
    · obtain ⟨_, _, _, u, R, rfl, rfl, g, r, o, -, rfl⟩ := a
      rcases job' with _ | _ | ⟨_, n'⟩
      · obtain ⟨-, -, _, _, -, -, -, e⟩ := a'; cases e
      · obtain ⟨-, _, _, -, -, e⟩ := a'; cases e
      · obtain ⟨_, _, _, u', _, rfl, rfl, g', r', o', -, e⟩ := a'; injection e with e₁ e₂ e₃; subst e₁ e₂
        obtain rfl : n = n' := unread_inj e₃
        obtain ⟨rfl, rfl, rfl⟩ := held g g'; rw [fresh r r' (o.trans o'.symm)]
  case gamma.gamma =>
    obtain ⟨_, _, _, hb, hi, hw, rfl⟩ := s; obtain ⟨_, _, _, hb', hi', hw', e⟩ := s'; cases e
    obtain rfl := batch hb hb'
    rw [A.wires hw hw', ← (member_some hi).2, ← (member_some hi').2]
  case first.first sid L rest sid' L' rest' =>
    obtain ⟨b, h, a, P, all, mx, rfl⟩ := s; obtain ⟨b', h', a', P', all', mx', e⟩ := s'
    simp only [Meaning.script.injEq, Script.mk.injEq, and_true] at e
    obtain ⟨rfl, eD, e⟩ := e
    obtain ⟨hb, nL, -, -, mt, rfl⟩ := parse_iff.1 P; obtain ⟨hb', nL', -, -, mt', rfl⟩ := parse_iff.1 P'
    obtain rfl := batch hb hb'
    obtain rfl : L = L' := by rw [← nL, eD, nL']
    obtain rfl : a = a' := by
      rcases hn : b.1.name with _ | l <;> rw [hn] at mt mt'
      · rw [Option.not_isSome_iff_eq_none.1 (Bool.eq_false_iff.1 mt), Option.not_isSome_iff_eq_none.1 (Bool.eq_false_iff.1 mt')]
      · obtain ⟨d, hd, g⟩ := mx l hn; obtain ⟨d', hd', g'⟩ := mx' l hn
        rw [Option.mem_def.1 hd, Option.mem_def.1 hd', inj g g']
    refine congrArg (fun h => In.hash (.first sid L (lines b.1.com h a))) (funext fun i => ?_)
    have ei := congrFun e i
    rcases hk : h i with _ | z <;> rcases hk' : h' i with _ | z'
    · rfl
    · obtain ⟨w, ew⟩ := Option.isSome_iff_exists.1 (all' i z' hk').1
      simp [heads, hk, hk', ew] at ei
    · obtain ⟨w, ew⟩ := Option.isSome_iff_exists.1 (all i z hk).1
      simp [heads, hk, hk', ew] at ei
    · obtain ⟨w, ew⟩ := Option.isSome_iff_exists.1 (all i z hk).1
      obtain ⟨w', ew'⟩ := Option.isSome_iff_exists.1 (all' i z' hk').1
      simp only [heads, hk, hk', ew, ew', Option.bind_some, Option.map_some, Option.some.injEq, Records.Head.mk.injEq] at ei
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
    rw [inj g g']
  case group.group =>
    obtain ⟨_, _, g, a, rfl⟩ := s; obtain ⟨_, _, g', a', e⟩ := s'
    injection e with e₁ e₂ e₃
    subst e₁ e₂
    rw [inj g g', ← a, e₃, a']
  case name.name =>
    obtain ⟨⟨_, _⟩, _, _, _, hb, g, a, ⟨_, _, rfl, rfl⟩ | ⟨_, _, _, rfl, z, rfl⟩⟩ := s <;>
      obtain ⟨⟨_, _⟩, _, _, _, hb', g', a', ⟨_, _, rfl, e⟩ | ⟨_, _, _, rfl, z', e⟩⟩ := s' <;> cases e
    · rw [batch hb hb', inj g g', inj a a']
    · cases z.trans z'.symm; rw [batch hb hb', inj g g', inj a a']
  case statement.statement =>
    obtain ⟨_, z, hb, rfl, a⟩ := s; obtain ⟨_, _, hb', e, a'⟩ := s'; cases e
    obtain rfl := batch hb hb'
    cases z
    · rw [inj a.1 a'.1, a.2.1, a'.2.1, a.2.2, a'.2.2]
    · rw [inj a.1 a'.1, inj a.2.1 a'.2.1, a.2.2, a'.2.2]
    · rw [a.1, a'.1, a.2.1, a'.2.1, a.2.2, a'.2.2]
  all_goals cases s; cases s'; rfl

/-! ## Before a step -/
theorem before_eq (c : Core p π) (x : In p π) : c.before x = c ∨ ∃ sid n d b i, x = .hash (.gamma sid n d) ∧ c.batch sid = some b ∧
    member b.1.com n = some i ∧ i ∈ p.C ∧ c.wires sid i d = none ∧ c.before x = { c with entries := c.entries ++ [((sid, i, d), fun l =>
      if l = i then some (counter c.entries.length) else if l ∈ p.C then none else c.wire sid i d l)] } := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | y | _ <;> try exact .inl rfl
  cases y <;> try exact .inl rfl
  rename_i sid n d
  rcases e : (c.batch sid).bind (member ·.1.com n) with _ | i
  · exact .inl (by rw [Core.before, e]; rfl)
  obtain ⟨b, hb, hi⟩ := Option.bind_eq_some_iff.1 e
  by_cases h : i ∈ p.C ∧ (c.wires sid i d).isNone
  · exact .inr ⟨sid, n, d, b, i, rfl, hb, hi, h.1, Option.isNone_iff_eq_none.1 h.2, by rw [Core.before, e]; exact if_pos h⟩
  · exact .inl (by rw [Core.before, e]; exact if_neg h)
theorem before_seen (c : Core p π) (x) : (c.before x).seen = c.seen := by
  rcases before_eq c x with e | ⟨_, _, _, _, _, _, _, _, _, _, e⟩ <;> rw [e]
theorem means_before (c : Core p π) (x) : (c.before x).means = c.means := by
  rcases before_eq c x with e | ⟨_, _, _, _, _, _, _, _, _, _, e⟩ <;> rw [e]
theorem get_before (c : Core p π) (x d) : (c.before x).get d = c.get d := by rw [Core.get, means_before]; rfl
theorem before_length (c : Core p π) (x) : (c.before x).entries.length ≤ c.entries.length + 1 := by
  rcases before_eq c x with e | ⟨_, _, _, _, _, _, _, _, _, _, e⟩ <;> simp [e]
theorem before_wires (c : Core p π) (x) {sid i d w} (hi : i ∈ p.C) (h : c.wires sid i d = some w) : (c.before x).wires sid i d = some w := by
  rcases before_eq c x with e | ⟨_, _, _, _, _, _, _, _, _, _, e⟩ <;> rw [e]
  · exact h
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 (wires_C hi ▸ h)
    rw [wires_C hi, List.find?_append, hy]; rfl
theorem before_same (c : Core p π) (x) {sid i d} (hi : i ∈ p.C) (h : (c.wires sid i d).isSome) :
    c.wires sid i d = (c.before x).wires sid i d := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h
  rw [hw, before_wires c x hi hw]
theorem before_gamma (c : Core p π) {sid n d b i} (hb : c.batch sid = some b) (hn : member b.1.com n = some i) (hi : i ∈ p.C) :
    ((c.before (.hash (.gamma sid n d))).wires sid i d).isSome := by
  rw [Core.before, hb, Option.bind_some, hn, Option.elim_some, sight]
  split_ifs with h
  · simp [wires_C hi, List.find?_append]
  · simpa [hi, Option.isSome_iff_ne_none] using h

/-! ## A step -/
variable {G : Ghost p π} {x : In p π} {v : x.Out}
theorem after_cases (r : Rec p π) (x : In p π) (γ v) :
    ((∀ d ∈ x.digest v, x ∈ r.1.seen) ∧ r.after pub mat Γ H E x γ v = (r.1.before x, r.2)) ∨ ∃ d ∈ x.digest v, x ∉ r.1.seen ∧
    r.after pub mat Γ H E x γ v = (⟨x :: r.1.seen, r.1.means ++ (((r.1.before x).meaning pub mat Γ H E γ x).map (d, ·)).toList, (r.1.before x).entries⟩,
      ⟨insert d (r.2.named ∪ x.names), (x, d, r.1.seen.length) :: r.2.log,
        r.2.bad ∨ 2 ^ 300 ≤ (r.1.before x).entries.length ∨ d ∈ r.2.named ∪ x.names⟩) := by
  rcases hd : x.digest v with _ | d
  · exact .inl ⟨nofun, by simp only [Rec.after, Core.after, Ghost.step, hd]⟩
  by_cases hx : x ∈ r.1.seen
  · exact .inl ⟨fun _ _ => hx, by simp only [Rec.after, Core.after, Ghost.step, hd, before_seen, if_pos hx]⟩
  · exact .inr ⟨d, rfl, hx, by simp only [Rec.after, Core.after, Ghost.step, hd, before_seen, means_before, if_neg hx]⟩
theorem before_old (w : Wf pub mat Γ H E c G) (old : ∀ d ∈ x.digest v, x ∈ c.seen) : c.before x = c := by
  rcases before_eq c x with e | ⟨sid, n, d, b, i, rfl, hb, hn, hi, no, -⟩
  · exact e
  · obtain ⟨e, k, log⟩ := (w.seen _).1 (old _ rfl)
    simpa [no] using w.sighted sid n d e k log b hb i hn hi
/-- The digests in the headers of a first view are named, and its corrupt headers have been read. -/
theorem Wf.read (w : Wf pub mat Γ H E c G) {sid L rest y i k} (ready : Ready c (.hash (.first sid L rest))) (P : c.parse sid L rest = some y)
    (hk : y.2.1 i = some k) : insert sid (k.digests.take p.T).toFinset ⊆ G.named ∧ (i ∈ p.C → (c.wires sid i k.digests).isSome) := by
  obtain ⟨hb, -, hD, -⟩ := parse_iff.1 P
  have ok := (w.narrow.batch _ _ hb).1
  obtain ⟨e, n, log⟩ := (w.seen _).1 (ready _ (mem_due P ok hk))
  exact ⟨(w.lt _ _ _ log).2.2.2, w.sighted _ _ _ _ _ log _ hb _ (member_of ok (setOf_subset _ _ ((hD i).1 (by simp [hk]))))⟩
theorem Wf.ready (w : Wf pub mat Γ H E c G) {y e k} (log : (y, e, k) ∈ G.log) : Ready c y := by
  unfold Ready
  split
  exacts [w.before _ _ _ _ _ log, trivial]

/-- A new input with a digest that was not named keeps the record well formed. -/
theorem Wf.add (hc : Countable π.sig.PK) {c' : Core p π} (w : Wf pub mat Γ H E c G) (ready : Ready c x) {d : Digest} (hd : x.digest v = some d) (new : x ∉ c.seen)
    (fresh : d ∉ G.named ∪ x.names) (short : (c.before x).entries.length < 2 ^ 300) (seen : c'.seen = x :: c.seen)
    (means : c'.means = c.means ++ (((c.before x).meaning pub mat Γ H E γ x).map (d, ·)).toList)
    (entries : c'.entries = (c.before x).entries) (bad : Prop) :
    Wf pub mat Γ H E c' ⟨insert d (G.named ∪ x.names), (x, d, c.seen.length) :: G.log, bad⟩ := by
  have named : ∀ y ∈ c.means, y.1 ∈ G.named := fun y hy => let ⟨_, k, h⟩ := (w.source y hy).2; (w.lt _ _ k h).2.1
  have other : ∀ e, d ≠ e → c'.get e = c.get e := fun e he => by rw [get_add means, if_neg he, Option.or_none]
  have kept : ∀ e ∈ G.named ∪ x.names, c'.get e = c.get e := fun e he => other e fun k => fresh (k ▸ he)
  have own : c'.get d = (c.before x).meaning pub mat Γ H E γ x := by
    rw [get_add means, if_pos rfl, get_none.2 fun y hy (e : y.1 = d) => fresh (mem_union_left _ (e ▸ named y hy)), Option.none_or]
  have wiresC : ∀ sid i a, i ∈ p.C → c'.wires sid i a = (c.before x).wires sid i a := fun _ _ _ hi => by
    rw [wires_C hi, wires_C hi, entries]
  have entry : ∀ k sid i a u, (c.before x).entries[k]? = some ((sid, i, a), u) → i ∈ p.C ∧
      (∃ b ∈ c.batch sid, i ∈ b.1.com.members ∧ In.hash (.gamma sid (num b.1.com i) a) ∈ x :: c.seen) ∧
      (c.before x).wires sid i a = some u ∧ u = fun l => if l = i then some (counter k) else if l ∈ p.C then none else c.wire sid i a l := by
    intro k sid i a u hk
    have old : c.entries[k]? = some ((sid, i, a), u) → _ := fun hk => let ⟨h1, ⟨b, hb, hm, h2⟩, h3, h4⟩ := w.entry k sid i a u hk
      (⟨h1, ⟨b, hb, hm, List.mem_cons_of_mem x h2⟩, before_wires c x h1 h3, h4⟩ :
        _ ∧ (∃ b ∈ c.batch sid, i ∈ b.1.com.members ∧ In.hash (.gamma sid (num b.1.com i) a) ∈ x :: c.seen) ∧ _ ∧ _)
    rcases before_eq c x with e | ⟨sid', n, a', b, i', rfl, hb, hn, hi, no, e⟩
    · exact old (e ▸ hk)
    rw [e] at hk
    rcases lt_or_ge k c.entries.length with lt | ge
    · exact old (List.getElem?_append_left lt ▸ hk)
    rw [List.getElem?_append_right ge, List.getElem?_singleton] at hk
    split_ifs at hk with z
    cases hk
    obtain rfl : k = c.entries.length := by omega
    refine ⟨hi, ⟨b, hb, (member_some hn).1, (member_some hn).2 ▸ List.mem_cons_self⟩, ?_, rfl⟩
    rw [wires_C hi, Option.map_eq_none_iff] at no
    simp [e, wires_C hi, List.find?_append, no]
  have A : Apart (c.before x) := ⟨by simpa only [get_before] using w.inj, by simpa only [get_batch, get_before] using w.batch,
    by simpa only [get_before] using w.number, fun k sid i a u e => by rw [(entry k sid i a u e).2.2.2]; exact if_pos rfl, short.le⟩
  have N (k) : Narrow (c.sized k) := ⟨w.narrow.task, w.narrow.batch⟩
  have N' (k) : Narrow ((c.before x).sized k) := ⟨fun a j h => w.narrow.task a j ((task_congr (get_before c x a)).symm.trans h),
    fun a b h => w.narrow.batch a b ((batch_congr (get_before c x a)).symm.trans h)⟩
  -- the meaning of a logged input, read before the step and after it
  have ahead : ∀ y e k γ', (y, e, k) ∈ G.log → (c.sized k).meaning pub mat Γ H E γ' y = ((c.before x).sized k).meaning pub mat Γ H E γ' y :=
    fun y e k γ' log => meaning_congr pub mat Γ H E (N k) γ' (fun a _ => (get_before c x a).symm) rfl
      (fun sid n a z b hb i hn hi => before_same c x hi (w.sighted sid n a e k (z ▸ log) b hb i hn hi))
      (fun sid L rest z u P i a ha => wires_congr (N k) (get_before c x _).symm (fun _ _ _ _ => (get_before c x _).symm)
        fun hi => before_same c x hi ((w.read (z ▸ w.ready log) P ha).2 hi)) fun _ _ _ _ _ => (means_before c x).symm
  have later : ∀ (y : In p π) k γ', y.names ⊆ G.named ∪ x.names → Ready c y → (∀ n i t ek, y ≠ .nonce n i t ek) →
      ((c.before x).sized k).meaning pub mat Γ H E γ' y = (c'.sized k).meaning pub mat Γ H E γ' y := fun y k γ' names rd plain =>
    meaning_congr pub mat Γ H E (N' k) γ' (fun a ha => (get_before c x a).trans (kept a (names ha)).symm) rfl
      (fun sid n a _ _ _ i _ hi => (wiresC sid i a hi).symm) (fun sid L rest z u P i a ha =>
        have sub := (w.read (z ▸ rd) ((parse_congr (batch_congr (get_before c x sid)) L rest).symm.trans P) ha).1
        wires_congr (N' k) ((get_before c x _).trans (kept _ (mem_union_left _ (sub (mem_insert_self ..)))).symm)
          (fun j hj e he => (get_before c x _).trans (kept _ (mem_union_left _ (sub (mem_insert_of_mem (mem_take hj he))))).symm)
          fun hi => (wiresC sid i _ hi).symm)
      fun n i t ek e => absurd e (plain n i t ek)
  have sized : (c.before x).meaning pub mat Γ H E γ x = ((c.before x).sized c.seen.length).meaning pub mat Γ H E γ x :=
    meaning_congr (c := c.before x) (c' := (c.before x).sized c.seen.length) pub mat Γ H E ⟨(N' 0).task, (N' 0).batch⟩ γ (fun _ _ => rfl) (by rw [sized_length, before_seen]) (fun _ _ _ _ _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ _ _ _ _ => rfl) fun _ _ _ _ _ => rfl
  have names : ∀ y e k, (y, e, k) ∈ (x, d, c.seen.length) :: G.log → y.names ⊆ G.named ∪ x.names := fun y e k h =>
    (List.mem_cons.1 h).elim (fun z => by cases z; exact subset_union_right) fun h => (w.lt _ _ _ h).2.2.2.trans subset_union_left
  -- each old meaning comes from a logged input, which is not the new one and has a smaller number
  have source : ∀ e m, c.get e = some m → (∃ n i t ek, m = .nonce n i t ek) ∨
      ∃ y k γ', ((c.before x).sized k).Meant pub mat Γ H E γ' y m ∧ ¬ (x = y ∨ c.seen.length = k) := fun e m g => by
    obtain ⟨y, k, log⟩ := (w.source _ (get_mem g)).2
    rcases w.spec y e k log with ⟨γ', s⟩ | ⟨n, i, t, ek, -, s⟩
    · exact .inr ⟨y, k, γ', meant (by rw [← ahead y e k γ' log, ← s, g]), not_or.2
        ⟨fun z => new (z ▸ (w.seen y).2 ⟨e, k, log⟩), (w.lt y e k log).1.ne'⟩⟩
    · exact .inl ⟨n, i, t, ek, s m g⟩
  have mine : ∀ m, c'.get d = some m → ((c.before x).sized c.seen.length).Meant pub mat Γ H E γ x m := fun m g => meant (by rw [← sized, ← own, g])
  have nonce : ∀ e n i t ek i' t' ek', c'.get d = some (.nonce n i t ek) → c.get e ≠ some (.nonce n i' t' ek') :=
    fun e n i t ek i' t' ek' g g' => (mine _ g).nonce.2 _ (means_before c x ▸ get_mem g') i' t' ek' rfl
  have unique : ∀ e m, c'.get d = some m → c.get e ≠ some m := fun e m g g' => by
    rcases source e m g' with ⟨n, i, t, ek, rfl⟩ | ⟨y, k, γ', s, ne⟩
    · exact nonce e n i t ek i t ek g g'
    cases x <;> try cases hd
    · exact ne (A.meant hc (fun a u R h => w.record_fits ((record_congr (get_before c _ a)).symm.trans h)) (mine m g) s)
    · obtain ⟨-, rfl⟩ := mine m g; exact nonce e _ _ _ _ _ _ _ g g'
  have listing : ∀ e b o o', c'.get d = some (.batch b o) → c.get e ≠ some (.batch b o') := fun e b o o' g g' => by
    rcases source e _ g' with ⟨_, _, _, _, z⟩ | ⟨y, k, γ', s, ne⟩
    · cases z
    obtain ⟨t, M, rfl, -, -, a⟩ := (mine _ g).batch
    obtain ⟨t', M', rfl, -, -, a'⟩ := s.batch
    exact ne ((A.members a a').imp_left fun ⟨e₁, e₂, e₃⟩ => by rw [e₁, e₂, e₃])
  have two {P : Option (Meaning p π) → Prop} {P' : Option (Meaning p π) → Prop} {e e'} (old : P (c.get e) → P' (c.get e') → e = e')
      (l : P (c'.get d) → ¬ P' (c.get e')) (r : P' (c'.get d) → ¬ P (c.get e)) (a : P (c'.get e)) (b : P' (c'.get e')) : e = e' := by
    by_cases z : d = e <;> by_cases z' : d = e'
    · exact z.symm.trans z'
    · exact absurd (other e' z' ▸ b) (l (z ▸ a))
    · exact absurd (other e z ▸ a) (r (z' ▸ b))
    · exact old (other e z ▸ a) (other e' z' ▸ b)
  have grow : G.named ⊆ insert d (G.named ∪ x.names) := subset_union_left.trans (subset_insert ..)
  refine ⟨fun y => ?_, fun y a k a' k' h h' => ?_, fun y a k h => ?_, grow w.zero, fun y a k y' k' h h' => ?_, fun y a k h => ?_,
    fun y hy => ?_, fun e e' m u => ?_, fun e e' b h h' => ?_, fun e e' n i t ek i' t' ek' => ?_, fun sid n a e k h b hb i hn hi => ?_,
    fun sid L rest e k log y hy => ?_, fun k sid i a u hk => ?_, entries ▸ short.le, fun y a k y' a' h h' => ?_⟩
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
    · cases h; exact .inl ⟨γ, by rw [own, sized, later _ _ _ subset_union_right ready plain]⟩
    obtain ⟨-, h2, -, h4⟩ := w.lt y a k h
    obtain ⟨γ', s⟩ := (w.spec y a k h).resolve_right fun ⟨n, i, t, ek, z, _⟩ => plain n i t ek z
    exact .inl ⟨γ', by rw [kept a (mem_union_left _ h2), s, ahead y a k γ' h, later _ _ _ (h4.trans subset_union_left) (w.ready h) plain]⟩
  · rcases List.mem_append.1 (means ▸ hy) with hy | hy
    · obtain ⟨g, z, k, log⟩ := w.source y hy
      exact ⟨by rw [kept _ (mem_union_left _ (named y hy)), g], z, k, List.mem_cons_of_mem _ log⟩
    · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hy)
      exact ⟨own.trans hm, x, _, List.mem_cons_self⟩
  · exact two (P := (· = some m)) (P' := (· = some m)) (w.inj e e' m u) (unique e' m) (unique e m)
  · exact two (P := fun g => ∃ o, g = some (.batch b o)) (P' := fun g => ∃ o, g = some (.batch b o))
      (fun a a' => w.batch e e' b (get_batch.2 a) (get_batch.2 a')) (fun ⟨o, g⟩ ⟨o', g'⟩ => listing e' b o o' g g')
      (fun ⟨o, g⟩ ⟨o', g'⟩ => listing e b o o' g g') (get_batch.1 h) (get_batch.1 h')
  · exact two (P := (· = some (.nonce n i t ek))) (P' := (· = some (.nonce n i' t' ek'))) (w.number e e' n i t ek i' t' ek')
      (nonce e' n i t ek i' t' ek') (nonce e n i' t' ek' i t ek)
  · rw [wiresC _ _ _ hi]
    rw [batch_congr (kept sid (names _ _ _ h (mem_insert_self ..)))] at hb
    rcases List.mem_cons.1 h with h | h
    · cases h; exact before_gamma c hb hn hi
    · have := w.sighted sid n a e k h b hb i hn hi
      rwa [← before_same c x hi this]
  · rw [due_congr (kept sid (names _ _ _ log (mem_insert_self ..)))] at hy
    exact seen ▸ List.mem_cons_of_mem _ ((List.mem_cons.1 log).elim (fun z => by cases z; exact ready y hy) fun log => w.before _ _ _ _ _ log y hy)
  · obtain ⟨hi, ⟨b, hb, hm, mem⟩, h3, h4⟩ := entry k sid i a u (entries ▸ hk)
    have names : (In.hash (.gamma sid (num b.1.com i) a)).names ⊆ G.named ∪ x.names := (List.mem_cons.1 mem).elim (fun z => z ▸ subset_union_right)
      fun z => let ⟨_, _, log⟩ := (w.seen _).1 z; (w.lt _ _ _ log).2.2.2.trans subset_union_left
    refine ⟨hi, ⟨b, (batch_congr (kept sid (names (mem_insert_self ..)))).trans hb, hm, seen ▸ mem⟩, (wiresC _ _ _ hi).trans h3, h4.trans ?_⟩
    simp only [wire_congr (c' := c') w.narrow (kept sid (names (mem_insert_self ..))).symm
      fun j hj e he => (kept e (names (mem_insert_of_mem (mem_take hj he)))).symm]
  · rcases List.mem_cons.1 h with h | h <;> rcases List.mem_cons.1 h' with h' | h'
    · cases h; cases h'; rfl
    · cases h; exact absurd (w.lt _ _ _ h').1 (lt_irrefl _)
    · cases h'; exact absurd (w.lt _ _ _ h).1 (lt_irrefl _)
    · exact w.index _ _ _ _ _ h h'

theorem keeps : Keeps := by
  intro p π _ _ pub mat Γ H E r x γ v r'
  rcases after_cases (pub := pub) (mat := mat) (Γ := Γ) (H := H) (E := E) r x γ v with ⟨old, e⟩ | ⟨d, hd, new, e⟩ <;> simp only [r', e]
  · exact ⟨⟨fun d m g => (get_before ..).trans g, fun _ _ _ hi _ => before_wires _ x hi, Subset.rfl, fun _ => id, id⟩,
      fun _ w _ _ => (before_old w old).symm ▸ w,
      fun y _ => ⟨route_congr fun d _ => (get_before ..).symm, turn_congr fun d _ => (get_before ..).symm⟩⟩
  · refine ⟨⟨fun e m g => by rw [get_add rfl, Option.mem_def.1 g]; rfl, fun _ _ _ hi _ h => by
      simpa only [wires_C hi] using before_wires _ x hi h, subset_union_left.trans (subset_insert ..), fun _ => List.mem_cons_of_mem _, .inl⟩,
      fun hc w ready good => w.add hc (γ := γ) ready hd new (fun m => good (.inr (.inr m))) (not_le.1 fun m => good (.inr (.inl m)))
        (by rfl) (by rfl) (by rfl) _,
      fun y hy => ⟨route_congr fun a ha => ?_, turn_congr fun a ha => ?_⟩⟩ <;>
    exact ((get_add (c := r.1) rfl a).trans (by rw [if_neg fun (z : d = a) => hy d hd new (z ▸ ha), Option.or_none])).symm
end Gyre.Records.Typed

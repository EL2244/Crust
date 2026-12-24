import Seed.Witness.PhaseHostRun
/-! # If all parts have one digest, a replay names a party that nobody corrupted

The adversary drops the part from d to v. The digest of no part passes, so v complains, the batch is void, and the
replay finds that the true part passes. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Host
open Classical Finset Common Seed.Witness
variable {F : Type} [Field F] {τ : Types} {g : Host F τ} {tl : F → τ.Tl → F} {Q : Type} {R : Q → Type}
  (emb : Act F τ → Q) (back : ∀ a, R (emb a) → a.Reply) {h : (x : Q) → Scene F τ → R x × Scene F τ}

def drop (d v : F) (P : Board F τ) : Board F τ :=
  fun i => (P i).map fun y => (y.1, y.2.1, if i = d then Function.update y.2.2.1 v none else y.2.2.1, y.2.2.2)
def framing (A : Finset F) (d v : F) : Prog Q R Unit :=
  chain emb back A [.join, .join] (fun _ => none) fun P =>
    chain emb back A [.deal, .state, .decide, .reveal] (drop d v P) fun _ => .ret ()

variable {emb back} {d v j : F} {m : Member F τ} {x : Inbox F τ}
theorem seen_round {q : Plan F τ} {H e m' o} (a : round q H e m x = some (m', some o)) :
    m'.seen = (noted q m x).seen := by
  rcases round_cases a with ⟨-, -, k, -⟩ | ⟨k, -⟩ | ⟨n, s, b, ps, sl, mv, rfl, -⟩
  · cases k
  · cases k
  · cases mv <;> first | rfl | (subst_vars; rfl)
theorem seen_noted {q : Plan F τ} {s} (l : m.last = some s) (n : s.noted) (t : Step) (i : F) :
    (noted q m x).seen t i = if t = s then m.seen s i <|> if i ∈ active q m then
      ((view q m x).1 s i).map (context q m s, ·.1) else none else m.seen t i := by
  simp only [noted, l, n, if_true, note]
  split_ifs with c <;> first | (subst c; simp [view, *]) | exact congrFun (Function.update_of_ne c ..) i
variable (g d v) in
/-- The statement of j once the part from d to v is dropped. -/
def stated (j : F) : Post F τ := bare (.run (g.fr.run g.plan))
  (.state (g.on fun i => (Decidable.decide (i ≠ d ∨ j ≠ v), g.plan.id (g.fr.run g.plan) i (g.dl i))))
variable (g d v) in
/-- What a member holds after its post of the step s, the n-th of the run. -/
structure Kept (s : Step) (n : ℕ) (m : Member F τ) : Prop where
  batch : m.batch = 0
  out : m.out = g.first
  last : m.last = some s
  joins : m.joins = some (g.on g.key)
  join : ∀ i ∈ g.act, (m.seen .join i).isSome
  deal : 3 ≤ n → (∀ i ∈ g.act, (m.seen .deal i).isSome) ∧ m.held = g.on g.dl
  state : m.seen .state v = if 4 ≤ n then some ((g.stated d v v).1, (g.stated d v v).2.1) else none
variable {s : Step} {n : ℕ}
theorem Kept.name (k : g.Kept d v s n m) : nameOf g.plan m = g.name := by rw [nameOf, k.batch, k.out]; rfl
theorem Kept.act (k : g.Kept d v s n m) : active g.plan m = g.act := by rw [active, k.out]; rfl
theorem Kept.frame (k : g.Kept d v s n m) : frameOf g.plan m = g.fr := by rw [frameOf, k.name, k.act, k.joins]; rfl
theorem Kept.run (k : g.Kept d v s n m) : runOf g.plan m = g.fr.run g.plan := by rw [runOf, k.frame]
theorem Kept.tab (k : g.Kept d v s n m) (h1 : s ≠ .join) (h2 : s ≠ .reveal) : g.tablesOf m x = g.tab := by
  rw [tablesOf, listed, k.name, k.last, if_neg (by simpa using h1), if_neg (by simpa using h2), k.frame]; rfl
theorem view_on {p : F → Post F τ} (c : ∀ i, (p i).1 = context g.plan m s) {i} (hi : i ∈ g.act) :
    (view g.plan m (give s (g.on p) j)).1 s i = some ((p i).2.1, (p i).2.2.1 j, (p i).2.2.2 j) := by
  rw [view_give fun l y e => ?_, on_pos _ hi]; rfl
  obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e
  cases e
  exact c l
/-- Noting the posts of the step s keeps the rest. -/
theorem Kept.note (k : g.Kept d v s n m) (hs : s.noted) {n'} (h1 : 3 ≤ n' → (∀ i ∈ g.act,
    ((noted g.plan m x).seen .deal i).isSome) ∧ m.held = g.on g.dl) (h2 : (noted g.plan m x).seen .state v =
      if 4 ≤ n' then some ((g.stated d v v).1, (g.stated d v v).2.1) else none) (h3 : s ≠ .join) :
    g.Kept d v s n' (noted g.plan m x) := by
  have e : noted g.plan m x = Phase.note g.plan m x (context g.plan m s) s := by simp only [noted, k.last, hs, if_true]
  exact ⟨e ▸ k.batch, e ▸ k.out, e ▸ k.last, e ▸ k.joins, fun i a => by
    rw [seen_noted k.last hs, if_neg h3.symm]; exact k.join i a, fun a => ⟨(h1 a).1, e ▸ (h1 a).2⟩, h2⟩

variable (hl : g.Live tl) (one : ∀ a b : τ.PartD, a = b) (hd : d ∈ g.act) (hv : v ∈ g.act) (ne : d ≠ v)
  (hj : j ∈ g.act)
include hl hj
include one ne in
theorem complains (k : g.Kept d v .deal 2 m) (e : x = give .deal (drop d v (g.on (g.posts tl .deal))) j) :
    ∃ M, round g.plan (g.tablesOf m x) (g.env j) m x = some (M, some (g.stated d v j)) ∧ g.Kept d v .state 3 M := by
  have w : ∀ i ∈ g.act, (view g.plan m x).1 .deal i = some (.deal (g.dl i),
      if i = d ∧ j = v then none else parts g.plan g.tab g.fr i (g.sd i) j, none) := fun i hi => by
    rw [e, view_give fun l y e => ?_, drop, on_pos _ hi]
    · by_cases a : i = d <;> by_cases b : j = v <;> simp [posts, a, b]
    · obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨-, e''⟩ := Option.ite_none_right_eq_some.1 e'
      cases e''
      exact congrArg Ctx.run k.run.symm
  have n := k.note (x := x) rfl (n' := 2) nofun (by rw [seen_noted k.last rfl, if_neg nofun, k.state]) nofun
  have sn : ∀ i ∈ g.act, ((noted g.plan m x).seen .deal i).isSome := fun i hi => by
    rw [seen_noted k.last rfl, if_pos rfl, k.act, if_pos hi, w i hi]; cases m.seen .deal i <;> rfl
  rw [k.tab nofun nofun, round_of hl.timely k.last]
  generalize noted g.plan m x = m₁ at n sn
  generalize (view g.plan m x).1 = y at w
  have r : receive g.plan g.tab (g.env j) m₁ y = g.on fun i =>
      (g.dl i, if i = d ∧ j = v then none else some fun κ => g.pt i κ j, true) := funext fun i => by
    unfold receive
    rw [n.act, n.frame, seedOf, n.name, hl.me]
    by_cases hi : i ∈ g.act
    · rw [if_neg (not_not.2 hi), on_pos _ hi, w i hi]
      dsimp only
      by_cases c : i = j
      · rw [if_pos c, if_neg fun a : i = d ∧ j = v => ne (a.1.symm.trans (c.trans a.2)), c]; rfl
      · rw [if_neg c, if_pos (one _ _)]
        split_ifs
        · rfl
        · exact congrArg (fun u => some (_, u, true)) (acc_true hl c hj)
    · rw [if_pos hi, on_neg _ hi]
  dsimp only
  rw [state, r, n.run]
  refine posts_as (Prod.ext (congrArg Ctx.run n.run) (Prod.ext (congrArg Body.state (funext fun i => ?_)) rfl))
    ⟨n.batch, n.out, rfl, n.joins, n.join, fun _ => ⟨sn, funext fun i => ?_⟩, n.state⟩
  · simp only [on]
    by_cases a : i = d <;> by_cases b : j = v <;> split_ifs <;> simp_all
  · simp only [on]; split_ifs <;> rfl
include hd hv in
theorem voids (k : g.Kept d v .state 3 m) (e : x = give .state (g.on (g.stated d v)) j) :
    ∃ M, round g.plan (g.tablesOf m x) (g.env j) m x = some (M, some (bare (.name g.name) (.decide none))) ∧
      g.Kept d v .decide 4 M := by
  have w := view_on (j := j) (p := g.stated d v) (s := .state) (fun _ => congrArg Ctx.run k.run.symm) hv
  rw [← e] at w
  have n := k.note (x := x) rfl (n' := 4) (fun _ => ⟨fun i a => by
      rw [seen_noted k.last rfl, if_neg nofun]; exact (k.deal le_rfl).1 i a, (k.deal le_rfl).2⟩)
    (by rw [seen_noted k.last rfl, if_pos rfl, k.state, k.act, if_pos hv, w, context, k.run]; rfl) nofun
  rw [round_of hl.timely k.last]
  dsimp only
  rw [spread, if_neg fun a => ?_]
  · exact posts_as (Prod.ext (congrArg Ctx.name n.name) rfl) { n with last := rfl }
  · obtain ⟨-, _, -, a⟩ := a d (n.act ▸ hd)
    obtain ⟨y, _, a, b⟩ := a v (n.act ▸ hv)
    rw [w] at a
    cases a
    simp [on_pos _ hd] at b
theorem reveals (k : g.Kept d v .decide 4 m)
    (e : x = give .decide (g.on fun _ => bare (.name g.name) (.decide none)) j) :
    ∃ M, round g.plan (g.tablesOf m x) (g.env j) m x = some (M, some (bare (.name g.name) (.reveal (g.sd j)))) ∧
      g.Kept d v .reveal 4 M := by
  have n := k.note (x := x) rfl (n' := 4) (fun _ => ⟨fun i a => by
      rw [seen_noted k.last rfl, if_neg nofun]; exact (k.deal (by decide)).1 i a, (k.deal (by decide)).2⟩)
    (by rw [seen_noted k.last rfl, if_neg nofun, k.state]) nofun
  rw [round_of hl.timely k.last]
  dsimp only
  have vt : g.plan.T ≤ votes g.plan (noted g.plan m x) (view g.plan m x).1 none :=
    hl.sizes.2.2.2.1.trans (card_le_card fun i hi => mem_filter.2 ⟨n.act ▸ hi, _, by
      rw [e]; exact view_on (fun _ => congrArg Ctx.name k.name.symm) hi⟩)
  rw [follow, if_pos vt, reveal, seedOf, n.name]
  exact posts_as (Prod.ext (congrArg Ctx.name n.name) rfl) { n with last := rfl }
include hd hv ne in
theorem names (k : g.Kept d v .reveal 4 m)
    (e : x = give .reveal (g.on fun i => bare (.name g.name) (.reveal (g.sd i))) j) :
    ∃ M, round g.plan (g.tablesOf m x) (g.env j) m x = some (M, none) ∧ ∃ y ∈ M.found, y.1.Nonempty := by
  have no : ∀ (m' : Member F τ) c t, t ≠ .reveal → note g.plan m' x c t = m' := fun m' c t a => by
    have u : ∀ i, (under x c).1 t i = none := fun i => by simp [e, under, give, a]
    simp [note, u]
  have la : ∀ (m' : Member F τ) c t, t ≠ .reveal → late g.plan m' x c t = m' := fun m' c t a => by
    rw [late, no m' c t a, ite_self]
  have cu : catchUp g.plan m x = m := by
    simp only [catchUp, la, no, ne_eq, reduceCtorEq, not_false_eq_true, k.joins, false_and, if_false]
    exact congrArg (fun t => { m with joins := t }) k.joins.symm
  have sd : seedsIn g.plan m (view g.plan m x).1 = g.on g.sd := funext fun i => by
    rw [seedsIn, k.act, on]
    split_ifs with hi
    · rw [e, view_on (fun _ => congrArg Ctx.name k.name.symm) hi]; rfl
    · rfl
  have tb : g.tablesOf m x = g.tab := by
    rw [tablesOf, listed, k.name, k.last, if_neg nofun, if_pos rfl, cu, k.frame]; rfl
  rw [tb, round_of hl.timely k.last, show noted g.plan m x = m by simp [noted, k.last, Step.noted]]
  dsimp only
  rw [blame, cu, sd, if_neg (by simp [hl.timely])]
  refine ⟨_, rfl, _, rfl, ?_⟩
  have cm : ∀ s c b, (∀ i ∈ g.act, (m.seen s i).isSome ∧ (b i).isSome) → (compare g.plan m s c b).2 = (∅, ∅) :=
    fun s c b a => by
      have : {i ∈ active g.plan m | m.seen s i = none ∨ b i = none} = ∅ := filter_false_of_mem fun i hi o => by
        have := a i (k.act ▸ hi)
        rcases o with o | o <;> simp [o] at this
      simp only [compare, this]
  have st : v ∈ (statements g.plan g.tab m (g.on g.sd)).1 := mem_filter.2 ⟨k.act ▸ hv, d, k.act ▸ hd,
    g.plan.id (g.fr.run g.plan) d (g.dl d), by rw [trueId, trueDeal, on_pos _ hd, k.frame, k.run]; rfl,
    by simp [entry, k.state, stated, bare, on_pos _ hd], by
      rw [trueShare, on_pos _ hd, on_pos _ hv, Option.bind_some, Option.bind_some, if_neg ne, k.frame]
      exact Option.isSome_iff_exists.2 ⟨_, acc_true hl ne hv⟩⟩
  have c0 := cm .join (.name (nameOf g.plan m)) (fun i => (g.on g.sd i).map fun s =>
    .join (keyPair g.plan g.tab (nameOf g.plan m) i s).1) fun i a => ⟨k.join i a, by simp [on_pos _ a]⟩
  have c1 := cm .deal (.run (runOf g.plan m)) (fun i => (trueDeal g.plan g.tab m (g.on g.sd) i).map .deal)
    fun i a => ⟨(k.deal (by decide)).1 i a, by simp [trueDeal, on_pos _ a]⟩
  simp only [replay, c0, k.joins, reduceCtorEq, if_false, List.cons_append, List.nil_append, List.find?_cons]
  split
  · rename_i a; exact nonempty_iff_ne_empty.2 fun b => of_decide_eq_true a (Prod.ext b rfl)
  split
  · rename_i a; exact nonempty_iff_ne_empty.2 fun b => of_decide_eq_true a (Prod.ext b c1)
  split
  · exact ⟨v, st⟩
  · rename_i a; exact absurd (not_not.1 (of_decide_eq_false a) ▸ st) (notMem_empty _)

omit hj
variable (hh : ∀ a σ, back a (h (emb a) σ).1 = g.reply σ a ∧ (h (emb a) σ).2 = g.step σ a)
  (pa : ∀ j, g.parses (g.stated d v j).2.1 ∧ g.parses (.decide none) ∧ g.parses (.reveal (g.sd j)))
include hh one hd hv ne pa
theorem framing_runs : ∃ r, Runs h (framing emb back g.act d v) (.start g.first) r ∧ r.2.corrupt = ∅ ∧
    g.Framed r.2 := by
  have nd := nodup_toList g.act
  have fg : ∀ {s} {p : F → Post F τ} {σ : Scene F τ}, (∀ i ∈ g.act, (p i).2.1.step = s ∧ g.parses (p i).2.1 ∧
      (i, (p i).1, (p i).2.1) ∈ σ.log) → ∀ j ∈ g.act.toList, ∀ σ' : Scene F τ, σ.log ⊆ σ'.log →
        g.filtered σ' (give s (g.on p) j) = give s (g.on p) j := fun a j _ => filtered_give fun i y e => by
    obtain ⟨hi, e⟩ := Option.ite_none_right_eq_some.1 e
    cases e
    exact a i hi
  obtain ⟨σ₀, c0, -, -, k0, r0⟩ := stage_runs (α := Unit) hh (give .join fun _ => none)
    (fun j m => g.Has .join j m ∧ m.seen = fun _ _ => none) (fun j => some (g.posts tl .join j)) g.act.toList
    (.start g.first) nd ⟨rfl, rfl, rfl⟩ (fun _ => mem_toList.1) (fun j _ => filtered_give nofun) fun j a =>
      ⟨{ out := g.first, last := some .join }, (if_pos ⟨Nat.zero_le _, hl.sizes.2.1, (hl.me j).symm ▸ mem_toList.1 a⟩ :
        join _ _ _ _ = _).trans
        (by rw [hl.me]; rfl), ⟨rfl, rfl, rfl, nofun, nofun, nofun, nofun, nofun, nofun⟩, rfl⟩
  obtain ⟨σ₁, c1, -, -, k1, r1⟩ := stage_runs (α := Unit) hh (give .join (g.on (g.posts tl .join)))
    (fun _ => g.Kept d v .deal 2) (fun j => some (g.posts tl .deal j)) g.act.toList σ₀ nd c0 (fun _ => mem_toList.1)
    (fg fun i a => ⟨rfl, hl.parses _ _, (k0 i (mem_toList.2 a)).2 _ rfl⟩) fun j a => by
      obtain ⟨b1, b2⟩ := (k0 j a).1
      obtain ⟨M, e, k⟩ := goes hl (s' := .deal) rfl nofun (mem_toList.1 a) b1
      refine ⟨M, e, k.batch, k.out, k.last, k.joins le_rfl, fun i hi => ?_, nofun, ?_⟩ <;>
        rw [seen_round e, seen_noted b1.last rfl, b2]
      · rw [if_pos rfl, b1.act, if_pos hi, view_on (fun l => (b1.ctx nofun l).symm) hi]; rfl
      · rw [if_neg nofun]; rfl
  obtain ⟨σ₂, c2, -, -, k2, r2⟩ := stage_runs (α := Unit) hh (give .deal (drop d v (g.on (g.posts tl .deal))))
    (fun _ => g.Kept d v .state 3) (fun j => some (g.stated d v j)) g.act.toList σ₁ nd c1 (fun _ => mem_toList.1)
    (fun j _ => filtered_give fun i y e => by
      obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨hi, e''⟩ := Option.ite_none_right_eq_some.1 e'
      cases e''
      exact ⟨rfl, hl.parses _ _, (k1 i (mem_toList.2 hi)).2 (g.posts tl .deal i) rfl⟩)
    fun j a => complains hl one ne (mem_toList.1 a) (k1 j a).1 rfl
  obtain ⟨σ₃, c3, -, -, k3, r3⟩ := stage_runs (α := Unit) hh (give .state (g.on (g.stated d v)))
    (fun _ => g.Kept d v .decide 4) (fun _ => some (bare (.name g.name) (.decide none))) g.act.toList σ₂ nd c2
    (fun _ => mem_toList.1) (fg fun i a => ⟨rfl, (pa i).1, (k2 i (mem_toList.2 a)).2 _ rfl⟩)
    fun j a => voids hl hd hv (mem_toList.1 a) (k2 j a).1 rfl
  obtain ⟨σ₄, c4, -, -, k4, r4⟩ := stage_runs (α := Unit) hh
    (give .decide (g.on fun _ => bare (.name g.name) (.decide none))) (fun _ => g.Kept d v .reveal 4)
    (fun j => some (bare (.name g.name) (.reveal (g.sd j)))) g.act.toList σ₃ nd c3
    (fun _ => mem_toList.1) (fg fun i a => ⟨rfl, (pa i).2.1, (k3 i (mem_toList.2 a)).2 _ rfl⟩)
    fun j a => reveals hl (mem_toList.1 a) (k3 j a).1 rfl
  obtain ⟨σ₅, c5, -, -, k5, r5⟩ := stage_runs (α := Unit) hh
    (give .reveal (g.on fun i => bare (.name g.name) (.reveal (g.sd i)))) (fun _ M => ∃ y ∈ M.found, y.1.Nonempty)
    (fun _ => none) g.act.toList σ₄ nd c4
    (fun _ => mem_toList.1) (fg fun i a => ⟨rfl, (pa i).2.2, (k4 i (mem_toList.2 a)).2 _ rfl⟩)
    fun j a => names hl hd hv ne (mem_toList.1 a) (k4 j a).1 rfl
  obtain ⟨y, y1, y2⟩ := (k5 v (mem_toList.2 hv)).1
  refine ⟨((), σ₅), r0 _ _ _ ?_, c5.1, v, .inl ⟨y, y1, by rw [c5.2.2, subset_empty]; exact y2.ne_empty⟩⟩
  simp only [mem_toList] at r1 r2 r3 r4 ⊢
  exact r1 _ _ _ (r2 _ _ _ (r3 _ _ _ (r4 _ _ _ (r5 _ _ _ (Runs.ret ..)))))
end Seed.Phase.Host

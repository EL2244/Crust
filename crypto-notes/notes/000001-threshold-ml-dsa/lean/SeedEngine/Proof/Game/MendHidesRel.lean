import SeedEngine.Proof.Game.MendHidesStatic
/-! Two states of the functionality that differ in lasting values or in private values. -/
noncomputable section
namespace SeedEngine.Proof.Game.Hide
open Common Finset Function Classical Setting Swap

section Twin
variable {Q α β α' β' σ : Type} {R : Q → Type}

/-- Two programs of one shape whose results are related. -/
inductive Twin (T : α → β → Prop) : Prog Q R α → Prog Q R β → Prop
  | ret {a b} : T a b → Twin T (.ret a) (.ret b)
  | draw {γ : Type} (p : PMF γ) {k k'} : (∀ c, Twin T (k c) (k' c)) → Twin T (.draw p k) (.draw p k')
  | ask (x : Q) {k k'} : (∀ r, Twin T (k r) (k' r)) → Twin T (.ask x k) (.ask x k')

theorem Twin.bind {T : α → β → Prop} {T' : α' → β' → Prop} {p : Prog Q R α} {p' : Prog Q R β} (h : Twin T p p')
    {f : α → Prog Q R α'} {f' : β → Prog Q R β'} (k : ∀ a b, T a b → Twin T' (f a) (f' b)) : Twin T' (p >>= f) (p' >>= f') := by
  induction h with
  | ret t => exact k _ _ t
  | draw p _ ih => exact .draw p ih
  | ask x _ ih => exact .ask x ih

theorem Twin.map {T : α → β → Prop} {T' : α' → β' → Prop} {p : Prog Q R α} {p' : Prog Q R β} (h : Twin T p p')
    {f : α → α'} {f' : β → β'} (k : ∀ a b, T a b → T' (f a) (f' b)) : Twin T' (f <$> p) (f' <$> p') :=
  h.bind (f := fun a => pure (f a)) (f' := fun b => pure (f' b)) fun a b t => .ret (k a b t)

theorem Twin.refl (p : Prog Q R α) : Twin Eq p p := by
  induction p with
  | ret a => exact .ret rfl
  | draw p k ih => exact .draw p ih
  | ask x k ih => exact .ask x ih

theorem Twin.eq {p p' : Prog Q R α} (h : Twin Eq p p') : p = p' := by
  induction h with
  | ret t => rw [t]
  | draw p _ ih => rw [funext ih]
  | ask x _ ih => rw [funext ih]

theorem Twin.serve {Q' : Type} {R' : Q' → Type} {T : σ → σ → Prop} {o : Q' → Bool} {g g' : (c : Q') → σ → Prog Q R (R' c × σ)}
    (k : ∀ c s s', o c = false → T s s' → Twin (fun r r' => r.1 = r'.1 ∧ T r.2 r'.2) (g c s) (g' c s'))
    {A : Prog Q' R' α} (hA : A.Calls o 0) {s s'} (hs : T s s') :
    Twin (fun r r' => r.1 = r'.1) (A.serve g s) (A.serve g' s') := by
  induction A generalizing s s' with
  | ret a => exact .ret rfl
  | draw p f ih => exact .draw p fun b => ih b (hA b) hs
  | ask c f ih =>
    have z : o c = false := by simpa using hA.1
    refine (k c s s' z hs).bind (f := fun r => (f r.1).serve g r.2) (f' := fun r => (f r.1).serve g' r.2) fun r r' t => ?_
    obtain ⟨a, u⟩ := r
    obtain ⟨a', u'⟩ := r'
    obtain ⟨rfl, t⟩ := t
    exact ih a (by simpa [z] using hA.2 a) t
end Twin

variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {pass pv : Prop}

/-- The private values in two records. -/
def Differ (pv : Prop) (P : G.Program) (a a' : G.H → Option G.Priv) : Prop :=
  ∀ j, a' j = a j ∨ ∃ b b', a j = some b ∧ a' j = some b' ∧ pv ∧ P.Sealed ∧ j ∉ G.plus.1 ∧ P.Blind j b b'

section Differ
variable {P : G.Program} {a a' : G.H → Option G.Priv} (h : Differ pv P a a')
include h

theorem Differ.isSome (j) : (a' j).isSome = (a j).isSome := by rcases h j with e | ⟨_, _, e, e', -⟩ <;> simp [*]

theorem Differ.none (j) : a' j = none ↔ a j = none := by rcases h j with e | ⟨_, _, e, e', -⟩ <;> simp [*]

theorem Differ.eq (ns : ¬ P.Sealed) : a' = a := funext fun j => (h j).resolve_right fun ⟨_, _, k⟩ => ns k.2.2.2.1

theorem Differ.symm : Differ pv P a' a := fun j => (h j).imp Eq.symm fun ⟨b, b', e, e', c, d, m, k⟩ =>
  ⟨b', b, e', e, c, d, m, blind_symm k⟩

theorem Differ.some {j b} (e : a j = some b) : ∃ b', a' j = some b' ∧ (b = b' ∨ pv ∧ P.Sealed ∧ j ∉ G.plus.1 ∧ P.Blind j b b') := by
  rcases h j with k | ⟨c, c', k, k', r⟩
  · exact ⟨b, k.trans e, .inl rfl⟩
  · obtain rfl := Option.some.inj (k.symm.trans e)
    exact ⟨c', k', .inr r⟩

theorem Differ.unlike (x : G.Priv) : Unlike pv P (fun j => (a j).getD x) fun j => (a' j).getD x := fun j => by
  rcases h j with k | ⟨c, c', k, k', r⟩
  · exact .inl (by simp only [k])
  · exact .inr (by simpa only [k, k', Option.getD_some] using r)
end Differ

/-- What holds of a record on the streams `t`. -/
structure Tidy (X : G.Profile) (B : G.Record) (t : G.Sets → G.Stream) : Prop where
  parse : X.parse B.x = some B.req
  values : B.req.prog.Values (B.hand t)
  allowed : ∀ j a, B.priv j = some a → B.req.prog.allowed j a
  own : ∀ p, (B.own p).isSome → ¬ B.req.prog.Formed p
  stands : ∀ p j value e a, B.req.prog.role p = .input j value → j ∈ G.plus.1 → B.given j (B.req.prog.round p) = some e →
    B.priv j = some a → B.own p = some (B.req.prog.truth (B.hand t) (fun _ => a) e p)
  entry : ∀ j r e, B.given j r = some e → Nonempty G.Entry ∧ (B.priv j).isSome

theorem Tidy.congr {B : G.Record} {t t' : G.Sets → G.Stream} (h : Tidy X B t) (k : known t = known t') {las : G.Lass}
    (hl : ∀ s l, las s l ∈ (G.kind s).W) {pr} (d : Differ pv B.req.prog B.priv pr) : Tidy X { B with las := las, priv := pr } t' := by
  refine ⟨h.parse, ⟨h.values.1, hl⟩, fun j a q => ?_, h.own, fun p j v e a r m g q => ?_,
    fun j r e g => ⟨(h.entry j r e g).1, (d.isSome j).trans (h.entry j r e g).2⟩⟩
  · obtain ⟨b, q', rfl | k⟩ := d.symm.some q
    exacts [h.allowed j a q', k.2.2.2.1]
  · obtain ⟨b, q', rfl | k'⟩ := d.symm.some q
    · exact (h.stands p j v e a r m g q').trans (congrArg some (truth_plus (h := B.hand t)
        (h' := ({ B with las := las, priv := pr } : G.Record).hand t') k rfl r m _ _))
    · exact absurd m k'.2.2.1

/-- A record with the streams `t`, and the same record with the lasting values `las`, the private values `pr` and the streams
`t'`. -/
structure Pair (X : G.Profile) (M : G.Program → G.Matching) (pass pv : Prop) (B : G.Record) (las : G.Lass)
    (pr : G.H → Option G.Priv) (t t' : G.Sets → G.Stream) : Prop where
  tidy : Tidy X B t
  mem : ∀ s l, las s l ∈ (G.kind s).W
  known : known t = known t'
  rest : (M B.req.prog).rest t = (M B.req.prog).rest t'
  first : B.first.isSome → pass ∧ B.Joined ∧ B.req.prog.span ≤ B.stage ∧
    ∀ j, B.req.prog.late j (Program.held j t) = B.req.prog.late j (Program.held j t')
  priv : Differ pv B.req.prog B.priv pr
  same : pv → las = B.las

theorem Pair.joined {B las pr t t'} (h : Pair X M pass pv B las pr t t') :
    Record.Joined { B with las := las, priv := pr } ↔ B.Joined := by
  simp only [Record.Joined, h.priv.isSome]

theorem Pair.alike {B las pr t t'} (h : Pair X M pass pv B las pr t t') :
    (M B.req.prog).Alike (B.hand t) (({ B with las := las, priv := pr } : G.Record).hand t') := ⟨h.known, h.rest, rfl, rfl⟩

/-- Stores with the same wires and the same points at corrupt holders. -/
def Stores (t t' : G.Store) : Prop := ∀ k l, (t k l = none ∧ t' k l = none) ∨ ∃ y y', t k l = some y ∧ t' k l = some y' ∧
  y.1 ∈ (G.kind k).W ∧ y'.1 ∈ (G.kind k).W ∧ ∀ j ∈ G.corrupt, y.2 j = y'.2 j

variable (G) in
/-- The outputs under one digest. -/
abbrev Made := Option ((s : G.S) → G.Out s → Option (Option G.Address × (G.kind s).P))

/-- Outputs with the same addresses, and with the same values where they have one. -/
def Mades (m m' : Made G) : Prop := (m = none ↔ m' = none) ∧ ∀ k u, (m'.bind (· k u)).bind (·.1) = (m.bind (· k u)).bind (·.1) ∧
  ((m.bind (· k u)).map (·.2)).getD 0 ∈ (G.kind k).W ∧
  (((m.bind (· k u)).bind (·.1)).isSome → (m'.bind (· k u)).map (·.2) = (m.bind (· k u)).map (·.2))

/-- The same state of a run, or a pass on both sides. -/
def Runs (pass : Prop) (a a' : G.Stand) : Prop :=
  (a' = a ∧ ∀ out, a ≠ .passed out) ∨ pass ∧ ∃ out out', a = .passed out ∧ a' = .passed out'

/-- The records and streams of two states. -/
structure Recs (X : G.Profile) (M : G.Program → G.Matching) (pass pv : Prop) (s s' : G.Func) : Prop where
  known : s'.known = s.known
  none : ∀ rid, s.records rid = none → s'.records rid = none ∧ s'.hid rid = s.hid rid
  some : ∀ rid B, s.records rid = some B → s.known.isSome ∧ ∃ las pr, s'.records rid = some { B with las := las, priv := pr } ∧
    Pair X M pass pv B las pr (s.streams B.req.prog rid) (s'.streams B.req.prog rid)
  went : ∀ i n y, s.went i n = .some y → ∃ B, s.records y.2 = .some B ∧ B.req.prog = y.1
  going : ∀ i n rid r, s.stand i n = .going rid r → ∃ B, s.records rid = .some B ∧ B.Joined

/-- The relation. -/
structure Rel (X : G.Profile) (M : G.Program → G.Matching) (pass pv : Prop) (s s' : G.Func) : Prop where
  recs : Recs X M pass pv s s'
  count : s'.count = s.count
  salt : s'.salt = s.salt
  entry : s'.entry = s.entry
  went : s'.went = s.went
  holds : s'.holds = s.holds
  store : Stores s.store s'.store
  stood : ∀ i, Stores (s.stood i) (s'.stood i)
  stand : ∀ i n, Runs pass (s.stand i n) (s'.stand i n)
  made : ∀ g, Mades (s.made g) (s'.made g)
  salted : ∀ i, (s.salt i).isSome → i ∉ G.corrupt ∧ s.known.isSome
  kept : pv → s'.store = s.store

theorem streams_congr {s u : G.Func} {rid : G.Dg} (k : u.known = s.known) (h : u.hid rid = s.hid rid) {P : G.Program} :
    u.streams P rid = s.streams P rid := by
  unfold Func.streams
  rw [k, h]
  cases s.known with
  | none => exact congrArg _ (funext fun _ => h)
  | some _ => rfl

/-- A step that leaves records and streams as they are. -/
theorem Recs.same {s s' u u' : G.Func} (h : Recs X M pass pv s s') (k : u'.known = u.known) (k₀ : s.known.isSome → u.known = s.known)
    (hid : u.hid = s.hid) (hid' : u'.hid = s'.hid) (r : u.records = s.records) (r' : u'.records = s'.records)
    (went : ∀ i n y, u.went i n = .some y → s.went i n = .some y ∨ ∃ B, s.records y.2 = .some B ∧ B.req.prog = y.1)
    (going : ∀ i n rid r, u.stand i n = .going rid r → (∃ r, s.stand i n = .going rid r) ∨ ∃ B, s.records rid = .some B ∧ B.Joined) :
    Recs X M pass pv u u' where
  known := k
  none rid e := by rw [r', hid, hid']; exact h.none rid (r ▸ e)
  some rid B e := by
    obtain ⟨a, las, pr, b, c⟩ := h.some rid B (r ▸ e)
    refine ⟨k₀ a ▸ a, las, pr, r' ▸ b, ?_⟩
    rwa [streams_congr (k₀ a) (congrFun hid rid), streams_congr (k.trans ((k₀ a).trans h.known.symm)) (congrFun hid' rid)]
  went i n y e := r ▸ (went i n y e).elim (h.went i n y) id
  going i n rid m e := r ▸ (going i n rid m e).elim (fun ⟨m, e⟩ => h.going i n rid m e) id

/-- A step that changes the record and the hidden stream of one name. -/
theorem Recs.note {s s' u u' : G.Func} (h : Recs X M pass pv s s') {rid : G.Dg} {B : G.Record} {las : G.Lass} {pr}
    (kn : s.known.isSome)
    (k : u.known = s.known) (k' : u'.known = s'.known) (hid : ∀ n ≠ rid, u.hid n = s.hid n) (hid' : ∀ n ≠ rid, u'.hid n = s'.hid n)
    (r : u.records = update s.records rid (.some B))
    (r' : u'.records = update s'.records rid (.some { B with las := las, priv := pr }))
    (pair : Pair X M pass pv B las pr (u.streams B.req.prog rid) (u'.streams B.req.prog rid))
    (grow : ∀ B₀, s.records rid = .some B₀ → B.req = B₀.req ∧ (B₀.Joined → B.Joined)) (went : u.went = s.went)
    (going : ∀ i n rid r, u.stand i n = .going rid r → ∃ r, s.stand i n = .going rid r) : Recs X M pass pv u u' where
  known := k'.trans (h.known.trans k.symm)
  none n e := by
    have ne : n ≠ rid := fun c => by simp [r, c] at e
    rw [r, update_of_ne ne] at e
    rw [r', update_of_ne ne, hid n ne, hid' n ne]
    exact h.none n e
  some n C e := by
    refine ⟨k ▸ kn, ?_⟩
    by_cases c : n = rid
    · subst c
      rw [r, update_self] at e
      obtain rfl := Option.some.inj e
      exact ⟨las, pr, by rw [r', update_self], pair⟩
    · rw [r, update_of_ne c] at e
      obtain ⟨-, l, q, b, d⟩ := h.some n C e
      refine ⟨l, q, by rw [r', update_of_ne c, b], ?_⟩
      rwa [streams_congr k (hid n c), streams_congr k' (hid' n c)]
  went i n y e := by
    obtain ⟨C, a, b⟩ := h.went i n y (went ▸ e)
    by_cases c : y.2 = rid
    · exact ⟨B, by rw [r, c, update_self], by rw [(grow C (c ▸ a)).1, b]⟩
    · exact ⟨C, by rw [r, update_of_ne c, a], b⟩
  going i n m z e := by
    obtain ⟨z, e⟩ := going i n m z e
    obtain ⟨C, a, b⟩ := h.going i n m z e
    by_cases c : m = rid
    · exact ⟨B, by rw [r, c, update_self], (grow C (c ▸ a)).2 b⟩
    · exact ⟨C, by rw [r, update_of_ne c, a], b⟩

theorem put_cases {β : Type} (s : G.H → ℕ → β) (i n b j m) :
    (j = i ∧ m = n ∧ put s i n b j m = b) ∨ (¬ (j = i ∧ m = n) ∧ put s i n b j m = s j m) := by
  by_cases h : j = i ∧ m = n
  · obtain ⟨rfl, rfl⟩ := h; exact .inl ⟨rfl, rfl, by simp [put]⟩
  · refine .inr ⟨h, ?_⟩
    unfold put
    by_cases e : j = i
    · subst e; rw [update_self, update_of_ne fun k => h ⟨rfl, k⟩]
    · rw [update_of_ne e]

theorem runs_put {a a' : G.H → ℕ → G.Stand} (h : ∀ i n, Runs pass (a i n) (a' i n)) (i n) {b b'} (k : Runs pass b b') :
    ∀ j m, Runs pass (put a i n b j m) (put a' i n b' j m) := fun j m => by
  rcases put_cases a i n b j m with ⟨rfl, rfl, e⟩ | ⟨c, e⟩ <;> rcases put_cases a' _ _ b' j m with ⟨c₁, c₂, e'⟩ | ⟨c', e'⟩
  · rwa [e, e']
  · exact absurd ⟨rfl, rfl⟩ c'
  · exact absurd ⟨c₁, c₂⟩ c
  · rw [e, e']; exact h j m

theorem going_put {a : G.H → ℕ → G.Stand} {i n b j m rid r} (e : put a i n b j m = .going rid r) :
    a j m = .going rid r ∨ j = i ∧ m = n ∧ b = .going rid r := by
  rcases put_cases a i n b j m with ⟨c, d, k⟩ | ⟨-, k⟩
  exacts [.inr ⟨c, d, k.symm.trans e⟩, .inl (k.symm.trans e)]

theorem Runs.cases {a a' : G.Stand} (h : Runs pass a a') : a' = a ∨ ∃ out out', a = .passed out ∧ a' = .passed out' :=
  h.imp And.left And.right

theorem Stores.put {t t' : G.Store} (h : Stores t t') {k l v v' y y'}
    (e : (v ∈ (G.kind k).W ∧ (G.kind k).pts.Shares ((G.kind k).slot (G.lasSlot k l)) Set.univ G.f y v) ↔
      (v' ∈ (G.kind k).W ∧ (G.kind k).pts.Shares ((G.kind k).slot (G.lasSlot k l)) Set.univ G.f y' v'))
    (c : ∀ j ∈ G.corrupt, y j = y' j) : Stores (t.put k l v y) (t'.put k l v' y') := by
  have n : t k l = none ↔ t' k l = none := by rcases h k l with ⟨a, b⟩ | ⟨_, _, a, b, -⟩ <;> simp [a, b]
  unfold Store.put
  by_cases z : t k l = none ∧ v ∈ (G.kind k).W ∧ (G.kind k).pts.Shares ((G.kind k).slot (G.lasSlot k l)) Set.univ G.f y v
  · rw [if_pos z, if_pos ⟨n.1 z.1, e.1 z.2⟩]
    intro k₁ l₁
    by_cases a : k₁ = k
    · subst a
      rw [update_self, update_self]
      by_cases b : l₁ = l
      · subst b
        exact .inr ⟨_, _, update_self .., update_self .., z.2.1, (e.1 z.2).1, c⟩
      · rw [update_of_ne b, update_of_ne b]; exact h _ _
    · rw [update_of_ne a, update_of_ne a]; exact h _ _
  · rwa [if_neg z, if_neg fun w => z ⟨n.2 w.1, e.2 w.2⟩]

theorem Stores.mem {t t' : G.Store} (h : Stores t t') (k l) : t.at none k l ∈ (G.kind k).W ∧ t'.at none k l ∈ (G.kind k).W := by
  rcases h k l with ⟨a, b⟩ | ⟨y, y', a, b, c, d, -⟩ <;> simp [Store.at, *]

theorem Stores.points {t t' : G.Store} (h : Stores t t') {j} (hj : j ∈ G.corrupt) : t.at (some j) = t'.at (some j) := by
  funext k l
  rcases h k l with ⟨a, b⟩ | ⟨y, y', a, b, -, -, c⟩ <;> simp [Store.at, *]

theorem Stores.isSome {t t' : G.Store} (h : Stores t t') (k l) : (t' k l).isSome = (t k l).isSome := by
  rcases h k l with ⟨a, b⟩ | ⟨y, y', a, b, -⟩ <;> simp [a, b]

/-! ## A new hidden stream -/

theorem reset_streams {s : G.Func} (kn : s.known.isSome) {P : G.Program} (N : G.Matching) (rid : G.Dg) (T) :
    (s.reset P N rid T).streams P rid = pick (epsilon fun a =>
      N.rest (pick a (s.streams P rid)) = N.rest (s.streams P rid) ∧ T (pick a (s.streams P rid))) (s.streams P rid) := by
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 kn
  simp only [Func.streams, Func.reset, e, update_self, Option.getD_some, pick_pick]

theorem reset_spec {s : G.Func} (kn : s.known.isSome) {P : G.Program} {N : G.Matching} {rid : G.Dg}
    {T : (G.Sets → G.Stream) → Prop}
    (h : ∃ a, N.rest (pick a (s.streams P rid)) = N.rest (s.streams P rid) ∧ T (pick a (s.streams P rid))) :
    known ((s.reset P N rid T).streams P rid) = known (s.streams P rid) ∧
      N.rest ((s.reset P N rid T).streams P rid) = N.rest (s.streams P rid) ∧ T ((s.reset P N rid T).streams P rid) := by
  rw [reset_streams kn]
  exact ⟨known_pick .., epsilon_spec h⟩

theorem reset_hid (s : G.Func) {P : G.Program} (N : G.Matching) (rid : G.Dg) (T) :
    ∀ n ≠ rid, (s.reset P N rid T).hid n = s.hid n :=
  fun _ c => update_of_ne c ..

end SeedEngine.Proof.Game.Hide

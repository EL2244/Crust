import Gyre.Late.Proof.Record
import Gyre.Engine.Proof.Basic
/-! # The invariant, the relation between the two games, and the steps of `Records` -/
noncomputable section
namespace Gyre.Late
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
variable {p : Setup} {κ : Kinds p} (F : Format κ) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)

/-- What holds in each state of a run on a fixed table, under any hook. It reads the blank state alone. -/
structure Inv (ν : Fin p.procs → κ.Digest) (s : State κ) : Prop where
  data : ∀ a d d', .datum a d ∈ s.log → .datum a d' ∈ s.log → d = d'
  reads : ∀ x y y', .read x y ∈ s.log → .read x y' ∈ s.log → y = y'
  honest : ∀ (n : ℕ) x, s.procs[n]? = some x → x.party ∉ p.C ∧ (∃ h : n < p.procs, x.hello.1 = ν ⟨n, h⟩) ∧
    (∀ c a w B, x.job = .sign c a w B → (s.stored x.party a).isSome) ∧
    (x.batch = none → x.own = none ∧ x.seen = none ∧ x.said = [] ∧ x.halted = false)
  joined : ∀ x ∈ s.procs, ∀ sid M, x.batch = some (sid, M) → ∃ obj, .datum (.list x.job M obj (s.named x)) sid ∈ s.log ∧ ∃ k ∈ x.own, ∃ a γ,
    .datum (.dealt sid x.party k.digests) a ∈ s.log ∧ .read (.challenge a) γ ∈ s.log
  lists : ∀ job M obj key sid, .datum (.list job M obj key) sid ∈ s.log → (∃ x ∈ s.procs, x.job = job ∧ x.batch = some (sid, M) ∧ M x.party = some x.hello) ∧
    p.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ p.T + p.f ∧
    (∀ i ∉ p.C, ∀ m ∈ M i, ∃ y ∈ s.procs, y.party = i ∧ y.job = job ∧ y.hello = m) ∧
    ∀ a ∈ obj, (M a.1).isSome ∧ (M a.2).isSome ∧ (a.1 ∈ p.C ∨ a.2 ∈ p.C)
  listed : ∀ x ∈ s.procs, ∀ b ∈ x.batch, b.2 x.party = some x.hello
  tested : ∀ x ∈ s.procs, ∀ b ∈ x.batch, ∀ V ∈ x.seen, Chain s.log V.head V.rest V.V ∧ x.party ∈ V.D ∧ p.T ≤ #V.D ∧ ∃ h u,
    .datum (.first b.1 V.D h u) V.head ∈ s.log ∧ ∀ i, if i ∈ V.D then (b.2 i).isSome ∧ ∃ k ∈ h i,
      if i ∈ p.C then ∃ w key a γ u, (∃ d ∈ κ.pick (Late.listed b.2) x.party k.digests, .datum (.parcel w) d ∈ s.log) ∧
        .read (.kappa key b.1 i x.party) (κ.kappa w) ∈ s.log ∧ .read (.stream key b.1 i x.party) u ∈ s.log ∧
        .datum (.dealt b.1 i k.digests) a ∈ s.log ∧ .read (.challenge a) γ ∈ s.log ∧
        x.points i = κ.spread (rows x.job b.2) u + κ.item (rows x.job b.2) w ∧
        ∑ e, point x.party ^ e.val • k.sigma b.2 i e = total γ (x.points i)
      else ∃ y ∈ s.member b.1 i, y.1.own = some k else h i = none
  firsts : ∀ sid D h u d, .datum (.first sid D h u) d ∈ s.log →
    ∃ x ∈ s.procs, x.batch.map (·.1) = some sid ∧ ∃ V ∈ x.seen, V.head = d ∧ V.D = D
  aux : ∀ sid D D' h h' u u' d d', .datum (.first sid D h u) d ∈ s.log → .datum (.first sid D' h' u') d' ∈ s.log → u = u'
  coins : ∀ x ∈ s.procs, ∀ W ∈ x.seen, ∀ rest r, rest ++ [.coin r] <+: W.rest → ∃ V, Chain s.log W.head rest V ∧ .read (.challenge V) r ∈ s.log
  said : ∀ x ∈ s.procs, ∀ y rest, (y, rest) ∈ x.said → match y with
    | .vouch V => ∃ W ∈ x.seen, rest <+: W.rest ∧ Chain s.log W.head rest V
    | .shares V d => (∃ W ∈ x.seen, rest <+: W.rest ∧ Chain s.log W.head rest V) ∧ ∃ v, .datum (.body v) d ∈ s.log
    | .vote => True
  disk : ∀ k ∈ s.disk, ∃ x ∈ s.procs, x.party = k.party ∧ (∃ c, x.job = .keygen c) ∧ x.batch.map (·.1) = some k.sid ∧
    ∃ W ∈ x.seen, ∃ rest V, rest <+: W.rest ∧ Chain s.log W.head rest V ∧ .datum (.name k.sid V k.rho k.t) k.name ∈ s.log
  names : ∀ sid V rho t d, .datum (.name sid V rho t) d ∈ s.log → ∃ k ∈ s.disk, k.name = d ∧ k.sid = sid
  first : ∀ job sid V k, (job, sid, V, k) ∈ s.first → ∃ x ∈ s.procs, x.job = job ∧ x.batch.map (·.1) = some sid ∧
    ∃ W ∈ x.seen, ∃ rest, rest <+: W.rest ∧ Chain s.log W.head rest V
  disclosed : ∀ j sid, (j, sid) ∈ s.disclosed → (s.member sid j).isSome
/-- A record of a run with unequal nonces and no clash. -/
def Sane (ν : Fin p.procs → κ.Digest) (ρ : Record κ) : Prop := Function.Injective ν ∧ Inv ν ρ ∧ Bound ρ.log ∧ ρ.blank = ρ
/-- The state of `Gyre.Engine` that stands for `s` under the record. -/
structure Rel (ρ : Record κ) (ω : Coins p) (s : State κ) (s' : Engine.State p) : Prop where
  procs : s'.procs = s.procs.map (proc' ρ)
  said : ∀ j sid y, (j, sid, y) ∈ s'.said ↔ ∃ x ∈ s.procs, x.party = j ∧ ∃ b ∈ x.batch, sid = sid' ρ b.1 ∧ ∃ c ∈ x.said, y = claim' ρ c.1
  disclosed : s'.disclosed = s.disclosed.map fun y => (y.1, sid' ρ y.2)
  disk : s'.disk = s.disk.map fun k => (k.party, name' ρ k.name, k.s1)
  first : s'.first = s.first.map fun y => (sid' ρ y.2.1, viewAt ρ y.2.2.1, y.2.2.2)
  own : ∀ (n : ℕ) x, s.procs[n]? = some x → ∀ b ∈ x.batch, ∀ k ∈ x.own,
    k.sigma b.2 x.party = (header (rows x.job b.2) (ω.of n) (gamma ρ b.1 x.party k.digests)).sigma
  points : ∀ x ∈ s.procs, ∀ b ∈ x.batch, ∀ V ∈ x.seen, ∀ i ∈ V.D, i ∉ p.C → ∀ y ∈ s.member b.1 i,
    x.points i = fun t => (trim (rows x.job b.2) (ω.of y.2) t).at x.party

section Hosts
variable {Q σ σ' : Type} {R : Q → Type}
/-- The late game on a fixed table. -/
def hostL (T : (x : In κ) → x.Out) (hook : Hook κ Q R σ) (ω : Draws κ) (x : In κ ⊕ Move κ) (s : State κ × σ) :
    Prog Q R (Two In.Out (fun _ => Reply κ) x × State κ × σ) :=
  (answer F Γ H E hook ω x s).via fun | .inl a => call a | .inr y => pure (T y)
/-- The translator over the game of `Gyre.Engine`, on fixed tables. -/
def hostE (ρ : Record κ) (g : Tables κ) (hook : Engine.Hook p Q R σ') (ω : Draws κ) (x : In κ ⊕ Move κ)
    (s : State κ × Engine.State p × σ') : Prog Q R (Two In.Out (fun _ => Reply κ) x × State κ × Engine.State p × σ') :=
  (fun y => (y.1.1, y.1.2, y.2)) <$> (translate ρ F Γ H E ω.2 x s.1).serve (fun
    | .inl mv, t => (Engine.answer Γ H E hook ω.1 mv t).via fun | .inl a => call a | .inr y => pure (g.1 y)
    | .inr y, t => pure (g.2 y, t)) s.2
/-- Two hooks make the same calls and release the same values. -/
def Fitting (ρ : Record κ) (ω : Draws κ) (hook : Hook κ Q R σ) (hook' : Engine.Hook p Q R σ') (Z : State κ → σ → σ' → Prop) : Prop :=
  (∀ s x sid V note v z, hook false s x sid V note v z = pure (v, z)) ∧
  (∀ s t z z', s.log <:+ t.log → (∀ (n : ℕ) x, s.procs[n]? = some x → ∃ y, t.procs[n]? = some y ∧ x.Grows y) → Z s z z' → Z t z z') ∧
  ∀ s s' x M sid V note v z z', Inv ω.2 s → Under ρ s → Rel ρ ω.1 s s' → x ∈ s.procs → x.batch = some (sid, M) → x.seen = some V →
    (place Γ H E s x).2 = true → (place Γ H E s x).1.front.1 ∈ ({3, 4} : Set ℕ) → v = (place Γ H E s x).1.front.2.1 →
    note = (place Γ H E s x).1.front.2.2 → Z s z z' →
    Twin (fun y y' => y.1 = y'.1 ∧ Z s y.2 y'.2) (hook true s x sid V note v z)
      (hook' s' (sid' ρ sid) x.party (view ρ V.head V.rest) note v z')
end Hosts

/-- The table of digests inside a table of all oracles. -/
def hashes' (T : (x : In κ) → x.Out) : κ.Node → κ.Digest := fun n => T (.hash n)
/-- An entry agrees with the table. -/
def Entry.Fits (T : (x : In κ) → x.Out) : Entry κ → Prop
  | .datum a d => d = value (hashes' T) (F.code a)
  | .read x y => y = T x
/-- What a run on a fixed table keeps: the log agrees with the table, each first transcript carries the key of a process of its
batch, and while no two data share a digest the invariant holds. -/
def Kept (T : (x : In κ) → x.Out) (ν : Fin p.procs → κ.Digest) (s : State κ) : Prop :=
  (∀ e ∈ s.log, Entry.Fits F T e) ∧
  (Bound s.log → ∀ sid D h u d, .datum (.first sid D h u) d ∈ s.log → ∃ x ∈ s.procs, x.batch.map (·.1) = some sid ∧
    u = F.aux (s.named x)) ∧
  (Bound s.log → Inv ν s)
/-- The invariant is kept, and a state under the record has earlier states under it. The same holds for the shadow. -/
def Keeps : Prop := ∀ (p : Setup) (κ : Kinds p) (F : Format κ) Γ (_ : Γ.Good) H E (Q σ : Type) (R : Q → Type), (∀ a, NoDraw (F.code a)) →
  (∀ T (hook : Hook κ Q R σ) ω x s, Function.Injective ω.2 → Kept F T ω.2 s.1 →
    Leaves (fun y => Kept F T ω.2 y.2.1 ∧ s.1.log <:+ y.2.1.log) (hostL F Γ H E T hook ω x s)) ∧
  (∀ T (hook : Hook κ Q R σ) ω x s ρ, Leaves (fun y => Under ρ y.2.1 → Under ρ s.1) (hostL F Γ H E T hook ω x s)) ∧
  ∀ ρ g (hook : Engine.Hook p Q R σ) ω x s, Leaves (fun y => Under ρ y.2.1 → Under ρ s.1) (hostE F Γ H E ρ g hook ω x s)
/-- Routes are one to one. -/
def Routes : Prop := ∀ (p : Setup) (κ : Kinds p) (F : Format κ) Γ (_ : Γ.Good) H E ν (ρ : Record κ), p.Ok → Sane ν ρ →
  Function.Injective (route ρ F Γ H E)
/-- One call. While either game stays under the record, both give the same reply and stay related. -/
def Step : Prop := ∀ (p : Setup) (κ : Kinds p) (F : Format κ) Γ (_ : Γ.Good) H E (Q σ σ' : Type) (R : Q → Type) (ρ : Record κ) g ω
  (hook : Hook κ Q R σ) (hook' : Engine.Hook p Q R σ') Z x s s' z z', p.Ok → (∀ a, NoDraw (F.code a)) → Sane ω.2 ρ →
  Fitting Γ H E ρ ω hook hook' Z → Inv ω.2 s → Under ρ s → Rel ρ ω.1 s s' → Z s z z' →
  Twin (fun y y' => Under ρ y.2.1 ∨ Under ρ y'.2.1 → y.1 = y'.1 ∧ y'.2.1 = y.2.1.blank ∧ Rel ρ ω.1 y.2.1 y'.2.2.1 ∧ Z y.2.1 y.2.2 y'.2.2.2)
    (hostL F Γ H E (table ρ F Γ H E g) hook ω x (s, z)) (hostE F Γ H E ρ g hook' ω x (s.blank, s', z'))
/-- The planted hooks fit. -/
def Hooks : Prop := ∀ (p : Setup) (κ : Kinds p) (_ : Format κ) Γ (_ : Γ.Good) H E (Q : Type) (R : Q → Type) (ρ : Record κ) ω g N rho t
  (attempt : List Fq × Bytes → Prog Q R (List (List Fq))), (∀ a, NoDraw (attempt a)) → p.Ok → Sane ω.2 ρ → ∃ Z, Z .empty ([], 0) ([], 0) ∧
  Fitting Γ H E ρ ω (planted Γ H E g N rho t attempt) (Engine.planted Γ H E g N rho t attempt ω.1) Z
/-- A win without luck is a win without luck in `Gyre.Engine`. -/
def Ends : Prop := ∀ (p : Setup) (κ : Kinds p) Γ (_ : Γ.Good) H E (ω : Draws κ) (s : State κ) s' a k m, p.Ok → Sane ω.2 s.blank → Inv ω.2 s →
  Rel s.blank ω.1 s s' → Basic Γ H E ω.1 s' → ¬ Luck Γ H E s → s.disk.find? (·.name = a) = some k → ¬ s.Excused a m →
  let b := name' s.blank a
  b.rho = k.rho ∧ b.t = k.t ∧ (∃ i, (s'.stored i b).isSome) ∧ ¬ s'.Excused b m ∧ s'.born.length = s.born.length ∧
    (s'.first.map (·.2.2)).sum = (s.first.map (·.2.2.2)).sum ∧ ¬ Lucky Γ H E ω.1 s'
end Gyre.Late

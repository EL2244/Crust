import QuantumLedger.KeyStatements
/-! The first stray form of the last game on the ledger with binding commitments. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace BindingLedger.Par
variable {W : Type} {P : Par W}

variable (P) in
/-- Marks of a credited note: nk or rcm closed; both open under closed bl; all open, of account b. -/
inductive Kind where
  | shut
  | half (ak : W) (nk rcm : P.K) (v : ℕ)
  | full (o : P.Opening) (b : ℕ)
variable (P) in
/-- A credited note: the game's call under cm, and its terms y_f. -/
structure Note where
  op : P.Op
  (a j : ℕ)
  y : ℕ → W
  kind : P.Kind
def Note.cm (n : P.Note) : P.Cm := P.com n.op n.a n.j
variable (P) in
structure Data where
  (θ rv0 : P.K)
  (w cap lmax : ℕ)
variable (P) in
/-- A plan of the last game; opn = none: closed. dum i f is the term of a dummy. -/
structure Gp where
  acct : ℕ
  sd : P.Sd
  B : Pb W P.Hd P.S
  ow0 : Ow W P.S
  tv0 : P.S
  ins : ℕ → Option P.Note
  dum : ℕ → ℕ → W
  opn : Option P.Data
def Gp.acall (π : P.Gp) : P.Cl := .na π.B π.ow0 π.tv0 (P.idOf π.sd) π.sd.n
def Gp.plan (π : P.Gp) (d : P.Data) : P.Plan := ⟨d.θ, π.sd.n, fun i => (π.ins i).map (·.cm), d.w, d.cap, d.lmax⟩
variable (P) in
/-- State of the last game. pl: the list of words h^pl(s*) that it holds. terms: calls under cm with closed rv, trials too.
rel u: the plan of which the statement of u is an earlier Release. -/
structure Game where
  pl : List W
  notes : List P.Note
  plans : List P.Gp
  terms : List (P.Op × ℕ × ℕ)
  rel : P.Item → Option P.Gp
/-- The name at slot i, date d. -/
def Form.nf (f : P.Form) (d i : ℕ) : ℕ := if d = 0 then f.nf0 i else f.nf1 i
def Slotted (u : P.Item) (d i : ℕ) : Prop := i < u.1.f.sd.n ∧ d ≤ (P.pb u.1.f.l).toNat
def ShowsN (u : P.Item) (i : ℕ) (n : P.Note) : Prop :=
  ∃ d, ∃ f < 2 ^ P.dE, Slotted u d i ∧ u.1.f.nf d i = P.name (n.y f)
/-- Slot i takes a leaf under its anchor with the cm and the names of n, unfiled from its era to the index. -/
def Takes (V : View P) (u : P.Item) (i : ℕ) (n : P.Note) : Prop :=
  ∃ z ∈ leaves V.items, z.t < u.1.f.l ∧ z.cm = n.cm ∧ Spends V.ch (u, i) (fun g => P.name (n.y g)) (P.era z.t)

namespace Game
variable (G : P.Game) (V : View P)
abbrev Pl (y : W) : Prop := y ∈ G.pl
def wide : List P.Cl := G.notes.map (fun n => P.ccall n.op n.a n.j) ++ G.terms.map fun t => P.ccall t.1 t.2.1 t.2.2
def short : List P.Cl :=
  G.notes.flatMap (fun n => (List.range (2 ^ P.dE)).map fun f => .nm (n.y f)) ++
  G.plans.flatMap fun π => [.tx π.sd, π.acall] ++
    (List.range π.sd.n).flatMap fun i => (List.range (2 ^ P.dE)).map fun f => .nm (π.dum i f)
/-- How the last game makes its values; no meet so far; what the tests of Plan and Release give. -/
structure Ok : Prop where
  shut : ∀ n ∈ G.notes, n.kind = .shut → ∀ f, G.Pl (n.y f)
  half : ∀ n ∈ G.notes, ∀ ak nk rcm v, n.kind = .half ak nk rcm v → G.Pl ak ∧
    n.op = ⟨P.mkOw ak (P.tg .nk nk) rcm, P.tg .cv (P.rv rcm), P.msk v (P.rv rcm)⟩ ∧ n.y = P.yf nk rcm n.cm ∧ n.a ≤ P.top ∧ n.j < 256
  full : ∀ n ∈ G.notes, ∀ o b, n.kind = .full o b → n.op = o.op ∧ n.a = o.a ∧ n.j = o.j ∧ n.y = o.y ∧ o.Fits ∧ o.kd = (V.A b).kd
  tuple : ∀ n ∈ G.notes, ∀ n' ∈ G.notes, n.cm = n'.cm → n = n'
  a : ∀ π ∈ G.plans, π.sd.a = P.bits (P.h π.acall)
  one : ∀ π ∈ G.plans, ∀ π' ∈ G.plans, π.sd.a = π'.sd.a → π = π'
  ins : ∀ π ∈ G.plans, ∀ i n, π.ins i = some n → n ∈ G.notes
  dum : ∀ π ∈ G.plans, π.opn = none → ∀ i f, G.Pl (π.dum i f)
  opn : ∀ π ∈ G.plans, ∀ d, π.opn = some d → π.B = (π.plan d).B ∧ π.tv0 = P.tg .cv d.rv0 ∧ d.cap ≤ d.w ∧ d.w < 2 ^ 51 ∧
    d.lmax < 2 ^ 56 ∧ ∀ i n, π.ins i = some n → ∃ o b, n.kind = .full o b
  rel : ∀ u ∈ V.items, ∀ π, G.rel u = some π → π ∈ G.plans ∧ u.1.f.sd = π.sd ∧
    (∀ i < π.sd.n, ∀ n, π.ins i = some n → Takes V u i n) ∧ ((∀ i < π.sd.n, π.ins i = none) → π.sd.vbal < 0) ∧
    ∀ i, ∀ n ∈ G.notes, ShowsN u i n → π.ins i = some n
def Seed : Prop := (∃ π ∈ G.plans, π.opn = none ∧ ∃ θ, π.B.1 = P.tg .pl θ) ∨ ∃ t ∈ G.terms, ∃ r, t.1.tv = P.tg .cv r
def Term (y : W) : Prop := (∃ n ∈ G.notes, ∃ f < 2 ^ P.dE, y = n.y f) ∨
  ∃ π ∈ G.plans, π.opn = none ∧ ∃ i < π.sd.n, ∃ f < 2 ^ P.dE, y = π.dum i f
def Excused (u : P.Item) (i : ℕ) (n : P.Note) : Prop :=
  ∃ π ∈ G.plans, ∃ d, π.opn = some d ∧ P.tid u.1.f.sd = P.tid π.sd ∧ π.ins i = some n
/-- u shows a closed a (as a or nf), a cm under closed rv, a name as a, or the name of a closed dummy. -/
def Word (u : P.Item) : Prop :=
  (∃ π ∈ G.plans, π.opn = none ∧ (u.1.f.sd.a = π.sd.a ∨ ∃ d i, Slotted u d i ∧ u.1.f.nf d i = π.sd.a)) ∨
  (∃ t ∈ G.terms, P.com t.1 t.2.1 t.2.2 ∈ u.1.f.cms) ∨ (∃ y, G.Term y ∧ u.1.f.sd.a = P.name y) ∨
  ∃ π ∈ G.plans, π.opn = none ∧ ∃ i' < π.sd.n, ∃ f < 2 ^ P.dE, ∃ d i, Slotted u d i ∧ u.1.f.nf d i = P.name (π.dum i' f)
def Name (u : P.Item) : Prop := ∃ n ∈ G.notes, ∃ i, ShowsN u i n ∧ ¬ G.Excused u i n
/-- Under the tid of an open plan: other data, fee, date or change; an input that is no leaf, shows other names or stays live. -/
def Departs (u : P.Item) : Prop := ∃ π ∈ G.plans, ∃ d, π.opn = some d ∧ P.tid u.1.f.sd = P.tid π.sd ∧
  (u.1.f.sd ≠ π.sd ∨ d.cap < u.1.f.fee ∨ d.lmax < u.1.f.l ∨
   u.1.f.cm0 ≠ P.com ⟨π.ow0, π.tv0, P.msk (d.w - u.1.f.fee) d.rv0⟩ π.sd.a 0 ∨
   ∃ i < π.sd.n, ∃ n, π.ins i = some n ∧ (¬ Takes V u i n ∨ ∃ o b, n.kind = .full o b ∧ Live V.ch o))
def Fault (u : P.Item) : Prop := G.rel u = none ∧ (G.Word u ∨ G.Name u ∨ G.Departs V u)
/-- x and y repeat a cm, a plan or the spend of a credited note. -/
def Repeat (x y : P.Item) : Prop :=
  (∃ j < x.1.f.sd.n, ∃ j' < y.1.f.sd.n, (x, j) ≠ (y, j') ∧ Leaf.cm (x, j) = Leaf.cm (y, j')) ∨
  (x ≠ y ∧ ∃ π ∈ G.plans, P.tid x.1.f.sd = P.tid π.sd ∧ P.tid y.1.f.sd = P.tid π.sd) ∨
  ∃ n ∈ G.notes, ∃ i i', (x, i) ≠ (y, i') ∧ ShowsN x i n ∧ ShowsN y i' n
/-- False at a listed form. -/
def Fls (u : P.Item) : Prop := G.rel u = none ∧ ¬ ∃ Ω, Val (V.label u) Ω
def R5 (u : P.Item) (d i : ℕ) : Prop := (V.label u).Sound ∧ Slotted u d i ∧ G.Pl (u.2.y d i)
/-- Condition (r6) of Ref+ for the charge o' = (ak, nk, rcm, v, a, j) at era f. -/
def R6 (u : P.Item) (d i f : ℕ) (ak : W) (nk rcm : P.K) (v a j : ℕ) : Prop := (V.label u).Sound ∧ Slotted u d i ∧ f < 2 ^ P.dE ∧
  (a ≤ P.top ∧ j < 256) ∧ G.Pl ak ∧ u.2.y d i = P.yf nk rcm (P.com ⟨P.mkOw ak (P.tg .nk nk) rcm, P.tg .cv (P.rv rcm), P.msk v (P.rv rcm)⟩ a j) f
open Classical in
/-- The coin of the open plan with the tid of this form, if any: read from statement and game state. -/
noncomputable def θof (f : P.Form) : Option P.K :=
  (G.plans.find? fun π => decide (P.tid f.sd = P.tid π.sd)).bind fun π => π.opn.map (·.θ)
/-- The charge of slot (d, i) and note n at era f: Ref+ holds, or Forge. -/
def Hit (u : P.Item) (d i f : ℕ) (n : P.Note) : Prop := (n.kind = .shut ∧ G.R5 V u d i ∧ u.2.y d i = n.y f) ∨
  (∃ ak nk rcm v, n.kind = .half ak nk rcm v ∧ G.R6 V u d i f ak nk rcm v n.a n.j) ∨ ∃ o b, n.kind = .full o b ∧
  (Ref false (V.label u) ⟨i, d, f, o, G.θof u.1.f, some ((V.A b).vk, (V.A b).uw)⟩ ∨
   (P.Ver (V.A b).vk (P.tid u.1.f.sd) (readSig o u.2 i) ∧ ¬ ∃ π ∈ G.plans, π.acct = b ∧ P.tid u.1.f.sd = P.tid π.sd))
end Game

structure Halt (G : P.Game) (V : View P) (C C1 : List P.Cl) (t : ℕ) : Prop extends Clear V C C1 where
  b : P.Bind
  ok' : G.Ok V
  gw : G.wide ⊆ C
  gs : G.short ⊆ C1
  D : Differ V t
  last : ∀ u ∈ V.items, u.1.t ≤ t
  seed : ¬ G.Seed

namespace Halt
variable {G : P.Game} {V : View P} {C C1 : List P.Cl} {t : ℕ} (H : Halt G V C C1 t)
include H
theorem val0 {u} (hu : u ∈ V.items) {Ω} (v : Val (V.label u) Ω) : Val0 (upto V.items u.1.f.l) u.1.f u.2 Ω :=
  v.resolve_left fun c => c ⟨H.cl.sound hu, fun r => r (((nodup H.cl.valid).sublist (List.filter_sublist.flatMap _)).map_on
    fun z hz z' hz' e => by
      have l := (H.toClear.ok hu).since.trans (H.last u hu)
      exact H.D z (leaves_upto.mp hz).1 z' (leaves_upto.mp hz').1 ((leaves_upto.mp hz).2.trans_le l)
        ((leaves_upto.mp hz').2.trans_le l) e)⟩
theorem pm {π} (h : π ∈ G.plans) : Call.tx π.sd ∈ C1 ∧ π.acall ∈ C1 ∧
    ∀ i < π.sd.n, ∀ f < 2 ^ P.dE, Call.nm (π.dum i f) ∈ C1 := by
  have := fm (List.append_subset.mp H.gs).2 h
  refine ⟨this (by simp), this (by simp), fun i hi f hf => fm (List.append_subset.mp this).2 (List.mem_range.mpr hi) ?_⟩
  exact List.mem_map_of_mem (f := fun f => Call.nm (π.dum i f)) (List.mem_range.mpr hf)
theorem nm {n} (h : n ∈ G.notes) {f} (hf : f < 2 ^ P.dE) : Call.nm (n.y f) ∈ C1 :=
  fm (List.append_subset.mp H.gs).1 h (List.mem_map_of_mem (f := fun f => Call.nm (n.y f)) (List.mem_range.mpr hf))
theorem port {u} (hu : u ∈ V.items) {d i} (s : Slotted u d i) :
    Call.nm (u.2.y d i) ∈ C1 ∧ u.1.f.nf d i = P.name (u.2.y d i) := by
  have mem : [Call.nm (u.2.y0 i), Call.nm (u.2.y1 i)] ⊆ C1 :=
    fm (List.append_subset.mp (H.toClear.parts.2.2.2.2.1 u hu)).2 (List.mem_range.mpr s.1)
  simp only [List.cons_subset] at mem
  have ti := H.cl.tie u hu
  unfold Ports.y Form.nf
  split_ifs with c
  · exact ⟨mem.1, ti.n0 i s.1⟩
  · refine ⟨mem.2.1, ti.n1 ?_ i s.1⟩
    have := s.2
    cases hp : P.pb u.1.f.l with
    | false => simp [hp] at this; omega
    | true => rfl
theorem same_y {u} (hu : u ∈ V.items) {d i y} (s : Slotted u d i) (m : Call.nm y ∈ C1) (e : u.1.f.nf d i = P.name y) :
    u.2.y d i = y := Call.nm.inj (H.ns _ (H.port hu s).1 _ m ((H.port hu s).2.symm.trans e))
theorem ac {u} (hu : u ∈ V.items) {π} (h : π ∈ G.plans) (e : u.1.f.sd.a = π.sd.a) : acall u.1.f u.2 = π.acall :=
  H.toClear.same_a hu (H.pm h).2.1 (e.trans (H.ok'.a π h))
/-- The clause for a. -/
theorem opened {u} (hu : u ∈ V.items) {Ω} (v : Val (V.label u) Ω) {π} (h : π ∈ G.plans) (e : u.1.f.sd.a = π.sd.a) :
    ∃ d, π.opn = some d := by
  cases o : π.opn with
  | some d => exact ⟨d, rfl⟩
  | none => exact absurd (.inl ⟨π, h, o, Ω.θ, (Call.na.inj (H.ac hu h e)).1 ▸ (H.val0 hu v).tag⟩) H.seed
theorem spends {u} (hu : u ∈ V.items) {Ω} (v : Val (V.label u) Ω) {i} (hi : i < u.1.f.sd.n) {c}
    (e : Ω.c u.2 i = P.cw (some c)) : ∃ z ∈ leaves V.items, z.t < u.1.f.l ∧ z.cm = c ∧ Opens z.op (Ω.nk i) (Ω.rcm i) ∧
      ∀ nk rcm, Opens z.op nk rcm → Spends V.ch (u, i) (fun g => P.name (P.yf nk rcm z.cm g)) (P.era z.t) := by
  have v := H.val0 hu v
  have ti := H.cl.tie _ hu
  obtain ⟨z, h⟩ := Option.isSome_iff_exists.mp (v.there i hi (e ▸ P.leaf_ne _ _))
  obtain ⟨m, lt⟩ := leaves_upto.mp (leaf_spec h).1
  refine ⟨z, m, lt, Option.some.inj (cw_inj ((leaf_spec h).2.trans e)), v.opens _ hi z h, fun nk rcm o => ?_⟩
  obtain ⟨-, -, e2⟩ := (v.opens _ hi z h).same H.b o
  rw [← e2]
  exact ⟨by rw [ti.n0 _ hi, v.y0 _ hi z h], fun hp => by rw [ti.n1 hp _ hi, v.y1 _ hi z h hp],
    era_mono (lt.le.trans (H.toClear.ok hu).since), fun g g0 g1 hm => v.gap _ hi z h g g0 g1 (chain_upto _ _ ▸ F_pre g1 hm)⟩
/-- A valid word on the a of an open plan takes the plan's inputs. -/
theorem takes {u} (hu : u ∈ V.items) {Ω} (v : Val (V.label u) Ω) {π} (h : π ∈ G.plans) (e : u.1.f.sd.a = π.sd.a)
    {i} (hi : i < π.sd.n) {n} (hn : π.ins i = some n) : Takes V u i n := by
  obtain ⟨d, o⟩ := H.opened hu v h e
  obtain ⟨eB, -, -, -, en⟩ := Call.na.inj (H.ac hu h e)
  obtain ⟨pB, -, -, -, -, fl⟩ := H.ok'.opn π h d o
  have eB := eB.trans pB
  have rc := (plan_read (θ := Ω.θ) eB (H.b _ _ _ ((H.val0 hu v).tag.symm.trans (congrArg Prod.fst eB)))).1 i hi
  obtain ⟨z, hz, lt, ec, -, s⟩ := H.spends hu v (en ▸ hi) (c := n.cm) (by rw [Omega.c, rc]; simp [Gp.plan, hn])
  obtain ⟨o, b, k⟩ := fl i n hn
  have nn := H.ok'.ins π h i n hn
  obtain ⟨e1, e2, e3, e4, -⟩ := H.ok'.full n nn o b k
  have eo : z.op = n.op := (ccall_inj (H.nc _ (H.toClear.parts.2.1 (List.mem_map_of_mem hz)) _
    (H.gw (List.mem_append_left _ (List.mem_map_of_mem (f := fun n : P.Note => P.ccall n.op n.a n.j) nn))) ec)).1
  have oc : n.cm = o.cm := by rw [Note.cm, e1, e2, e3]; rfl
  have := s o.nk o.rcm (by rw [eo, e1]; exact o.opens)
  rw [ec, oc] at this
  exact ⟨z, hz, lt, ec, e4 ▸ this⟩
theorem twice {x y} (hx : x ∈ V.items) (hy : y ∈ V.items) {i i' n} (hi : i < x.1.f.sd.n) (hi' : i' < y.1.f.sd.n)
    (s : Takes V x i n) (s' : Takes V y i' n) : (x, i) = (y, i') := by
  obtain ⟨z, hz, lt, e, s⟩ := s
  obtain ⟨z', hz', lt', e', s'⟩ := s'
  obtain rfl := H.D z hz z' hz' (lt.trans_le ((H.toClear.ok hx).since.trans (H.last x hx)))
    (lt'.trans_le ((H.toClear.ok hy).since.trans (H.last y hy))) (e.trans e'.symm)
  exact window H.cl.valid (mem_leaves.mpr ⟨hx, hi⟩) (mem_leaves.mpr ⟨hy, hi'⟩) s s'
theorem ids {x y} (hx : x ∈ V.items) (hy : y ∈ V.items) (id : P.idOf x.1.f.sd = P.idOf y.1.f.sd) (neg : x.1.f.sd.vbal < 0) :
    x = y := by
  have ne := H.cl.tr.funded _ (List.mem_map_of_mem hx) neg
  obtain ⟨d, ds, hd⟩ := List.exists_cons_of_ne_nil ne
  simp only [idOf, hd, List.head?_cons] at id
  have m1 : d ∈ P.tins x.1.f.sd.rest := by rw [hd]; simp
  have m2 : d ∈ P.tins y.1.f.sd.rest := List.mem_of_mem_head? (by rw [← id]; simp)
  by_contra ne
  exact (either (List.pairwise_map.mp (List.pairwise_flatMap.mp H.cl.tr.once).2) hx hy ne).elim
    (fun c => c d m1 d m2 rfl) fun c => c d m2 d m1 rfl

/-- For dummies: a shown word gives condition (r5). -/
theorem word {u} (hu : u ∈ V.items) {Ω} (v : Val (V.label u) Ω) (h : G.Word u) : ∃ d i, G.R5 V u d i := by
  have ta : acall u.1.f u.2 ∈ C1 := H.toClear.parts.2.2.2.2.1 u hu (by simp [tieCalls])
  rcases h with ⟨π, h, o, e | ⟨d, i, s, e⟩⟩ | ⟨c, hc, m⟩ | ⟨y, hy, e⟩ | ⟨π, h, o, i', hi', f, hf, d, i, s, e⟩
  · obtain ⟨d, o'⟩ := H.opened hu v h e
    cases o.symm.trans o'
  · cases H.ns _ (H.port hu s).1 _ (H.pm h).2.1 ((H.port hu s).2.symm.trans (e.trans (H.ok'.a π h)))
  · rw [(H.cl.tie u hu).outs] at m
    obtain ⟨j, hj, e⟩ := List.mem_map.mp m
    have hj := List.mem_range.mp hj
    have eo := (ccall_inj (H.nc _ (H.toClear.parts.2.1 (List.mem_map_of_mem ((mem_leaves (z := (u, j))).mpr ⟨hu, hj⟩))) _
      (H.gw (List.mem_append_right _ (List.mem_map_of_mem (f := fun t : P.Op × ℕ × ℕ => P.ccall t.1 t.2.1 t.2.2) hc))) e)).1
    exact absurd (.inr ⟨c, hc, Ω.rv j, eo ▸ (H.val0 hu v).tv j hj⟩) H.seed
  · have m : Call.nm y ∈ C1 := by
      rcases hy with ⟨n, hn, f, hf, rfl⟩ | ⟨π, h, -, i, hi, f, hf, rfl⟩
      exacts [H.nm hn hf, (H.pm h).2.2 i hi f hf]
    cases H.toClear.same_a hu m e
  · exact ⟨d, i, H.cl.sound hu, s, H.same_y hu s ((H.pm h).2.2 i' hi' f hf) e ▸ H.ok'.dum π h o i' f⟩

/-- EVERY unexcused name has a charge with Ref+, or forges. -/
theorem name {u} (hu : u ∈ V.items) {Ω} (v : Val (V.label u) Ω) {n} (hn : n ∈ G.notes) {d i f} (hf : f < 2 ^ P.dE)
    (s : Slotted u d i) (e : u.1.f.nf d i = P.name (n.y f)) (ne : ¬ G.Excused u i n) : G.Hit V u d i f n := by
  classical
  have y := H.same_y hu s (H.nm hn hf) e
  have sd := H.cl.sound hu
  cases k : n.kind with
  | shut => exact .inl ⟨k, ⟨sd, s, y ▸ H.ok'.shut n hn k f⟩, y⟩
  | half ak nk rcm w =>
    obtain ⟨p, eo, ey, rg⟩ := H.ok'.half n hn _ _ _ _ k
    exact .inr (.inl ⟨ak, nk, rcm, w, k, sd, s, hf, rg, p, by rw [y, ey, Note.cm, eo]⟩)
  | full o b =>
    obtain ⟨e1, e2, e3, e4, fit, kd⟩ := H.ok'.full n hn o b k
    refine .inr (.inr ⟨o, b, k, or_iff_not_imp_left.mpr fun nr => ?_⟩)
    have nb := fun bad => nr ⟨sd, s.1, s.2, hf, fit, y.trans (congrFun e4 f), bad⟩
    refine ⟨by_contra fun c => nb (.inr (.inr (.inr ⟨_, rfl, kd, c, fun h => nomatch h⟩))), fun ⟨π, h, _, em⟩ => ?_⟩
    have es := H.toClear.same_m hu (H.pm h).1 em
    obtain ⟨dd, op⟩ := H.opened hu v h (congrArg (·.a) es)
    obtain ⟨π0, h0⟩ := Option.isSome_iff_exists.mp ((List.find?_isSome (xs := G.plans)
      (p := fun π => decide (P.tid u.1.f.sd = P.tid π.sd))).mpr ⟨π, h, decide_eq_true em⟩)
    have m0 := List.mem_of_find?_eq_some h0
    have q0 := List.find?_some h0
    obtain rfl : π = π0 := H.ok'.one π h π0 m0 (by rw [← es, H.toClear.same_m hu (H.pm m0).1 (of_decide_eq_true q0)])
    have th : G.θof u.1.f = some dd.θ := by unfold Game.θof; rw [h0]; simp [op]
    have eB := (Call.na.inj (H.ac hu h (congrArg (·.a) es))).1.trans (H.ok'.opn π h dd op).1
    have c : u.2.c dd.θ i = P.cw (some o.cm) := by_contra fun c => nb (.inr (.inr (.inl ⟨dd.θ, th, congrArg Prod.fst eB, c⟩)))
    have r := cw_inj (((plan_read (θ := dd.θ) eB rfl).1 i (es ▸ s.1 : i < π.sd.n)).symm.trans c)
    obtain ⟨n', hn', ec⟩ := Option.map_eq_some_iff.mp r
    obtain rfl := H.ok'.tuple n' (H.ok'.ins π h i n' hn') n hn (ec.trans (by rw [Note.cm, e1, e2, e3]; rfl))
    exact ne ⟨π, h, dd, op, em, hn'⟩

/-- For a form of the last block: it does not depart. -/
theorem keeps {u} (hu : u ∈ V.items) (ht : u.1.t = t) {Ω} (v : Val (V.label u) Ω) : ¬ G.Departs V u := by
  rintro ⟨π, h, d, op, em, bad⟩
  have es := H.toClear.same_m hu (H.pm h).1 em
  have ea := congrArg (·.a) es
  obtain ⟨eB, eo, et, -, en⟩ := Call.na.inj (H.ac hu h ea)
  obtain ⟨pB, tv, c1, c2, c3, -⟩ := H.ok'.opn π h d op
  have eB := eB.trans pB
  have v0 := H.val0 hu v
  have rn : Ω.nums u.2 = (d.w, d.cap, d.lmax) :=
    (plan_read (θ := Ω.θ) eB (H.b _ _ _ (v0.tag.symm.trans (congrArg Prod.fst eB)))).2 c1 c2 c3
  have c := v0.chg
  have f := v0.fee
  have l := v0.last
  rw [rn] at c f l
  have ti := H.cl.tie u hu
  have two := (H.toClear.ok hu).fmt.two
  rcases bad with e | e | e | e | ⟨i, hi, n, hn, e | ⟨o, b, k, β, h1, h2⟩⟩
  · exact e es
  · simp only at f; omega
  · simp only at l; omega
  · have o := ti.outs
    rw [Form.cms, ← (H.toClear.ok hu).fmt.shape, List.range_succ_eq_map, List.map_cons] at o
    rw [Omega.vout, H.b.unm ((v0.tv 0 (by omega)).symm.trans (et.trans tv))] at c
    have ex := msk_unm (ti.x 0 (by omega)) d.rv0
    rw [Nat.eq_sub_of_add_eq c] at ex
    refine e ?_
    rw [(List.cons.inj o).1, com, ccall, eo, et, ← ex, es]
    rfl
  · exact e (H.takes hu v h ea hi hn)
  · obtain ⟨z, -, -, -, s⟩ := H.takes hu v h ea hi hn
    obtain ⟨y, hy, rfl, -⟩ := mem_notes.mp h1
    obtain ⟨y, hy', rfl⟩ := List.mem_map.mp hy
    have fl := filedF H.cl.valid (a := (u, i)) (mem_leaves.mpr ⟨hu, en ▸ hi⟩) s
    rw [(H.ok'.full n (H.ok'.ins π h i n hn) o b k).2.2.2.1] at fl
    exact h2 _ (era_mono ((H.last y hy').trans ht.ge)) (Nat.lt_of_succ_lt (H.toClear.ok hu).eras) fl

theorem word_of {u} (h : ¬ G.Fls V u) (r : G.rel u = none) : ∃ Ω, Val (V.label u) Ω := by_contra fun c => h ⟨r, c⟩
theorem half_a {x y} (hx : x ∈ V.items) (hy : y ∈ V.items) (fy : ¬ G.Fls V y) (e : x.1.f.sd.a = y.1.f.sd.a) {π}
    (r : G.rel x = some π) : x = y := by
  obtain ⟨h, es, tk, neg, -⟩ := H.ok'.rel x hx π r
  have ey : y.1.f.sd.a = π.sd.a := e.symm.trans (congrArg (·.a) es)
  obtain ⟨-, -, -, id, en⟩ := Call.na.inj (H.ac hy h ey)
  by_cases c : ∀ i < π.sd.n, π.ins i = none
  · exact H.ids hx hy (by rw [es, id]) (es ▸ neg c)
  · push Not at c
    obtain ⟨i, hi, c⟩ := c
    obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp c
    refine congrArg Prod.fst (H.twice hx hy (es ▸ hi) (en ▸ hi) (tk i hi n hn) ?_)
    cases r' : G.rel y with
    | none => obtain ⟨Ω, v⟩ := H.word_of fy r'; exact H.takes hy v h ey hi hn
    | some π' =>
      obtain ⟨h', es', tk', -⟩ := H.ok'.rel y hy π' r'
      obtain rfl := H.ok'.one π h π' h' (ey.symm.trans (congrArg (·.a) es'))
      exact tk' i hi n hn
/-- Twins with one a are one form. -/
theorem one_a {x y} (hx : x ∈ V.items) (hy : y ∈ V.items) (fx : ¬ G.Fls V x) (fy : ¬ G.Fls V y)
    (e : x.1.f.sd.a = y.1.f.sd.a) : x = y := by
  cases r : G.rel x with
  | some π => exact H.half_a hx hy fy e r
  | none =>
  cases r' : G.rel y with
  | some π => exact (H.half_a hy hx fx e.symm r').symm
  | none =>
    obtain ⟨Ω, v⟩ := H.word_of fx r
    obtain ⟨Ω', v'⟩ := H.word_of fy r'
    obtain ⟨eB, -, -, id, en⟩ := Call.na.inj (H.toClear.same_a hx (H.toClear.parts.2.2.2.2.1 y hy (by simp [tieCalls, acall]))
      (e.trans (H.cl.tie y hy).a))
    have v0 := H.val0 hx v
    have k := H.b _ _ _ (v0.tag.symm.trans (eB ▸ (H.val0 hy v').tag))
    by_cases hr : ∃ i < x.1.f.sd.n, ∃ z, Ω.leaf (upto V.items x.1.f.l) x.2 i = some z
    · obtain ⟨i, hi, z0, h0⟩ := hr
      obtain ⟨z, hz, lt, ec, o, s⟩ := H.spends hx v hi (leaf_spec h0).2.symm
      obtain ⟨z', hz', lt', ec', -, s'⟩ := H.spends hy v' (en ▸ hi) (c := z0.cm)
        (by rw [(leaf_spec h0).2]; simp only [Ports.c, eB, k])
      obtain rfl := H.D z hz z' hz' (lt.trans_le ((H.toClear.ok hx).since.trans (H.last x hx)))
        (lt'.trans_le ((H.toClear.ok hy).since.trans (H.last y hy))) (ec.trans ec'.symm)
      exact congrArg Prod.fst (window H.cl.valid (a := (x, i)) (b := (y, i)) (mem_leaves.mpr ⟨hx, hi⟩)
        (mem_leaves.mpr ⟨hy, en ▸ hi⟩) (s _ _ o) (s' _ _ o))
    · have b := v0.bal
      rw [Finset.sum_eq_zero fun i hi => by
        unfold Omega.vin
        cases h : Ω.leaf (upto V.items x.1.f.l) x.2 i with
        | none => rfl
        | some z => exact absurd ⟨i, Finset.mem_range.mp hi, z, h⟩ hr] at b
      have f0 := (H.toClear.ok hx).fee0
      have f1 := v0.chg
      exact H.ids hx hy id (by omega)
theorem spend {u} (hu : u ∈ V.items) (fu : ¬ G.Fls V u) (nu : ¬ (G.rel u = none ∧ G.Name u)) {n} (hn : n ∈ G.notes) {i} (s : ShowsN u i n) :
    i < u.1.f.sd.n ∧ Takes V u i n := by
  have hi : i < u.1.f.sd.n := let ⟨_, _, _, s, _⟩ := s; s.1
  refine ⟨hi, ?_⟩
  cases r : G.rel u with
  | some π => obtain ⟨-, es, tk, -, nt⟩ := H.ok'.rel u hu π r; exact tk i (es ▸ hi) n (nt i n hn s)
  | none =>
    obtain ⟨π, h, d, -, em, e⟩ : G.Excused u i n := by_contra fun c => nu ⟨r, ⟨n, hn, i, s, c⟩⟩
    obtain ⟨Ω, v⟩ := H.word_of fu r
    have es := H.toClear.same_m hu (H.pm h).1 em
    exact H.takes hu v h (congrArg (·.a) es) (es ▸ hi) e
theorem fresh {x y} (hx : x ∈ V.items) (hy : y ∈ V.items) (fx : ¬ G.Fls V x) (fy : ¬ G.Fls V y) (nx : ¬ (G.rel x = none ∧ G.Name x))
    (ny : ¬ (G.rel y = none ∧ G.Name y)) : ¬ G.Repeat x y := by
  rintro (⟨j, hj, j', hj', ne, e⟩ | ⟨ne, π, h, e, e'⟩ | ⟨n, hn, i, i', ne, s, s'⟩)
  · obtain ⟨-, a, b⟩ := ccall_inj (H.nc _ (H.toClear.parts.2.1 (List.mem_map_of_mem (mem_leaves.mpr (⟨hx, hj⟩ : _ ∧ (x, j).2 < _)))) _
      (H.toClear.parts.2.1 (List.mem_map_of_mem (mem_leaves.mpr (⟨hy, hj'⟩ : _ ∧ (y, j').2 < _)))) e)
    exact ne (Prod.ext (H.one_a hx hy fx fy a) b)
  · exact ne (H.one_a hx hy fx fy (by rw [H.toClear.same_m hx (H.pm h).1 e, H.toClear.same_m hy (H.pm h).1 e']))
  · obtain ⟨hi, k⟩ := H.spend hx fx nx hn s
    obtain ⟨hi', k'⟩ := H.spend hy fy ny hn s'
    exact ne (H.twice hx hy hi hi' k k')
end Halt

/-- The chain is cut after the block of x; no cm repeats in earlier blocks. x has a fault, or repeats with y,
which is x or shows no unexcused name. Off Clear (the two lists): Seed, False at x or y, or Ref+ or Forge at a slot of x. -/
theorem stray_form_outcomes {G : P.Game} {V : View P} {C C1 : List P.Cl} (X : Clear V C C1) (b : P.Bind) (ok : G.Ok V) (gw : G.wide ⊆ C)
    (gs : G.short ⊆ C1) {x y : P.Item} (hx : x ∈ V.items) (hy : y ∈ V.items) (last : ∀ u ∈ V.items, u.1.t ≤ x.1.t)
    (D : Differ V x.1.t) (h : G.Fault V x ∨ ((y = x ∨ ¬ (G.rel y = none ∧ G.Name y)) ∧ G.Repeat x y)) :
    G.Seed ∨ G.Fls V x ∨ (¬ G.Fault V x ∧ G.Fls V y) ∨ (G.rel x = none ∧ ((G.Word x ∧ ∃ d i, G.R5 V x d i) ∨
      (G.Name x ∧ ∀ n ∈ G.notes, ∀ d i, ∀ f < 2 ^ P.dE, Slotted x d i → x.1.f.nf d i = P.name (n.y f) →
        ¬ G.Excused x i n → G.Hit V x d i f n))) := by
  refine or_iff_not_imp_left.mpr fun s => or_iff_not_imp_left.mpr fun fx => ?_
  have H : Halt G V C C1 x.1.t := ⟨X, b, ok, gw, gs, D, last, s⟩
  by_cases nx : G.Fault V x
  · obtain ⟨r, c⟩ := nx
    obtain ⟨Ω, v⟩ := H.word_of fx r
    rcases c with c | c | c
    · exact .inr ⟨r, .inl ⟨c, H.word hx v c⟩⟩
    · exact .inr ⟨r, .inr ⟨c, fun n hn d i f hf s e ne => H.name hx v hn hf s e ne⟩⟩
    · exact absurd c (H.keeps hx rfl v)
  · obtain ⟨ny, rp⟩ := h.resolve_left nx
    have nx' : ¬ (G.rel x = none ∧ G.Name x) := fun c => nx ⟨c.1, .inr (.inl c.2)⟩
    exact .inl ⟨nx, by_contra fun fy => H.fresh hx hy fx fy nx' (ny.elim (fun e => e ▸ nx') id) rp⟩

/-- The calls of the charge on note n at era f. -/
noncomputable def Game.calls (G : P.Game) (V : View P) (u : P.Item) (d i f : ℕ) (n : P.Note) : List P.Cl :=
  match n.kind with
  | .shut => []
  | .half ak nk rcm v =>
    let c := P.ccall ⟨P.mkOw ak (P.tg .nk nk) rcm, P.tg .cv (P.rv rcm), P.msk v (P.rv rcm)⟩ n.a n.j
    [.nf (P.kx nk rcm (P.cut (P.h c))) (P.cut (P.h c)) f, c]
  | .full o b => (⟨i, d, f, o, G.θof u.1.f, some ((V.A b).vk, (V.A b).uw)⟩ : P.Charge).calls
/-- For Ref+: condition (r5) and any witness: one of its calls outputs a planted word. -/
theorem r5_breaks {G : P.Game} {V : View P} {u : P.Item} {d i} (h : G.R5 V u d i) {w : P.Wit}
    (r : Rel (V.label u).x u.2 w) : ∃ c ∈ w.calls u.1.f, P.h c ∈ G.pl :=
  let ⟨m, e⟩ := LedgerResults.plant_y r h.2.1.1 h.2.1.2; ⟨_, m, e ▸ h.2.2⟩
/-- A Hit and ANY witness: a call of the witness outputs a planted word, two listed calls in range collide, or Forge. -/
theorem hit_breaks (b : P.Bind) {G : P.Game} {V : View P} {u : P.Item} {d i f n} (h : G.Hit V u d i f n) {w : P.Wit}
    (r : Rel (V.label u).x u.2 w) : (∃ c ∈ w.calls u.1.f, P.h c ∈ G.pl) ∨
    Col P.cut (w.calls u.1.f ++ G.calls V u d i f n ++ (V.label u).calls) ∨ ∃ o a, n.kind = .full o a ∧
      P.Ver (V.A a).vk (P.tid u.1.f.sd) (readSig o u.2 i) ∧ ¬ ∃ π ∈ G.plans, π.acct = a ∧ P.tid u.1.f.sd = P.tid π.sd := by
  rcases h with ⟨-, h, -⟩ | ⟨ak, nk, rcm, v, k, sd, s, hf, rg, p, y⟩ | ⟨o, a, k, h | h⟩
  · exact .inl (r5_breaks h r)
  · refine or_iff_not_imp_right.mpr fun c => ?_
    have nc : NC P (G.calls V u d i f n ++ w.calls u.1.f) := noColl (.app (by
      simp only [Game.calls, k]; exact .cons hf (.cons ⟨rg.1, rg.2, msk_lt _ _⟩ .nil)) (wit_in r sd.eras))
      fun ⟨x, hx, z, hz, q⟩ => c (.inl ⟨x, by rcases List.mem_append.mp hx with h | h <;> simp [h], z,
        by rcases List.mem_append.mp hz with h | h <;> simp [h], q⟩)
    simp only [Game.calls, k] at nc
    obtain ⟨bl, kd, m, e⟩ := LedgerResults.plant_ak r s.1 s.2 b
      ⟨⟨nk, fun _ => nk, fun _ => rcm, fun _ => nk⟩, fun _ => ak, fun _ => n.a, fun _ => v, fun _ => n.j⟩ y nc
    exact ⟨_, m, e ▸ p⟩
  · exact .inr (.inl (by simp only [Game.calls, k]; exact charge_collides b h r))
  · exact .inr (.inr ⟨o, a, k, h⟩)
end BindingLedger.Par
#print axioms BindingLedger.Par.r5_breaks
#print axioms BindingLedger.Par.hit_breaks
#print axioms BindingLedger.Par.stray_form_outcomes

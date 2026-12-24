import FlatLedger.MainProofSteps
/-! On the flat design the witnesses of TWO named forms bound a stray chain. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace FlatLedger.Par.StrayFormBound
variable {W : Type} {P : Par W}
abbrev Item (P : Par W) := P.Mined × P.Ports

theorem either {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R) {a b} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) :
    R a b ∨ R b a := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  rcases lt_trichotomy i j with c | rfl | c
  exacts [.inl (List.pairwise_iff_getElem.mp h i j hi hj c), absurd rfl ne, .inr (List.pairwise_iff_getElem.mp h j i hj hi c)]
theorem fm {α β : Type} {l : List α} {f : α → List β} {D : List β} (h : l.flatMap f ⊆ D) {x} (hx : x ∈ l) : f x ⊆ D :=
  fun _ hc => h (List.mem_flatMap.mpr ⟨x, hx, hc⟩)
def places (Z : List (Item P)) : List (Item P × ℕ) := Z.flatMap fun y => (List.range y.1.f.sd.n).map (y, ·)
theorem mem_places {Z : List (Item P)} {u i} (hu : u ∈ Z) (hi : i < u.1.f.sd.n) : (u, i) ∈ places Z :=
  List.mem_flatMap.mpr ⟨u, hu, List.mem_map_of_mem (List.mem_range.mpr hi)⟩
/-- Slot i takes a leaf c of era β under its anchor and shows the names N, unfiled from β to the index. -/
structure Spends (ch : List P.Mined) (x : P.Mined) (i : ℕ) (c : P.Cm) (N : ℕ → ℕ) (β : ℕ) : Prop where
  leaf : c ∈ notes (pre ch x.f.l) β
  n0 : x.f.nf0 i = N (P.ix x.f.l)
  n1 : P.pb x.f.l = true → x.f.nf1 i = N (P.ix x.f.l + 1)
  gap : ∀ g, β ≤ g → g < P.ix x.f.l → N g ∉ F ch g

inductive Kind (P : Par W) where
  | shut
  | half (ak : W) (nk rcm : P.K) (v a j : ℕ)
  | full (o : P.Opening) (b : ℕ)
/-- A credited note: its cm and its terms y_f. -/
structure Note (P : Par W) where
  cm : P.Cm
  y : ℕ → W
  kind : Kind P
structure Data (P : Par W) where
  θ : P.K
  ow0 : W
  (w cap lmax : ℕ)
structure Gp (P : Par W) where
  acct : ℕ
  sd : P.Sd
  B : W
  ins : ℕ → Option (Note P)
  opn : Option (Data P)
def Gp.plan (π : Gp P) (d : Data P) : P.Plan := ⟨d.θ, π.sd.n, fun i => (π.ins i).map (·.cm), d.ow0, d.w, d.cap, d.lmax, P.idOf π.sd⟩
/-- Pl: the first omega bytes of the words h^pl(s*). words: planted B, y of closed dummies, padded planted cm. -/
structure Game (P : Par W) where
  Pl : P.Cm → Prop
  notes : List (Note P)
  plans : List (Gp P)
  words : List W
  rel : Item P → Option (Gp P)
def nfd (f : P.Form) (d i : ℕ) : ℕ := if d = 0 then f.nf0 i else f.nf1 i
def Slotted (u : Item P) (d i : ℕ) : Prop := i < u.1.f.sd.n ∧ d ≤ (P.pb u.1.f.l).toNat
def ShowsN (u : Item P) (i : ℕ) (n : Note P) : Prop := ∃ d, ∃ f < 2 ^ P.dE, Slotted u d i ∧ nfd u.1.f d i = P.name (n.y f)
def Takes (V : View P) (u : Item P) (i : ℕ) (n : Note P) : Prop := ∃ β, Spends V.ch u.1 i n.cm (fun g => P.name (n.y g)) β
/-- A witness whose calls, with the trees under its anchor, are in C. -/
def Has (V : View P) (C : List P.Cl) (u : Item P) (w : P.Wit) : Prop :=
  Rel (stmt V.ch u.1.f) u.2 w ∧ w.calls u.1.f ⊆ C ∧ vcalls V.ch u.1.f.l ⊆ C

namespace Game
variable (G : Game P) (V : View P) (C C1 : List P.Cl)
/-- How the last game makes its values, with its calls in C, C1; no meet so far; the tests of Plan and Release. -/
structure Ok : Prop where
  shut : ∀ n ∈ G.notes, n.kind = .shut → ∀ f, G.Pl (P.cut (n.y f))
  half : ∀ n ∈ G.notes, ∀ ak nk rcm v a j, n.kind = .half ak nk rcm v a j → G.Pl (P.cut ak) ∧
    n.cm = P.com (P.h (.ow rcm (P.h (.pk ak (P.h (.nk nk)))))) a j v ∧
    [.pk ak (P.h (.nk nk)), .ow rcm (P.h (.pk ak (P.h (.nk nk)))), .cm (P.h (.ow rcm (P.h (.pk ak (P.h (.nk nk)))))) a j v] ⊆ C ∧
    ∃ kx, ∀ f < 2 ^ P.dE, n.y f = P.h (.nf kx n.cm f) ∧ Call.nf kx n.cm f ∈ C
  full : ∀ n ∈ G.notes, ∀ o b, n.kind = .full o b → n.cm = o.cm ∧ n.y = o.y ∧ o.kd = (V.A b).kd ∧ o.wide ⊆ C ∧
    P.kcalls (V.A b).vk (V.A b).uw ⊆ C
  nm : ∀ n ∈ G.notes, ∀ f < 2 ^ P.dE, Call.nm (n.y f) ∈ C1
  tuple : ∀ n ∈ G.notes, ∀ n' ∈ G.notes, n.cm = n'.cm → n = n'
  words : ∀ y ∈ G.words, G.Pl (P.cut y) ∧ Call.nm y ∈ C1
  a : ∀ π ∈ G.plans, π.sd.a = P.name π.B ∧ Call.nm π.B ∈ C1 ∧ Call.tx π.sd ∈ C1
  one : ∀ π ∈ G.plans, ∀ π' ∈ G.plans, π.sd.a = π'.sd.a → π = π'
  ins : ∀ π ∈ G.plans, ∀ i n, π.ins i = some n → n ∈ G.notes
  shutp : ∀ π ∈ G.plans, π.opn = none → G.Pl (P.cut π.B)
  opn : ∀ π ∈ G.plans, ∀ d, π.opn = some d → π.B = (π.plan d).B ∧ (π.plan d).calls ⊆ C ∧
    ∀ i n, π.ins i = some n → ∃ o b, n.kind = .full o b
  rel : ∀ u ∈ V.items, ∀ π, G.rel u = some π → π ∈ G.plans ∧ u.1.f.sd = π.sd ∧
    (∀ i < π.sd.n, ∀ n, π.ins i = some n → Takes V u i n) ∧ ((∀ i < π.sd.n, π.ins i = none) → π.sd.vbal < 0) ∧
    (∀ i, ∀ n ∈ G.notes, ShowsN u i n → π.ins i = some n) ∧
    ∀ j c, u.1.f.cms[j]? = some c → (∃ ow v, c = P.com ow π.sd.a j v ∧ Call.cm ow π.sd.a j v ∈ C) ∨
      (G.Pl c ∧ ∀ u' ∈ V.items, ∀ π' j', G.rel u' = some π' → u'.1.f.cms[j']? = some c → π = π' ∧ j = j')
def Excused (u : Item P) (i : ℕ) (n : Note P) : Prop :=
  ∃ π ∈ G.plans, ∃ d, π.opn = some d ∧ P.tid u.1.f.sd = P.tid π.sd ∧ π.ins i = some n
def Word (u : Item P) : Prop :=
  (∃ y ∈ G.words, u.1.f.sd.a = P.name y ∨ ∃ d i, Slotted u d i ∧ nfd u.1.f d i = P.name y) ∨ (∃ c ∈ u.1.f.cms, G.Pl c) ∨
  ∃ n ∈ G.notes, ∃ f < 2 ^ P.dE, u.1.f.sd.a = P.name (n.y f)
def Name (u : Item P) : Prop := ∃ n ∈ G.notes, ∃ i, ShowsN u i n ∧ ¬ G.Excused u i n
def Departs (u : Item P) : Prop := ∃ π ∈ G.plans, ∃ d, π.opn = some d ∧ P.tid u.1.f.sd = P.tid π.sd ∧
  (u.1.f.sd ≠ π.sd ∨ d.cap < u.1.f.fee ∨ d.lmax < u.1.f.l ∨ u.1.f.cm0 ≠ P.com d.ow0 π.sd.a 0 (d.w - u.1.f.fee) ∨
   ∃ i < π.sd.n, ∃ n, π.ins i = some n ∧ (¬ Takes V u i n ∨ ∃ o b, n.kind = .full o b ∧ Live V.ch o))
def Fault (u : Item P) : Prop := G.rel u = none ∧ (G.Word u ∨ G.Name u ∨ G.Departs V u)
def Repeat (x y : Item P) : Prop :=
  (∃ (j j' : ℕ) (c : P.Cm), (x, j) ≠ (y, j') ∧ x.1.f.cms[j]? = some c ∧ y.1.f.cms[j']? = some c) ∨
  (x ≠ y ∧ ∃ π ∈ G.plans, P.tid x.1.f.sd = P.tid π.sd ∧ P.tid y.1.f.sd = P.tid π.sd) ∨
  ∃ n ∈ G.notes, ∃ i i', (x, i) ≠ (y, i') ∧ ShowsN x i n ∧ ShowsN y i' n
def Forge (u : Item P) (i : ℕ) (n : Note P) : Prop := ∃ o b, n.kind = .full o b ∧
  P.Ver (V.A b).vk (P.tid u.1.f.sd) (readSig o u.2 i) ∧ ¬ ∃ π ∈ G.plans, π.acct = b ∧ P.tid u.1.f.sd = P.tid π.sd
end Game

/-- The chain is cut at height t; a cm of earlier blocks has one era; no collision in C (omega bytes), C1 (254 bits);
no call of C meets a planted word. -/
structure Halt (G : Game P) (V : View P) (C C1 : List P.Cl) (t : ℕ) : Prop where
  cl : V.Clean
  nc : NC P C
  ns : TapeTheorems.NoColl (fun c => P.bits (P.h c)) C1
  np : ∀ c ∈ C, ¬ G.Pl (P.cut (P.h c))
  ties : ∀ u ∈ V.items, tieCalls u.1.f u.2 ⊆ C1
  ok : G.Ok V C C1
  D : ∀ c β β', c ∈ notes (pre V.ch t) β → c ∈ notes (pre V.ch t) β' → β = β'
  last : ∀ u ∈ V.items, u.1.t ≤ t

namespace Halt
variable {G : Game P} {V : View P} {C C1 : List P.Cl} {t : ℕ} (H : Halt G V C C1 t)
include H
theorem mok {u} (hu : u ∈ V.items) : u.1.Ok := H.cl.valid.each _ (List.mem_map_of_mem hu)
theorem order : (places V.items).Pairwise fun a b => a.1.1.t ≤ b.1.1.t ∧ P.Passes (a.1.1.slot a.2) (b.1.1.slot b.2) := by
  refine List.Pairwise.and ?_ ?_
  · refine List.pairwise_flatMap.mpr ⟨fun y _ => List.pairwise_map.mpr (List.pairwise_of_forall fun _ _ => le_rfl),
      (List.pairwise_map.mp H.cl.valid.sorted).imp fun h a ha b hb => ?_⟩
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hb
    exact h
  · have : slots V.ch = (places V.items).map fun a => a.1.1.slot a.2 := by
      rw [slots, View.ch, List.flatMap_map, places, List.map_flatMap]
      exact List.flatMap_congr fun y _ => by rw [List.map_map]; rfl
    exact List.pairwise_map.mp (this ▸ H.cl.valid.names)
theorem files {u} (hu : u ∈ V.items) {i c N β} (s : Spends V.ch u.1 i c N β) : P.filed (u.1.slot i) = N (P.era u.1.t) := by
  rcases era_window (P := P) (H.mok hu).since (H.mok hu).till with h | h
  · simp [filed, Mined.slot, h, s.n0]
  · simp [filed, Mined.slot, h.2, s.n1 h.1]
theorem filedF {u} (hu : u ∈ V.items) {i c N β} (hi : i < u.1.f.sd.n) (s : Spends V.ch u.1 i c N β) :
    N (P.era u.1.t) ∈ F V.ch (P.era u.1.t) := mem_F.mpr ⟨_, List.mem_map_of_mem hu, _, hi, rfl, H.files hu s⟩
theorem early {u} (hu : u ∈ V.items) {c β} (h : c ∈ notes (pre V.ch u.1.f.l) β) : c ∈ notes (pre V.ch t) β ∧ β ≤ P.era u.1.t := by
  obtain ⟨y, hy, rfl, m⟩ := mem_notes.mp h
  obtain ⟨a, lt⟩ := mem_pre.mp hy
  have := (H.mok hu).since
  have := H.last u hu
  exact ⟨mem_notes.mpr ⟨y, mem_pre.mpr ⟨a, by omega⟩, rfl, m⟩, era_mono (by omega)⟩
theorem twice {x y} (hx : x ∈ V.items) (hy : y ∈ V.items) {i i' c N β β'} (hi : i < x.1.f.sd.n) (hi' : i' < y.1.f.sd.n)
    (s : Spends V.ch x.1 i c N β) (s' : Spends V.ch y.1 i' c N β') : (x, i) = (y, i') := by
  obtain rfl := H.D c β β' (H.early hx s.leaf).1 (H.early hy s'.leaf).1
  have key : ∀ {x y : Item P} {i i'}, x ∈ V.items → y ∈ V.items → i < x.1.f.sd.n → Spends V.ch x.1 i c N β →
      Spends V.ch y.1 i' c N β → ¬ (x.1.t ≤ y.1.t ∧ P.Passes (x.1.slot i) (y.1.slot i')) :=
    fun {x y i i'} hx hy hi s s' ⟨le, ps⟩ => by
    have fl := H.files hx s
    have e2 : P.era x.1.t ≤ P.era y.1.t := era_mono le
    by_cases c : P.era x.1.t < P.ix y.1.f.l
    · exact s'.gap _ (H.early hx s.leaf).2 c (H.filedF hx hi s)
    · by_cases c' : P.era x.1.t = P.ix y.1.f.l
      · exact ps.1 ⟨c', by rw [fl, c']; exact s'.n0.symm⟩
      · rcases era_window (P := P) (H.mok hy).since (H.mok hy).till with h | h
        · omega
        · have c'' : P.era x.1.t = P.ix y.1.f.l + 1 := by omega
          exact ps.2 ⟨h.1, c'', by rw [fl, c'']; exact (s'.n1 h.1).symm⟩
  by_contra ne
  exact (either H.order (mem_places hx hi) (mem_places hy hi') ne).elim (key hx hy hi s s') (key hy hx hi' s' s)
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
theorem same_m {u} (hu : u ∈ V.items) {π} (h : π ∈ G.plans) (em : P.tid u.1.f.sd = P.tid π.sd) : u.1.f.sd = π.sd :=
  Call.tx.inj (H.ns (.tx u.1.f.sd) (H.ties u hu (by simp [tieCalls])) _ (H.ok.a π h).2.2 (congrArg P.fmt em))

section one
variable {u : Item P} (hu : u ∈ V.items) {w : P.Wit} (r : Has V C u w)
include hu r
theorem inSub {i} (hi : i < u.1.f.sd.n) : w.inCalls u.1.f i ⊆ C := fm (List.append_subset.mp r.2.1).2 (List.mem_range.mpr hi)
theorem opSub {i} (hi : i < u.1.f.sd.n) : (w.op i).calls ⊆ C := fun _ hc =>
  H.inSub hu r hi (by simp only [Wit.inCalls, List.mem_append]; exact Or.inl (Or.inl (Or.inl hc)))
theorem planSub : (w.plan u.1.f.sd).calls ⊆ C := (List.append_subset.mp (List.append_subset.mp r.2.1).1).2
theorem out {j c} (h : u.1.f.cms[j]? = some c) :
    c = P.com (w.ow j) u.1.f.sd.a j (w.v' j) ∧ Call.cm (w.ow j) u.1.f.sd.a j (w.v' j) ∈ C := by
  have o := r.1.outs
  simp only [stmt] at o
  rw [o, List.getElem?_map] at h
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
  rw [List.getElem_range]
  exact ⟨rfl, H.inSub hu r (by simpa using lt) (by simp [Wit.inCalls])⟩
theorem real {i} (hi : i < u.1.f.sd.n) (hr : (w.ins i).real = true) :
    Spends V.ch u.1 i (w.op i).cm (w.op i).nf (w.ins i).β := by
  obtain ⟨a, b, c⟩ := r.1.path i hi hr
  have ti := H.cl.tie u hu
  refine ⟨leaf_sound H.nc (pre V.ch u.1.f.l) _ _ a _ b c
    (fun _ hc => H.inSub hu r hi (by simp only [Wit.inCalls, List.mem_append]; exact Or.inl (Or.inr hc)))
    (List.append_subset.mp r.2.2).1, ?_, fun hp => ?_, fun f h0 h1 hm => ?_⟩
  · rw [ti.n0 i hi, r.1.y0 i hi]; simp [Wit.ycall, hr, stmt, Opening.nf, Opening.y]
  · rw [ti.n1 hp i hi, r.1.y1 i hi]; simp [Wit.ycall, hr, stmt, hp, Opening.nf, Opening.y]
  · obtain ⟨a, b, c⟩ := r.1.read i hi hr f h0 h1
    simp only [stmt, List.getElem?_map, List.getElem?_range h1, Option.map_some, Option.some.injEq] at c
    have := read_sound H.nc (F (pre V.ch u.1.f.l) f) _ _ a b c.symm
      (fun _ hc => H.inSub hu r hi (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, List.mem_range.mpr h1, hc⟩)))
      (fm (List.append_subset.mp r.2.2).2 (List.mem_range.mpr h1))
    obtain ⟨y, hy, j, hj, e1, e2⟩ := mem_F.mp hm
    exact this (mem_F.mpr ⟨y, mem_pre.mpr ⟨hy, lt_of_era (P := P) (by omega)⟩, j, hj, e1, e2⟩)
theorem port {d i y} (s : Slotted u d i) (m : Call.nm y ∈ C1) (e : nfd u.1.f d i = P.name y) :
    ∃ g, w.ycall i g ∈ C ∧ P.h (w.ycall i g) = y := by
  have mem : [Call.nm (u.2.y0 i), Call.nm (u.2.y1 i)] ⊆ C1 := fm (List.append_subset.mp (H.ties u hu)).2 (List.mem_range.mpr s.1)
  simp only [List.cons_subset] at mem
  have ti := H.cl.tie u hu
  unfold nfd at e
  split_ifs at e with c
  · exact ⟨_, H.inSub hu r s.1 (by simp [Wit.inCalls, stmt]), (r.1.y0 i s.1).symm.trans
      (Call.nm.inj (H.ns _ mem.1 _ m ((ti.n0 i s.1).symm.trans e)))⟩
  · have hp : P.pb u.1.f.l = true := by
      have := s.2
      cases hp : P.pb u.1.f.l with
      | false => simp [hp] at this; omega
      | true => rfl
    have y1 := r.1.y1 i s.1
    simp only [stmt, hp, if_true] at y1
    exact ⟨_, H.inSub hu r s.1 (by simp [Wit.inCalls]), y1.symm.trans
      (Call.nm.inj (H.ns _ mem.2.1 _ m ((ti.n1 hp i s.1).symm.trans e)))⟩
theorem portB {B} (m : Call.nm B ∈ C1) (e : u.1.f.sd.a = P.name B) : (w.plan u.1.f.sd).B = B :=
  r.1.B.symm.trans (Call.nm.inj (H.ns (.nm u.2.B) (H.ties u hu (by simp [tieCalls])) _ m ((H.cl.tie u hu).a.symm.trans e)))
theorem bmem : Call.B (w.plan u.1.f.sd).θ ((w.plan u.1.f.sd).D (w.plan u.1.f.sd).n) (w.plan u.1.f.sd).n ∈ C :=
  H.planSub hu r (by simp [Plan.calls])
theorem opened {π} (h : π ∈ G.plans) (e : u.1.f.sd.a = π.sd.a) : ∃ d, π.opn = some d ∧ (w.plan u.1.f.sd).Same (π.plan d) := by
  have eB := H.portB hu r (H.ok.a π h).2.1 (e.trans (H.ok.a π h).1)
  cases o : π.opn with
  | none => exact absurd (eB ▸ H.ok.shutp π h o :) (H.np _ (H.bmem hu r))
  | some d => exact ⟨d, rfl, plan_same H.nc (H.planSub hu r) (H.ok.opn π h d o).2.1 (eB.trans (H.ok.opn π h d o).1)⟩
theorem takes {π} (h : π ∈ G.plans) (e : u.1.f.sd.a = π.sd.a) {i} (hi : i < π.sd.n) {n} (hn : π.ins i = some n) :
    i < u.1.f.sd.n ∧ Takes V u i n := by
  obtain ⟨d, op, sm⟩ := H.opened hu r h e
  have hi' : i < u.1.f.sd.n := lt_of_lt_of_eq hi sm.n.symm
  obtain ⟨o, b, k⟩ := (H.ok.opn π h d op).2.2 i n hn
  obtain ⟨e1, e2, -, wd, -⟩ := H.ok.full n (H.ok.ins π h i n hn) o b k
  have c := sm.c i hi'
  simp only [Wit.plan, Wit.c, Gp.plan, hn, Option.map_some] at c
  split_ifs at c with hr
  obtain rfl := opening_eq H.nc (H.opSub hu r hi') (List.append_subset.mp wd).1 ((Option.some.inj c).trans e1)
  exact ⟨hi', _, by rw [e1, e2]; exact H.real hu r hi' hr⟩
theorem word : ¬ G.Word u := by
  rintro (⟨y, hy, e | ⟨d, i, s, e⟩⟩ | ⟨c, hc, p⟩ | ⟨n, hn, f, hf, e⟩)
  · exact H.np _ (H.bmem hu r) (H.portB hu r (H.ok.words y hy).2 e ▸ (H.ok.words y hy).1 :)
  · obtain ⟨g, m, rfl⟩ := H.port hu r s (H.ok.words y hy).2 e
    exact H.np _ m (H.ok.words _ hy).1
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
    obtain ⟨rfl, m⟩ := H.out hu r hj
    exact H.np _ m p
  · have eB := H.portB hu r (H.ok.nm n hn f hf) e
    cases k : n.kind with
    | shut => exact H.np _ (H.bmem hu r) (eB ▸ H.ok.shut n hn k f :)
    | half ak nk rcm v a j =>
      obtain ⟨-, -, -, kx, y⟩ := H.ok.half n hn _ _ _ _ _ _ k
      cases H.nc.full (H.bmem hu r) (y f hf).2 (eB.trans (y f hf).1)
    | full o b =>
      obtain ⟨-, e2, -, wd, -⟩ := H.ok.full n hn o b k
      cases H.nc.full (H.bmem hu r) (wd (List.mem_append_right _ (List.mem_map_of_mem (f := fun f => Call.nf o.kx o.cm f)
        (List.mem_range.mpr hf)))) (eB.trans (congrFun e2 f))
theorem name {n} (hn : n ∈ G.notes) {i} (s : ShowsN u i n) (ne : ¬ G.Excused u i n) : G.Forge V u i n := by
  obtain ⟨d, f, hf, s, e⟩ := s
  obtain ⟨g, m, y⟩ := H.port hu r s (H.ok.nm n hn f hf) e
  have os := H.opSub hu r s.1
  cases k : n.kind with
  | shut => exact absurd (y ▸ H.ok.shut n hn k f :) (H.np _ m)
  | half ak nk rcm v a j =>
    obtain ⟨p, ec, cs, kx, ey⟩ := H.ok.half n hn _ _ _ _ _ _ k
    have c := H.nc.full m (ey f hf).2 (y.trans (ey f hf).1)
    unfold Wit.ycall at c
    split_ifs at c with hr
    simp only [Opening.calls, List.cons_subset] at os cs
    have e1 := Call.cm.inj (H.nc _ os.2.2.2.2.1 _ cs.2.2.1 ((Call.nf.inj c).2.1.trans ec))
    have e2 := Call.ow.inj (H.nc.full os.2.2.2.1 cs.2.1 e1.1)
    have e3 := Call.pk.inj (H.nc.full os.2.2.1 cs.1 e2.2)
    exact absurd (e3.1 ▸ p :) (H.np _ os.1)
  | full o b =>
    obtain ⟨e1, e2, kd, wd, hk⟩ := H.ok.full n hn o b k
    have c := H.nc.full m (wd (List.mem_append_right _ (List.mem_map_of_mem (f := fun f => Call.nf o.kx o.cm f)
      (List.mem_range.mpr hf)))) (y.trans (congrFun e2 f))
    unfold Wit.ycall at c
    split_ifs at c with hr
    have eo := opening_eq H.nc os (List.append_subset.mp wd).1 (Call.nf.inj c).2.1
    have ks : P.kcalls w.vk w.uw ⊆ C := (List.append_subset.mp (List.append_subset.mp r.2.1).1).1
    simp only [kcalls, List.cons_subset] at hk ks
    have k1 := Call.kd.inj (H.nc.full ks.2.1 hk.2.1 ((congrArg (·.kd) eo).trans kd))
    have k2 := Call.vk.inj (H.nc.full ks.1 hk.1 k1.1)
    refine ⟨o, b, k, ?_, fun ⟨π, h, _, em⟩ => ?_⟩
    · rw [readSig, r.1.wr i s.1 hr, r.1.ct, eo, P.xor_cancel, P.sxor_cancel, ← k2]; exact r.1.ver
    · obtain ⟨dd, op, sm⟩ := H.opened hu r h (congrArg (·.a) (H.same_m hu h em))
      have c := sm.c i s.1
      simp only [Wit.plan, Wit.c, hr, if_true, Gp.plan] at c
      obtain ⟨n', hn', ec⟩ := Option.map_eq_some_iff.mp c.symm
      obtain rfl := H.ok.tuple n' (H.ok.ins π h i n' hn') n hn (by rw [ec, eo, e1])
      exact ne ⟨π, h, dd, op, em, hn'⟩
theorem keeps (ht : u.1.t = t) : ¬ G.Departs V u := by
  rintro ⟨π, h, d, op, em, bad⟩
  have es := H.same_m hu h em
  have ea := congrArg (·.a) es
  obtain ⟨d', op', sm⟩ := H.opened hu r h ea
  obtain rfl := Option.some.inj (op.symm.trans op')
  have f : u.1.f.fee ≤ d.cap := r.1.fee.trans_eq sm.cap
  have l : u.1.f.l ≤ d.lmax := r.1.last.trans_eq sm.lmax
  rcases bad with e | e | e | e | ⟨i, hi, n, hn, e | ⟨o, b, k, β, h1, h2⟩⟩
  · exact e es
  · omega
  · omega
  · have c : w.v' 0 + u.1.f.fee = d.w := r.1.chg.trans sm.w
    have ow : w.ow 0 = d.ow0 := sm.ow0
    refine e ?_
    rw [(H.out hu r (j := 0) rfl).1, ow, es, show w.v' 0 = d.w - u.1.f.fee by omega]
  · exact e (H.takes hu r h ea hi hn).2
  · obtain ⟨hi', β', s⟩ := H.takes hu r h ea hi hn
    obtain ⟨y, hy, rfl, -⟩ := mem_notes.mp h1
    obtain ⟨y, hy', rfl⟩ := List.mem_map.mp hy
    have fl := H.filedF hu hi' s
    rw [(H.ok.full n (H.ok.ins π h i n hn) o b k).2.1] at fl
    exact h2 _ (era_mono ((H.last y hy').trans ht.ge)) (Nat.lt_of_succ_lt (H.mok hu).eras) fl
end one

theorem half_a {x y} (hx : x ∈ V.items) (hy : y ∈ V.items) (wy : G.rel y = none → ∃ w, Has V C y w)
    (e : x.1.f.sd.a = y.1.f.sd.a) {π} (r : G.rel x = some π) : x = y := by
  obtain ⟨h, es, tk, neg, -⟩ := H.ok.rel x hx π r
  have ey : y.1.f.sd.a = π.sd.a := e.symm.trans (congrArg (·.a) es)
  have key : P.idOf y.1.f.sd = P.idOf π.sd ∧ ∀ i < π.sd.n, ∀ n, π.ins i = some n → i < y.1.f.sd.n ∧ Takes V y i n := by
    cases r' : G.rel y with
    | none =>
      obtain ⟨w, v⟩ := wy r'
      obtain ⟨d, -, sm⟩ := H.opened hy v h ey
      exact ⟨sm.id, fun i hi n hn => H.takes hy v h ey hi hn⟩
    | some π' =>
      obtain ⟨h', es', tk', -⟩ := H.ok.rel y hy π' r'
      obtain rfl := H.ok.one π h π' h' (ey.symm.trans (congrArg (·.a) es'))
      exact ⟨by rw [es'], fun i hi n hn => ⟨es' ▸ hi, tk' i hi n hn⟩⟩
  by_cases c : ∀ i < π.sd.n, π.ins i = none
  · exact H.ids hx hy (by rw [es, key.1]) (es ▸ neg c)
  · push Not at c
    obtain ⟨i, hi, c⟩ := c
    obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp c
    obtain ⟨β, s⟩ := tk i hi n hn
    obtain ⟨hi', β', s'⟩ := key.2 i hi n hn
    exact congrArg Prod.fst (H.twice hx hy (es ▸ hi) hi' s s')
theorem one_a {x y} (hx : x ∈ V.items) (hy : y ∈ V.items) (wx : G.rel x = none → ∃ w, Has V C x w)
    (wy : G.rel y = none → ∃ w, Has V C y w) (e : x.1.f.sd.a = y.1.f.sd.a) : x = y := by
  cases r : G.rel x with
  | some π => exact H.half_a hx hy wy e r
  | none =>
  cases r' : G.rel y with
  | some π => exact (H.half_a hy hx wx e.symm r').symm
  | none =>
    obtain ⟨w, v⟩ := wx r
    obtain ⟨w', v'⟩ := wy r'
    have sm := plan_same H.nc (H.planSub hx v) (H.planSub hy v')
      ((H.portB hx v (H.ties y hy (by simp [tieCalls])) (e.trans (H.cl.tie y hy).a)).trans v'.1.B)
    by_cases hr : ∃ i < x.1.f.sd.n, (w.ins i).real = true
    · obtain ⟨i, hi, hr⟩ := hr
      have hi' : i < y.1.f.sd.n := lt_of_lt_of_eq hi sm.n
      have c := sm.c i hi
      simp only [Wit.plan, Wit.c, hr, if_true] at c
      split_ifs at c with hr'
      have eo := opening_eq H.nc (H.opSub hx v hi) (H.opSub hy v' hi') (Option.some.inj c)
      exact congrArg Prod.fst (H.twice hx hy hi hi' (H.real hx v hi hr) (eo ▸ H.real hy v' hi' hr'))
    · have z : ∑ i ∈ Finset.range x.1.f.sd.n, (w.ins i).v = 0 := Finset.sum_eq_zero fun i hi =>
        v.1.dummy i (Finset.mem_range.mp hi) (by
          by_contra c; exact hr ⟨i, Finset.mem_range.mp hi, by simpa using c⟩)
      have b := v.1.bal
      have f0 := (H.mok hx).fee0
      have f1 := v.1.fee
      have f2 := v.1.cap
      simp only [stmt] at b f1
      rw [z] at b
      exact H.ids hx hy sm.id (by omega)
theorem spend {u} (hu : u ∈ V.items) (wu : G.rel u = none → ∃ w, Has V C u w) (nu : ¬ (G.rel u = none ∧ G.Name u)) {n} (hn : n ∈ G.notes) {i}
    (s : ShowsN u i n) : i < u.1.f.sd.n ∧ Takes V u i n := by
  have hi : i < u.1.f.sd.n := let ⟨_, _, _, s, _⟩ := s; s.1
  cases r : G.rel u with
  | some π => obtain ⟨-, es, tk, -, nt, -⟩ := H.ok.rel u hu π r; exact ⟨hi, tk i (es ▸ hi) n (nt i n hn s)⟩
  | none =>
    obtain ⟨π, h, d, -, em, e⟩ : G.Excused u i n := by_contra fun c => nu ⟨r, ⟨n, hn, i, s, c⟩⟩
    obtain ⟨w, v⟩ := wu r
    have es := H.same_m hu h em
    exact H.takes hu v h (congrArg (·.a) es) (es ▸ hi) e
theorem made {u} (hu : u ∈ V.items) (wu : G.rel u = none → ∃ w, Has V C u w) {j c} (h : u.1.f.cms[j]? = some c) :
    (∃ ow v, c = P.com ow u.1.f.sd.a j v ∧ Call.cm ow u.1.f.sd.a j v ∈ C) ∨ ∃ π, G.rel u = some π ∧ u.1.f.sd = π.sd ∧
      G.Pl c ∧ ∀ u' ∈ V.items, ∀ π' j', G.rel u' = some π' → u'.1.f.cms[j']? = some c → π = π' ∧ j = j' := by
  cases r : G.rel u with
  | none => obtain ⟨w, v⟩ := wu r; exact .inl ⟨_, _, H.out hu v h⟩
  | some π =>
    obtain ⟨-, es, -, -, -, o⟩ := H.ok.rel u hu π r
    exact (o j c h).imp (fun a => es ▸ a) fun a => ⟨π, rfl, es, a⟩
theorem fresh {x y} (hx : x ∈ V.items) (hy : y ∈ V.items) (wx : G.rel x = none → ∃ w, Has V C x w)
    (wy : G.rel y = none → ∃ w, Has V C y w) (nx : ¬ (G.rel x = none ∧ G.Name x)) (ny : ¬ (G.rel y = none ∧ G.Name y)) : ¬ G.Repeat x y := by
  rintro (⟨j, j', c, ne, e, e'⟩ | ⟨ne, π, h, e, e'⟩ | ⟨n, hn, i, i', ne, s, s'⟩)
  · have : x.1.f.sd.a = y.1.f.sd.a ∧ j = j' := by
      rcases H.made hx wx e with ⟨ow, v, a, m⟩ | ⟨π, r, es, p, o⟩ <;> rcases H.made hy wy e' with ⟨ow', v', a', m'⟩ | ⟨π', r', es', p', -⟩
      · have := Call.cm.inj (H.nc _ m _ m' (a.symm.trans a')); exact ⟨this.2.1, this.2.2.1⟩
      · exact absurd (a ▸ p' :) (H.np _ m)
      · exact absurd (a' ▸ p :) (H.np _ m')
      · obtain ⟨rfl, b⟩ := o y hy π' j' r' e'; exact ⟨by rw [es, es'], b⟩
    exact ne (Prod.ext (H.one_a hx hy wx wy this.1) this.2)
  · exact ne (H.one_a hx hy wx wy (by rw [H.same_m hx h e, H.same_m hy h e']))
  · obtain ⟨hi, β, k⟩ := H.spend hx wx nx hn s
    obtain ⟨hi', β', k'⟩ := H.spend hy wy ny hn s'
    exact ne (H.twice hx hy hi hi' k k')
end Halt

/-- Two witnesses suffice. x has a fault, or repeats with y, which is x or shows no unexcused name; those of x, y that are no release have
a witness. With no collision and no call on a planted word, the fault is an unexcused name, and EVERY such name forges. -/
theorem twoSuffice {G : Game P} {V : View P} {C C1 : List P.Cl} {x y : Item P} (H : Halt G V C C1 x.1.t) (hx : x ∈ V.items)
    (hy : y ∈ V.items) (wx : G.rel x = none → ∃ w, Has V C x w) (wy : ¬ G.Fault V x → G.rel y = none → ∃ w, Has V C y w)
    (h : G.Fault V x ∨ ((y = x ∨ ¬ (G.rel y = none ∧ G.Name y)) ∧ G.Repeat x y)) :
    G.Name x ∧ ∀ n ∈ G.notes, ∀ i, ShowsN x i n → ¬ G.Excused x i n → G.Forge V x i n := by
  by_cases nx : G.Fault V x
  · obtain ⟨r, c⟩ := nx
    obtain ⟨w, v⟩ := wx r
    exact ⟨(c.resolve_left (H.word hx v)).resolve_right (H.keeps hx v rfl), fun n hn i => H.name hx v hn⟩
  · obtain ⟨ny, rp⟩ := h.resolve_left nx
    have nx' : ¬ (G.rel x = none ∧ G.Name x) := fun c => nx ⟨c.1, .inr (.inl c.2)⟩
    exact absurd rp (H.fresh hx hy wx (wy nx) nx' (ny.elim (fun e => e ▸ nx') id))
end FlatLedger.Par.StrayFormBound
#print axioms FlatLedger.Par.StrayFormBound.twoSuffice

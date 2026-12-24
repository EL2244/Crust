import NistP.Arith.WordInt
import NistP.Arith.DoubleTheory
/-! # The invariant of the arithmetic checker and the meaning of its views -/
namespace NistP.Arith
open Isa

/-- The numbers from 2^24 on name views of words as doubles. -/
def Virt (σ : Nat → W) : Prop := ∀ n, vbase ≤ n → σ n = f2i (n / vbase - 1) (σ (n % vbase))

/-- The run that is being described: meanings of calls, nodes, atoms, inputs, the whole body. -/
structure World (cx : Ctx) where
  F : Calls
  σ : Nat → W
  ρ : Nat → Int
  x : List W
  body : List Stmt
  one : ρ 0 = 1
  virt : Virt σ
  inp : ∀ i, i < cx.nIn → σ i = x.getD i 0
  inRange : cx.spec.inp.InRange x
  calls : ∀ e ∈ cx.calls, e.2.Holds (F.fn e.1) (F.pre e.1)

def Fact.True (ρ : Nat → Int) (f : Fact) : Prop := f.r.Has (f.p.eval ρ)

def Call.Ok (σ : Nat → W) (c : Call) : Prop :=
  ∃ y : List W, (∀ j, j < c.nOut → σ (c.base + j) = y.getD j 0) ∧ c.spec.out.InRange y ∧
    Congr c.spec.m (c.spec.out.vals y) (c.spec.prog.eval (c.spec.inp.vals (c.args.map (·.eval σ))))

def FeOk {cx : Ctx} (w : World cx) (nV : Nat) (lines : List Expr) (fe : Trie Poly) : Prop :=
  ∃ env : List Int, env.length = nV ∧ cx.spec.inp.elems.length ≤ nV ∧
    Slp.runLines env lines = Slp.runLines (cx.spec.inp.vals w.x) cx.spec.prog.lines ∧
    (∀ j, j < cx.spec.inp.elems.length → env.getD j 0 = (cx.spec.inp.vals w.x).getD j 0) ∧
    ∀ j p, fe.get j = some p → j < nV ∧ (cx.spec.m : Int) ∣ env.getD j 0 - p.eval w.ρ

structure Inv {cx : Ctx} (w : World cx) (s : St) : Prop where
  atoms : AtomsOk w.ρ s.atoms
  facts : ∀ i f, s.facts.get i = some f → i < s.nF ∧ f.True w.ρ
  rep : ∀ n j, s.rep.get n = some j → ∃ f, s.facts.get j = some f ∧ Rep (w.σ n) (f.p.eval w.ρ)
  mults : ∀ i p, s.mults.get i = some p → (cx.spec.m : Int) ∣ p.eval w.ρ
  sat : Sat w.F w.σ s.cur s.body
  ok : Ok w.F w.σ s.body → Ok w.F w.σ w.body
  last : ∀ c, s.last = some c → c.Ok w.σ
  fe : FeOk w s.nV s.lines s.fe
  wide : ∀ n k i, s.wide.get n = some (k, i) → ∃ f, s.facts.get i = some f ∧ IsF k (w.σ n) (f.p.eval w.ρ)
  guess : ∀ e ∈ s.guess, e.1 < vbase → dec e.2.lo (w.σ e.1) ≤ e.2.hi

variable {cx : Ctx} {w : World cx} {s : St}

theorem Inv.push (I : Inv w s) {f : Fact} (h : f.True w.ρ) : Inv w (s.push f) where
  atoms := I.atoms
  facts := by
    intro i g hg
    simp only [St.push, Trie.get_set] at hg ⊢
    split at hg
    · cases hg; exact ⟨by omega, h⟩
    · have := I.facts i g hg; exact ⟨by omega, this.2⟩
  rep := by
    intro n j hj
    obtain ⟨g, hg, hr⟩ := I.rep n j hj
    refine ⟨g, ?_, hr⟩
    have := (I.facts j g hg).1
    simp only [St.push, Trie.get_set]; rw [ite_eq_right (by omega)]; exact hg
  mults := I.mults
  sat := I.sat
  ok := I.ok
  last := I.last
  fe := I.fe
  guess := I.guess
  wide := by
    intro n k j hj
    obtain ⟨g, hg, hr⟩ := I.wide n k j hj
    refine ⟨g, ?_, hr⟩
    have := (I.facts j g hg).1
    simp only [St.push, Trie.get_set]; rw [ite_eq_right (by omega)]; exact hg

theorem St.push_get (s : St) (f : Fact) : (s.push f).facts.get s.nF = some f := by
  simp [St.push, Trie.get_set]

theorem Inv.narrow (I : Inv w s) {i : Nat} {f : Fact} {r : Rng} (hf : s.facts.get i = some f)
    (h : r.Has (f.p.eval w.ρ)) : Inv w { s with facts := s.facts.set ⟨f.p, r⟩ i } where
  atoms := I.atoms
  facts := by
    intro k g hg
    simp only [Trie.get_set] at hg ⊢
    split at hg
    · cases hg; subst k; exact ⟨(I.facts _ _ hf).1, h⟩
    · exact I.facts k g hg
  rep := by
    intro n j hj
    obtain ⟨g, hg, hr⟩ := I.rep n j hj
    simp only [Trie.get_set]
    split
    · subst j; rw [hf] at hg; cases hg; exact ⟨_, rfl, hr⟩
    · exact ⟨g, hg, hr⟩
  mults := I.mults
  sat := I.sat
  ok := I.ok
  last := I.last
  fe := I.fe
  guess := I.guess
  wide := by
    intro n k j hj
    obtain ⟨g, hg, hr⟩ := I.wide n k j hj
    simp only [Trie.get_set]
    split
    · subst j; rw [hf] at hg; cases hg; exact ⟨_, rfl, hr⟩
    · exact ⟨g, hg, hr⟩

theorem Inv.setAtom (I : Inv w s) {a : Nat} {r : Rng} (h : r.Has (w.ρ a)) :
    Inv w { s with atoms := s.atoms.set r a } where
  atoms := by
    intro b g hg
    simp only [Trie.get_set] at hg
    split at hg
    · cases hg; subst b; exact h
    · exact I.atoms b g hg
  facts := I.facts
  rep := I.rep
  mults := I.mults
  sat := I.sat
  ok := I.ok
  last := I.last
  fe := I.fe
  guess := I.guess
  wide := I.wide

theorem Inv.bind (I : Inv w s) {n i : Nat} {f : Fact} (hf : s.facts.get i = some f)
    (h : Rep (w.σ n) (f.p.eval w.ρ)) : Inv w (s.bind n i) where
  atoms := I.atoms
  facts := I.facts
  rep := by
    intro m j hj
    simp only [St.bind, Trie.get_set] at hj
    split at hj
    · cases hj; subst m; exact ⟨f, hf, h⟩
    · exact I.rep m j hj
  mults := I.mults
  sat := I.sat
  ok := I.ok
  last := I.last
  fe := I.fe
  guess := I.guess
  wide := I.wide

theorem Inv.setWide (I : Inv w s) {n k i : Nat} {f : Fact} (hf : s.facts.get i = some f)
    (h : IsF k (w.σ n) (f.p.eval w.ρ)) : Inv w { s with wide := s.wide.set (k, i) n } := by
  refine ⟨I.atoms, I.facts, I.rep, I.mults, I.sat, I.ok, I.last, I.fe, fun m k' j hj => ?_, I.guess⟩
  simp only [Trie.get_set] at hj
  split at hj
  · cases hj; subst m; exact ⟨f, hf, h⟩
  · exact I.wide m k' j hj

theorem ok_cons {F : Calls} {σ : Nat → W} {st : Stmt} {r : List Stmt} (h : st.Ok F σ) (k : Ok F σ r) :
    Ok F σ (st :: r) := by
  intro t ht
  rcases List.mem_cons.1 ht with rfl | ht
  · exact h
  · exact k t ht

theorem Inv.advance (I : Inv w s) {st : Stmt} {rest : List Stmt} (hb : s.body = st :: rest)
    (ho : st.Ok w.F w.σ) : Inv w { s with cur := s.cur + st.width, body := rest } where
  atoms := I.atoms
  facts := I.facts
  rep := I.rep
  mults := I.mults
  sat := by have := I.sat; rw [hb] at this; exact this.2
  ok := fun h => I.ok (by rw [hb]; exact ok_cons ho h)
  last := I.last
  fe := I.fe
  guess := I.guess
  wide := I.wide

theorem Inv.head (I : Inv w s) {st : Stmt} {rest : List Stmt} (hb : s.body = st :: rest) :
    st.Sat w.F w.σ s.cur := by have := I.sat; rw [hb] at this; exact this.1

/-- A statement that defines one node and assumes nothing. -/
def Plain (st : Stmt) : Prop := st.width = 1 ∧ ∀ F σ, st.Ok F σ

theorem plain_op (o a b c) : Plain (.op o a b c) := ⟨rfl, fun _ _ => trivial⟩
theorem plain_cat (l) : Plain (.cat l) := ⟨rfl, fun _ _ => trivial⟩
theorem plain_sel (x l) : Plain (.sel x l) := ⟨rfl, fun _ _ => trivial⟩

theorem Inv.next (I : Inv w s) {st : Stmt} {rest : List Stmt} (hb : s.body = st :: rest) (hp : Plain st)
    {i : Nat} {f : Fact} (hf : s.facts.get i = some f) (h : Rep (w.σ s.cur) (f.p.eval w.ρ)) :
    Inv w (s.next rest i) := by
  have := (I.bind hf h).advance (st := st) (rest := rest) hb (hp.2 _ _)
  rw [hp.1] at this
  exact this

theorem Inv.nextNew (I : Inv w s) {st : Stmt} {rest : List Stmt} (hb : s.body = st :: rest) (hp : Plain st)
    {f : Fact} (h : f.Is w.ρ (w.σ s.cur)) : Inv w (s.nextNew rest f) :=
  (I.push h.1).next (s := s.push f) hb hp (s.push_get f) h.2

theorem constFact_true (ρ : Nat → Int) (c : Int) : (St.constFact c).True ρ := by
  simp [Fact.True, St.constFact, Rng.has_pt]

@[simp] theorem constFact_eval (ρ : Nat → Int) (c : Int) : (St.constFact c).p.eval ρ = c := by
  simp [St.constFact]

theorem Inv.ofAtom (I : Inv w s) {a : Atom} {f : Fact} (h : s.ofAtom a = some f) : f.Is w.ρ (a.eval w.σ) := by
  cases a with
  | c v => cases h; exact ⟨constFact_true _ _, by simpa [Atom.eval] using Rep.self v⟩
  | n n =>
    simp only [St.ofAtom, Option.bind_eq_some_iff] at h
    obtain ⟨j, hj, hf⟩ := h
    obtain ⟨g, hg, hr⟩ := I.rep n j hj
    rw [hf] at hg; cases hg
    exact ⟨(I.facts j f hf).2, hr⟩

theorem Inv.congView (I : Inv w s) {n k i : Nat} {f : Fact} (h : s.congView n k i = some f) :
    s.facts.get i = some f ∧ ∃ x, Rep (w.σ n) x ∧ pow2 k ∣ f.p.eval w.ρ - x := by
  unfold St.congView at h
  split at h
  · rename_i j g hj hg
    obtain ⟨g', hg', hr⟩ := I.rep n j hj
    split at h
    · cases h; subst j; rw [hg] at hg'; cases hg'; exact ⟨hg, _, hr, by simp⟩
    · rw [hg'] at h
      simp only at h
      split at h
      · rename_i hd
        cases h
        exact ⟨hg, _, hr, by simpa using Poly.dvd_of_allDvd (ρ := w.ρ) hd⟩
      · cases h
  · cases h

theorem Inv.viewU (I : Inv w s) {a : Atom} {k i : Nat} {f : Fact} (h : s.viewU a k i = some f) :
    f.True w.ρ ∧ f.p.eval w.ρ = ((a.eval w.σ).toNat % 2 ^ k : Nat) := by
  cases a with
  | c v => cases h; exact ⟨constFact_true _ _, by simp [Atom.eval]⟩
  | n n =>
    simp only [St.viewU, Option.bind_eq_some_iff] at h
    obtain ⟨g, hg, h⟩ := h
    split at h
    · rename_i hc
      cases h
      obtain ⟨hf, x, hx, hd⟩ := I.congView hg
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have t := (I.facts _ _ hf).2
      have := Rng.within_has hc.2 t
      exact ⟨t, hx.viewU hc.1 hd this.1 this.2⟩
    · cases h

theorem Inv.viewS (I : Inv w s) {a : Atom} {k i : Nat} {f : Fact} (h : s.viewS a k i = some f) :
    f.True w.ρ ∧ f.p.eval w.ρ = W.sval (a.eval w.σ) k := by
  cases a with
  | c v => cases h; exact ⟨constFact_true _ _, by simp [Atom.eval]⟩
  | n n =>
    simp only [St.viewS, Option.bind_eq_some_iff] at h
    obtain ⟨g, hg, h⟩ := h
    split at h
    · rename_i hc
      cases h
      obtain ⟨hf, x, hx, hd⟩ := I.congView hg
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have t := (I.facts _ _ hf).2
      have t1 := t.1
      have t2 := t.2
      exact ⟨t, hx.viewS hc.1.1 hd (by omega) (by omega)⟩
    · cases h

theorem Inv.viewD (I : Inv w s) {a : Atom} {lo : Int} {f : Fact} (h : s.viewD a lo = some f) :
    f.True w.ρ ∧ f.p.eval w.ρ = dec lo (a.eval w.σ) := by
  cases a with
  | c v => cases h; exact ⟨constFact_true _ _, by simp [Atom.eval]⟩
  | n n =>
    simp only [St.viewD, Option.bind_eq_some_iff] at h
    obtain ⟨g, hg, h⟩ := h
    split at h
    · rename_i hc
      cases h
      have t := I.ofAtom hg
      have := Rng.within_has hc t.1
      exact ⟨t.1, t.2.dec_eq this.1 this.2⟩
    · cases h

theorem Inv.lin (I : Inv w s) : ∀ {l : Lin} {acc f : Fact}, acc.True w.ρ → s.lin l acc = some f → f.True w.ρ
  | [], _, _, ha, h => by cases h; exact ha
  | (c, i) :: r, acc, f, ha, h => by
    simp only [St.lin, Option.bind_eq_some_iff] at h
    obtain ⟨g, hg, h⟩ := h
    refine I.lin ?_ h
    simp only [Fact.True, Poly.eval_addMul]
    exact Rng.has_add ha (Rng.has_scale c (I.facts _ _ hg).2)

theorem Inv.addZeros (I : Inv w s) : ∀ {l : Cof} {acc p : Poly}, s.addZeros l acc = some p → p.eval w.ρ = acc.eval w.ρ
  | [], _, _, h => by cases h; rfl
  | (c, i) :: r, acc, p, h => by
    simp only [St.addZeros, Option.bind_eq_some_iff] at h
    obtain ⟨g, hg, h⟩ := h
    split at h
    · rename_i hz
      have := Rng.within_has hz (I.facts _ _ hg).2
      have z : g.p.eval w.ρ = 0 := by omega
      rw [I.addZeros h, Poly.eval_add, Poly.eval_mul w.one, z]; simp
    · cases h

theorem Inv.addMults (I : Inv w s) : ∀ {l : Cof} {acc p : Poly}, s.addMults l acc = some p →
    (cx.spec.m : Int) ∣ p.eval w.ρ - acc.eval w.ρ
  | [], _, _, h => by cases h; simp
  | (c, i) :: r, acc, p, h => by
    simp only [St.addMults, Option.bind_eq_some_iff] at h
    obtain ⟨g, hg, h⟩ := h
    have h1 := I.addMults h
    rw [Poly.eval_add, Poly.eval_mul w.one] at h1
    have h2 := (I.mults _ _ hg).mul_right (c.eval w.ρ)
    have := dvd_add h1 h2
    convert this using 1; ring

/-- `at'` names the words of the list `y`. -/
def At (σ : Nat → W) (at' : Nat → Option Atom) (y : List W) : Prop :=
  ∀ i a, at' i = some a → a.eval σ = vword y i

theorem Virt.at {σ : Nat → W} (hv : Virt σ) {y : List W} {i n : Nat} (hn : n < vbase)
    (h : σ n = y.getD (i % vbase) 0) : σ (i / vbase * vbase + n) = vword y i := by
  unfold vword vext
  split
  · rename_i hi
    rw [Nat.div_eq_of_lt hi, Nat.zero_mul, Nat.zero_add, h, Nat.mod_eq_of_lt hi]
  · rename_i hi
    have e1 : (i / vbase * vbase + n) / vbase = i / vbase := by unfold vbase at *; omega
    have e2 : (i / vbase * vbase + n) % vbase = n := by unfold vbase at *; omega
    rw [hv _ (by unfold vbase at *; omega), e1, e2, h]

theorem at_in (w : World cx) : At w.σ (inAt cx.nIn) w.x := by
  intro i a h
  unfold inAt at h
  split at h
  · cases h
    have := w.virt.at (y := w.x) (i := i) (Nat.mod_lt i (by decide)) (w.inp _ ‹_›)
    rwa [Nat.div_add_mod'] at this
  · cases h

theorem at_list {σ : Nat → W} (hv : Virt σ) (l : List Atom) : At σ (listAt l) (l.map (·.eval σ)) := by
  intro i a h
  have e : (l.map (·.eval σ)).getD (i % vbase) 0 = (l.getD (i % vbase) (.c 0)).eval σ := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases l[i % vbase]? <;> simp [Atom.eval]
  unfold listAt at h
  cases hl : l.getD (i % vbase) (.c 0) with
  | c v =>
    rw [hl] at h e
    cases h
    unfold vword vext
    simp only [Atom.eval] at e ⊢
    split
    · rename_i hi; rw [Nat.mod_eq_of_lt hi] at e; exact e.symm
    · rw [e]
  | n n =>
    rw [hl] at h e
    simp only [vAtom] at h
    split at h
    · cases h; exact hv.at ‹_› e.symm
    · cases h

theorem out_word {σ : Nat → W} (hv : Virt σ) {c : Call} {y : List W} (h : ∀ j, j < c.nOut → σ (c.base + j) = y.getD j 0)
    {i : Nat} (k : (decide (i % vbase < c.nOut) && decide (c.base + c.nOut ≤ vbase)) = true) :
    σ (c.base + i) = vword y i := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k
  have := hv.at (y := y) (i := i) (n := c.base + i % vbase) (by omega) (h _ k.1)
  rwa [show i / vbase * vbase + (c.base + i % vbase) = c.base + i by have := Nat.div_add_mod' i vbase; omega] at this

theorem at_out {σ : Nat → W} (hv : Virt σ) {c : Call} {y : List W} (h : ∀ j, j < c.nOut → σ (c.base + j) = y.getD j 0) :
    At σ (outAt c) y := by
  intro i a k
  unfold outAt at k
  split at k
  · cases k; exact out_word hv h ‹_›
  · cases k

theorem Inv.wordAt (I : Inv w s) {at' : Nat → Option Atom} {y : List W} (ha : At w.σ at' y) {rs : Ranges} {i : Nat}
    {f : Fact} (h : (at' i).bind (s.viewD · (rs.get i).lo) = some f) :
    f.True w.ρ ∧ f.p.eval w.ρ = rs.int y i := by
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨a, h1, h2⟩ := h
  have := I.viewD h2
  rw [ha i a h1] at this
  exact this

theorem Inv.feOf (I : Inv w s) {at' : Nat → Option Atom} {y : List W} (ha : At w.σ at' y) {rs : Ranges} :
    ∀ {e : Fe} {p : Poly}, s.feOf rs at' e = some p → p.eval w.ρ = e.val rs y
  | [], _, h => by cases h; rfl
  | (i, c) :: r, p, h => by
    simp only [St.feOf] at h
    split at h
    · rename_i f q h1 h2
      cases h
      rw [Poly.eval_addMul, I.feOf ha h2, (I.wordAt ha h1).2, Fe.val]; ring
    · cases h

theorem Inv.fesOf (I : Inv w s) {at' : Nat → Option Atom} {y : List W} (ha : At w.σ at' y) {rs : Ranges} :
    ∀ {es : List Fe} {ps : List Poly}, s.fesOf rs at' es = some ps → ps.map (·.eval w.ρ) = es.map (·.val rs y)
  | [], _, h => by cases h; rfl
  | e :: r, ps, h => by
    simp only [St.fesOf] at h
    split at h
    · rename_i p q h1 h2
      cases h
      simp [I.feOf ha h1, I.fesOf ha h2]
    · cases h

theorem Inv.wordsOk (I : Inv w s) {at' : Nat → Option Atom} {y : List W} (ha : At w.σ at' y) {rs : Ranges} :
    ∀ {l : Ranges}, s.wordsOk rs at' l = true → ∀ e ∈ l, rs.int y e.1 ≤ (rs.get e.1).hi
  | [], _ => by simp
  | e :: r, h => by
    simp only [St.wordsOk, Bool.and_eq_true] at h
    intro e' he
    rcases List.mem_cons.1 he with rfl | he
    · have h1 := h.1
      split at h1
      · rename_i f hf
        have := I.wordAt ha hf
        have t := this.1.2
        simp only [decide_eq_true_eq] at h1
        rw [← this.2]; omega
      · cases h1
    · exact I.wordsOk ha h.2 e' he

theorem Inv.sumsOk (I : Inv w s) {at' : Nat → Option Atom} {y : List W} (ha : At w.σ at' y) {rs : Ranges} :
    ∀ {l : List (Fe × Rng)} {is : List Nat}, s.sumsOk rs at' l is = true →
      ∀ e ∈ l, e.2.lo ≤ e.1.val rs y ∧ e.1.val rs y ≤ e.2.hi
  | [], _, _ => by simp
  | _ :: _, [], h => by cases h
  | e :: r, i :: is, h => by
    simp only [St.sumsOk, Bool.and_eq_true] at h
    intro e' he
    rcases List.mem_cons.1 he with rfl | he
    · have h1 := h.1
      split at h1
      · rename_i p f hp hf
        simp only [Bool.and_eq_true] at h1
        have z := Poly.dvd_of_allDvd (ρ := w.ρ) h1.1
        rw [zero_dvd_iff, Poly.eval_sub, I.feOf ha hp] at z
        have := Rng.within_has h1.2 (I.facts _ _ hf).2
        omega
      · cases h1
    · exact I.sumsOk ha h.2 e' he

theorem exprPoly_rel {ρ : Nat → Int} (h0 : ρ 0 = 1) {get : Nat → Option Poly} {g : Nat → Int}
    (hg : ∀ i p, get i = some p → p.eval ρ = g i) : ∀ {e : Expr} {p : Poly},
    exprPoly 0 get e = some p → p.eval ρ = relVal g e := by
  have red : ∀ p : Poly, (p.reduce 0).eval ρ = p.eval ρ := fun p => by
    have := Poly.eval_reduce (ρ := ρ) 0 p
    rw [zero_dvd_iff] at this; omega
  intro e
  induction e with
  | var i => exact fun h => hg i _ h
  | const c => intro p h; cases h; simp [relVal]
  | add a b ha hb | sub a b ha hb | mul a b ha hb =>
    intro p h
    simp only [exprPoly, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, v, hv, rfl⟩ := h
    simp [relVal, red, Poly.eval_mul h0, ha hu, hb hv]
  | neg a ha | smul _ a ha | sq a ha =>
    intro p h
    simp only [exprPoly, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, rfl⟩ := h
    simp [relVal, red, Poly.eval_mul h0, ha hu]

theorem Inv.relOf (I : Inv w s) {at' : Nat → Option Atom} {y : List W} (ha : At w.σ at' y) {rs : Ranges}
    {e : Expr} {p : Poly} (h : s.relOf rs at' e = some p) : p.eval w.ρ = relVal (rs.int y) e := by
  refine exprPoly_rel w.one (fun i q hq => ?_) h
  simp only [Option.map_eq_some_iff] at hq
  obtain ⟨f, hf, rfl⟩ := hq
  exact (I.wordAt ha hf).2

theorem Inv.relsOk (I : Inv w s) {at' : Nat → Option Atom} {y : List W} (ha : At w.σ at' y) {rs : Ranges} :
    ∀ {l : List (Expr × Rng)} {is : List Nat}, s.relsOk rs at' l is = true →
      ∀ e ∈ l, e.2.lo ≤ relVal (rs.int y) e.1 ∧ relVal (rs.int y) e.1 ≤ e.2.hi
  | [], _, _ => by simp
  | _ :: _, [], h => by cases h
  | e :: r, i :: is, h => by
    simp only [St.relsOk, Bool.and_eq_true] at h
    intro e' he
    rcases List.mem_cons.1 he with rfl | he
    · have h1 := h.1
      split at h1
      · rename_i p f hp hf
        simp only [Bool.and_eq_true] at h1
        have z := Poly.dvd_of_allDvd (ρ := w.ρ) h1.1
        rw [zero_dvd_iff, Poly.eval_sub, I.relOf ha hp] at z
        have := Rng.within_has h1.2 (I.facts _ _ hf).2
        omega
      · cases h1
    · exact I.relsOk ha h.2 e' he

theorem Inv.dvdsOk (I : Inv w s) {at' : Nat → Option Atom} {y : List W} (ha : At w.σ at' y) {rs : Ranges} :
    ∀ {l : List (Expr × Int)} {is : List Nat}, s.dvdsOk cx.spec.m rs at' l is = true →
      ∀ e ∈ l, e.2 ∣ relVal (rs.int y) e.1
  | [], _, _ => by simp
  | _ :: _, [], h => by simp [St.dvdsOk] at h
  | _ :: _, [_], h => by simp [St.dvdsOk] at h
  | e :: r, j :: t :: is, h => by
    simp only [St.dvdsOk, Bool.and_eq_true] at h
    intro e' he
    rcases List.mem_cons.1 he with rfl | he
    · have h1 := h.1
      split at h1
      · rename_i p hp
        simp only [Option.bind_eq_some_iff] at hp
        obtain ⟨u, hu, hp⟩ := hp
        have e1 := I.addZeros hp
        rw [I.relOf ha hu] at e1
        split at h1
        · rw [← e1]; exact Poly.dvd_of_allDvd h1
        · split at h1
          · rename_i q hq
            simp only [Bool.and_eq_true, beq_iff_eq] at h1
            have a := (Int.dvd_of_emod_eq_zero h1.1).trans (I.mults _ _ hq)
            have b := Poly.dvd_of_allDvd (ρ := w.ρ) h1.2
            rw [Poly.eval_sub, e1] at b
            simpa using dvd_add a b
          · cases h1
      · cases h1
    · exact I.dvdsOk ha h.2 e' he

theorem Inv.pushMult (I : Inv w s) {p : Poly} (h : (cx.spec.m : Int) ∣ p.eval w.ρ) : Inv w (s.pushMult p) := by
  refine ⟨I.atoms, I.facts, I.rep, fun i t ht => ?_, I.sat, I.ok, I.last, I.fe, I.wide, I.guess⟩
  simp only [St.pushMult, Trie.get_set] at ht
  split at ht
  · cases ht; exact h
  · exact I.mults i t ht

theorem Inv.dvdMult (I : Inv w s) {at' : Nat → Option Atom} {y : List W} (ha : At w.σ at' y) {d : Side}
    (hd : d.InRange y) {k : Nat} {s' : St} (h : s.dvdMult cx.spec.m d at' k = some s') : Inv w s' := by
  simp only [St.dvdMult, Option.bind_eq_some_iff] at h
  obtain ⟨e, he, p, hp, h⟩ := h
  split at h
  · rename_i hm
    cases h
    refine I.pushMult ((Int.dvd_of_emod_eq_zero hm).trans ?_)
    rw [I.relOf ha hp]
    exact hd.2.2.2 e (List.mem_of_getElem? he)
  · cases h

theorem Inv.sideOk (I : Inv w s) {at' : Nat → Option Atom} {y : List W} (ha : At w.σ at' y) {d : Side}
    {is : List Nat} (h : s.sideOk cx.spec.m d at' is = true) : d.InRange y := by
  simp only [St.sideOk, Bool.and_eq_true] at h
  exact ⟨I.wordsOk ha h.1.1.1, I.sumsOk ha h.1.1.2, I.relsOk ha h.1.2, I.dvdsOk ha h.2⟩

theorem Inv.refineAt (I : Inv w s) {f : Fact} (hf : f.True w.ρ) {k : Int} {l : Lin} {asg : List (Nat × Int)}
    (ha : AsgOk w.ρ asg) {r : Rng} (h : s.refineAt f k l asg = some r) : r.Has (f.p.eval w.ρ) := by
  unfold St.refineAt at h
  split at h
  · rename_i hk
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨e, he, q, hq, rfl⟩ := h
    have te : e.True w.ρ := I.lin (by simp [Fact.True, Rng.has_pt]) he
    have tq := Poly.range_has I.atoms hq
    rw [Poly.eval_subst w.one ha, Poly.eval_addMul] at tq
    refine Rng.has_meet hf (Rng.has_exactDiv hk ?_)
    have := Rng.has_sub tq te
    convert this using 1; ring
  · cases h

theorem Inv.refineAll (I : Inv w s) {f : Fact} (hf : f.True w.ρ) {asg : List (Nat × Int)} (ha : AsgOk w.ρ asg) :
    ∀ {l : List (Int × Lin)} {r : Rng}, s.refineAll f asg l = some r → r.Has (f.p.eval w.ρ)
  | [], _, h => by cases h; exact hf
  | e :: l, r, h => by
    simp only [St.refineAll] at h
    split at h
    · rename_i a b h1 h2
      cases h
      exact Rng.has_meet (I.refineAt hf ha h1) (I.refineAll hf ha h2)
    · cases h

theorem Inv.isSplit (I : Inv w s) {x : Poly} {k l h : Nat} {sg : Int} (H : s.isSplit x k sg l h = true) :
    ∃ f, s.facts.get h = some f ∧ IsSplit (x.eval w.ρ) k (sg * f.p.eval w.ρ) := by
  unfold St.isSplit at H
  split at H
  · rename_i fl fh h1 h2
    simp only [Bool.and_eq_true] at H
    have z := Poly.dvd_of_allDvd (ρ := w.ρ) H.2
    rw [zero_dvd_iff, Poly.eval_addMul, Poly.eval_sub] at z
    have := Rng.within_has H.1 (I.facts _ _ h1).2
    exact ⟨fh, h2, fl.p.eval w.ρ, this.1, this.2, by linear_combination z⟩
  · cases H

theorem wordRng_has {d : Side} {y : List W} (h : d.InRange y) (i : Nat) : (wordRng d.words i).Has (d.words.int y i) := by
  have r := dec_range (d.words.get i).lo (vword y i)
  refine ⟨r.1, le_min ?_ r.2⟩
  cases hl : d.words.lookup i with
  | none =>
    have : d.words.get i = Rng.full := by simp [Ranges.get, hl]
    rw [this] at r
    simp only [Ranges.int, this]
    have := r.2
    simp only [Rng.full, pow2_eq] at this ⊢
    omega
  | some g =>
    obtain ⟨l1, l2, e, _⟩ := List.lookup_eq_some_iff.1 hl
    exact h.1 (i, g) (by rw [e]; simp)

def Def.eval (σ : Nat → W) (ρ : Nat → Int) : Def → Int
  | .div p k => p.eval ρ / pow2 k
  | .quot p d => p.eval ρ / d
  | .rne p k => rneI (p.eval ρ) k
  | .wide n k => F64.val (σ n) / pow2 k
  | .word lo n => dec lo (σ n)

end NistP.Arith

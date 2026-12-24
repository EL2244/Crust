import Model.PB.RfBase
namespace E2E.PB.Rf
open Lean.Grind MM Fields Classical Skel

structure LB (E : Env) (cap : Caps) (k : FKey) (j : Nat) (hu he : VH) (g : G2) (s : SSt) (ps : FS) (τ : Tb) : Prop where
  core : g.s = coreOf s
  out : s.out = none
  live : ∀ x ∈ hu, ¬ x.1.final
  tbl : ∀ x y, (.hash x, .y y) ∈ hu → look τ x = some y
  kr : ps.kr = if g.s.nk ≤ j then {} else ⟨some g.w, s.te.map (·.1), s.d2.isSome⟩
  ten : s.te = none → ∀ n ∈ g.s.lin, ∀ i ρ d v, ¬ hu.Formed n i (.tz ρ d) v
  tes : ∀ x, s.te = some x → ∃ n ∈ g.s.lin, ∃ i ρ d v, he.Formed n i (.tz ρ d) v ∧ x = (shiftOf g.s.vq d, tOf (E.xa k.rho) k.s)
  d2n : s.d2 = none → ∀ n ∈ g.s.lin, ∀ i V v, ¬ hu.Formed n i (.tee V) v
  d2s : ∀ d, s.d2 = some d → ∃ n ∈ g.s.lin, ∃ i V v, he.Formed n i (.tee V) v ∧ d = d2Of k g.w V
  blen : ps.bats.length = g.s.nb
  bsum : (ps.bats.map (·.K / 4)).sum ≤ he.blocks
  bat : ∀ n R x, IsBat g n R x → ps.bats[g.s.blk n]? = some (g.bat R n) ∧
    ∀ n' R' x', IsBat g n' R' x' → g.s.blk n' = g.s.blk n → n' = n
  phs : ∀ φ ∈ ps.phs, ∃ n R x, IsBat g n R x ∧ φ.b = g.s.blk n ∧ PhAt E k he g τ φ n R x
  one : ∀ (u u' : Nat) φ φ', ps.phs[u]? = some φ → ps.phs[u']? = some φ' → φ.b = φ'.b → φ.I = φ'.I → u = u'
  rdy : ∀ n ∈ s.rdy, ∃ R x V, IsBat g n R x ∧ ps.vw (g.s.blk n) = some V ∧ AllPassed he R n ∧
    VAt (R.hon R.S) V (viewsOf E g.s R x.cs n)
  vw : ∀ b, ps.vw b ≠ none → ∃ n ∈ s.rdy, b = g.s.blk n
  cov : ∀ n R x, IsBat g n R x → ∀ i w v, hu.Formed n i w v → Covers s.rdy ps n (g.s.blk n) v w
  msgs : ∀ M ∈ ps.msgs, ∃ n ∈ g.s.lin, ∃ i I v, he.Formed n i (.psi I M) v
  sg : ∀ M ∈ ps.msgs, M ∈ s.msgs

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat} {h hu he : VH} {g : G2} {s : SSt} {ps : FS} {τ : Tb}

theorem formed_cons {x : VQ × VA} {n i w v} (c : h.Formed n i w v) : VH.Formed (x :: h) n i w v := List.mem_cons_of_mem _ c
theorem passed_cons {x : VQ × VA} {n i cs} (c : h.Passed n i cs) : VH.Passed (x :: h) n i cs :=
  let ⟨a, b, d, e⟩ := c; ⟨a, b, d, List.mem_cons_of_mem _ e⟩
theorem phAt_cons {φ n R x} (a : PhAt E k h g τ φ n R x) (y : VQ × VA) : PhAt E k (y :: h) g τ φ n R x :=
  let ⟨⟨i, v, a1⟩, a2⟩ := a
  ⟨⟨i, v, formed_cons a1⟩, fun z e => let ⟨i, st, L, v, c, d⟩ := a2 z e; ⟨i, st, L, v, formed_cons c, d⟩⟩
theorem phAt_ext {φ n R x τ'} (a : PhAt E k h g τ φ n R x) (_ : Ext τ τ') : PhAt E k h g τ' φ n R x := a

theorem LB.self (L : LinkB E cap k j (h, g) (s, ps) τ) : LB E cap k j h h g s ps τ :=
  ⟨L.core, L.out, L.live, L.tbl, L.kr, L.ten, L.tes, L.d2n, L.d2s, L.blen, L.bsum, L.bat, L.phs, L.one, L.rdy, L.vw, L.cov, L.msgs, L.sg⟩
theorem LB.link (L : LB E cap k j h h g s ps τ) : LinkB E cap k j (h, g) (s, ps) τ :=
  ⟨L.core, L.out, L.live, L.tbl, L.kr, L.ten, L.tes, L.d2n, L.d2s, L.blen, L.bsum, L.bat, L.phs, L.one, L.rdy, L.vw, L.cov, L.msgs, L.sg⟩
theorem LB.of_link (hI : Inv E cap k j (h, g)) (L : LinkB E cap k j (h, g) (s, ps) τ) (x : VQ × VA) : LB E cap k j h (x :: h) g s ps τ :=
  { LB.self L with
    tes := fun x e => let ⟨n, a, i, ρ, d, v, b, c⟩ := L.tes x e; ⟨n, a, i, ρ, d, v, formed_cons b, c⟩
    d2s := fun d e => let ⟨n, a, i, V, v, b, c⟩ := L.d2s d e; ⟨n, a, i, V, v, formed_cons b, c⟩
    bsum := Nat.le_trans L.bsum (blocks_le_cons hI.1.legal x)
    phs := fun φ m => let ⟨n, R, y, a, b, c⟩ := (LB.self L).phs φ m; ⟨n, R, y, a, b, phAt_cons c x⟩
    rdy := fun n m => let ⟨R, y, V, a, b, c, d⟩ := (LB.self L).rdy n m
      ⟨R, y, V, a, b, fun i hi => let ⟨cs, p⟩ := c i hi; ⟨cs, passed_cons p⟩, d⟩
    msgs := fun M e => let ⟨n, a, i, I, v, b⟩ := L.msgs M e; ⟨n, a, i, I, v, formed_cons b⟩ }

def CovK (s : SSt) : What → Prop | .tz .. => s.te ≠ none | .tee _ => s.d2 ≠ none | _ => True
def Cov (g : G2) (s : SSt) (ps : FS) (n : Nat) (v : Vec) (w : What) : Prop :=
  n ∈ g.s.lin → CovK s w ∧ Covers s.rdy ps n (g.s.blk n) v w
/-- Phases keep what they hold. -/
def Kept (ps ps' : FS) : Prop := ∀ φ ∈ ps.phs, ∃ φ' ∈ ps'.phs, φ'.b = φ.b ∧ φ'.I = φ.I ∧ (φ.y ≠ none → φ'.y ≠ none)
theorem kept_sub {ps' : FS} (c : ∀ φ ∈ ps.phs, φ ∈ ps'.phs) : Kept ps ps' := fun φ m => ⟨φ, c φ m, rfl, rfl, id⟩
theorem covers_mono {rdy rdy' : List Nat} {ps' : FS} {n b v w} (c : Covers rdy ps n b v w) (hr : ∀ m ∈ rdy, m ∈ rdy') (hp : Kept ps ps')
    (ht : ∀ e ∈ ps.ret, e ∈ ps'.ret) : Covers rdy' ps' n b v w := by
  cases w with
  | psi I M =>
    obtain ⟨a, φ, m, e1, e2, -⟩ := c
    obtain ⟨φ', m', d1, d2, -⟩ := hp φ m
    exact ⟨hr _ a, φ', m', d1.trans e1, d2.trans e2, trivial⟩
  | v st I L =>
    obtain ⟨φ, m, e1, e2, e3⟩ := c
    obtain ⟨φ', m', d1, d2, d3⟩ := hp φ m
    exact ⟨φ', m', d1.trans e1, d2.trans e2, d3 e3⟩
  | key I l y => exact fun e c' m => ht _ (c e c' m)
  | _ => trivial

theorem formed_cases {n i w v n' i' w' v'} (c : VH.Formed ((.form n i w, .vec v) :: h) n' i' w' v') :
    (n' = n ∧ w' = w ∧ v' = v) ∨ h.Formed n' i' w' v' := by
  rcases List.mem_cons.1 c with e | e
  · cases e; exact .inl ⟨rfl, rfl, rfl⟩
  · exact .inr e

theorem LB.link_of {x : VQ × VA} (L : LB E cap k j h (x :: h) g s ps τ) (h1 : ¬ x.1.final) (h2 : ∀ b, x.1 ≠ .hash b)
    (hc : ∀ n i w v, VH.Formed (x :: h) n i w v → h.Formed n i w v ∨ Cov g s ps n v w) :
    LinkB E cap k j (x :: h, g) (s, ps) τ where
  core := L.core
  out := L.out
  live y hy := by
    rcases List.mem_cons.1 hy with rfl | e
    · exact h1
    · exact L.live y e
  tbl b y hx := by
    rcases List.mem_cons.1 hx with e | e
    · exact absurd (congrArg Prod.fst e).symm (h2 b)
    · exact L.tbl b y e
  kr := L.kr
  ten e n' hn i' ρ d v' c := (hc _ _ _ _ c).elim (L.ten e n' hn i' ρ d v') fun z => (z hn).1 e
  tes := L.tes
  d2n e n' hn i' V v' c := (hc _ _ _ _ c).elim (L.d2n e n' hn i' V v') fun z => (z hn).1 e
  d2s := L.d2s
  blen := L.blen
  bsum := L.bsum
  bat := L.bat
  phs := L.phs
  one := L.one
  rdy := L.rdy
  vw := L.vw
  cov n R y hB i w v c := (hc _ _ _ _ c).elim (L.cov n R y hB i w v) fun z => (z hB.1).2
  msgs := L.msgs
  sg := L.sg
theorem LB.to_link {n i w v} (L : LB E cap k j h ((.form n i w, .vec v) :: h) g s ps τ) (hc : Cov g s ps n v w) :
    LinkB E cap k j ((.form n i w, .vec v) :: h, g) (s, ps) τ :=
  L.link_of (fun c => c) (fun _ e => nomatch e) fun _ _ _ _ c => by
    rcases formed_cases c with ⟨rfl, rfl, rfl⟩ | c
    · exact .inr hc
    · exact .inl c
theorem LB.to_encResp {n i I y a} (L : LB E cap k j h ((.encResp n i I y, a) :: h) g s ps τ) :
    LinkB E cap k j ((.encResp n i I y, a) :: h, g) (s, ps) τ :=
  L.link_of (fun c => c) (fun _ e => nomatch e) fun _ _ _ _ c => by
    rcases List.mem_cons.1 c with e | e
    · cases e
    · exact .inl e

theorem LB.ext (L : LB E cap k j hu he g s ps τ) {τ' : Tb} (e : Ext τ τ') : LB E cap k j hu he g s ps τ' :=
  { L with
    tbl := fun x y c => e _ _ (L.tbl x y c)
    phs := fun φ m => let ⟨n, R, y, a, b, c⟩ := L.phs φ m; ⟨n, R, y, a, b, phAt_ext c e⟩ }

theorem bat_uniq {n R x R' x'} (a : IsBat g n R x) (b : IsBat g n R' x') : R' = R ∧ x' = x := by
  obtain ⟨_, _, ω, t, e⟩ := a
  obtain ⟨_, _, ω', t', e'⟩ := b
  cases e.symm.trans e'; exact ⟨rfl, rfl⟩
theorem LB.phAt (L : LB E cap k j hu he g s ps τ) {n R x φ} (hB : IsBat g n R x) (m : φ ∈ ps.phs) (e : φ.b = g.s.blk n) :
    PhAt E k he g τ φ n R x := by
  obtain ⟨n', R', x', a, b, c⟩ := L.phs φ m
  cases (L.bat n R x hB).2 n' R' x' a (b.symm.trans e)
  obtain ⟨rfl, rfl⟩ := bat_uniq hB a
  exact c
theorem at_some {b I φ u} (c : ps.at b I = some (φ, u)) : ps.phs[u]? = some φ ∧ φ.b = b ∧ φ.I = I := by
  have p := List.find?_some c
  simp only [decide_eq_true_eq] at p
  exact ⟨List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some c), p⟩
theorem at_none {b I} (c : ps.at b I = none) : ∀ φ ∈ ps.phs, φ.b = b → φ.I ≠ I := fun φ m e q => by
  obtain ⟨u, hu⟩ := List.getElem?_of_mem m
  have := List.find?_eq_none.1 c (φ, u) (List.mem_zipIdx_iff_getElem?.2 hu)
  simp [e, q] at this
theorem LB.has (L : LB E cap k j hu he g s ps τ) {b I p} (c : HasPh ps b I p) : ∃ φ u, ps.at b I = some (φ, u) ∧ p φ := by
  obtain ⟨φ, m, e1, e2, e3⟩ := c
  cases q : ps.at b I with
  | none => exact absurd e2 (at_none q φ m e1)
  | some y =>
    obtain ⟨φ', u'⟩ := y
    obtain ⟨u, hu⟩ := List.getElem?_of_mem m
    obtain ⟨a1, a2, a3⟩ := at_some q
    cases L.one _ _ _ _ a1 hu (a2.trans e1.symm) (a3.trans e2.symm)
    cases Option.some.inj (a1.symm.trans hu)
    exact ⟨_, _, rfl, e3⟩
/-- A phase takes a further value. -/
theorem LB.set (L : LB E cap k j hu he g s ps τ) {n R x u φ φ'} (hB : IsBat g n R x) (a : ps.phs[u]? = some φ) (b : φ.b = g.s.blk n)
    (e1 : φ'.b = φ.b) (e2 : φ'.I = φ.I) (e3 : φ.y ≠ none → φ'.y ≠ none)
    (p : PhAt E k he g τ φ' n R x) : LB E cap k j hu he g s { ps with phs := ps.phs.set u φ' } τ := by
  have lt := (List.getElem?_eq_some_iff.1 a).1
  have lk : ∀ (t : Nat) χ, (ps.phs.set u φ')[t]? = some χ → ∃ χ', ps.phs[t]? = some χ' ∧ χ.b = χ'.b ∧ χ.I = χ'.I := fun t χ e => by
    by_cases q : u = t
    · subst q; rw [List.getElem?_set_self lt] at e; cases e; exact ⟨φ, a, e1, e2⟩
    · rw [List.getElem?_set_ne q] at e; exact ⟨χ, e, rfl, rfl⟩
  have kp : Kept ps { ps with phs := ps.phs.set u φ' } := fun χ m => by
    obtain ⟨t, ht⟩ := List.getElem?_of_mem m
    by_cases q : u = t
    · subst q; cases Option.some.inj (ht.symm.trans a); exact ⟨φ', List.mem_set lt _, e1, e2, e3⟩
    · exact ⟨χ, List.mem_of_getElem? ((List.getElem?_set_ne q).trans ht), rfl, rfl, id⟩
  exact { L with
    phs := fun χ m => (List.mem_or_eq_of_mem_set m).elim (L.phs χ) fun q => ⟨n, R, x, hB, q ▸ e1.trans b, q ▸ p⟩
    one := fun t t' χ χ' c c' d d' =>
      let ⟨_, y1, y2, y3⟩ := lk t χ c
      let ⟨_, z1, z2, z3⟩ := lk t' χ' c'
      L.one t t' _ _ y1 z1 (y2.symm.trans (d.trans z2)) (y3.symm.trans (d'.trans z3))
    cov := fun n' R' x' c i w v f => covers_mono (L.cov n' R' x' c i w v f) (fun _ m => m) kp fun _ m => m }

end E2E.PB.Rf

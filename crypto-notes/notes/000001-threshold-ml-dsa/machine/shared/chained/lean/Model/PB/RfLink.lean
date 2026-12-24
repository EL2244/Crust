import Model.PB.RfBase
namespace E2E.PB.Rf
open Lean.Grind MM Fields Classical Skel

/-- What holds of a phase of the functionality in the batch n. -/
def PhAt (E : Env) (k : FKey) (he : VH) (g : G2) (s : SSt) (τ : Tb) (φ : HPh) (n : Nat) (R : Par) (x : Fix) : Prop :=
  φ.ts = R.kits x.cs φ.I ∧ s.pz (n, φ.I) = some (psiOf (g.bat R n) φ.I) ∧
    (∃ i M v μ o y tr, he.Formed n i (.psi φ.I M) v ∧ s.te = some y ∧ look τ (k.key E y.1).pk = some tr ∧
      look τ (bytesOf tr ++ M) = some μ ∧
      SeedT E τ (E.xa k.rho) μ (psiOf (g.bat R n) φ.I) (wTrue E k g R x.cs n φ.I) o ∧ φ.o = (o.mapM id).map flatP) ∧
    s.gz (n, φ.I) = φ.g.map (termsOf E k (g.bat R n) φ.I φ.rows) ∧
    ∀ g0, φ.g = some g0 → (∃ i lam pos m L v, he.Formed n i (.gate φ.I lam pos m L) v) ∧ (∀ i ∈ R.hon R.S, ∃ cs, he.Passed n i cs) ∧
      GAt (R.hon R.S) g0 (gateIn g.s R n φ.I (opened E k (g.bat R n) φ.rows) (φ.rows.map fun y => y.2.2))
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
  phs : ∀ φ ∈ ps.phs, ∃ n R x, IsBat g n R x ∧ φ.b = g.s.blk n ∧ PhAt E k he g s τ φ n R x
  one : ∀ (u u' : Nat) φ φ', ps.phs[u]? = some φ → ps.phs[u']? = some φ' → φ.b = φ'.b → φ.I = φ'.I → u = u'
  pz : ∀ n I, ((s.pz (n, I)).isSome ∨ (s.gz (n, I)).isSome) → ∃ R x, IsBat g n R x ∧ ∃ φ ∈ ps.phs, φ.b = g.s.blk n ∧ φ.I = I
  psi : ∀ n R x, IsBat g n R x → ∀ i I M v, hu.Formed n i (.psi I M) v → (s.pz (n, I)).isSome
  cz : ∀ n R x, IsBat g n R x → ∀ i st I L v, hu.Formed n i (.v st I L) v → s.cz (n, I) = L.map (·.2.2)
  gate : ∀ n R x, IsBat g n R x → ∀ i I lam pos m L v, hu.Formed n i (.gate I lam pos m L) v → (s.gz (n, I)).isSome
  ret : ∀ n R x, IsBat g n R x → ∀ i I l y, hu.Formed n i (.key I l y) ⟨[1], []⟩ → ∀ c ∈ back I l, (g.s.blk n, c) ∈ ps.ret
  msgs : ∀ M ∈ ps.msgs, ∃ n ∈ g.s.lin, ∃ i I v, he.Formed n i (.psi I M) v
  sg : ps.msgs = s.msgs

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat} {h hu he : VH} {g : G2} {s : SSt} {ps : FS} {τ : Tb}

theorem formed_cons {x : VQ × VA} {n i w v} (c : h.Formed n i w v) : VH.Formed (x :: h) n i w v := List.mem_cons_of_mem _ c
theorem passed_cons {x : VQ × VA} {n i cs} (c : h.Passed n i cs) : VH.Passed (x :: h) n i cs :=
  let ⟨a, b, d, e⟩ := c; ⟨a, b, d, List.mem_cons_of_mem _ e⟩
theorem PhAt.cons {φ n R x} (a : PhAt E k h g s τ φ n R x) (y : VQ × VA) : PhAt E k (y :: h) g s τ φ n R x :=
  let ⟨a1, a2, ⟨i, M, v, μ, o, z, tr, b1, b2⟩, a4, a5⟩ := a
  ⟨a1, a2, ⟨i, M, v, μ, o, z, tr, formed_cons b1, b2⟩, a4, fun g0 e =>
    let ⟨⟨i, l, p, m, L, v, c⟩, c2, c3⟩ := a5 g0 e
    ⟨⟨i, l, p, m, L, v, formed_cons c⟩, fun i hi => let ⟨cs, d⟩ := c2 i hi; ⟨cs, passed_cons d⟩, c3⟩⟩
theorem PhAt.ext {φ n R x τ'} (a : PhAt E k h g s τ φ n R x) (e : Ext τ τ') : PhAt E k h g s τ' φ n R x :=
  let ⟨a1, a2, ⟨i, M, v, μ, o, z, tr, b1, b5, b6, b2, b3, b4⟩, a4⟩ := a
  ⟨a1, a2, ⟨i, M, v, μ, o, z, tr, b1, b5, e _ _ b6, e _ _ b2, SeedT.ext e b3, b4⟩, a4⟩

theorem LB.self (L : LinkB E cap k j (h, g) (s, ps) τ) : LB E cap k j h h g s ps τ :=
  ⟨L.core, L.out, L.live, L.tbl, L.kr, L.ten, L.tes, L.d2n, L.d2s, L.blen, L.bsum, L.bat, L.phs, L.one, L.pz, L.psi, L.cz, L.gate, L.ret, L.msgs, L.sg⟩
theorem LB.of_link (hI : Inv E cap k j (h, g)) (L : LinkB E cap k j (h, g) (s, ps) τ) (x : VQ × VA) : LB E cap k j h (x :: h) g s ps τ :=
  { LB.self L with
    tes := fun x e => let ⟨n, a, i, ρ, d, v, b, c⟩ := L.tes x e; ⟨n, a, i, ρ, d, v, formed_cons b, c⟩
    d2s := fun d e => let ⟨n, a, i, V, v, b, c⟩ := L.d2s d e; ⟨n, a, i, V, v, formed_cons b, c⟩
    bsum := Nat.le_trans L.bsum (blocks_le_cons hI.1.legal x)
    phs := fun φ m => let ⟨n, R, y, a, b, c⟩ := (LB.self L).phs φ m; ⟨n, R, y, a, b, c.cons x⟩
    msgs := fun M e => let ⟨n, a, i, I, v, b⟩ := L.msgs M e; ⟨n, a, i, I, v, formed_cons b⟩ }

def Covers (g : G2) (s : SSt) (ps : FS) (n : Nat) (v : Vec) : What → Prop
  | .tz .. => n ∈ g.s.lin → s.te ≠ none
  | .tee _ => n ∈ g.s.lin → s.d2 ≠ none
  | .psi I _ => n ∈ g.s.lin → (s.pz (n, I)).isSome
  | .v _ I L => n ∈ g.s.lin → s.cz (n, I) = L.map (·.2.2)
  | .gate I .. => n ∈ g.s.lin → (s.gz (n, I)).isSome
  | .key I l _ => n ∈ g.s.lin → v = ⟨[1], []⟩ → ∀ c ∈ back I l, (g.s.blk n, c) ∈ ps.ret
  | _ => True

theorem formed_cases {n i w v n' i' w' v'} (c : VH.Formed ((.form n i w, .vec v) :: h) n' i' w' v') :
    (n' = n ∧ w' = w ∧ v' = v) ∨ h.Formed n' i' w' v' := by
  rcases List.mem_cons.1 c with e | e
  · cases e; exact .inl ⟨rfl, rfl, rfl⟩
  · exact .inr e

theorem LB.link_of {x : VQ × VA} (L : LB E cap k j h (x :: h) g s ps τ) (h1 : ¬ x.1.final) (h2 : ∀ b, x.1 ≠ .hash b)
    (hc : ∀ n i w v, VH.Formed (x :: h) n i w v → h.Formed n i w v ∨ Covers g s ps n v w) :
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
  ten e n' hn i' ρ d v' c := (hc _ _ _ _ c).elim (L.ten e n' hn i' ρ d v') fun z => z hn e
  tes := L.tes
  d2n e n' hn i' V v' c := (hc _ _ _ _ c).elim (L.d2n e n' hn i' V v') fun z => z hn e
  d2s := L.d2s
  blen := L.blen
  bsum := L.bsum
  bat := L.bat
  phs := L.phs
  one := L.one
  pz := L.pz
  psi n R y hB i I M v c := (hc _ _ _ _ c).elim (L.psi n R y hB i I M v) fun z => z hB.1
  cz n R y hB i st I l v c := (hc _ _ _ _ c).elim (L.cz n R y hB i st I l v) fun z => z hB.1
  gate n R y hB i I a b m l v c := (hc _ _ _ _ c).elim (L.gate n R y hB i I a b m l v) fun z => z hB.1
  ret n R y hB i I l z c := (hc _ _ _ _ c).elim (L.ret n R y hB i I l z) fun z => z hB.1 rfl
  msgs := L.msgs
  sg := L.sg
theorem LB.to_link {n i w v} (L : LB E cap k j h ((.form n i w, .vec v) :: h) g s ps τ) (hc : Covers g s ps n v w) :
    LinkB E cap k j ((.form n i w, .vec v) :: h, g) (s, ps) τ :=
  L.link_of (fun c => c) (fun _ e => nomatch e) fun _ _ _ _ c => by
    rcases formed_cases c with ⟨rfl, rfl, rfl⟩ | c
    · exact .inr hc
    · exact .inl c
theorem LB.to_encResp {n i I l c a} (L : LB E cap k j h ((.encResp n i I l c, a) :: h) g s ps τ) :
    LinkB E cap k j ((.encResp n i I l c, a) :: h, g) (s, ps) τ :=
  L.link_of (fun c => c) (fun _ e => nomatch e) fun _ _ _ _ c => by
    rcases List.mem_cons.1 c with e | e
    · cases e
    · exact .inl e

theorem LB.ext (L : LB E cap k j hu he g s ps τ) {τ' : Tb} (e : Ext τ τ') : LB E cap k j hu he g s ps τ' :=
  { L with
    tbl := fun x y c => e _ _ (L.tbl x y c)
    phs := fun φ m => let ⟨n, R, y, a, b, c⟩ := L.phs φ m; ⟨n, R, y, a, b, c.ext e⟩ }

theorem bat_uniq {n R x R' x'} (a : IsBat g n R x) (b : IsBat g n R' x') : R' = R ∧ x' = x := by
  obtain ⟨_, _, ω, t, e⟩ := a
  obtain ⟨_, _, ω', t', e'⟩ := b
  cases e.symm.trans e'; exact ⟨rfl, rfl⟩
theorem LB.phAt (L : LB E cap k j hu he g s ps τ) {n R x φ} (hB : IsBat g n R x) (m : φ ∈ ps.phs) (e : φ.b = g.s.blk n) :
    PhAt E k he g s τ φ n R x := by
  obtain ⟨n', R', x', a, b, c⟩ := L.phs φ m
  cases (L.bat n R x hB).2 n' R' x' a (b.symm.trans e)
  obtain ⟨rfl, rfl⟩ := bat_uniq hB a
  exact c
theorem LB.at_eq (L : LB E cap k j hu he g s ps τ) {n R x φ} (hB : IsBat g n R x) (m : φ ∈ ps.phs) (e : φ.b = g.s.blk n) :
    ∃ u, ps.phs[u]? = some φ ∧ ps.at (g.s.blk n) φ.I = some (g.bat R n, φ, u) := by
  obtain ⟨u, hu⟩ := List.getElem?_of_mem m
  refine ⟨u, hu, ?_⟩
  unfold St2.at
  rw [(L.bat n R x hB).1, Option.bind_some]
  cases c : ps.phs.zipIdx.find? fun y => decide (y.1.b = g.s.blk n ∧ y.1.I = φ.I) with
  | none =>
    have := List.find?_eq_none.1 c (φ, u) (List.mem_zipIdx_iff_getElem?.2 hu)
    simp [e] at this
  | some y =>
    have p := List.find?_some c
    simp only [decide_eq_true_eq] at p
    have q := List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some c)
    have := L.one _ _ _ _ q hu (p.1.trans e.symm) p.2
    obtain ⟨φ', u'⟩ := y
    cases this
    cases Option.some.inj (q.symm.trans hu); rfl
/-- The phase of a late coin or a challenge that was given. -/
theorem LB.phase (L : LB E cap k j hu he g s ps τ) {n R x I} (hB : IsBat g n R x) (c : (s.pz (n, I)).isSome ∨ (s.gz (n, I)).isSome) :
    ∃ φ u, φ.I = I ∧ φ.b = g.s.blk n ∧ ps.phs[u]? = some φ ∧ ps.at (g.s.blk n) I = some (g.bat R n, φ, u) ∧ PhAt E k he g s τ φ n R x := by
  obtain ⟨_, _, _, φ, m, e, rfl⟩ := L.pz n I c
  obtain ⟨u, a, b⟩ := L.at_eq hB m e
  exact ⟨φ, u, rfl, e, a, b, L.phAt hB m e⟩

end E2E.PB.Rf

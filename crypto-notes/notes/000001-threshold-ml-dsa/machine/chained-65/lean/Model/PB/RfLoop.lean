import Model.PB.RfLink
namespace E2E.PB.Rf
open Lean.Grind MM Fields Classical Skel
attribute [local instance] Semiring.natCast Ring.intCast

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat} {h : VH} {g : G2} {s : SSt} {ps : FS} {τ : Tb}

theorem upd_self {α γ : Type} [DecidableEq α] (f : α → γ) (a : α) (b : γ) : E2E.upd f a b a = b := if_pos rfl
theorem upd_ne {α γ : Type} [DecidableEq α] (f : α → γ) {a x : α} (b : γ) (h : x ≠ a) : E2E.upd f a b x = f x := if_neg h
theorem bat_ok (hI : Inv E cap k j (h, g)) {n R x} (hB : IsBat g n R x) : R.Ok := by
  obtain ⟨_, _, ω, t, e⟩ := hB
  exact hI.1.ok R (by rw [← hI.1.pars]; exact List.mem_map.2 ⟨_, List.mem_of_getElem? e, rfl⟩)
theorem K_le {R : Par} (hR : R.Ok) (hk : R.kind = .batch) : R.K ≤ 32 := by
  have := (hR.K_ok hk).1
  omega
theorem valid_nodup (R : Par) (cs : List Common) : (R.valid cs).Nodup := List.nodup_range.filter _
theorem mem_valid {R : Par} {cs : List Common} {t : Nat} (m : t ∈ R.valid cs) : t < nKit R.K ∧ liveOf R cs t = true :=
  ⟨List.mem_range.1 (List.mem_filter.1 m).1, (List.mem_filter.1 m).2⟩
theorem valid_len (R : Par) (cs : List Common) : (R.valid cs).length ≤ nKit R.K :=
  Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
theorem mem_kits {R : Par} {cs : List Common} {I : List Nat} {t : Nat} (m : t ∈ R.kits cs I) : t ∈ R.valid cs :=
  List.mem_of_mem_drop (List.mem_of_mem_take m)
theorem nonces_len {I : List Nat} (h : Shape I) : 1 ≤ (nonces I).length ∧ (nonces I).length ≤ 3 := by
  have := h.2.1; have := h.2.2.1
  simp only [nonces, List.length_map, List.length_dropLast]; omega
theorem kits_len {R : Par} {cs : List Common} {I : List Nat} (h : Shape I) (hp : phNo I < R.nph cs) :
    (R.kits cs I).length = (nonces I).length := by
  have := nonces_len h
  unfold Par.nph at hp
  simp only [Par.kits, List.length_take, List.length_drop]; omega
theorem kits_nodup (R : Par) (cs : List Common) (I : List Nat) : (R.kits cs I).Nodup :=
  ((valid_nodup R cs).sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
theorem kits_apart {R : Par} {cs : List Common} {I I' : List Nat} (h : Shape I) (h' : Shape I') (d : ∀ c ∈ I, c ∉ I') :
    ∀ t ∈ R.kits cs I, t ∉ R.kits cs I' := fun t a b => by
  have last : ∀ J : List Nat, Shape J → J.getLastD 0 ∈ J := fun J c => by
    cases J with
    | nil => exact absurd c.2.1 (by decide)
    | cons y l => rw [List.getLastD_cons]; exact List.getLastD_mem_cons
  have ne : phNo I ≠ phNo I' := fun e => by
    have a1 := h.2.2.2.1; have a2 := h'.2.2.2.1
    have : I.getLastD 0 = I'.getLastD 0 := by unfold phNo at e; omega
    exact d _ (last I h) (this ▸ last I' h')
  have at' : ∀ J : List Nat, Shape J → t ∈ R.kits cs J → ∃ u, u < 3 ∧ (R.valid cs)[3 * phNo J + u]? = some t := fun J c m => by
    obtain ⟨u, hu⟩ := List.getElem?_of_mem m
    have := nonces_len c
    unfold Par.kits at hu
    rw [List.getElem?_take] at hu
    split at hu
    · exact ⟨u, by omega, by rwa [List.getElem?_drop] at hu⟩
    · cases hu
  obtain ⟨u, u4, e⟩ := at' I h a
  obtain ⟨u', u4', e'⟩ := at' I' h' b
  have := (List.getElem?_inj (List.getElem?_eq_some_iff.1 e).1 (valid_nodup R cs)).1 (e.trans e'.symm)
  omega
theorem nph_le (R : Par) (cs : List Common) : R.nph cs ≤ nPh := Nat.min_le_left _ _
theorem getD_mem {l : List Nat} {u : Nat} (h : u < l.length) : l.getD u 0 ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h
theorem rows_len (R : Par) (cs : List Common) (I : List Nat) (o : List (Sig.NP Int)) : (rowsOf R cs I o).length = o.length := by
  simp only [rowsOf, withKits, List.length_map, List.length_zipIdx]
theorem rows_get {R : Par} {cs : List Common} {I : List Nat} {o : List (Sig.NP Int)} {l : Nat} {y} (e : (rowsOf R cs I o)[l]? = some y) :
    l < o.length ∧ y.1 = (nonces I).getD (l / 2) 0 ∧ y.2.1 = 2 * (R.kits cs I).getD (l / 2) 0 + l % 2 := by
  have hl : l < o.length := rows_len R cs I o ▸ (List.getElem?_eq_some_iff.1 e).1
  simp only [rowsOf, withKits, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem hl, Option.map_some, Nat.zero_add,
    Option.some.injEq] at e
  subst e
  exact ⟨hl, rfl, rfl⟩
theorem flatP_len {γ : Type} (o : List (γ × γ)) : (flatP o).length = 2 * o.length := by
  induction o with
  | nil => rfl
  | cons x o ih => unfold flatP at ih ⊢; rw [List.flatMap_cons, List.length_append, ih]; simp only [List.length_cons, List.length_nil]; omega
theorem rows_ok {R : Par} (hR : R.Ok) (hk : R.kind = .batch) {cs : List Common} {I : List Nat} (sh : Shape I) (hp : phNo I < R.nph cs)
    (hn : ∀ a ∈ nonces I, a < R.K) {o : List (Sig.NP Int)} (ho : o.length = 2 * (nonces I).length) :
    ∀ y ∈ rowsOf R cs I o, y.1 < R.K ∧ y.1 < 100 ∧ y.2.1 < 200 ∧ liveOf R cs (y.2.1 / 2) = true := fun y m => by
  obtain ⟨l, e⟩ := List.getElem?_of_mem m
  obtain ⟨a1, a2, a3⟩ := rows_get e
  have b := mem_valid (mem_kits (getD_mem (l := R.kits cs I) (u := l / 2) (by rw [kits_len sh hp]; omega)))
  have := K_le hR hk
  have := hn _ (getD_mem (u := l / 2) (by omega))
  have c : nKit R.K ≤ 80 := nKit_le
  have b1 := b.1
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [a3, show (2 * (R.kits cs I).getD (l / 2) 0 + l % 2) / 2 = (R.kits cs I).getD (l / 2) 0 by omega]; exact b.2

section
variable (hI : Inv E cap k j (h, g)) (L0 : LinkB E cap k j (h, g) (s, ps) τ) {n : Nat} {R : Par} {x : Fix} (hB : IsBat g n R x)
include hI L0 hB
/-- The challenges of a legal v are those that the functionality recorded. -/
theorem picks {i st I L} (hw : WasLegal E cap h n i (.v st I L)) : st = (tab 2816 fun m => ((g.d n).sh m : FP)) ∧
    ∃ φ u o, φ.I = I ∧ φ.b = g.s.blk n ∧ ps.phs[u]? = some φ ∧ ps.at (g.s.blk n) I = some (g.bat R n, φ, u) ∧ PhAt E k h g s τ φ n R x ∧
      φ.o = some o ∧ φ.rows = rowsOf R x.cs I o ∧ o.length = 2 * (nonces I).length ∧
      L = φ.rows ∧ Shape I ∧ phNo I < R.nph x.cs ∧ ∀ a ∈ nonces I, a < R.K := by
  obtain ⟨hst, i', M, v', tr, μ, k', o, τ0, hk', hf, h0, htr, hμ, hs, hL⟩ := truth_v hI hB hw
  obtain ⟨sh, hp, hn, hdis, -⟩ := truth_psi hI hB (.inr ⟨v', hf⟩)
  obtain ⟨y0, ey, rfl, -⟩ := key_te hI L0 hk'
  have LL := LB.self L0
  have ext : Ext τ0 τ := fun b y c => LL.tbl b y (h0 b y c)
  obtain ⟨φ, u, rfl, b, c1, c2, c3⟩ := LL.phase hB (.inl (LL.psi n R x hB i' _ M v' hf))
  obtain ⟨i2, M2, v2, μ2, o2, y2, tr2, f2, ey2, t2, m2, s2, e2⟩ := c3.2.2.1
  cases Option.some.inj (ey.symm.trans ey2)
  cases Option.some.inj ((ext _ _ htr).symm.trans t2)
  have eM : M2 = M := by
    refine ((hdis i2 _ M2 v2 f2).resolve_right fun z => ?_).2
    cases e : φ.I with
    | nil => rw [e] at sh; exact absurd sh.2.1 (by decide)
    | cons y l => rw [e] at z; exact z y List.mem_cons_self List.mem_cons_self
  rw [eM] at m2
  cases Option.some.inj (m2.symm.trans (ext _ _ hμ))
  have eo := SeedT.unique s2 (SeedT.ext ext hs)
  rw [eo, mapM_some, Option.map_some] at e2
  have er : φ.rows = rowsOf R x.cs φ.I (flatP o) := by unfold HPh.rows rowsOf; rw [e2, c3.1]; rfl
  have lo : o.length = (nonces φ.I).length := by have := hs.1; rwa [wTrue, List.length_map, List.length_map] at this
  exact ⟨hst, φ, u, flatP o, rfl, b, c1, c2, c3, e2, er, by rw [flatP_len, lo], hL.trans er.symm, sh, hp, hn⟩
end

end E2E.PB.Rf

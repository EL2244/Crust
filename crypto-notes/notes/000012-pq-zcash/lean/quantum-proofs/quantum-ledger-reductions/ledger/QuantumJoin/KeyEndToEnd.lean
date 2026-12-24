import QuantumJoin.EndToEnd
import QuantumEngine.KeyFinders
import QuantumLedger.MeasuredViewCases
import FlatLedger.RealWidthFormats
/-! win_bound_form, end to end: the flat ledger at its real widths, for any width of cm, with the key clause, the engine theorem with Seek, four finders. -/
open Finset Classical
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option autoImplicit false
noncomputable section
namespace LedgerJoin.KeyRoute
open QuantumRewinding QueryEngine FlatLedger.Par FlatLedger.Par.Key LedgerJoin.Run FlatLedger.Gate.OneCallLayout
variable {W X Y Pt F Rs Pl Key : Type} {k : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Pt]
  [DecidableEq Pt] [Fintype F] [Field F] [CharP F 2] [DecidableEq F] [Fintype Rs] [DecidableEq Rs] [DecidableEq Y]
  [Nonempty Y] [LinearOrder X] [Nonempty Rs] [Fintype Key] {π : Key → ℝ} {𝒯 : Key → Two W X Y Pt (Vl F k Rs)} {pl : X → Pl}
  [CmWidth] {Z : Side} {S0 : KeyCall (par Z)} {Zs : Key → Side} {Sκ : ∀ κ, KeyCall (par (Zs κ))}

/-- The input of the call of the key clause: (ke, nu; 1; st). -/
def stIn (y ν : Bv 256) : List FlatLedger.Gate.F := str 1088 (blk (ex y) (ex ν) 1 22)
omit [CmWidth] in
theorem stIn_inj {y y' ν} (e : stIn y ν = stIn y' ν) : y = y' :=
  (ag_ex (by omega) _ _).mp ((FlatLedger.Gate.OneCallLayout.ag_cat (by omega) _ _ _ _).mp (str_inj.mp e)).1
theorem enc_len (c) (r : (fm Z).In c) : (enc Z.pid c).length ≤ 2 ^ 52 := by
  have l : ∀ m t, m.length < 2 ^ 51 → (long m t).length ≤ 2 ^ 52 := fun m t h => by
    simp only [long, tail, List.length_append, List.length_replicate, str_len]; omega
  have r := fm_in Z c r
  rcases kinds Z.pid Z.eL c with ⟨s, rfl⟩ | ⟨s, rfl⟩ | k
  exacts [l _ _ (ser_len Z.eL_lt _ r), l _ _ r, by rw [k.1, str_len]; omega]
/-- Labels, witnesses and keys of the engine read as those of the ledger; messages are strings; h = h_* is the ledger's H,
h_d its first d bits, tg its value on stIn. -/
structure Led {σ : Sig} (M : Data σ) (Z : Side) (S0 : KeyCall (par Z)) where
  lbl : M.Lab → M.Msg → Label S0
  wit : M.Lab → M.Msg → M.Wit → (par Z).Wit
  ky : M.Wit → Bv 256
  rows : ∀ z m w, (lbl z m).Sound (fm Z) → M.Rel z m w →
    FlatLedger.Par.Rel (lbl z m).x (lbl z m).q (wit z m w) ∧ (wit z m w).Rng (lbl z m).x.f ∧ KeyClause (lbl z m) (wit z m w) (ky w)
  str : M.Msg ↪ List FlatLedger.Gate.F
  put : List FlatLedger.Gate.F → M.Msg
  put_str : ∀ s, s.length ≤ 2 ^ 52 → str (put s) = s
  dg : Bv 512 ↪ M.Dg
  d : ℕ
  h : ∀ s, M.h s = dg (Z.H (str s))
  hd : ∀ s, M.hd s = dg (res 512 (ex (res d (ex (Z.H (str s))))))
  hw : M.hw = M.h
  tg : ∀ y ν, S0.tg y ν = Z.H (stIn y ν)
  brk : ∀ u b w, M.Brk u b w = (TapeTheorems.search M.hw (((wit u.2.2 u.2.1 w).calls (lbl u.2.2 u.2.1).x.f ++
    (lbl u.2.2 u.2.1).calls).map fun c => put (enc Z.pid c))).getD (u.2.1, u.2.1)
/-- Two keys of a form, and Col, are collisions of H. -/
theorem Led.twin {σ : Sig} {M : Data σ} (L : Led M Z S0) {t ν y y'} (h : t = S0.tg y ν) (h' : t = S0.tg y' ν) (ne : y ≠ y') :
    stIn y ν ≠ stIn y' ν ∧ Z.H (stIn y ν) = Z.H (stIn y' ν) :=
  ⟨fun e => ne (stIn_inj e), by rw [← L.tg, ← L.tg, ← h, ← h']⟩
theorem col_H {B : Type} {g : Bv 512 → B} {C} (h : Col (fm Z) g C) :
    ∃ s ∈ C.map (enc Z.pid), ∃ s' ∈ C.map (enc Z.pid), s ≠ s' ∧ g (Z.H s) = g (Z.H s') :=
  let ⟨a, ha, b, hb, ra, rb, ne, e⟩ := h
  ⟨_, List.mem_map_of_mem ha, _, List.mem_map_of_mem hb, fun z => ne (fm_inj Z a b ra rb z), e⟩
def Led.keys {σ : Sig} {M : Data σ} (L : Led M Z S0) : KeyD M (Bv 256) :=
  ⟨fun u => (L.lbl u.2.2 u.2.1).Sound (fm Z), fun u y => (L.lbl u.2.2 u.2.1).tg = S0.tg y (L.lbl u.2.2 u.2.1).q.ν,
    fun u y => ValidKey (L.lbl u.2.2 u.2.1) y, fun _ _ h => h.choose_spec.1.1, L.ky⟩
theorem Led.WK {σ : Sig} {I : Inst σ} (L : Led I.M Z S0) : I.WK L.keys := fun u _ s b w _ r nv => by
  obtain ⟨r1, r2, r3⟩ := L.rows _ _ _ s r
  obtain ⟨a, ha, c, hc, ra, rc, ne, e⟩ := W_col s r1 r2 r3 nv
  have a' := L.put_str _ (enc_len a ra)
  have c' := L.put_str _ (enc_len c rc)
  obtain ⟨x, hx, c⟩ := TapeTheorems.search_spec I.M.hw (List.map (fun c => L.put (enc Z.pid c)) _) fun n => ne (fm_inj Z a c ra rc (by
    rw [← a', ← c', n _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hc) (by
      rw [L.hw, L.h, L.h, a', c']; exact congrArg L.dg e)]))
  rw [L.brk, hx]; exact c
variable (π) in
/-- The hypotheses of Theorem D with Seek as the decider, less witness_key_valid. -/
structure Engine (ν : NumK) (U : ∀ κ, Use (𝒯 κ) pl ν.Γ ν.β) (L : ∀ κ, Led (U κ).M (Zs κ) (Sκ κ)) : Prop where
  ok : ∀ κ, (U κ).Ok ν.e ν.cb 0 ν.cm ν.Φ ν.r ν.n ν.t ν.lb
  no : ∀ κ, ¬ (U κ).o
  n0 : 0 < ν.n
  ζ1 : ν.Φ.ζ < 1
  hj : tq (Bv 256) ν.j ^ 2 ≤ 1
  hm : 0 < ν.m
  hm' : (Fintype.card (Bv 256) : ℝ) ≤ 2 * ν.m' ^ 2
  a1 : ν.a ≤ 1 / 4
  entry : AdvIn π (fun κ => (U κ).inst) ν.cm ν.r ν.n ν.Cd ν.Ch
  run : AdvK π (fun κ => (U κ).inst) (fun κ => (L κ).keys) ν.Φ ν.n ν.lb ν.j ν.m ν.m' ν.Cf ν.Xc
/-- The ledger inside the run: at most N forms and N' slots. win is any event of the real run that is Sup, Dbl or Dev on Π. -/
structure Run {Γ : ℕ} {β : Bg} (S : ∀ κ, Seal (𝒯 κ) pl Γ β) (Sκ : ∀ κ, KeyCall (par (Zs κ))) (N N' : ℕ) where
  view : ∀ κ, B2 W X Y Pt (Vl F k Rs) → KV (Sκ κ)
  win : Key → W → (Pt → Vl F k Rs) → Prop
  three : ∀ κ b, (S κ).Pi b → win κ b.1.1 b.2 → (view κ b).Three
  clean : ∀ κ b, (S κ).Pi b → (view κ b).V.Clean ∧ (view κ b).V.Rng (fm _)
  opens : ∀ κ b, (S κ).Pi b → (view κ b).Opens
  size : ∀ κ b, (S κ).Pi b → (view κ b).V.items.length ≤ N ∧ (view κ b).slots.length ≤ N'
variable (π 𝒯) in
/-- An amplified finder: m turns, guess weight 1/y, success at most x. -/
structure Finder {An : Type} [Fintype An] (v : Key → B2 W X Y Pt (Vl F k Rs) → Reg An ℂ)
    (fl : Key → B2 W X Y Pt (Vl F k Rs) × An → Prop) (y : ℝ) (m : ℕ) (x : ℝ) : Prop where
  m0 : 0 < m
  a1 : (4 * m ^ 2 - 1) / (3 * y) ≤ 1 / 4
  bound : ∑ κ, π κ * (lev (dep (𝒯 κ).comp.φ (v κ)) (fl κ) m).pr (fl κ) 1 ≤ x
def Lv (y : ℝ) (m : ℕ) (x : ℝ) : ℝ := x / ((4 * m ^ 2 - 1) / (3 * y) * (1 - 1.1 * ((4 * m ^ 2 - 1) / (3 * y))))
abbrev Pair (N : ℕ) := {p : Fin N × Fin N // p.1 < p.2}
omit [CmWidth] in
theorem pair_card (N : ℕ) : 2 * Fintype.card (Pair N) ≤ N ^ 2 := by
  have := Fintype.card_le_of_injective (fun x : Bool × Pair N => if x.1 then x.2.1 else x.2.1.swap) (by
    rintro ⟨_ | _, ⟨a, b⟩, h⟩ ⟨_ | _, ⟨c, d⟩, h'⟩ e <;> simp at e h h' ⊢ <;> omega)
  simpa [sq] using this
omit [CmWidth] in
theorem col_mono {Wd B : Type} {P : FlatLedger.Par Wd} {G : Fm P} {g : Wd → B} {C D : List P.Cl} (h : C ⊆ D) : Col G g C → Col G g D :=
  fun ⟨a, ha, b, hb, r⟩ => ⟨a, h ha, b, h hb, r⟩
variable {Γ N N' : ℕ} [NeZero N] [NeZero N'] {β : Bg} {ϵ : ℝ} {S : ∀ κ, Seal (𝒯 κ) pl Γ β} (R : Run S Sκ N N') (k0 : (Bv 256)) (j m' : ℕ)
namespace Run
variable (π)
/-- Two keys of one form: a collision on tg. -/
def Twin := Finder π 𝒯 (fun κ b => twoKeys (Ky := Bv 256) ((R.view κ b).key k0) m' (fun g : Fin N => (R.view κ b).V.items[g.1]?) k0)
  (fun κ x => (R.view κ x.1).key k0 (R.view κ x.1).V.items[x.2.1.1]? x.2.2.1.2 ∧
    (R.view κ x.1).key k0 (R.view κ x.1).V.items[x.2.1.1]? x.2.2.2.2 ∧ x.2.2.2.2 ≠ x.2.2.1.2) (16 * N)
/-- Guess an input or output, open its form and the first maker's; a collision on ω bytes. -/
def X2 := Finder π 𝒯 (fun κ b => open2 (Ky := Bv 256) ((R.view κ b).key k0) j (fun g : Fin N' × Bool => (R.view κ b).slot (g.1, g.2))
    fun g => (R.view κ b).maker (g.1, g.2))
  (fun κ x => Col (fm (Zs κ)) (par (Zs κ)).cut ((R.view κ x.1).V.wide ++ (R.view κ x.1).calls ((R.view κ x.1).slot (x.2.1.1, x.2.1.2)) x.2.2.1.1 ++
    (R.view κ x.1).calls ((R.view κ x.1).maker (x.2.1.1, x.2.1.2) x.2.2.1.1) x.2.2.2.1)) (2 * N')
/-- Guess two forms g < g' and open them; an uncut collision. -/
def X1 [Nonempty (Pair N)] := Finder π 𝒯 (fun κ b => open2 (Ky := Bv 256) ((R.view κ b).key k0) j
    (fun g : Pair N => (R.view κ b).V.items[g.1.1.1]?) fun g _ => (R.view κ b).V.items[g.1.2.1]?)
  (fun κ x => Col (fm (Zs κ)) id ((R.view κ x.1).V.wide ++ (R.view κ x.1).calls (R.view κ x.1).V.items[x.2.1.1.1.1]? x.2.2.1.1 ++
    (R.view κ x.1).calls (R.view κ x.1).V.items[x.2.1.1.2.1]? x.2.2.2.1)) (N ^ 2 / 2)
/-- Another finder for a collision between two transactions. Split the transactions into `a` runs of `c` each, open one run,
and search all transactions for the other half of the collision. -/
def hitR (κ : Key) (b : B2 W X Y Pt (Vl F k Rs)) {a c : ℕ} (g : Fin a) (ks : Fin c → (Bv 256)) (t : Fin N) (y : (Bv 256)) : Prop :=
  Col (fm (Zs κ)) id ((R.view κ b).V.wide ++ (List.finRange c).flatMap (fun i => (R.view κ b).calls (R.view κ b).V.items[g.1 * c + i.1]? (ks i)) ++
    (R.view κ b).calls (R.view κ b).V.items[t.1]? y)
def X1' (a c : ℕ) [NeZero a] := Finder π 𝒯 (fun κ b => openRun (Ky := Bv 256) ((R.view κ b).key k0) j m'
    (fun (g : Fin a) (i : Fin c) => (R.view κ b).V.items[g.1 * c + i.1]?) (fun t : Fin N => (R.view κ b).V.items[t.1]?) (R.hitR κ b))
  (fun κ x => R.hitR κ x.1 x.2.1 (fun i => (x.2.2.1 i).1) x.2.2.2.2.1 x.2.2.2.2.2.1) (4 * a)
/-- The chance of the case of two forms. -/
def pX1 : ℝ := Run.pr π 𝒯 fun κ b => ∃ ky, (R.view κ b).Only k0 ky ∧ (R.view κ b).CaseX1 (fm _) ky N
/-- On Π every form is selected with the chain's own label. -/
def All {M : Key → Data (sig2 W X Y Pt F Rs k)} (L : ∀ κ, Led (M κ) (Zs κ) (Sκ κ)) : Prop :=
  ∀ κ b, (S κ).Pi b → ∀ u ∈ (R.view κ b).V.items, ∃ v, (M κ).occ v b ∧ (L κ).lbl v.2.2 v.2.1 = (R.view κ b).label u
variable {π R k0 j m'} (π0 : ∀ κ, 0 ≤ π κ) {m : ℕ} {x : ℝ}
include π0
theorem twin_le (hm : (Fintype.card (Bv 256) : ℝ) ≤ 2 * m' ^ 2) (f : R.Twin π k0 m' m x) :
    Run.pr π 𝒯 (fun κ b => (S κ).Pi b ∧ (R.view κ b).Two k0) ≤ Lv (16 * N) m x := by
  have n0 : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  refine lv π0 _ (fun κ => (𝒯 κ).comp.φ_norm) _ (fun κ b => ?_) _ _ (by positivity) f.m0 rfl f.a1 (fun κ b h => ?_) f.bound
  · exact (twoKeys_spec hm _ _).1
  obtain ⟨p, i, y, y', c⟩ := h
  have hi : i < N := by
    by_contra hi
    rw [List.getElem?_eq_none ((R.size κ b p).1.trans (not_lt.1 hi))] at c
    exact c.2.2 (Eq.trans c.1 (Eq.symm c.2.1))
  have := (twoKeys_spec hm (fun g : Fin N => (R.view κ b).V.items[g.1]?) k0).2 ⟨⟨i, hi⟩, y, y', c⟩
  rwa [Fintype.card_fin] at this
theorem x2_le (hj : tq (Bv 256) j ^ 2 ≤ 1) (f : R.X2 π k0 j m x) :
    Run.pr π 𝒯 (fun κ b => (S κ).Pi b ∧ ∃ ky, (R.view κ b).Only k0 ky ∧ (R.view κ b).CaseX2 (fm _) ky) ≤ Lv (2 * N') m x := by
  have n1 : (0 : ℝ) < N' := Nat.cast_pos.2 (NeZero.pos N')
  refine lv π0 _ (fun κ => (𝒯 κ).comp.φ_norm) _ (fun κ b => ?_) _ _ (by positivity) f.m0 rfl f.a1 (fun κ b h => ?_) f.bound
  · exact (open2_spec hj _ _ fun _ _ _ => True).1
  obtain ⟨p, ky, o, g, hg, c⟩ := h
  have := (open2_spec hj (fun g : Fin N' × Bool => (R.view κ b).slot (g.1, g.2)) (fun g => (R.view κ b).maker (g.1, g.2))
    fun g y y' => Col (fm (Zs κ)) (par (Zs κ)).cut ((R.view κ b).V.wide ++ (R.view κ b).calls ((R.view κ b).slot (g.1, g.2)) y ++
      (R.view κ b).calls ((R.view κ b).maker (g.1, g.2) y) y')).2
    ⟨(⟨g.1, hg.trans_le (R.size κ b p).2⟩, g.2), _, _, o _ fun u hu => ?_, o _ fun u hu => ?_, c⟩
  · rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, mul_comm, Nat.cast_ofNat] at this
  · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hu
    obtain ⟨y, hy, hz⟩ := List.mem_flatMap.1 (List.mem_of_getElem? hz)
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hz
    exact hy
  · obtain ⟨_, -, hu⟩ := Option.bind_eq_some_iff.1 hu
    obtain ⟨_, -, hu⟩ := Option.bind_eq_some_iff.1 hu
    exact List.mem_of_find?_eq_some hu
theorem x1_le [ne : Nonempty (Pair N)] (hj : tq (Bv 256) j ^ 2 ≤ 1) (f : R.X1 π k0 j m x) : R.pX1 π k0 ≤ Lv (N ^ 2 / 2) m x := by
  have n0 : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  refine lv π0 _ (fun κ => (𝒯 κ).comp.φ_norm) _ (fun κ b => ?_) _ _ (by positivity) f.m0 rfl f.a1 (fun κ b h => ?_) f.bound
  · exact (open2_spec hj _ _ fun _ _ _ => True).1
  obtain ⟨ky, o, i, hi, i', hi', c⟩ := h
  obtain ⟨g, gi, gi'⟩ : ∃ g : Pair N, (i = g.1.1 ∨ i = g.1.2) ∧ (i' = g.1.1 ∨ i' = g.1.2) := by
    obtain ⟨⟨u, v⟩, uv⟩ := ne
    have := v.2
    have : u.1 < v.1 := uv
    rcases lt_trichotomy i i' with h | rfl | h
    · exact ⟨⟨(⟨i, hi⟩, ⟨i', hi'⟩), h⟩, .inl rfl, .inr rfl⟩
    · rcases Nat.eq_zero_or_pos i with rfl | h
      · exact ⟨⟨(⟨0, hi⟩, ⟨1, by omega⟩), Nat.one_pos⟩, .inl rfl, .inl rfl⟩
      · exact ⟨⟨(⟨0, by omega⟩, ⟨i, hi⟩), h⟩, .inr rfl, .inr rfl⟩
    · exact ⟨⟨(⟨i', hi'⟩, ⟨i, hi⟩), h⟩, .inr rfl, .inl rfl⟩
  refine le_trans (inv_anti₀ (Nat.cast_pos.2 Fintype.card_pos) ?_) ((open2_spec hj (fun g : Pair N => (R.view κ b).V.items[g.1.1.1]?)
    (fun g _ => (R.view κ b).V.items[g.1.2.1]?) fun g y y' => Col (fm (Zs κ)) id ((R.view κ b).V.wide ++
      (R.view κ b).calls (R.view κ b).V.items[g.1.1.1]? y ++ (R.view κ b).calls (R.view κ b).V.items[g.1.2.1]? y')).2
    ⟨g, _, _, o _ fun _ h => List.mem_of_getElem? h, o _ fun _ h => List.mem_of_getElem? h, col_mono (fun z hz => ?_) c⟩)
  · have := (Nat.cast_le (α := ℝ)).2 (pair_card N); push_cast at this; linarith
  · simp only [List.mem_append] at hz ⊢
    rcases gi with rfl | rfl <;> rcases gi' with rfl | rfl <;> tauto
theorem x1_le' {a c : ℕ} [NeZero a] (ac : N ≤ a * c) (hj : tq (Bv 256) j ^ 2 ≤ 1) (hm : (N : ℝ) ≤ 2 * m' ^ 2)
    (f : R.X1' π k0 j m' a c m x) : R.pX1 π k0 ≤ Lv (4 * a) m x := by
  have a0 : (0 : ℝ) < a := Nat.cast_pos.2 (NeZero.pos a)
  have hm' : (Fintype.card (Fin N) : ℝ) ≤ 2 * m' ^ 2 := by rwa [Fintype.card_fin]
  refine lv π0 _ (fun κ => (𝒯 κ).comp.φ_norm) _ (fun κ b => ?_) _ _ (by positivity) f.m0 rfl f.a1 (fun κ b h => ?_) f.bound
  · exact (openRun_spec hj hm' _ _ _).1
  obtain ⟨ky, o, i, hi, i', hi', z⟩ := h
  have c0 : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have := (openRun_spec hj hm' (fun (g : Fin a) (i : Fin c) => (R.view κ b).V.items[g.1 * c + i.1]?)
    (fun t : Fin N => (R.view κ b).V.items[t.1]?) (R.hitR κ b)).2 ⟨⟨i / c, (Nat.div_lt_iff_lt_mul c0).2 (hi.trans_le ac)⟩, _,
      ⟨i', hi'⟩, _, fun _ => o _ fun _ h => List.mem_of_getElem? h, o _ fun _ h => List.mem_of_getElem? h, col_mono (fun y hy => ?_) z⟩
  · rwa [Fintype.card_fin] at this
  · simp only [List.mem_append, List.mem_flatMap] at hy ⊢
    refine hy.imp_left (Or.imp_right fun h => ⟨⟨i % c, Nat.mod_lt _ c0⟩, List.mem_finRange _, ?_⟩)
    rwa [Nat.div_add_mod']
/-- The first bound of Theorem A2 for any bound p on the chance that a sound label with no valid key occurs. -/
theorem win_bound [Nonempty (Pair N)] (π1 : ∑ κ, π κ = 1) (hS : ∀ κ, (S κ).Ok ϵ) {M : Key → Data (sig2 W X Y Pt F Rs k)}
    {L : ∀ κ, Led (M κ) (Zs κ) (Sκ κ)} (a : R.All L) {p : ℝ}
    (hp : Run.pr π 𝒯 (fun κ b => ∃ u, ((L κ).keys.sound u ∧ ∀ y, ¬ (L κ).keys.valid u y) ∧ (M κ).occ u b) ≤ p)
    {m5 : ℕ} (hj : tq (Bv 256) j ^ 2 ≤ 1) (hm : (Fintype.card (Bv 256) : ℝ) ≤ 2 * m' ^ 2) {m1 m2 m3 m4 x1 x2 x3 x4}
    (f1 : R.Twin π k0 m' m1 x1) (f2 : R.X2 π k0 j m2 x2) (f3 : R.X1 π k0 j m3 x3) {a' c : ℕ} [NeZero a'] (ac : N ≤ a' * c)
    (h5 : (N : ℝ) ≤ 2 * m5 ^ 2) (f4 : R.X1' π k0 j m5 a' c m4 x4) : ∑ κ, π κ * (𝒯 κ).Pr (fun w g => (S κ).acc w g ∧ R.win κ w g) ≤
      Run.pr π 𝒯 (fun κ b => Col (fm (Zs κ)) (par (Zs κ)).bits (R.view κ b).V.short) + kap β Γ (Fintype.card Y) ϵ +
      (p + Lv (16 * N) m1 x1 + Lv (2 * N') m2 x2 + min (Lv (N ^ 2 / 2) m3 x3) (Lv (4 * a') m4 x4)) := by
  refine (top0 π0 π1 S hS (univ : Finset (Fin 4)) ![fun κ b => ∃ u, ((L κ).keys.sound u ∧ ∀ y, ¬ (L κ).keys.valid u y) ∧
      (M κ).occ u b, fun κ b => (S κ).Pi b ∧ (R.view κ b).Two k0,
      fun κ b => (S κ).Pi b ∧ ∃ ky, (R.view κ b).Only k0 ky ∧ (R.view κ b).CaseX2 (fm _) ky,
      fun κ b => ∃ ky, (R.view κ b).Only k0 ky ∧ (R.view κ b).CaseX1 (fm _) ky N]
    ![p, Lv (16 * N) m1 x1, Lv (2 * N') m2 x2, min (Lv (N ^ 2 / 2) m3 x3) (Lv (4 * a') m4 x4)] (fun i _ => ?_) _ (fun _ _ _ h => h.1) _
    le_rfl fun κ b h p n => ?_).trans_eq (by rw [Fin.sum_univ_four]; rfl)
  · fin_cases i
    exacts [hp, twin_le π0 hm f1, x2_le π0 hj f2, le_min (x1_le π0 hj f3) (x1_le' π0 ac hj h5 f4)]
  · obtain ⟨cl, rg⟩ := R.clean κ b p
    rcases KV.cases k0 cl rg (R.opens κ b p) (NeZero.pos N) (R.size κ b p).1 (R.three κ b p h.2) with c | ⟨u, hu, c⟩ | c | ⟨ky, o, c | c⟩
    · exact absurd c n
    · obtain ⟨v, oc, e⟩ := a κ b p u hu
      exact ⟨0, mem_univ _, v, ⟨(congrArg (·.Sound (fm _)) e).mpr (KV.sound cl rg hu), fun y z => c y (e ▸ z)⟩, oc⟩
    exacts [⟨1, mem_univ _, p, c⟩, ⟨2, mem_univ _, p, ky, o, c⟩, ⟨3, mem_univ _, ky, o, c⟩]
theorem win_bound_form [Nonempty (Pair N)] (π1 : ∑ κ, π κ = 1) (hS : ∀ κ, (S κ).Ok ϵ) {ν : NumK} {U : ∀ κ, Use (𝒯 κ) pl ν.Γ ν.β} {L : ∀ κ, Led (U κ).M (Zs κ) (Sκ κ)}
    (E : Engine π ν U L) (al : R.All L) {m1 m2 m3 m4 x1 x2 x3 x4} (f1 : R.Twin π k0 ν.m' m1 x1) (f2 : R.X2 π k0 ν.j m2 x2)
    (f3 : R.X1 π k0 ν.j m3 x3) {a c : ℕ} [NeZero a] (ac : N ≤ a * c) (hm : (N : ℝ) ≤ 2 * m' ^ 2)
    (f4 : R.X1' π k0 ν.j m' a c m4 x4) : ∑ κ, π κ * (𝒯 κ).Pr (fun w g => (S κ).acc w g ∧ R.win κ w g) ≤
      Run.pr π 𝒯 (fun κ b => Col (fm (Zs κ)) (par (Zs κ)).bits (R.view κ b).V.short) + kap β Γ (Fintype.card Y) ϵ + (ν.bound (Fintype.card Y) +
      Lv (16 * N) m1 x1 + Lv (2 * N') m2 x2 + min (Lv (N ^ 2 / 2) m3 x3) (Lv (4 * a) m4 x4)) :=
  win_bound π0 π1 hS al (FullK.bound π0 π1 ⟨E.ok, E.no, fun κ => Led.WK (I := (U κ).inst) (L κ), E.n0,
    E.ζ1, E.hj, E.hm, E.hm', E.a1, E.entry, E.run⟩) E.hj E.hm' f1 f2 f3 ac hm f4
end Run
end LedgerJoin.KeyRoute

import Nunatak.Engine.Keygen.Proof.Sound.Chain
import Nunatak.Engine.Keygen.Proof.Sound.Ev
/-! # The bad event of soundness, and its potential

A run's name `sid` names a proof of the corrupt party through the input of SHA3-512 that gave it: the roles and the
broadcasts, whose fresh strings of the two honest parties name the run, and the run's coins give the honest parties' keys with
the corrupt party. The record of the honest pair may be drawn after the calls of `Chain` that read it; until then it is read
from a table drawn in advance (`Recs`). The potential `Φ` is the chance, over the tables drawn in advance, of a collision or
of a call that left a doomed state. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Sound
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal
variable {G : FieldQ} {κ : Kem} {Yb : Type}

/-! ## The proof that a run's name names -/

/-- The role of the first verifier of each proof. -/
def firstRole : Fin 3 → Role | 0 => 1 | _ => 0
/-- The role of the second verifier of each proof. -/
def secondRole : Fin 3 → Role | 2 => 1 | _ => 2
/-- The first verifier's factors, from its records. -/
def uV : Fin 3 → (Piece → KRec G) → ℕ → Fq
  | 0, val => u₀ (val 0).digit
  | 1, val => uOf (val 0).dealt
  | 2, val => uOf (dealtTwo (val 0).digit (val 1).digit (val 0).dealt)
/-- The first verifier's constants, from its records. -/
def lV : Fin 3 → (Piece → KRec G) → ℕ → Fq
  | 0, val => negDealt (val 0).dealt
  | 1, val => negPiece (val 0).piece
  | 2, val => negPiece (val 1).piece
/-- The second verifier's factors, from its records. -/
def vV : Fin 3 → (Piece → KRec G) → ℕ → Fq
  | 0, val => v₀ (val 1).digit
  | _, val => vOf (val 2).digit
/-- Proof `p` with the records `val₁` of its first verifier and `val₂` of its second. -/
def mkInst (p : Fin 3) (val₁ val₂ : Piece → KRec G) : Inst G :=
  ⟨p, uV p val₁, vV p val₂, lV p val₁, seq ((val₁ (PState.firstPair p)).proof p), (val₂ (PState.secondPair p)).proof p 0⟩
theorem mkInst_congr (p : Fin 3) {val₁ val₂ val₁' val₂' : Piece → KRec G}
    (h₁ : ∀ K, lacking K ≠ firstRole p → val₁ K = val₁' K) 
    (h₂ : val₂ (PState.secondPair p) = val₂' (PState.secondPair p)) :
    mkInst p val₁ val₂ = mkInst p val₁' val₂' := by
  fin_cases p
  · simp only [mkInst, uV, vV, lV, PState.firstPair, PState.secondPair, Fin.zero_eta, h₁ 0 (by decide),
      show val₂ 1 = val₂' 1 from h₂]
  · simp only [mkInst, uV, vV, lV, PState.firstPair, PState.secondPair, Fin.mk_one, h₁ 0 (by decide),
      show val₂ 2 = val₂' 2 from h₂]
  · simp only [mkInst, uV, vV, lV, PState.firstPair, PState.secondPair, Fin.reduceFinMk, h₁ 0 (by decide), h₁ 1 (by decide),
      show val₂ 2 = val₂' 2 from h₂]
theorem firstRole_ne : ∀ p, firstRole p ≠ p := by decide
theorem secondRole_ne : ∀ p, secondRole p ≠ p := by decide
theorem second_ne_first : ∀ p, secondRole p ≠ firstRole p := by decide
theorem lacking_second : ∀ p, lacking (PState.secondPair p) = firstRole p := by decide
theorem add_one_ne : ∀ c : Party, c + 1 ≠ c := by decide
theorem add_two_ne : ∀ c : Party, c + 2 ≠ c := by decide

/-- What the bad event reads of a run: its roles and coins, the fresh strings of the two honest parties, and the tables of
the honest pair's records. -/
structure View (G : FieldQ) (κ : Kem) (Yb : Type) where
  roles : Roles
  coins : Party → Party → κ.Coins
  fresh : Str32 × Str32
  vals : Str64 → Name → Option (Yb × KRec G)
/-- Records drawn in advance, for each pair of fresh strings and each run's name. -/
abbrev Recs (G : FieldQ) := (Str32 × Str32) × Str64 → KRec G

variable (F : Str32 → Name → Yb × KRec G) (c : Party)
/-- The secret that honest party `i` shares with the corrupt party, on the broadcasts `b₀` and `b₁`. -/
def ssOf (coins : Party → Party → κ.Coins) (i : Party) (b₀ : Party → Hello κ) (b₁ : Party → Cts κ) : Option Str32 :=
  if i < c then ((b₁ c)[(i : ℕ)]?).map (κ.decaps (κ.keygen (coins i c)).2)
  else (PState.ekFor (b₀ c) i c).map fun ek => (κ.encaps ek (coins i c)).2
/-- The pair key of honest party `i` with the corrupt party. -/
def keyOf (coins : Party → Party → κ.Coins) (i : Party) (b₀ : Party → Hello κ) (b₁ : Party → Cts κ) (s : Str64) : Str32 :=
  (F ((ssOf c coins i b₀ b₁).getD 0) (.inr s)).2.pair
/-- The record of the pair key `K_p` at `s`: the honest pair's from its table, or `d` if not drawn, and else `F`'s. -/
def valAt (vals : Str64 → Name → Option (Yb × KRec G)) (d : KRec G) (keys : Party → Str32) (s : Str64) (p : Party) : KRec G :=
  if p = c then ((vals s (.inr s)).map (·.2)).getD d else (F (keys p) (.inr s)).2
/-- The corrupt party's proof in a run, on the broadcasts `b₀` and `b₁` that gave the name `s`. -/
def View.inst (v : View G κ Yb) (d : KRec G) (b₀ : Party → Hello κ) (b₁ : Party → Cts κ) (s : Str64) : Inst G :=
  let val (i : Party) (K : Piece) := valAt F c v.vals d (fun _ => keyOf F c v.coins i b₀ b₁ s) s (v.roles (lacking K))
  let p := v.roles.symm c
  mkInst p (val (v.roles (firstRole p))) (val (v.roles (secondRole p)))
/-- The name `s` names the proof `I`. -/
def Own (vs : List (View G κ Yb)) (T : Table G κ) (ρ : Recs G) (s : Str64) (I : Inst G) : Prop :=
  ∃ (k : ℕ) (v : View G κ Yb) (b₀ : Party → Hello κ) (b₁ : Party → Cts κ), vs[k]? = some v ∧ T (.sha v.roles b₀ b₁) = some s ∧
    ((b₀ (c + 1)).1, (b₀ (c + 2)).1) = v.fresh ∧ I = v.inst F c (ρ (v.fresh, s)) b₀ b₁ s
/-- Two inputs of SHA3-512 have one value. -/
def ShaColl (T : Table G κ) : Prop :=
  ∃ rb b₀ b₁ rb' b₀' b₁' s, Call.sha (G := G) rb b₀ b₁ ≠ .sha rb' b₀' b₁' ∧ T (.sha rb b₀ b₁) = some s ∧
    T (.sha rb' b₀' b₁') = some s
/-- Two runs have the same fresh strings. -/
def FreshColl (vs : List (View G κ Yb)) : Prop :=
  ∃ (j k : ℕ) (a b : View G κ Yb), j ≠ k ∧ vs[j]? = some a ∧ vs[k]? = some b ∧ a.fresh = b.fresh
/-- A collision. -/
def Coll (vs : List (View G κ Yb)) (T : Table G κ) : Prop := DgColl T ∨ ShaColl T ∨ FreshColl vs
/-- The chance of a collision or of a call that left a doomed state, over the tables drawn in advance. -/
def Φ (vs : List (View G κ Yb)) (T : Table G κ) : ℝ≥0∞ :=
  mean (unif (Recs G)) fun ρ => mean (unif (Starts G)) fun ω => ind (Coll vs T ∨ Esc T ω (Own F c vs T ρ))

variable {F c} {vs : List (View G κ Yb)} {T : Table G κ}
theorem Φ_le_one : Φ F c vs T ≤ 1 := mean_le_one _ fun _ => mean_ind_le_one _ _
theorem Φ_of_bad (h : ∀ ρ ω, Coll vs T ∨ Esc T ω (Own F c vs T ρ)) : Φ F c vs T = 1 := by
  simp only [Φ, fun ρ ω => ind_pos (h ρ ω), mean_const]
theorem Φ_mono {vs' : List (View G κ Yb)} {T' : Table G κ}
    (h : ∀ ρ ω, Coll vs' T' ∨ Esc T' ω (Own F c vs' T' ρ) → Coll vs T ∨ Esc T ω (Own F c vs T ρ)) :
    Φ F c vs' T' ≤ Φ F c vs T := mean_mono _ fun ρ _ => mean_ind_mono _ fun ω _ => h ρ ω
theorem Φ_nil : Φ F c ([] : List (View G κ Yb)) (fun _ => none : Table G κ) = 0 := by
  refine nonpos_iff_eq_zero.1 (mean_le _ fun ρ _ => mean_le _ fun ω _ => (ind_neg ?_).le)
  simp [Coll, DgColl, Dg, ShaColl, FreshColl, Esc]
theorem own_unique (h : ¬ Coll vs T) (ρ : Recs G) (s : Str64) (I I' : Inst G) (h₁ : Own F c vs T ρ s I)
    (h₂ : Own F c vs T ρ s I') : I = I' := by
  obtain ⟨k, v, b₀, b₁, e1, e2, e3, rfl⟩ := h₁
  obtain ⟨k', v', b₀', b₁', e1', e2', e3', rfl⟩ := h₂
  have hx : Call.sha (G := G) v.roles b₀ b₁ = .sha v'.roles b₀' b₁' := by
    by_contra ne; exact h (.inr (.inl ⟨_, _, _, _, _, _, s, ne, e2, e2'⟩))
  obtain ⟨-, rfl, rfl⟩ := Call.sha.inj hx
  have hk : k = k' := by
    by_contra ne; exact h (.inr (.inr ⟨k, k', v, v', ne, e1, e1', e3.symm.trans e3'⟩))
  subst hk
  rw [e1] at e1'; cases e1'; rfl
theorem Esc.own {ω : Starts G} {O O' : Str64 → Inst G → Prop} (h : Esc T ω O)
    (i : ∀ s l a I, T (.chain s l) = some a → O s I → O' s I) : Esc T ω O' :=
  let ⟨s, I, l, a, ho, ha, h⟩ := h; ⟨s, I, l, a, i s l a I ha ho, ha, h⟩

theorem card_bits (n : ℕ) : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by simp
theorem card_Str64 : (Fintype.card Str64 : ℝ≥0∞) = 2 ^ 512 := by rw [card_bits, Nat.cast_pow, Nat.cast_ofNat]
theorem card_Str32_sq : (Fintype.card (Str32 × Str32) : ℝ≥0∞) = 2 ^ 512 := by
  have h (n : ℕ) : (Fintype.card ((Fin n → ZMod 2) × (Fin n → ZMod 2)) : ℝ≥0∞) = 2 ^ (n + n) := by
    rw [Fintype.card_prod, card_bits, ← pow_add, Nat.cast_pow, Nat.cast_ofNat]
  exact h 256
/-- Off a set of at most `k` values of 64 bytes the potential does not rise. -/
theorem mean_off {Y : Type} [Fintype Y] [Nonempty Y] (hY : (Fintype.card Y : ℝ≥0∞) = 2 ^ 512) (f : Y → ℝ≥0∞) (b : ℝ≥0∞)
    (h1 : ∀ y, f y ≤ 1) (S : Set Y) (k : ℕ) (hS : S.encard ≤ k) (h : ∀ y ∉ S, f y ≤ b) :
    mean (unif Y) f ≤ b + k / 2 ^ 512 := by
  refine (mean_le_add_bad _ (g' := fun _ => b) (B := (· ∈ S)) h1 fun y _ hy => h y hy).trans ?_
  rw [mean_const, ← hY]
  exact add_le_add_right (mean_unif_set S k hS) _

/-! ## The steps -/

theorem shaColl_update {y : Call G κ} {v : y.Reply} (hy : ∀ rb b₀ b₁, y ≠ .sha rb b₀ b₁) :
    ShaColl (update T y (some v)) ↔ ShaColl T := by
  simp only [ShaColl, fun rb b₀ b₁ => update_of_ne (f := T) (hy rb b₀ b₁).symm]
theorem own_update {y : Call G κ} {v : y.Reply} (hy : ∀ rb b₀ b₁, y ≠ .sha rb b₀ b₁) (ρ : Recs G) :
    Own F c vs (update T y (some v)) ρ = Own F c vs T ρ := by
  funext s I
  simp only [Own, fun rb b₀ b₁ => update_of_ne (f := T) (hy rb b₀ b₁).symm]
theorem dgColl_update {y : Call G κ} {v : y.Reply} (hy : ∀ k x, y ≠ .digest k x) :
    DgColl (update T y (some v)) ↔ DgColl T := by simp only [DgColl, Dg.of_update hy]

/-- **One call of an oracle**, on a table of at most `m` points. -/
theorem Φ_oracle (hE : 2 ^ 16 < Fintype.card G.E) {m : ℕ} (hm : Tab.size T ≤ m) (x : Call G κ) :
    mean (ro Call.law x T) (fun r => Φ F c vs r.2) ≤ Φ F c vs T + (ε G + (6 * m : ℕ) / 2 ^ 512) := by
  rcases hx : T x with _ | v
  swap
  · rw [ro_some _ hx, mean_pure]; exact le_self_add
  by_cases hC : Coll vs T
  · rw [Φ_of_bad fun _ _ => .inl hC]; exact (mean_le_one _ fun _ => Φ_le_one).trans le_self_add
  rw [ro_none _ hx, mean_map]
  have other : ∀ {y : Call G κ}, (∀ k x, y ≠ .digest k x) → (∀ s h, y ≠ .chain s h) → (∀ rb b₀ b₁, y ≠ .sha rb b₀ b₁) →
      mean (Call.law y) (fun v => Φ F c vs (update T y (some v))) ≤ Φ F c vs T + (ε G + (6 * m : ℕ) / 2 ^ 512) :=
    fun h1 h2 h3 => (mean_le _ fun v _ => Φ_mono fun ρ ω => by
      simp only [Coll, dgColl_update h1, shaColl_update h3, own_update h3, esc_other h1 h2, imp_self]).trans le_self_add
  cases x with
  | salt k δ => exact other (by simp) (by simp) (by simp)
  | macRho k y => exact other (by simp) (by simp) (by simp)
  | macT k y => exact other (by simp) (by simp) (by simp)
  | digest k y =>
    let f : (x : Call G κ) → x.Reply → Finset Str64 := fun x => match x with
      | .digest .. => fun g => {g}
      | .chain _ h => fun _ => digestsOf h
      | _ => fun _ => ∅
    have hf : ∀ x v, (f x v).card ≤ 6 := fun x v => by cases x <;> simp [f, card_digestsOf]
    refine (mean_off card_Str64 _ _ (fun _ => Φ_le_one) _ _ (encard_named T f hf hm) fun g hg => Φ_mono fun ρ ω h => ?_).trans
      (add_le_add_right le_add_self _)
    simp only [Coll, shaColl_update (y := .digest k y) (by simp), own_update (y := .digest k y) (by simp)] at h
    have old : ∀ z, ¬ Dg T z g := fun z ⟨k', e⟩ => hg ⟨.digest k' z, g, e, by simp [f]⟩
    rcases h with (⟨z, z', g', ne, h1, h2⟩ | h) | h
    · refine .inl (.inl ⟨z, z', g', ne, ?_⟩)
      have key : ∀ {z}, Dg (update T (.digest k y) (some g)) z g' → Dg T z g' ∨ (z = y ∧ g' = g) := fun {z} ⟨k', e⟩ => by
        by_cases e' : Call.digest (κ := κ) k' z = .digest k y
        · cases e'; rw [update_self] at e; exact .inr ⟨rfl, (Option.some.inj e).symm⟩
        · rw [update_of_ne e'] at e; exact .inl ⟨k', e⟩
      rcases key h1 with h1 | ⟨e1, e2⟩ <;> rcases key h2 with h2 | ⟨e3, e4⟩
      · exact ⟨h1, h2⟩
      · exact absurd (e4 ▸ h1) (old z)
      · exact absurd (e2 ▸ h2) (old z')
      · exact absurd (e1.trans e3.symm) ne
    · exact .inl (.inr h)
    · exact .inr (esc_digest (fun s l a e hl => hg ⟨.chain s l, a, e, hl⟩) h)
  | sha rb b₀ b₁ =>
    let f : (x : Call G κ) → x.Reply → Finset Str64 := fun x => match x with
      | .sha .. => fun g => {g}
      | .chain s _ => fun _ => {s}
      | _ => fun _ => ∅
    have hf : ∀ x v, (f x v).card ≤ 6 := fun x v => by cases x <;> simp [f]
    refine (mean_off card_Str64 _ _ (fun _ => Φ_le_one) _ _ (encard_named T f hf hm) fun g hg => Φ_mono fun ρ ω h => ?_).trans
      (add_le_add_right le_add_self _)
    have key : ∀ {rb' b₀' b₁' s}, update T (.sha rb b₀ b₁) (some g) (.sha rb' b₀' b₁') = some s →
        T (.sha rb' b₀' b₁') = some s ∨ (Call.sha (G := G) rb' b₀' b₁' = .sha rb b₀ b₁ ∧ s = g) := fun {rb' b₀' b₁' s} e => by
      by_cases e' : Call.sha (G := G) rb' b₀' b₁' = .sha rb b₀ b₁
      · refine .inr ⟨e', ?_⟩; cases e'; rw [update_self] at e; exact (Option.some.inj e).symm
      · rw [update_of_ne e'] at e; exact .inl e
    have old : ∀ rb' b₀' b₁', T (.sha rb' b₀' b₁') ≠ some g := fun rb' b₀' b₁' e => hg ⟨.sha rb' b₀' b₁', g, e, by simp [f]⟩
    simp only [Coll, dgColl_update (y := .sha rb b₀ b₁) (by simp), esc_other (y := .sha rb b₀ b₁) (by simp) (by simp)] at h
    rcases h with (h | ⟨r1, a1, a2, r2, a3, a4, s, ne, h1, h2⟩ | h) | h
    · exact .inl (.inl h)
    · refine .inl (.inr (.inl ⟨r1, a1, a2, r2, a3, a4, s, ne, ?_⟩))
      rcases key h1 with h1 | ⟨e1, e2⟩ <;> rcases key h2 with h2 | ⟨e3, e4⟩
      · exact ⟨h1, h2⟩
      · exact absurd (e4 ▸ h1) (old _ _ _)
      · exact absurd (e2 ▸ h2) (old _ _ _)
      · exact absurd (e1.trans e3.symm) ne
    · exact .inl (.inr (.inr h))
    · refine .inr (h.own fun s l a I ha ⟨k, v, a1, a2, e1, e2, e3⟩ => ⟨k, v, a1, a2, e1, ?_, e3⟩)
      exact (key e2).resolve_right fun ⟨_, e⟩ => hg ⟨.chain s l, a, ha, by simp [f, e]⟩
  | chain s l =>
    have hC' : ∀ a, ¬ Coll vs (update T (.chain s l) (some a)) := fun a => by
      simpa only [Coll, dgColl_update (y := .chain s l) (by simp), shaColl_update (y := .chain s l) (by simp)] using hC
    simp only [Φ, hC, hC', false_or, own_update (y := .chain s l) (by simp)]
    rw [mean_comm, ← mean_add_const]
    exact mean_mono _ fun ρ _ => (esc_chain hE (fun h => hC (.inl h)) (own_unique hC ρ) s l hx).trans
      (add_le_add_right le_self_add _)

theorem mean_two (f : Str32 × Str32 → ℝ≥0∞) :
    mean (unif (Party → Str32)) (fun a => f (a (c + 1), a (c + 2))) = mean (unif (Str32 × Str32)) f := by
  have h1 : c + 1 ≠ c := by revert c; decide
  have h2 : c + 2 ≠ c := by revert c; decide
  have h3 : c + 2 ≠ c + 1 := by revert c; decide
  have h4 : ∀ i, i ≠ c → i ≠ c + 1 → i = c + 2 := by revert c; decide
  let e : (Party → Str32) ≃ Str32 × Str32 × Str32 :=
    ⟨fun a => (a c, a (c + 1), a (c + 2)), fun z i => if i = c then z.1 else if i = c + 1 then z.2.1 else z.2.2,
      fun a => by
        funext i
        by_cases e1 : i = c
        · simp [e1]
        by_cases e2 : i = c + 1
        · simp [e2, h1]
        · simp [h4 i e1 e2, h2, h3],
      fun z => by simp [h1, h2, h3]⟩
  have := mean_unif_congr e fun z => f z.2
  rw [mean_unif_prod] at this
  simp only [mean_const] at this
  exact this

/-- **The start of a run**, with at most `m` points of the table and runs together. -/
theorem Φ_start {m : ℕ} (hm : Tab.size T + vs.length ≤ m) (roles : Roles) (coins : Party → Party → κ.Coins) :
    mean (unif (Str32 × Str32)) (fun f => Φ F c (vs ++ [⟨roles, coins, f, fun _ _ => none⟩]) T) ≤
      Φ F c vs T + (ε G + (6 * m : ℕ) / 2 ^ 512) := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, Tab.size T = a := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.coe_ne_top m)
    (le_self_add.trans hm)) |>.imp fun _ => Eq.symm
  have ham : a + vs.length ≤ m := by rw [ha] at hm; exact_mod_cast hm
  let f : (x : Call G κ) → x.Reply → Finset (Str32 × Str32) := fun x => match x with
    | .sha _ b₀ _ => fun _ => {((b₀ (c + 1)).1, (b₀ (c + 2)).1)}
    | _ => fun _ => ∅
  have hf : ∀ x v, (f x v).card ≤ 1 := fun x v => by cases x <;> simp [f]
  have hS : ({y | ∃ x v, T x = some v ∧ y ∈ f x v} ∪ ↑(vs.map View.fresh).toFinset).encard ≤ (6 * m : ℕ) := by
    refine (Set.encard_union_le _ _).trans ((add_le_add (encard_named T f hf ha.le) (Set.encard_coe_eq_coe_finsetCard _).le).trans ?_)
    have := List.toFinset_card_le (vs.map View.fresh)
    rw [List.length_map] at this
    exact_mod_cast (by omega : 1 * a + (vs.map View.fresh).toFinset.card ≤ 6 * m)
  refine (mean_off card_Str32_sq _ _ (fun _ => Φ_le_one) _ _ hS fun g hg => Φ_mono fun ρ ω h => ?_).trans
    (add_le_add_right le_add_self _)
  have key : ∀ {k : ℕ} {v : View G κ Yb}, (vs ++ [(⟨roles, coins, g, fun _ _ => none⟩ : View G κ Yb)])[k]? = some v →
      vs[k]? = some v ∨ (k = vs.length ∧ v.fresh = g) := fun {k v} e => by
    rcases lt_or_ge k vs.length with l | l
    · rw [List.getElem?_append_left l] at e; exact .inl e
    · rw [List.getElem?_append_right l, List.getElem?_singleton] at e
      split_ifs at e with z
      · cases e; exact .inr ⟨by omega, rfl⟩
  have old : ∀ {k : ℕ} {v : View G κ Yb}, vs[k]? = some v → v.fresh ≠ g := fun {k v} e e' =>
    hg (.inr (by simpa using ⟨v, List.mem_of_getElem? e, e'⟩))
  rcases h with (h | h | ⟨j, k, u, v, ne, h1, h2, e⟩) | h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · refine .inl (.inr (.inr ⟨j, k, u, v, ne, ?_⟩))
    rcases key h1 with h1 | ⟨e1, e2⟩ <;> rcases key h2 with h2 | ⟨e3, e4⟩
    · exact ⟨h1, h2, e⟩
    · exact absurd (e.trans e4) (old h1)
    · exact absurd (e.symm.trans e2) (old h2)
    · exact absurd (e1.trans e3.symm) ne
  · refine .inr (h.own fun s l a I _ ⟨k, v, a1, a2, e1, e2, e3, e4⟩ => ⟨k, v, a1, a2, ?_, e2, e3, e4⟩)
    exact (key e1).resolve_right fun ⟨_, e⟩ => hg (.inl ⟨.sha v.roles a1 a2, s, e2, by simp [f, e3, e]⟩)

/-- **The draw of a record of the honest pair** does not raise the potential in the mean. -/
theorem Φ_draw [Fintype Yb] [Nonempty Yb] {k : ℕ} {v : View G κ Yb} (hk : vs[k]? = some v) (s : Str64) (x : Name)
    (hx : v.vals s x = none) :
    mean (unif (Yb × KRec G)) (fun y => Φ F c (vs.set k { v with vals := update v.vals s (update (v.vals s) x (some y)) }) T)
      ≤ Φ F c vs T := by
  by_cases hC : Coll vs T
  · rw [Φ_of_bad fun _ _ => .inl hC]; exact mean_le_one _ fun _ => Φ_le_one
  have hlt : k < vs.length := (List.getElem?_eq_some_iff.1 hk).1
  have key : ∀ {v' u : View G κ Yb} {j : ℕ}, (vs.set k v')[j]? = some u → (j = k ∧ u = v') ∨ (j ≠ k ∧ vs[j]? = some u) :=
    fun {v' u j} e => by
      by_cases h : j = k
      · subst h; rw [List.getElem?_set_self hlt] at e; cases e; exact .inl ⟨rfl, rfl⟩
      · rw [List.getElem?_set_ne (Ne.symm h)] at e; exact .inr ⟨h, e⟩
  let up (y : Yb × KRec G) (ρ : Recs G) : Recs G := if x = .inr s then update ρ (v.fresh, s) y.2 else ρ
  calc _ ≤ mean (unif (Yb × KRec G)) fun y => mean (unif (Recs G)) fun ρ => mean (unif (Starts G)) fun ω =>
        ind (Coll vs T ∨ Esc T ω (Own F c vs T (up y ρ))) := by
        refine mean_mono _ fun y _ => mean_mono _ fun ρ _ => mean_ind_mono _ fun ω _ h => ?_
        rcases h with (h | h | ⟨i, j, a, b, ne, h1, h2, e⟩) | h
        · exact .inl (.inl h)
        · exact .inl (.inr (.inl h))
        · refine .inl (.inr (.inr ?_))
          rcases key h1 with ⟨rfl, rfl⟩ | ⟨-, h3⟩ <;> rcases key h2 with ⟨rfl, rfl⟩ | ⟨-, h4⟩
          · exact absurd rfl ne
          · exact ⟨_, _, v, b, ne, hk, h4, e⟩
          · exact ⟨_, _, a, v, ne, h3, hk, e⟩
          · exact ⟨_, _, a, b, ne, h3, h4, e⟩
        · refine .inr (h.own fun s' l a I _ ⟨j, u, a1, a2, e1, e2, e3, e4⟩ => ?_)
          rcases key e1 with ⟨rfl, rfl⟩ | ⟨ne, e1⟩
          · refine ⟨j, v, a1, a2, hk, e2, e3, e4.trans ?_⟩
            have : ∀ keys p, valAt F c (update v.vals s (update (v.vals s) x (some y))) (ρ (v.fresh, s')) keys s' p =
                valAt F c v.vals (up y ρ (v.fresh, s')) keys s' p := fun keys p => by
              unfold valAt
              split_ifs with hp
              · by_cases es : s' = s
                · subst es
                  by_cases ex : x = .inr s'
                  · subst ex; simp [up, hx]
                  · simp [up, ex, update_of_ne (Ne.symm ex)]
                · have : up y ρ (v.fresh, s') = ρ (v.fresh, s') := by
                    simp only [up]; split_ifs
                    · exact update_of_ne (by simpa using es) _ _
                    · rfl
                  rw [update_of_ne es, this]
              · rfl
            simp only [View.inst, this]
          · refine ⟨j, u, a1, a2, e1, e2, e3, e4.trans ?_⟩
            have : up y ρ (u.fresh, s') = ρ (u.fresh, s') := by
              simp only [up]; split_ifs
              · exact update_of_ne (fun e => hC (.inr (.inr ⟨j, k, u, v, ne, e1, hk, congrArg Prod.fst e⟩))) _ _
              · rfl
            rw [this]
    _ = Φ F c vs T := by
        by_cases ex : x = .inr s
        · simp only [up, if_pos ex]
          rw [mean_unif_prod, mean_comm]; simp only [mean_const]
          exact mean_unif_update (v.fresh, s) fun ρ : Recs G => mean (unif (Starts G)) fun ω =>
            ind (Coll vs T ∨ Esc T ω (Own F c vs T ρ))
        · simp only [up, if_neg ex, mean_const]; rfl

end Nunatak.Engine.Keygen.Sound

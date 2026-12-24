import Nunatak.Engine.Keygen.Statement.Basic
import Nunatak.Engine.Proof.Check.Sound
import Common.Tools.OracleTable
import Common.Tools.RingSlots
/-! # Doomed states along the chain of coins

Under Fiat–Shamir each answer of `Chain` is drawn at its first call. A call on a chain reads, through the digests in it, a
statement and the levels before its point, and it reads the earlier points from the chain itself. So each call is one
chance to leave a doomed state, for the one proof whose run's name and digests it reads. A chain may be called before the
call that gives its weights; such weights are read from a table drawn in advance (`Starts`), which the later call
replaces by its own answer of the same law. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Sound
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal
variable {G : FieldQ} {κ : Kem}

/-! ## The plan of the three proofs -/

theorem width_le {ns : ℕ} (h : ns ≤ 7 ^ 4) : ∀ k, 1 ≤ k → k ≤ 4 → Check.before ns k ≤ 7 ^ (5 - k) ∧ Check.width ns k ≤ 7 := by
  have key : ∀ k, k ≤ 4 → Check.before ns k ≤ 7 ^ (5 - k) → Check.width ns k ≤ 7 := fun k hk hb =>
    Nat.sInf_le ⟨by norm_num, by rwa [show 4 - k + 1 = 5 - k by omega]⟩
  intro k h1 h4
  induction k, h1 using Nat.le_induction with
  | base =>
    have : Check.before ns 1 ≤ 7 ^ (5 - 1) := by simp only [Check.before, if_true]; exact max_le h (by norm_num)
    exact ⟨this, key 1 h4 this⟩
  | succ k hk ih =>
    obtain ⟨-, hw⟩ := ih (by omega)
    have : Check.before ns (k + 1) ≤ 7 ^ (5 - (k + 1)) := by
      rw [Check.before_succ ns k (by omega)]
      have hs := (Check.least_spec (4 - k) (Check.before ns k)).2
      have hp := Check.width_pos ns k
      change Check.before ns k ≤ Check.width ns k ^ (4 - k + 1) at hs
      refine le_trans (Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_))
        (Nat.pow_le_pow_left hw (5 - (k + 1)))
      rw [show 5 - (k + 1) = 4 - k by omega, Nat.succ_mul, ← pow_succ]
      omega
    exact ⟨this, key _ h4 this⟩

theorem shape_sum : ∀ p : Fin 3, (shape p).sum ≤ 7 ^ 4
  | 0 => (List.sum_replicate_nat (n := 704) (a := 3)).le.trans (by norm_num)
  | 1 => (List.sum_replicate_nat (n := 176) (a := 4)).le.trans (by norm_num)
  | 2 => (List.sum_replicate_nat (n := 176) (a := 4)).le.trans (by norm_num)
theorem shape_length : ∀ p : Fin 3, (shape p).length ≤ 704
  | 0 => (List.length_replicate (n := 704) (a := 3)).le
  | 1 => (List.length_replicate (n := 176) (a := 4)).le.trans (by norm_num)
  | 2 => (List.length_replicate (n := 176) (a := 4)).le.trans (by norm_num)
theorem fits (p : Fin 3) : Check.Fits (shape p).sum := fun k hk => by
  have := (width_le (shape_sum p) k (mem_Icc.1 hk).1 (mem_Icc.1 hk).2).2
  omega
theorem deg_le (p : Fin 3) (j : Fin 5) : Check.deg (shape p).sum j ≤ 30 := by
  unfold Check.deg
  split_ifs with h0 h4
  · rfl
  · have := (width_le (shape_sum p) 4 (by norm_num) le_rfl).2; omega
  · have := (width_le (shape_sum p) j (by omega) (by omega)).2; omega
theorem nodes_inj : Set.InjOn G.nodes (Set.Iio (2 ^ 16)) := fun a ha b hb e => by
  simp only [Set.mem_Iio] at ha hb
  simp only [FieldQ.nodes, dif_pos ha, dif_pos hb] at e
  exact congrArg Fin.val (G.nd_inj e)
theorem φ_inj : Injective G.φ := by
  haveI := Slots.primeQ
  exact G.φ.injective

/-- A uniform function on more places is uniform on the first of them. -/
theorem mean_unif_restrict {E : Type} [Fintype E] [Nonempty E] {n m : ℕ} (h : n ≤ m) (f : (Fin n → E) → ℝ≥0∞) :
    mean (unif (Fin m → E)) (fun w => f fun j => w (Fin.castLE h j)) = mean (unif (Fin n → E)) f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← mean_unif_congr (Fin.appendEquiv n k), mean_unif_prod]
  refine mean_congr _ fun a _ => (mean_congr _ fun b _ => congrArg f (funext fun j => ?_)).trans (mean_const _ _)
  exact Fin.append_left a b j
/-- One value of a uniform function may be drawn anew. -/
theorem mean_unif_update {C V : Type} [DecidableEq C] [Fintype V] [Nonempty V] [Fintype (C → V)] (x : C) (g : (C → V) → ℝ≥0∞) :
    mean (unif V) (fun v => mean (unif (C → V)) fun O => g (update O x v)) = mean (unif (C → V)) g := by
  let e : Equiv.Perm (V × (C → V)) :=
    ⟨fun z => (z.2 x, update z.2 x z.1), fun z => (z.2 x, update z.2 x z.1), fun z => by simp, fun z => by simp⟩
  have h := mean_unif_equiv e fun z => g z.2
  simp only [mean_unif_prod, mean_const] at h
  exact h

/-! ## A proof's tables, and its doomed states -/

/-- What the two verifiers of a proof hold before it: its number, the first verifier's factors, constants and stream, and the
second verifier's factors and first draw. -/
structure Inst (G : FieldQ) where
  p : Fin 3
  (u v l₁ : ℕ → Fq)
  st₁ : ℕ → G.E
  pv : G.E
/-- The second verifier's constants, from the statement. -/
def l₂Of : Dealt ⊕ ModPair → ℕ → Fq
  | .inl o => negDealt o
  | .inr d => negPiece d
/-- The relations hold for the statement `x`. -/
def Inst.Holds (I : Inst G) (x : Dealt ⊕ ModPair) : Prop := Check.Holds (shape I.p) I.u I.v I.l₁ (l₂Of x)
/-- The state after `j` coins is doomed. -/
def Inst.Doomed (I : Inst G) (x : Dealt ⊕ ModPair) (w : Weights G) (lv : Levels G) (pts : Fin 5 → G.E) (j : ℕ) : Prop :=
  Check.Doomed G.φ G.nodes (shape I.p) I.u I.v I.l₁ (l₂Of x) (weightSeq w) I.st₁ I.pv (fun i => seq (lv i)) pts j
/-- The chance of one call to leave a doomed state. -/
def ε (G : FieldQ) : ℝ≥0∞ := 30 / (Fintype.card G.E - 2 ^ 16 : ℕ)

section Rounds
variable (hE : 2 ^ 16 < Fintype.card G.E) (I : Inst G) (x : Dealt ⊕ ModPair)
include hE
theorem Inst.doomed_congr (w : Weights G) {lv lv' : Levels G} {pts pts' : Fin 5 → G.E} {j : ℕ}
    (h : ∀ k : Fin 5, (k : ℕ) < j → lv k = lv' k ∧ pts k = pts' k) : I.Doomed x w lv pts j ↔ I.Doomed x w lv' pts' j :=
  (Check.roundByRound G.φ φ_inj G.nodes nodes_inj hE _ (fits I.p) I.u I.v I.l₁ (l₂Of x) I.st₁ I.pv).1 _ _ _ _ _ j
    fun k hk => ⟨by rw [(h k hk).1], (h k hk).2⟩
theorem Inst.start_le (h : ¬ I.Holds x) : mean (unif (Weights G)) (fun w => ind (¬ I.Doomed x w 0 0 0)) ≤ ε G := by
  have b := (Check.roundByRound G.φ φ_inj G.nodes nodes_inj hE _ (fits I.p) I.u I.v I.l₁ (l₂Of x) I.st₁ I.pv).2.1 h
    (fun _ => seq 0) 0
  rw [← mean_unif_restrict (shape_length I.p)] at b
  refine le_trans (le_of_eq (mean_congr _ fun w _ => ind_congr (not_congr ?_))) (b.trans ?_)
  · refine exists_congr fun y => and_congr_right fun _ => not_congr (iff_of_eq (congrArg (· = 0) ?_))
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    simp only [weightSeq, Check.weights, dif_pos hj', dif_pos (hj'.trans_le (shape_length I.p)), Fin.castLE_mk]
  · refine ENNReal.div_le_div (by norm_num) ?_
    exact_mod_cast Nat.sub_le _ _
theorem Inst.step_le (w : Weights G) (lv : Levels G) (pts : Fin 5 → G.E) (j : Fin 5) (h : I.Doomed x w lv pts j) :
    mean (Check.coin G.nodes) (fun z => ind (¬ I.Doomed x w lv (update pts j z) ((j : ℕ) + 1))) ≤ ε G := by
  refine ((Check.roundByRound G.φ φ_inj G.nodes nodes_inj hE _ (fits I.p) I.u I.v I.l₁ (l₂Of x) I.st₁ I.pv).2.2.1
    _ _ _ j h).trans (ENNReal.div_le_div_right ?_ _)
  exact_mod_cast deg_le I.p j
end Rounds

/-! ## Leaving a doomed state -/

/-- The table of the oracles. -/
abbrev Table (G : FieldQ) (κ : Kem) := Tab (Call.Reply (G := G) (κ := κ))
/-- The table holds the digest `g` of `x`, under some key. -/
def Dg (T : Table G κ) (x : HashIn G) (g : Str64) : Prop := ∃ k, T (.digest k x) = some g
/-- Two inputs have one digest. -/
def DgColl (T : Table G κ) : Prop := ∃ x x' g, x ≠ x' ∧ Dg T x g ∧ Dg T x' g
/-- The chain on which the point of level `j` is drawn. -/
def chainAt (g : Fin 6 → Str64) (pre : Str32) (pts : Fin 5 → G.E) : Fin 5 → List (ChainItem G) :=
  ![[.dg (g 0), .pre pre, .dg (g 1)], [.dg (g 0), .pre pre, .dg (g 1), .pt (pts 0), .dg (g 2)],
    [.dg (g 0), .pre pre, .dg (g 1), .pt (pts 0), .dg (g 2), .pt (pts 1), .dg (g 3)],
    [.dg (g 0), .pre pre, .dg (g 1), .pt (pts 0), .dg (g 2), .pt (pts 1), .dg (g 3), .pt (pts 2), .dg (g 4)],
    [.dg (g 0), .pre pre, .dg (g 1), .pt (pts 0), .dg (g 2), .pt (pts 1), .dg (g 3), .pt (pts 2), .dg (g 4), .pt (pts 3),
      .dg (g 5)]]
/-- The digests at the even places of a chain, up to place 10. -/
def digestsOf (h : List (ChainItem G)) : Finset Str64 :=
  (range 6).biUnion fun i => match h[2 * i]? with
    | some (.dg g) => {g}
    | _ => ∅
/-- Weights and first bytes drawn in advance, for each run's name and first digest. -/
abbrev Starts (G : FieldQ) := Str64 × Str64 → Weights G × Str32
/-- The weights and first bytes of the chain that starts with `g`: the table's, or else those drawn in advance. -/
def start (T : Table G κ) (ω : Starts G) (s g : Str64) : Weights G × Str32 :=
  ((T (.chain s [.dg g])).map fun a => (a.1, a.2.1)).getD (ω (s, g))
/-- The weights `w` on the first digest `g` leave no false claim of a false statement. -/
def EscZero (T : Table G κ) (I : Inst G) (s g : Str64) (w : Weights G) : Prop :=
  ∃ x, Dg T (.statement s I.p x) g ∧ ¬ I.Holds x ∧ ¬ I.Doomed x w 0 0 0
/-- The point `z` on the chain `h` leaves a doomed state. -/
def EscAt (T : Table G κ) (ω : Starts G) (I : Inst G) (s : Str64) (h : List (ChainItem G)) (z : G.E) : Prop :=
  ∃ (j : Fin 5) (x : Dealt ⊕ ModPair) (g : Fin 6 → Str64) (lv : Levels G) (pts : Fin 5 → G.E),
    h = chainAt g (start T ω s (g 0)).2 pts j ∧ Dg T (.statement s I.p x) (g 0) ∧
    (∀ k ≤ j, Dg T (.level s I.p k.succ (lv k)) (g k.succ)) ∧
    I.Doomed x (start T ω s (g 0)).1 lv pts j ∧ ¬ I.Doomed x (start T ω s (g 0)).1 lv (update pts j z) ((j : ℕ) + 1)
/-- Some call of `Chain` left a doomed state of a proof `I` that the run's name `s` of the call names (`Own s I`). -/
def Esc (T : Table G κ) (ω : Starts G) (Own : Str64 → Inst G → Prop) : Prop :=
  ∃ s I h a, Own s I ∧ T (.chain s h) = some a ∧ ((∃ g, h = [.dg g] ∧ EscZero T I s g a.1) ∨ EscAt T ω I s h a.2.2)

theorem chainAt_ne (g : Fin 6 → Str64) (pre : Str32) (pts : Fin 5 → G.E) (j : Fin 5) (g' : Str64) :
    chainAt g pre pts j ≠ [.dg g'] := by fin_cases j <;> simp [chainAt]
theorem chainAt_inj {g g' : Fin 6 → Str64} {pre pre' : Str32} {pts pts' : Fin 5 → G.E} {j j' : Fin 5}
    (h : chainAt g pre pts j = chainAt g' pre' pts' j') :
    j = j' ∧ g 0 = g' 0 ∧ (∀ k ≤ j, g k.succ = g' k.succ) ∧ ∀ k < j, pts k = pts' k := by
  fin_cases j <;> fin_cases j' <;> simp [chainAt] at h <;>
    refine ⟨rfl, by tauto, fun k hk => ?_, fun k hk => ?_⟩ <;> fin_cases k <;> simp_all
theorem mem_digestsOf (g : Fin 6 → Str64) (pre : Str32) (pts : Fin 5 → G.E) (j : Fin 5) :
    g 0 ∈ digestsOf (chainAt g pre pts j) ∧ ∀ k ≤ j, g k.succ ∈ digestsOf (chainAt g pre pts j) := by
  refine ⟨mem_biUnion.2 ⟨0, by simp, by fin_cases j <;> simp [chainAt]⟩, fun k hk => mem_biUnion.2 ⟨k + 1, by simp; omega, ?_⟩⟩
  fin_cases j <;> fin_cases k <;> simp_all [chainAt]
theorem card_digestsOf (h : List (ChainItem G)) : (digestsOf h).card ≤ 6 := by
  refine card_biUnion_le_card_mul _ _ 1 (fun i _ => ?_)
  split <;> simp

section Bounds
variable (hE : 2 ^ 16 < Fintype.card G.E) {T : Table G κ} (hT : ¬ DgColl T)
include hE hT
theorem escZero_le (I : Inst G) (s g : Str64) : mean (unif (Weights G)) (fun w => ind (EscZero T I s g w)) ≤ ε G := by
  by_cases h : ∃ x, Dg T (.statement s I.p x) g ∧ ¬ I.Holds x
  · obtain ⟨x, hx, hh⟩ := h
    refine (mean_ind_mono _ fun w _ ⟨x', hx', _, hd⟩ => ?_).trans (I.start_le hE x hh)
    by_contra hn
    by_cases e : x' = x
    · exact hd (e ▸ hn)
    · exact hT ⟨_, _, g, by simpa using e, hx', hx⟩
  · exact (mean_le _ fun w _ => (ind_neg fun ⟨x, hx, hh, _⟩ => h ⟨x, hx, hh⟩).le).trans zero_le
theorem escAt_le (ω : Starts G) (I : Inst G) (s : Str64) (h : List (ChainItem G)) :
    mean (Check.coin G.nodes) (fun z => ind (EscAt T ω I s h z)) ≤ ε G := by
  by_cases hz : ∃ z, EscAt T ω I s h z
  · obtain ⟨z₀, j, x, g, lv, pts, e, hx, hl, hd, -⟩ := hz
    refine (mean_ind_mono _ fun z _ ⟨j', x', g', lv', pts', e', hx', hl', _, hn⟩ => ?_).trans (I.step_le hE x _ lv pts j hd)
    obtain ⟨rfl, e0, eg, ep⟩ := chainAt_inj (e.symm.trans e')
    have ex : x' = x := by
      by_contra ne
      exact hT ⟨_, _, g 0, by simpa using ne, e0 ▸ hx', hx⟩
    subst ex
    rw [e0, I.doomed_congr hE x' _ (lv' := lv') (pts' := update pts' j z)]
    · exact hn
    intro k hk
    have hk' : k ≤ j := by rw [Fin.le_def]; omega
    refine ⟨?_, ?_⟩
    · by_contra ne
      exact hT ⟨_, _, g k.succ, by simpa using ne, hl k hk', eg k hk' ▸ hl' k hk'⟩
    · by_cases ek : k = j
      · subst ek; simp
      · rw [update_of_ne ek, update_of_ne ek, ep k (lt_of_le_of_ne hk' ek)]
  · exact (mean_le _ fun z _ => (ind_neg fun h => hz ⟨z, h⟩).le).trans zero_le
end Bounds

/-! ## The steps of the table -/

theorem Dg.of_update {T : Table G κ} {y : Call G κ} {v : y.Reply} (hy : ∀ k x, y ≠ .digest k x) {x : HashIn G} {g : Str64} :
    Dg (update T y (some v)) x g ↔ Dg T x g := exists_congr fun k => by rw [update_of_ne (hy k x).symm]
theorem Dg.of_digest {T : Table G κ} {k : Str32} {y x : HashIn G} {v g : Str64}
    (h : Dg (update T (.digest k y) (some v)) x g) : g = v ∨ Dg T x g := by
  obtain ⟨k', h⟩ := h
  by_cases e : Call.digest (κ := κ) k' x = .digest k y
  · cases e; rw [update_self] at h; exact .inl (Option.some.inj h).symm
  · rw [update_of_ne e] at h; exact .inr ⟨k', h⟩

/-- A call other than `Digest` and `Chain` leaves no new doomed state. -/
theorem esc_other {T : Table G κ} {y : Call G κ} {v : y.Reply} (hd : ∀ k x, y ≠ .digest k x) (hc : ∀ s h, y ≠ .chain s h)
    {ω : Starts G} {Own : Str64 → Inst G → Prop} : Esc (update T y (some v)) ω Own ↔ Esc T ω Own := by
  have hs : start (update T y (some v)) ω = start T ω := by
    funext s g; simp only [start, update_of_ne (hc s _).symm]
  simp only [Esc, EscZero, EscAt, Dg.of_update hd, hs, fun s h => update_of_ne (f := T) (hc s h).symm]
/-- A new digest that no chain has read leaves no new doomed state. -/
theorem esc_digest {T : Table G κ} {k : Str32} {y : HashIn G} {v : Str64}
    (hv : ∀ s h a, T (.chain s h) = some a → v ∉ digestsOf h) {ω : Starts G} {Own : Str64 → Inst G → Prop}
    (h : Esc (update T (.digest k y) (some v)) ω Own) : Esc T ω Own := by
  have hs : start (update T (.digest k y) (some v)) ω = start T ω := by
    funext s g; simp only [start]; rw [update_of_ne (by simp)]
  obtain ⟨s, I, l, a, ho, ha, h⟩ := h
  rw [update_of_ne (by simp)] at ha
  have key : ∀ {x g}, g ∈ digestsOf l → Dg (update T (.digest k y) (some v)) x g → Dg T x g := fun hg h =>
    h.of_digest.resolve_left fun e => hv s l a ha (e ▸ hg)
  refine ⟨s, I, l, a, ho, ha, h.imp ?_ ?_⟩
  · rintro ⟨g, rfl, x, hx, h⟩
    exact ⟨g, rfl, x, key (mem_biUnion.2 ⟨0, by simp, by simp⟩) hx, h⟩
  · rintro ⟨j, x, g, lv, pts, e, hx, hl, h⟩
    rw [hs] at e h
    have := mem_digestsOf g (start T ω s (g 0)).2 pts j
    rw [← e] at this
    exact ⟨j, x, g, lv, pts, e, key this.1 hx, fun k hk => key (this.2 k hk) (hl k hk), h⟩

theorem mean_chain (s : Str64) (h : List (ChainItem G)) (f : Weights G × Str32 × G.E → ℝ≥0∞) :
    mean (Call.law (κ := κ) (.chain s h)) f =
      mean (unif (Weights G × Str32)) fun b => mean (Check.coin G.nodes) fun z => f (b.1, b.2, z) := by
  simp only [Call.law, mean_bind', mean_pure', mean_unif_prod]

/-- **One call of `Chain` is one chance.** If no two inputs have one digest and each run's name names one proof at most, a
new call of `Chain` leaves a doomed state with chance at most `ε`. -/
theorem esc_chain (hE : 2 ^ 16 < Fintype.card G.E) {T : Table G κ} (hT : ¬ DgColl T) {Own : Str64 → Inst G → Prop}
    (hO : ∀ s I I', Own s I → Own s I' → I = I') (s : Str64) (h : List (ChainItem G)) (hn : T (.chain s h) = none) :
    mean (Call.law (.chain s h)) (fun a => mean (unif (Starts G)) fun ω => ind (Esc (update T (.chain s h) (some a)) ω Own))
      ≤ mean (unif (Starts G)) (fun ω => ind (Esc T ω Own)) + ε G := by
  have dg : ∀ a x g, Dg (update T (.chain s h) (some a)) x g ↔ Dg T x g := fun a x g => Dg.of_update (by simp)
  have one : ∀ (μ : PMF (Weights G × Str32 × G.E)) (f : Inst G → Weights G × Str32 × G.E → Prop),
      (∀ I, mean μ (fun a => ind (f I a)) ≤ ε G) → mean μ (fun a => ind (∃ I, Own s I ∧ f I a)) ≤ ε G := by
    intro μ f hf
    by_cases hI : ∃ I, Own s I
    · obtain ⟨I, hI⟩ := hI
      exact (mean_ind_mono _ fun a _ ⟨I', h1, h2⟩ => hO s I I' hI h1 ▸ h2).trans (hf I)
    · exact (mean_le _ fun a _ => (ind_neg fun ⟨I, h, _⟩ => hI ⟨I, h⟩).le).trans zero_le
  by_cases hh : ∃ g, h = [.dg g]
  · obtain ⟨g₀, rfl⟩ := hh
    have hs : ∀ a ω, start (update T (.chain s [.dg g₀]) (some a)) ω = start T (update ω (s, g₀) (a.1, a.2.1)) := by
      intro a ω; funext s' g'
      by_cases e : (s', g') = (s, g₀)
      · cases e; simp [start, hn]
      · have : Call.chain (κ := κ) s' [ChainItem.dg (G := G) g'] ≠ .chain s [.dg g₀] := by simpa using e
        simp only [start, update_of_ne this, update_of_ne e]
    calc _ ≤ mean (Call.law (.chain s [.dg g₀])) (fun a => mean (unif (Starts G)) (fun ω =>
          ind (Esc T (update ω (s, g₀) (a.1, a.2.1)) Own)) + ind (∃ I, Own s I ∧ EscZero T I s g₀ a.1)) := by
          refine mean_mono _ fun a _ => ?_
          rw [← mean_add_const]
          refine mean_mono _ fun ω _ => (ind_mono ?_).trans (ind_or_le _ _)
          rintro ⟨s', I, l, b, ho, hb, hx⟩
          simp only [EscZero, EscAt, dg, hs] at hx
          by_cases e : Call.chain (κ := κ) s' l = .chain s [.dg g₀]
          · cases e; rw [update_self] at hb; cases hb
            rcases hx with ⟨g, e, hx⟩ | ⟨j, x, g, lv, pts, e, -⟩
            · cases e; exact .inr ⟨I, ho, hx⟩
            · exact absurd e.symm (chainAt_ne _ _ _ _ _)
          · rw [update_of_ne e] at hb; exact .inl ⟨s', I, l, b, ho, hb, hx⟩
      _ ≤ _ := by
          rw [mean_add]
          refine add_le_add (le_of_eq ?_) (one _ _ fun I => ?_)
          · rw [mean_chain]; simp only [mean_const]
            exact mean_unif_update (s, g₀) fun ω : Starts G => ind (Esc T ω Own)
          · rw [mean_chain, mean_unif_prod]; simp only [mean_const]
            exact escZero_le hE hT I s g₀
  · have hs : ∀ a ω, start (update T (.chain s h) (some a)) ω = start T ω := by
      intro a ω; funext s' g'
      have : Call.chain (κ := κ) s' [ChainItem.dg (G := G) g'] ≠ .chain s h := fun e => by cases e; exact hh ⟨g', rfl⟩
      simp only [start, update_of_ne this]
    rw [mean_comm, ← mean_add_const]
    refine mean_mono _ fun ω _ => ?_
    calc _ ≤ mean (Call.law (.chain s h)) (fun a => ind (Esc T ω Own) + ind (∃ I, Own s I ∧ EscAt T ω I s h a.2.2)) := by
          refine mean_mono _ fun a _ => (ind_mono ?_).trans (ind_or_le _ _)
          rintro ⟨s', I, l, b, ho, hb, hx⟩
          simp only [EscZero, EscAt, dg, hs] at hx
          by_cases e : Call.chain (κ := κ) s' l = .chain s h
          · cases e; rw [update_self] at hb; cases hb
            exact .inr ⟨I, ho, hx.resolve_left fun ⟨g, e, _⟩ => hh ⟨g, e⟩⟩
          · rw [update_of_ne e] at hb; exact .inl ⟨s', I, l, b, ho, hb, hx⟩
      _ ≤ _ := by
          rw [mean_add, mean_const]
          refine add_le_add_right (one _ _ fun I => ?_) _
          rw [mean_chain, mean_comm]; simp only [mean_const]
          exact escAt_le hE hT ω I s h

/-! ## A whole proof -/

/-- The table holds the chain of coins on the digests `g`, with the weights `w` and the points `pts`. -/
def Coins (T : Table G κ) (s : Str64) (g : Fin 6 → Str64) (w : Weights G) (pts : Fin 5 → G.E) : Prop :=
  ∃ pre z, T (.chain s [.dg (g 0)]) = some (w, pre, z) ∧ ∀ j, ∃ a, T (.chain s (chainAt g pre pts j)) = some a ∧ a.2.2 = pts j
theorem Coins.unique {T : Table G κ} {s : Str64} {g : Fin 6 → Str64} {w w' : Weights G} {pts pts' : Fin 5 → G.E}
    (h : Coins T s g w pts) (h' : Coins T s g w' pts') : w = w' ∧ pts = pts' := by
  obtain ⟨pre, z, h0, h⟩ := h
  obtain ⟨pre', z', h0', h'⟩ := h'
  rw [h0] at h0'; cases h0'
  have key : ∀ j : Fin 5, chainAt g pre pts j = chainAt g pre pts' j → pts j = pts' j := fun j e => by
    obtain ⟨a, e1, e2⟩ := h j
    obtain ⟨a', e1', e2'⟩ := h' j
    rw [e, e1'] at e1; cases e1; rw [← e2, e2']
  have e0 := key 0 (by simp [chainAt])
  have e1 := key 1 (by simp [chainAt, e0])
  have e2 := key 2 (by simp [chainAt, e0, e1])
  have e3 := key 3 (by simp [chainAt, e0, e1, e2])
  have e4 := key 4 (by simp [chainAt, e0, e1, e2, e3])
  exact ⟨rfl, funext fun j => by fin_cases j <;> assumption⟩

/-- **A false statement that passes left a doomed state.** -/
theorem esc_of_pass (hE : 2 ^ 16 < Fintype.card G.E) {T : Table G κ} {Own : Str64 → Inst G → Prop} {s : Str64} {I : Inst G}
    (ho : Own s I) {x : Dealt ⊕ ModPair} {g : Fin 6 → Str64} {lv : Levels G} {w : Weights G} {pts : Fin 5 → G.E}
    (hx : Dg T (.statement s I.p x) (g 0)) (hl : ∀ k, Dg T (.level s I.p k.succ (lv k)) (g k.succ))
    (hc : Coins T s g w pts) (hh : ¬ I.Holds x) (hp : ¬ I.Doomed x w lv pts 5) (ω : Starts G) : Esc T ω Own := by
  obtain ⟨pre, z, h0, hc⟩ := hc
  have hs : start T ω s (g 0) = (w, pre) := by simp [start, h0]
  by_cases d0 : I.Doomed x w lv pts 0
  · have : ∃ j : Fin 5, I.Doomed x w lv pts j ∧ ¬ I.Doomed x w lv pts ((j : ℕ) + 1) := by
      by_contra hn
      push Not at hn
      exact hp (hn 4 (hn 3 (hn 2 (hn 1 (hn 0 d0)))))
    obtain ⟨j, d1, d2⟩ := this
    obtain ⟨a, ha, e⟩ := hc j
    refine ⟨s, I, _, a, ho, ha, .inr ⟨j, x, g, lv, pts, by rw [hs], hx, fun k _ => hl k, by rwa [hs], ?_⟩⟩
    rwa [hs, e, update_eq_self]
  · refine ⟨s, I, _, _, ho, h0, .inl ⟨g 0, rfl, x, hx, hh, ?_⟩⟩
    rwa [I.doomed_congr hE x w (lv' := lv) (pts' := pts) fun k hk => absurd hk (Nat.not_lt_zero _)]

end Nunatak.Engine.Keygen.Sound

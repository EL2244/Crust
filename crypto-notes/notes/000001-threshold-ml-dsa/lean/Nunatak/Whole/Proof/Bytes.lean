import Nunatak.Whole.Statement
import Nunatak.Engine.Proof.Labels.WireTop
/-! # From uniform bytes to uniform records

The byte game whose hidden seeds are read off uniform bytes is won at most as often as the byte game with uniform records, up
to the samplers that run past their bytes. The bytes of a function in place of KMAC give the design's records. -/
noncomputable section
namespace Nunatak.Whole
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Labels
open Wire (val fill)
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {L : ℕ} {W : World} {O ω : Type} {RO : O → Type} (e : B32 ≃ F.E) (e' : B32 ≃ M.F)

theorem exact : Exact := by
  intro F M e e' L
  refine ⟨?_, fun K k s => ⟨fun h => seedOf_same e e' (str' := fun l n i => K k (input s l n, i))
    (fun l n hn i hi => dif_pos (And.intro hn hi)) h, rfl⟩⟩
  rintro ⟨s, u | ⟨i, j, t⟩⟩ ⟨s', u' | ⟨i', j', t'⟩⟩ h
  · obtain ⟨a, b⟩ := addr_inj (x := (0, s)) (x' := (0, s')) (u := u) (u' := u') (congrArg (Prod.mk 0) h)
    rw [(Prod.mk.inj a).2, b]
  · exact absurd (congrArg (Prod.mk 0) h).symm (padAddr_ne (0, s', i', j') t' (0, s) u)
  · exact absurd (congrArg (Prod.mk 0) h) (padAddr_ne (0, s, i, j) t (0, s') u')
  · obtain ⟨a, b⟩ := padAddr_inj (x := (0, s, i, j)) (x' := (0, s', i', j')) (t := t) (t' := t') (congrArg (Prod.mk 0) h)
    simp only [Prod.mk.injEq, true_and] at a
    rw [a.1, a.2.1, a.2.2, Fin.ext b]

/-- The seed that bytes give, and the note of a sampler that ran past them. -/
def readSeed (past : Prop) (y : Place → Fin 256) : Seed F M × Prop :=
  (seedOf e e' (streamsOf y), past ∨ ¬ Within e (streamsOf y))
/-- Seeds from calls for their bytes. -/
def fromBytes : (x : O ⊕ Party × Sid) → Prop →
    Prog (O ⊕ Party × Sid) (Two RO fun _ => Place → Fin 256) (Two RO (fun _ => Seed F M) x × Prop)
  | .inl y, f => (·, f) <$> call (R := Two RO fun _ => Place → Fin 256) (.inl y)
  | .inr x, f => readSeed e e' f <$> call (R := Two RO fun _ => Place → Fin 256) (.inr x)
/-- Seeds and pads from calls for all bytes of a key at a name. -/
def fromRaw : (x : (O ⊕ PadAt) ⊕ Party × Sid) → Prop →
    Prog (O ⊕ Party × Sid) (Two RO fun _ => Raw L) (Two (Two RO fun _ => Fin L → Fin 256) (fun _ => Seed F M) x × Prop)
  | .inl (.inl y), f => (·, f) <$> call (R := Two RO fun _ => Raw L) (.inl y)
  | .inl (.inr x), f => (fun v => (v.2 x.2.2.1 x.2.2.2, f)) <$> call (R := Two RO fun _ => Raw L) (.inr (x.1, x.2.1))
  | .inr x, f => (fun v => readSeed e e' f v.1) <$> call (R := Two RO fun _ => Raw L) (.inr x)
/-- The byte game with the hidden seeds and pads read off uniform bytes. A sampler that runs past its bytes counts as a win. -/
def rawGame [EarlyRule] (W : World) (c : Corruption) (C : Wire.Code F M L) (Fw : PairKey → Sid → Wire.Record F M L) (strong : Bool)
    (B : Wire.Forger F M W) : W.Prog Prop :=
  aside (fun _ => unif (Raw L)) ((fun r => r.1 ∨ r.2) <$> (splitProg W c C Fw strong B).serve (fromRaw e e') False)

section Random
variable (g : (x : W.Q) → ω → PMF (W.R x × ω))
/-- The world with uniform pads. -/
abbrev padded (L : ℕ) := under g (keeps (V' := fun _ : PadAt => Fin L → Fin 256) fun _ => unif _)
/-- The host that reads seeds off uniform bytes. -/
abbrev leftRaw (L : ℕ) :=
  under (under (padded g L) (keeps (V' := fun _ : Party × Sid => Place → Fin 256) fun _ => unif _)) (fromBytes e e')
/-- The table of bytes and the table of seeds hold the same pairs, and no sampler ran past its bytes. -/
def HoldsRaw {τ : Type} (T : Pairs F M) (u₁ : Prop × (Party × Sid → Option (Place → Fin 256)) × τ)
    (u₂ : (Party × Sid → Option (Seed F M)) × τ) : Prop :=
  u₁.2.2 = u₂.2 ∧ ¬ u₁.1 ∧ (∀ x, u₂.1 x = (T x).map Prod.snd) ∧ ∀ x, (T x = none → u₁.2.1 x = none) ∧
    ∀ v v', T x = some (v, v') → ∃ y, u₁.2.1 x = some y ∧ Within e (streamsOf y) ∧ v = seedOf e e' (streamsOf y)
theorem under_from {τ : Type} (h : (x : O ⊕ Party × Sid) → τ → PMF (Two RO (fun _ => Place → Fin 256) x × τ)) (past : Prop) (t : τ) :
    (∀ y, under h (fromBytes e e') (.inl y) (past, t) = (h (.inl y) t).map fun r => (r.1, past, r.2)) ∧
      ∀ x, under h (fromBytes e e') (.inr x) (past, t) =
        (h (.inr x) t).map fun r => ((readSeed e e' past r.1).1, (readSeed e e' past r.1).2, r.2) := by
  constructor <;> intro y <;> simp only [under, fromBytes] <;> rw [lawWith_map, lawWith_call, PMF.map_comp] <;> rfl
theorem low_raw (T : Pairs F M) (y : W.Q ⊕ PadAt) (u₁ u₂) (h : HoldsRaw e e' T u₁ u₂) :
    Coupled (fun r r' => r.1 = r'.1 ∧ HoldsRaw e e' T r.2 r'.2) 1 0 (leftRaw e e' g L (.inl y) u₁) (right g F M L (.inl y) u₂) := by
  obtain ⟨past, TB, t⟩ := u₁
  obtain ⟨TS, t'⟩ := u₂
  obtain ⟨a, b⟩ := h
  obtain rfl : t = t' := a
  rw [leftRaw, (under_from e e' _ past _).1, right, under_keeps_inl, under_keeps_inl, PMF.map_comp]
  exact Coupled.map ((Coupled.refl _).mono (fun _ _ r => ⟨by rw [r]; rfl, by rw [r]; rfl, b⟩) le_rfl le_rfl)
theorem seed_raw (x : Party × Sid) (K : Piece) (rq : Request) (T : Pairs F M) (u₁ u₂) (ok : K = 1 → rq.plan.Ok)
    (h : HoldsRaw e e' T u₁ u₂) : Coupled (fun r r' => ∃ T', HoldsRaw e e' T' r.2 r'.2 ∧ Next T T' x K rq r.1 r'.1) 1
      (260 * Rd.eps) (leftRaw e e' g L (.inr x) u₁) (right g F M L (.inr x) u₂) := by
  obtain ⟨past, TB, t⟩ := u₁
  obtain ⟨TS, t'⟩ := u₂
  obtain ⟨a, h1, h2, h3⟩ := h
  obtain rfl : t = t' := a
  dsimp only at h1 h2 h3
  rw [leftRaw, (under_from e e' _ past _).2, right]
  rcases hT : T x with _ | ⟨v, v'⟩
  · rw [under_keeps_none _ _ ((h3 x).1 hT), under_keeps_none _ _ (by rw [h2, hT]; rfl), PMF.map_comp, unif_eq_U, unif_eq_U]
    refine Coupled.map ((near_record e e' ok).mono (fun y v' r =>
      ⟨_, ⟨rfl, fun c => c.elim h1 fun c => c r.1, fun x' => ?_, fun x' => ?_⟩, .inr (.inr ⟨hT, r.2, rfl⟩)⟩) le_rfl le_rfl)
    · dsimp only
      by_cases c : x' = x
      · subst c; simp only [update_self]; rfl
      · exact (@update_of_ne _ _ (_) _ _ c _ _).trans ((h2 x').trans (congrArg _ (update_of_ne c _ _).symm))
    · dsimp only [comp_apply]
      by_cases c : x' = x
      · subst c
        rw [update_self]
        exact ⟨fun c => absurd c (by simp), fun a a' c =>
          ⟨y, @update_self _ _ (_) _ _ _, r.1, (Prod.mk.inj (Option.some.inj c)).1.symm⟩⟩
      · rw [update_of_ne c, @update_of_ne _ _ (_) _ _ c]
        exact h3 x'
  · obtain ⟨y, y1, y2, rfl⟩ := (h3 x).2 v v' hT
    rw [under_keeps_some _ _ y1, PMF.pure_map, under_keeps_some _ _ (by rw [h2, hT]; rfl)]
    exact (Coupled.pure ⟨T, ⟨rfl, fun c => c.elim h1 fun c => c y2, h2, h3⟩, .inr (.inl ⟨hT, rfl⟩)⟩).mono (fun _ _ r => r) le_rfl
      zero_le
theorem raw_split [EarlyRule] (c : Corruption) (C : Wire.Code F M L) (Fw : PairKey → Sid → Wire.Record F M L) (strong : Bool)
    {B : Wire.Forger F M W} {N : ℕ} (hB : ∀ x, (B.rest x).Calls (Wire.back FAsk.isRead) N) (w : ω) :
    mean (lawWith (leftRaw e e' g L) (splitProg W c C Fw strong B) (False, fun _ => none, fun _ => none, w))
        (fun r => ind (r.1 ∨ r.2.1)) ≤
      val (right g F M L) (splitProg W c C Fw strong B) (fun _ => none, fun _ => none, w) ind + N * (197 * (260 * Rd.eps)) := by
  let Bs (T : Pairs F M) (t₁ : ((y : Wire.Hash) → Option y.Reply) × ((y : Call F M) → Option (Call.Reply F M y)) × Prop ×
      (Party × Sid → Option (Place → Fin 256)) × (PadAt → Option (Fin L → Fin 256)) × ω) (t₂ : ((y : Wire.Hash) → Option y.Reply) ×
      ((y : Call F M) → Option (Call.Reply F M y)) × (Party × Sid → Option (Seed F M)) × (PadAt → Option (Fin L → Fin 256)) × ω) :
      Prop := t₁.1 = t₂.1 ∧ t₁.2.1 = t₂.2.1 ∧ HoldsRaw e e' T t₁.2.2 t₂.2.2
  have low : ∀ T y, Calm (under (under (leftRaw e e' g L) (keeps (ν F M))) (keeps Wire.Hash.ν))
      (under (under (right g F M L) (keeps (ν F M))) (keeps Wire.Hash.ν)) (Bs T) (call (.inl (.inl (.inl y)))) := by
    rintro T y ⟨a, b, t₁⟩ ⟨a', b', t₂⟩ ⟨e1, e2, h⟩
    refine Cp.call ?_
    simp only [under_keeps_inl, PMF.map_comp]
    exact Coupled.map ((low_raw e e' g T y _ _ h).mono (fun _ _ r => ⟨r.1, e1, e2, r.2⟩) le_rfl le_rfl)
  let R := Two (Two (Two (Two W.R fun _ : PadAt => Fin L → Fin 256) fun _ : Party × Sid => Seed F M) (Call.Reply F M)) Wire.Hash.Reply
  have k := play_cp (G₁ := under (under (leftRaw e e' g L) (keeps (ν F M))) (keeps Wire.Hash.ν))
    (G₂ := under (under (right g F M L) (keeps (ν F M))) (keeps Wire.Hash.ν)) (Bs := Bs) (δ := 260 * Rd.eps) c C Fw
    (lift := fun | .inl y => call (R := R) (.inl (.inl (.inl (.inl y)))) | .inr y => call (R := R) (.inl (.inr y)))
    (hash := fun y => call (R := R) (.inr y)) (seed := fun p s => call (R := R) (.inl (.inl (.inr (p, s)))))
    (pad := fun p s i j => call (R := R) (.inl (.inl (.inl (.inr (p, s, i, j)))))) ?_ ?_ ?_ (fun T p s i j => low T (.inr (p, s, i, j))) strong hB
    (t₁ := (fun _ => none, fun _ => none, False, fun _ => none, fun _ => none, w))
    (t₂ := (fun _ => none, fun _ => none, fun _ => none, fun _ => none, w))
    ⟨rfl, rfl, rfl, id, fun _ => rfl, fun _ => ⟨fun _ => rfl, fun _ _ h => absurd h (by simp)⟩⟩
  · have := k (fun r => ind (r.1 ∨ r.2.2.2.1)) (fun r => ind r.1) (fun _ => ind_le_one _) fun r r' h =>
      h.elim (fun h => (ind_le_one _).trans (ind_pos h).ge) fun ⟨h, T, t⟩ => ind_mono fun a => h ▸ a.resolve_right t.2.2.2.1
    rw [one_mul] at this
    unfold Wire.val splitProg aside
    simp only [mean_lawWith_map, mean_lawWith_serve]
    exact this
  · rintro T (y | y)
    · exact low T (.inl y)
    rintro ⟨a, b, t₁⟩ ⟨a', b', t₂⟩ ⟨e1, e2, h⟩
    obtain rfl : b = b' := e2
    refine Cp.call (x := Sum.inl (Sum.inr y)) ?_
    rw [under_keeps_inl, under_keeps_inl]
    rcases hy : b y with _ | v
    · rw [under_keeps_none _ _ hy, under_keeps_none _ _ hy, PMF.map_comp, PMF.map_comp]
      exact Coupled.map ((Coupled.refl _).mono (fun _ _ r => ⟨r, e1, by rw [r]; rfl, h⟩) le_rfl le_rfl)
    · rw [under_keeps_some _ _ hy, under_keeps_some _ _ hy, PMF.pure_map, PMF.pure_map]
      exact Coupled.pure ⟨rfl, e1, rfl, h⟩
  · rintro p sd K rq T ⟨a, b, t₁⟩ ⟨a', b', t₂⟩ ok ⟨e1, e2, h⟩
    refine Cp.call (x := Sum.inl (Sum.inl (Sum.inr (p, sd)))) ?_
    simp only [under_keeps_inl, PMF.map_comp]
    exact Coupled.map ((seed_raw e e' g (p, sd) K rq T _ _ ok h).mono (fun _ _ ⟨T', h1, h2⟩ => ⟨T', ⟨e1, e2, h1⟩, h2⟩) le_rfl le_rfl)
  · rintro T y ⟨a, t₁⟩ ⟨a', t₂⟩ ⟨e1, h⟩
    obtain rfl : a = a' := e1
    refine Cp.call (x := Sum.inr y) ?_
    rcases hy : a y with _ | v
    · rw [under_keeps_none _ _ hy, under_keeps_none _ _ hy]
      exact Coupled.map ((Coupled.refl _).mono (fun _ _ r => ⟨r, by rw [r], h⟩) le_rfl le_rfl)
    · rw [under_keeps_some _ _ hy, under_keeps_some _ _ hy]
      exact Coupled.pure ⟨rfl, rfl, h⟩
/-- One table of all bytes is a table of the seeds' bytes beside a table of pads. -/
theorem raw_eager (D : Prog ((W.Q ⊕ PadAt) ⊕ Party × Sid) (Two (Two W.R fun _ => Fin L → Fin 256) fun _ => Seed F M) Prop) (w : ω) :
    val g (aside (fun _ => unif (Raw L)) ((fun r => r.1 ∨ r.2) <$> D.serve (fromRaw e e') False)) w ind =
      mean (lawWith (leftRaw e e' g L) D (False, fun _ => none, fun _ => none, w)) fun r => ind (r.1 ∨ r.2.1) := by
  let φ (A : Party × Sid → Place → Fin 256) (P : PadAt → Fin L → Fin 256) := val g (((((fun r => r.1 ∨ r.2) <$>
    D.serve (fromBytes e e') False).via (fill (fun _ => none) A))).via (fill (fun _ => none) P)) w ind
  have r : (mean (lawWith (leftRaw e e' g L) D (False, fun _ => none, fun _ => none, w)) fun r => ind (r.1 ∨ r.2.1)) =
      val (Wire.both (Wire.both g fun _ : PadAt => unif (Fin L → Fin 256)) fun _ : Party × Sid => unif (Place → Fin 256))
        ((fun r => r.1 ∨ r.2) <$> D.serve (fromBytes e e') False) (fun _ => none, fun _ => none, w) ind := by
    unfold Wire.val
    simp only [mean_lawWith_map, mean_lawWith_serve]
  rw [r, aside, Wire.val_aside, Wire.val_eager, Wire.val_eager]
  simp only [Wire.val_eager]
  rw [mean_comm, ← Wire.mean_table_split φ]
  refine congrArg _ (funext fun T => ?_)
  simp only [φ, via_map, via_serve]
  congr 3
  funext x f
  rcases x with (y | y) | y <;> rfl
end Random

/-- **Uniform bytes give uniform records**, as far as the byte game reads them. -/
theorem raw_le [EarlyRule] (c : Corruption) (C : Wire.Code F M L) (Fw : PairKey → Sid → Wire.Record F M L) (strong : Bool)
    {B : Wire.Forger F M W} {N : ℕ} (hB : ∀ x, (B.rest x).Calls (Wire.back FAsk.isRead) N) :
    W.Pr (rawGame e e' W c C Fw strong B) ≤
      W.Pr (aside (fun _ => unif (Wire.Record F M L)) (Wire.openProg W c C Fw strong B)) + N / 2 ^ 304 := by
  simp only [World.Pr, Wire.pr_val]
  refine toReal_le_add_ofReal (mean_ne_top _ fun _ => Wire.val_le_one _ _ ind_le_one) (by positivity) ?_
  rw [← mean_add_const]
  refine mean_mono _ fun w _ => ?_
  have r : val W.env.answer (aside (fun _ => unif (Wire.Record F M L)) (Wire.openProg W c C Fw strong B)) w ind =
      val (right W.env.answer F M L) (splitProg W c C Fw strong B) (fun _ => none, fun _ => none, w) ind := by
    rw [aside, Wire.val_aside, Wire.val_eager, Wire.val_eager]
    simp only [Wire.val_eager, via_via, Wire.open_fill, ← split_tables]
    rw [Wire.mean_table_split fun A P => val W.env.answer ((splitProg W c C Fw strong B).via (fromTables A P)) w ind, mean_comm]
    rfl
  rw [r, rawGame, raw_eager]
  exact (raw_split e e' W.env.answer c C Fw strong hB w).trans (add_le_add le_rfl (loss_le N 197 le_rfl))
end Nunatak.Whole

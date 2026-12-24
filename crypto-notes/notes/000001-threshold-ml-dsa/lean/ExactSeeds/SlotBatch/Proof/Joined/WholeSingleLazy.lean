import ExactSeeds.SlotBatch.Proof.Joined.WholeSingleCode
import ExactSeeds.SlotBatch.Proof.Joined.KeysEndsTools
import Common.Tools.CoupledDist
/-! # From streams that are read label by label to a uniform table of values -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Whole.Single
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call real)
open SeedEngine.Keyed (fetch)
open Keys (truePoints)
open WholeCounts (isAct Brief brief_asking reads_asking)
open scoped ENNReal

section Tools
variable {Z Q α β σ : Type} {V : Z → Type} {R : Q → Type}
theorem law_fetch (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) : LowerBounds.Exact.law (fetch ν z T) = ro ν z T := by
  refine (Env.law_fixed _ _).trans ?_
  cases e : T z with
  | some v => simp only [fetch, e, ro_some ν e]; rfl
  | none => simp only [fetch, e, ro_none ν e]; rfl
theorem fixed_seq (O : (z : Z) → V z) (p : Prog Z V α) (k : α → Prog Z V β) :
    fixed O (p >>= k) = (fixed O p).bind fun a => fixed O (k a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed O (k a)).symm
  | draw μ f ih => exact (congrArg μ.bind (funext ih)).trans (PMF.bind_bind _ _ _).symm
  | ask c f ih => exact ih _
theorem fixed_map (O : (z : Z) → V z) (p : Prog Z V α) (f : α → β) : fixed O (f <$> p) = (fixed O p).map f := by
  rw [← bind_pure_comp, fixed_seq]; rfl
theorem fixed_serve (O : (z : Z) → V z) (k : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) :
    fixed O (p.serve k s) = lawWith (fun x s => fixed O (k x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw μ f ih => exact congrArg μ.bind (funext fun b => ih b s)
  | ask c f ih => exact (fixed_seq O (k c s) _).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem coupled_support {Rel : α → β → Prop} {P : α → Prop} {p : PMF α} {p' : PMF β} {k ε} (c : Coupled Rel k ε p p')
    (hP : ∀ a ∈ p.support, P a) : Coupled (fun a b => P a ∧ Rel a b) k ε p p' := fun F F' h1 hF => by
  rw [mean_congr p (g' := fun a => if P a then F a else 0) fun a ha => (if_pos (hP a ha)).symm]
  exact c _ F' (fun a => by split; exacts [h1 a, zero_le_one]) fun a b r => by split; exacts [hF a b ⟨‹_›, r⟩, zero_le]
variable [Fintype Z] [∀ c, Fintype (V c)] [∀ c, Nonempty (V c)]
theorem mean_update (c : Z) (g : ((z : Z) → V z) → ℝ≥0∞) :
    mean (unif ((z : Z) → V z)) g = mean (unif (V c)) fun v => mean (unif ((z : Z) → V z)) fun O => g (update O c v) := by
  let e : Equiv.Perm (V c × ((z : Z) → V z)) :=
    ⟨fun z => (z.2 c, update z.2 c z.1), fun z => (z.2 c, update z.2 c z.1), fun z => by simp, fun z => by simp⟩
  have h := mean_unif_equiv e fun z => g z.2
  simp only [mean_unif_prod, mean_const] at h
  exact h.symm
theorem ro_eager (p : Prog Z V α) (φ : α → ℝ≥0∞) (T : Tab V) : mean (lawWith (ro fun c => unif (V c)) p T) (fun r => φ r.1) =
    mean (unif ((z : Z) → V z)) fun O => mean (fixed (fun c => (T c).getD (O c)) p) φ := by
  induction p generalizing T with
  | ret a => simp [lawWith, fixed]
  | draw μ k ih => simp only [lawWith, fixed, mean_bind, ih]; exact mean_comm _ _ _
  | ask c k ih =>
    rw [lawWith, mean_bind]
    cases hT : T c with
    | some v => simp only [ro_some _ hT, mean_pure, fixed, hT, Option.getD_some, ih]
    | none =>
      simp only [ro_none _ hT, mean_map, ih]
      rw [mean_update c]
      refine congrArg _ (funext fun v => congrArg _ (funext fun O => ?_))
      have : (fun x => (update T c (some v) x).getD (O x)) = fun x => (T x).getD (update O c v x) := by
        funext x; by_cases hx : x = c
        · subst hx; simp [hT]
        · simp [hx]
      simp only [fixed, this, hT, Option.getD_none, update_self]
end Tools

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (Y : S.Keyring) (H : Bytes → Out) (C : Finset G.H) (kid : S.Kid) (s : Pair)
/-- The known values after a call. -/
def knownAfter (st : kid.J.State) (k : Known kid) : kid.J.Calls → Known kid
  | .inr (.fix table streams _) => if st.known = none then (table, streams) else k
  | _ => k
abbrev Mid := kid.J.State × Plain Y kid × Known kid × (G.H → G.Wires)
/-- The world of `midway` from its first state on. -/
def mid (c : Handed kid.J) (u : Mid Y kid) : PMF (c.Ans × Mid Y kid) :=
  let y' := pointed kid u.1 u.2.2.2 c.1 c.2
  let known := knownAfter kid u.1 u.2.2.1 c.2
  (lawWith (fillsReal Y C kid known) (asking H C kid (truePoints kid.J kid.pk.1.2 s y') c.2 u.1) u.2.1).map
    fun r => (r.1.1, r.1.2, r.2, known, y')
abbrev Low := (real kid.J.X).σ × Tab (Engine.Hash.Ans (G := G))
/-- The engine and the oracle of runs, with each read of a hidden label as a call. -/
def lower (known : Known kid) : (c : Needs kid) → Low kid → Prog (Use G) Use.Ans (c.Ans × Low kid)
  | .inl (.inl (.fix _)), (e, T) => (fun y => (y.1, y.2, T)) <$> sample ((real kid.J.X).answer (.fix known.1) e)
  | .inl (.inl c), (e, T) => (fun y => (y.1, y.2, T)) <$> sample ((real kid.J.X).answer c e)
  | .inl (.inr z), (e, T) => (fun y => (y.1, e, y.2)) <$> sample (ro G.uniform z T)
  | .inr (_, u), w => if Quiet C u then (·, w) <$> call u else pure (valuesOf known.2 u, w)
abbrev Core := kid.J.State × Low kid × Known kid × (G.H → G.Wires)
def step (c : Handed kid.J) (u : Core kid) : Prog (Use G) Use.Ans (c.Ans × Core kid) :=
  let y' := pointed kid u.1 u.2.2.2 c.1 c.2
  let known := knownAfter kid u.1 u.2.2.1 c.2
  (fun r => (r.1.1, r.1.2, r.2, known, y')) <$>
    (asking H C kid (truePoints kid.J kid.pk.1.2 s y') c.2 u.1).serve (lower C kid known) u.2.1
abbrev values : (l : Use G) → Tab (Use.Ans (G := G)) → PMF (l.Ans × Tab (Use.Ans (G := G))) := ro fun l => unif l.Ans

variable {Y C kid}
/-- The table of values holds what the streams so far give. -/
def Shows (g : Raws Y kid) (V : Tab (Use.Ans (G := G))) : Prop := ∀ l, V l = (g (.inr l)).map (Y.read₂ l)
def Below (u : Plain Y kid) (v : Low kid × Tab (Use.Ans (G := G))) : Prop := v.1 = (u.1, u.2.1) ∧ Shows u.2.2 v.2
/-- The reads of hidden labels. -/
def hiddenRead (C : Finset G.H) : Needs kid → Bool
  | .inl _ => false
  | .inr (_, l) => Quiet C l
variable {δ : ℝ} (near : ∀ u, statDist ((unif (Y.Raw₂ u)).map (Y.read₂ u)) (unif u.Ans) ≤ δ)
include near
theorem lower_near (known : Known kid) (c : Needs kid) (u : Plain Y kid) (v) (b : Below u v) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Below r.2 r'.2) (1 ^ (hiddenRead C c).toNat) ((hiddenRead C c).toNat * .ofReal δ)
      (fillsReal Y C kid known c u) (under values (lower C kid known) c v) := by
  obtain ⟨e, T, g⟩ := u
  obtain ⟨w, V⟩ := v
  obtain ⟨rfl, b⟩ : w = (e, T) ∧ Shows g V := b
  have same {α β β' : Type} {Rel : β → β' → Prop} (p : PMF α) (f : α → β) (f' : α → β') (h : ∀ a, Rel (f a) (f' a)) (n : ℕ) {ε} :
      Coupled Rel (1 ^ n) ε (p.map f) (p.map f') :=
    ((Coupled.refl p).mono (fun a _ e => e ▸ h a) (by simp) zero_le).map
  rcases c with (c | z) | ⟨i, l⟩
  · cases c <;> simp only [fillsReal, under, lower, lawWith_map, lawWith_sample, PMF.map_comp] <;>
      exact same _ _ _ (fun _ => ⟨by first | rfl | trivial, rfl, b⟩) _
  · simp only [fillsReal, under, lower, lawWith_map, lawWith_sample, PMF.map_comp, law_fetch]
    exact same _ _ _ (fun _ => ⟨by first | rfl | trivial, rfl, b⟩) _
  by_cases q : Quiet C l
  swap
  · simp only [fillsReal, Secret, under, lower, q, if_false, lawWith_pure, PMF.pure_map, one_pow]
    exact (Coupled.pure (Rel := fun r r' => r.1 = r'.1 ∧ Below r.2 r'.2) ⟨rfl, rfl, b⟩).mono (fun _ _ => id) le_rfl zero_le
  simp only [fillsReal, Secret, under, lower, if_true, lawWith_map, lawWith_call, PMF.map_comp, law_fetch, hiddenRead, q,
    decide_true, Bool.toNat_true, pow_one, Nat.cast_one, one_mul]
  cases hg : g (.inr l) with
  | some r =>
    rw [ro_some _ hg, values, ro_some _ ((b l).trans (by rw [hg]; rfl)), PMF.pure_map, PMF.pure_map]
    exact (Coupled.pure (Rel := fun r r' => r.1 = r'.1 ∧ Below r.2 r'.2) ⟨rfl, rfl, b⟩).mono (fun _ _ => id) le_rfl zero_le
  | none =>
    rw [ro_none _ hg, values, ro_none _ ((b l).trans (by rw [hg]; rfl)), PMF.map_comp, PMF.map_comp]
    have c := (Coupled.of_statDist (near l)).mono (Rel' := Eq) (fun _ _ => id) le_rfl le_rfl
    rw [← PMF.map_id (unif l.Ans)] at c
    refine (c.of_map.mono (fun r a e => ⟨e, rfl, fun l' => ?_⟩) le_rfl le_rfl).map
    obtain rfl : Y.read₂ l r = a := e
    by_cases d : l' = l
    · subst d; simp
    · simp only [comp_apply, ne_eq, d, not_false_eq_true, update_of_ne, Sum.inr.injEq]
      exact b l'

/-- The two worlds after a call. -/
def Beside (u : Mid Y kid) (v : Core kid × Tab (Use.Ans (G := G))) : Prop :=
  v.1.1 = u.1 ∧ v.1.2.2 = u.2.2 ∧ Below u.2.1 (v.1.2.1, v.2) ∧ Brief u.1
theorem step_near (c : Handed kid.J) (u : Mid Y kid) (v) (b : Beside u v) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Beside r.2 r'.2) (1 ^ (isAct c.2).toNat)
      ((isAct c.2).toNat * ((2 * (G.most + 4 * Γ.N ^ 3 + #G.family) : ℕ) * .ofReal δ)) (mid Y H C kid s c u) (under values (step H C kid s) c v) := by
  obtain ⟨st, w, k⟩ := u
  obtain ⟨⟨st', w', k'⟩, V⟩ := v
  obtain ⟨rfl, rfl, b, br⟩ : st' = st ∧ k' = k ∧ Below w (w', V) ∧ Brief st := b
  have n := reads_asking (H := H) (C := C) (key := truePoints kid.J kid.pk.1.2 s (pointed kid st' k'.2 c.1 c.2)) (o := hiddenRead C)
    (fun _ => rfl) {G.plus} (fun i x U h => mem_singleton.2 (show Quiet C (.seed x U) by simpa [hiddenRead] using h)) c.2 br
  have r := Coupled.run (Inv := fun _ => Below) le_rfl
    (fun x a a' _ _ i => lower_near near (knownAfter kid st' k'.1 c.2) x a a' i) (.of_calls n) b
  have l := lawWith_leaves (brief_asking (H := H) (C := C) (key := truePoints kid.J kid.pk.1.2 s (pointed kid st' k'.2 c.1 c.2)) c.2 br)
    (h := fillsReal Y C kid (knownAfter kid st' k'.1 c.2)) w
  simp only [mid, step, under, lawWith_map, lawWith_serve, PMF.map_comp]
  refine ((coupled_support r l).mono (fun a a' z => ?_) (by simp) (le_of_eq ?_)).map
  · obtain ⟨p, e, _, i⟩ := z
    exact ⟨congrArg Prod.fst e, (congrArg Prod.snd e).symm, rfl, i, p⟩
  · rw [card_singleton, Nat.mul_one, Nat.cast_mul]; ring
end ExactSeeds.SlotBatch.Joined.Proof.Whole.Single

import Nunatak.Engine.Proof.Labels.Link
import Nunatak.Engine.Proof.Labels.Top
import Nunatak.Engine.Proof.Wire.Top
/-! # The PRF term of the byte game from the PRF term of the streams -/
noncomputable section
namespace Nunatak.Engine.Labels
open Classical Finset Function Common Nunatak.Protocol Common.Channels
open Wire (val fill)
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {L : ℕ} {W : World} {ω : Type} (e : B32 ≃ F.E) (e' : B32 ≃ M.F)

/-- Calls for pads and seeds answered from tables. -/
def fromTables (A : Party × Sid → Seed F M) (P : PadAt → Fin L → Fin 256) : (x : (W.Q ⊕ PadAt) ⊕ Party × Sid) →
    W.Prog (Two (Two W.R fun _ => Fin L → Fin 256) (fun _ => Seed F M) x) := fun x =>
  (fill (RO := Two W.R fun _ => Fin L → Fin 256) (fun _ => none) A x).via (fill (fun _ => none) P)
theorem split_tables [EarlyRule] (c : Corruption) (C : Wire.Code F M L) (Fw : PairKey → Sid → Wire.Record F M L) (strong : Bool)
    (B : Wire.Forger F M W) (A : Party × Sid → Seed F M) (P : PadAt → Fin L → Fin 256) :
    (splitProg W c C Fw strong B).via (fromTables A P) =
      aside (ν F M) (aside Wire.Hash.ν (Wire.fixedBody c C Fw A P strong B)) := by
  unfold splitProg Wire.fixedBody
  dsimp only
  rw [Wire.via_aside, Wire.via_aside, Wire.play_via]
  congr 3
  funext y; rcases y with y | y <;> rfl

/-! ## Under a keyed function -/
theorem fixed_le (g : (x : W.Q) → ω → PMF (W.R x × ω)) (G : PairKey → Bytes × ℕ → Fin 256) (k : Party → PairKey)
    (D : Prog ((W.Q ⊕ PadAt) ⊕ Party × Sid) (Two (Two W.R fun _ => Fin L → Fin 256) fun _ => Seed F M) Prop) (w : ω) :
    val g (D.via (fromTables (fun x => design e e' G (k x.1) x.2) fun x t => G (k x.1) (input x.2.1 (.pad x.2.2.1) x.2.2.2, t.val))) w ind ≤
      val g (((toStreams e e' D).via padReads).via (fill (fun _ => none) fun x => G (k x.1) x.2)) w ind := by
  let g' := fun (x : (W.Q ⊕ PadAt) ⊕ Party × Bytes × ℕ) (t : ω) =>
    lawWith g ((padReads (L := L) x).via (fill (fun _ => none) fun x => G (k x.1) x.2)) t
  have bytes : ∀ (n : ℕ) (a : Fin n → Party × Bytes × ℕ) (t : ω),
      lawWith g' (each n fun j => call (R := Two (Two W.R fun _ => Fin L → Fin 256) fun _ => Fin 256) (.inr (a j))) t =
        .pure (fun j => G (k (a j).1) (a j).2, t) := fun n a t => by
    rw [← lawWith_via, via_each]
    exact congrArg (lawWith g · t) (each_pure fun j => G (k (a j).1) (a j).2)
  have := run_until (h := fun x t => lawWith g (fromTables (fun x => design e e' G (k x.1) x.2)
      (fun x t => G (k x.1) (input x.2.1 (.pad x.2.2.1) x.2.2.2, t.val)) x) t) (h' := under g' (answer e e'))
    (Inv := fun s (t : Prop × ω) => s = t.2) (Bad := fun t : Prop × ω => t.1) ?_ ?_ D (s := w) (t := (False, w)) rfl
    (fun r => ind r.1) (fun r => ind (r.1 ∨ r.2.1)) (fun _ => ind_le_one _)
    fun r r' h => h.elim (fun h => (ind_le_one _).trans (ind_pos (.inr h)).ge) fun h => ind_mono fun a => .inl (h ▸ a)
  · unfold Wire.val
    rw [via_via, lawWith_via, lawWith_via]
    simp only [toStreams, mean_lawWith_map, mean_lawWith_serve]
    simpa using this
  · rintro (y | x) ⟨past, t⟩ b r hr
    · rw [under_answer_inl] at hr
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact b
    · rw [under_answer_inr] at hr
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact .inl b
  · rintro ((y | ⟨p, s, i, j⟩) | ⟨p, sd⟩) w ⟨past, w'⟩ (rfl : w = w')
    · rw [under_answer_inl, ← PMF.map_id (lawWith g _ _)]
      exact Coupled.map ((Coupled.refl _).mono (fun _ _ r => .inr ⟨by rw [r]; rfl, by rw [r]; rfl⟩) le_rfl le_rfl)
    · have : g' (.inl (.inr (p, s, i, j))) w = .pure (fun t => G (k p) (input s (.pad i) j, t.val), w) := by
        simp only [g', padReads]
        rw [via_each]
        exact congrArg (lawWith g · w) (each_pure fun t : Fin L => G (k p) (input s (.pad i) j, t.val))
      rw [under_answer_inl, this, PMF.pure_map]
      exact Coupled.pure (.inr ⟨rfl, rfl⟩)
    · rw [under_answer_inr, bytes, PMF.pure_map]
      exact Coupled.pure ((record_design e e' G (k p) (p, sd) past).imp_right fun c => ⟨c, rfl⟩)

/-! ## Under a random function -/
/-- The call for a byte of a pad. -/
def padAddr (x : PadAt) (t : ℕ) : Party × Bytes × ℕ := (x.1, input x.2.1 (.pad x.2.2.1) x.2.2.2, t)
theorem padAddr_inj {x x' : PadAt} {t t' : ℕ} (h : padAddr x t = padAddr x' t') : x = x' ∧ t = t' := by
  obtain ⟨p, s, i, j⟩ := x
  obtain ⟨p', s', i', j'⟩ := x'
  simp only [padAddr, Prod.mk.injEq] at h
  obtain ⟨a, b, c⟩ := input_inj (by omega) (by omega) h.2.1
  exact ⟨by rw [h.1, a, Label.pad.inj b, Fin.ext c], h.2.2⟩
theorem padAddr_ne (x : PadAt) (t : ℕ) (x' : Party × Sid) (u : Place) : padAddr x t ≠ addr x' u := fun h => by
  obtain ⟨l, n, i⟩ := u
  simp only [padAddr, addr, Prod.mk.injEq] at h
  have := items_le l
  obtain ⟨-, rfl, -⟩ := input_inj (by omega) (by omega) h.2.1
  exact n.elim0
/-- The solver's state and the tables of uniform seeds and pads hold the same pairs and the same pads. -/
def HoldsW (T : Pairs F M) (u₁ : Prop × (Party × Bytes × ℕ → Option (Fin 256)) × ω)
    (u₂ : (Party × Sid → Option (Seed F M)) × (PadAt → Option (Fin L → Fin 256)) × ω) : Prop :=
  Holds e e' u₁ (u₂.1, u₂.2.2) T ∧ ∀ x (t : Fin L), u₁.2.1 (padAddr x t) = (u₂.2.1 x).map (· t)
section Random
variable (g : (x : W.Q) → ω → PMF (W.R x × ω))
/-- The solver's host under random bytes. -/
abbrev left (L : ℕ) := under (fun x t => lawWith (under g (keeps (V' := fun _ : Party × Bytes × ℕ => Fin 256) fun _ => unif _))
  (padReads (L := L) x) t) (answer e e')
/-- The host of uniform pads and seeds. -/
abbrev right (F : Field₂) (M : EtaMac) (L : ℕ) := under (under g (keeps (V' := fun _ : PadAt => Fin L → Fin 256) fun _ => unif _))
  (keeps (V' := fun _ : Party × Sid => Seed F M) fun _ => unif _)
theorem low_cp (T : Pairs F M) (y : W.Q ⊕ PadAt) (u₁ u₂) (h : HoldsW e e' T u₁ u₂) :
    Coupled (fun r r' => r.1 = r'.1 ∧ HoldsW e e' T r.2 r'.2) 1 0 (left e e' g L (.inl y) u₁) (right g F M L (.inl y) u₂) := by
  obtain ⟨past, TB, w⟩ := u₁
  obtain ⟨TS, TP, w'⟩ := u₂
  obtain ⟨⟨a, b⟩, hp⟩ := h
  obtain rfl : w = w' := a
  dsimp only at hp
  rw [left, under_answer_inl, right, under_keeps_inl]
  rcases y with y | x
  · simp only [padReads, lawWith_call, under_keeps_inl, PMF.map_comp]
    exact Coupled.map ((Coupled.refl _).mono (fun _ _ r => ⟨by rw [r]; rfl, ⟨by rw [r]; rfl, b⟩, hp⟩) le_rfl le_rfl)
  have pr : padReads (RO := W.R) (L := L) (.inl (.inr x)) =
      each L fun t => call (R := Two W.R fun _ => Fin 256) (.inr (padAddr x t.val)) := rfl
  rw [pr]
  rcases hx : TP x with _ | v
  · obtain ⟨put, p1, p2, p3⟩ := each_new g (a := fun t : Fin L => padAddr x t.val) (T := TB)
      (fun t t' c => Fin.ext (padAddr_inj c).2) (fun t => by rw [hp, hx]; rfl) w
    rw [p3, under_keeps_none _ _ hx, PMF.map_comp, PMF.map_comp, unif_eq_U]
    refine Coupled.map ((Coupled.refl _).mono (fun v _ r => r ▸ ⟨rfl, ⟨rfl, b.1, b.2.1, fun x' => ?_⟩, fun x' t => ?_⟩) le_rfl le_rfl)
    · have far : ∀ u, put v (addr x' u) = TB (addr x' u) := fun u => p2 _ _ fun t c => padAddr_ne _ _ _ _ c.symm
      exact ⟨fun t u => (far u).trans ((b.2.2 x').1 t u), fun a a' t => ((b.2.2 x').2 a a' t).imp fun y' t' =>
        ⟨fun u => (far u).trans (t'.1 u), t'.2⟩⟩
    · dsimp only [comp_apply]
      by_cases c : x' = x
      · subst c; rw [p1]; simp only [update_self]; rfl
      · exact (p2 _ _ fun t' c' => c (padAddr_inj c').1).trans ((hp x' t).trans (congrArg _ (@update_of_ne _ _ (_) _ _ c _ _).symm))
  · rw [each_old g _ (y := v) (fun t => by rw [hp, hx]; rfl), under_keeps_some _ _ hx, PMF.pure_map, PMF.pure_map]
    exact Coupled.pure ⟨rfl, ⟨rfl, b⟩, hp⟩
theorem seed_cp (x : Party × Sid) (K : Piece) (rq : Request) (T : Pairs F M) (u₁ u₂) (ok : K = 1 → rq.plan.Ok)
    (h : HoldsW e e' T u₁ u₂) : Coupled (fun r r' => ∃ T', HoldsW e e' T' r.2 r'.2 ∧ Next T T' x K rq r.1 r'.1) 1 (260 * Rd.eps)
      (left e e' g L (.inr x) u₁) (right g F M L (.inr x) u₂) := by
  obtain ⟨past, TB, w⟩ := u₁
  obtain ⟨TS, TP, w'⟩ := u₂
  have k := seed_step e e' g x K rq past TB TS T w w' ok h.1
  have l : left e e' g L (.inr x) (past, TB, w) =
      under (under g (keeps (V' := fun _ : Party × Bytes × ℕ => Fin 256) fun _ => unif _)) (answer e e') (.inr x) (past, TB, w) := by
    rw [left, under_answer_inr, under_answer_inr, ← lawWith_via, via_each]; rfl
  have r : right g F M L (.inr x) (TS, TP, w') = (under g (keeps (V' := fun _ : Party × Sid => Seed F M) fun _ => unif _) (.inr x)
      (TS, w')).map fun r => (r.1, r.2.1, TP, r.2.2) := by
    rcases hx : TS x with _ | v
    · rw [right, under_keeps_none _ _ hx, under_keeps_none _ _ hx, PMF.map_comp]; rfl
    · rw [right, under_keeps_some _ _ hx, under_keeps_some _ _ hx, PMF.pure_map]
  rw [l, r, ← PMF.map_id (under _ (answer e e') _ _)]
  exact Coupled.map (k.mono (fun a b ⟨⟨T', h1, h2⟩, h3⟩ => ⟨T', ⟨h1, fun y t =>
    (h3 _ fun u => padAddr_ne _ _ _ _).trans (h.2 y t)⟩, h2⟩) le_rfl le_rfl)
theorem random_split [EarlyRule] (c : Corruption) (C : Wire.Code F M L) (Fw : PairKey → Sid → Wire.Record F M L) (strong : Bool)
    {B : Wire.Forger F M W} {N : ℕ} (hB : ∀ x, (B.rest x).Calls (Wire.back FAsk.isRead) N) (w : ω) :
    mean (lawWith (left e e' g L) (splitProg W c C Fw strong B) (False, fun _ => none, w)) (fun r => ind (r.1 ∨ r.2.1)) ≤
      val (right g F M L) (splitProg W c C Fw strong B) (fun _ => none, fun _ => none, w) ind + N * (197 * (260 * Rd.eps)) := by
  let Bs (T : Pairs F M) (t₁ : ((y : Wire.Hash) → Option y.Reply) × ((y : Call F M) → Option (Call.Reply F M y)) × Prop ×
      (Party × Bytes × ℕ → Option (Fin 256)) × ω) (t₂ : ((y : Wire.Hash) → Option y.Reply) ×
      ((y : Call F M) → Option (Call.Reply F M y)) × (Party × Sid → Option (Seed F M)) × (PadAt → Option (Fin L → Fin 256)) × ω) :
      Prop := t₁.1 = t₂.1 ∧ t₁.2.1 = t₂.2.1 ∧ HoldsW e e' T t₁.2.2 t₂.2.2
  have low : ∀ T y, Calm (under (under (left e e' g L) (keeps (ν F M))) (keeps Wire.Hash.ν))
      (under (under (right g F M L) (keeps (ν F M))) (keeps Wire.Hash.ν)) (Bs T) (call (.inl (.inl (.inl y)))) := by
    rintro T y ⟨a, b, t₁⟩ ⟨a', b', t₂⟩ ⟨e1, e2, h⟩
    refine Cp.call ?_
    simp only [under_keeps_inl, PMF.map_comp]
    exact Coupled.map ((low_cp e e' g T y _ _ h).mono (fun _ _ r => ⟨r.1, e1, e2, r.2⟩) le_rfl le_rfl)
  let R := Two (Two (Two (Two W.R fun _ : PadAt => Fin L → Fin 256) fun _ : Party × Sid => Seed F M) (Call.Reply F M)) Wire.Hash.Reply
  have k := play_cp (G₁ := under (under (left e e' g L) (keeps (ν F M))) (keeps Wire.Hash.ν))
    (G₂ := under (under (right g F M L) (keeps (ν F M))) (keeps Wire.Hash.ν)) (Bs := Bs) (δ := 260 * Rd.eps) c C Fw
    (lift := fun | .inl y => call (R := R) (.inl (.inl (.inl (.inl y)))) | .inr y => call (R := R) (.inl (.inr y)))
    (hash := fun y => call (R := R) (.inr y)) (seed := fun p s => call (R := R) (.inl (.inl (.inr (p, s)))))
    (pad := fun p s i j => call (R := R) (.inl (.inl (.inl (.inr (p, s, i, j)))))) ?_ ?_ ?_ (fun T p s i j => low T (.inr (p, s, i, j))) strong hB
    (t₁ := (fun _ => none, fun _ => none, False, fun _ => none, w)) (t₂ := (fun _ => none, fun _ => none, fun _ => none, fun _ => none, w))
    ⟨rfl, rfl, ⟨rfl, id, fun _ => rfl, fun _ => ⟨fun _ _ => rfl, fun _ _ h => absurd h (by simp)⟩⟩, fun _ _ => rfl⟩
  · have := k (fun r => ind (r.1 ∨ r.2.2.2.1)) (fun r => ind r.1) (fun _ => ind_le_one _) fun r r' h =>
      h.elim (fun h => (ind_le_one _).trans (ind_pos h).ge) fun ⟨h, T, t⟩ => ind_mono fun a => h ▸ a.resolve_right t.2.2.1.2.1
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
    exact Coupled.map ((seed_cp e e' g (p, sd) K rq T _ _ ok h).mono (fun _ _ ⟨T', h1, h2⟩ => ⟨T', ⟨e1, e2, h1⟩, h2⟩) le_rfl le_rfl)
  · rintro T y ⟨a, t₁⟩ ⟨a', t₂⟩ ⟨e1, h⟩
    obtain rfl : a = a' := e1
    refine Cp.call (x := Sum.inr y) ?_
    rcases hy : a y with _ | v
    · rw [under_keeps_none _ _ hy, under_keeps_none _ _ hy]
      exact Coupled.map ((Coupled.refl _).mono (fun _ _ r => ⟨r, by rw [r], h⟩) le_rfl le_rfl)
    · rw [under_keeps_some _ _ hy, under_keeps_some _ _ hy]
      exact Coupled.pure ⟨rfl, rfl, h⟩
end Random

theorem wireLabelled : WireLabelled := by
  intro _ W F M L C e e' G strong c B N hB Fw
  have keyed : W.env.Pr (Prod.fst <$> (Wire.openProg W c C Fw strong B).serve (underKeys Fw) fun _ => none) ≤
      W.env.Pr (Prod.fst <$> ((toStreams e e' (splitProg W c C Fw strong B)).via padReads).serve (underKeys G) fun _ => none) := by
    simp only [Wire.pr_val, Wire.val_underKeys]
    refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => Wire.val_le_one _ _ ind_le_one) ?_
    refine mean_mono _ fun w _ => mean_mono _ fun k _ => ?_
    rw [Wire.open_fill, ← split_tables]
    exact fixed_le e e' _ G k _ w
  have random : W.env.Pr (aside (fun _ => unif (Fin 256)) ((toStreams e e' (splitProg W c C Fw strong B)).via padReads)) ≤
      W.env.Pr (aside (fun _ => unif (Wire.Record F M L)) (Wire.openProg W c C Fw strong B)) + N / 2 ^ 304 := by
    simp only [Wire.pr_val]
    refine toReal_le_add_ofReal (mean_ne_top _ fun _ => Wire.val_le_one _ _ ind_le_one) (by positivity) ?_
    rw [← mean_add_const]
    refine mean_mono _ fun w _ => ?_
    have r : val W.env.answer (aside (fun _ => unif (Wire.Record F M L)) (Wire.openProg W c C Fw strong B)) w ind =
        val (right W.env.answer F M L) (splitProg W c C Fw strong B) (fun _ => none, fun _ => none, w) ind := by
      rw [aside, Wire.val_aside, Wire.val_eager, Wire.val_eager]
      simp only [Wire.val_eager, via_via, Wire.open_fill, ← split_tables]
      rw [Wire.mean_table_split fun A P => val W.env.answer ((splitProg W c C Fw strong B).via (fromTables A P)) w ind, mean_comm]
      rfl
    rw [r, aside, Wire.val_aside]
    refine le_trans (le_of_eq ?_) ((random_split e e' W.env.answer c C Fw strong hB w).trans (add_le_add le_rfl (loss_le N 197 le_rfl)))
    unfold Wire.val
    rw [lawWith_via]
    simp only [toStreams, mean_lawWith_map, mean_lawWith_serve]
  unfold prfMany
  linarith
theorem boundedKmac_of (h : Wire.Bounded) : BoundedKmac := by
  intro _ H expandA F M L C e e' strong c B n q b hn hb W Fw
  have a := h H expandA F M L C Fw strong c B n q b hn hb
  have k := wireLabelled W F M L C e e' kmac strong c B b.reads fun x => (hb x).2.2.2.2.1
  dsimp only at a k
  rw [show Wire.seeds Fw = design e e' kmac from rfl] at a
  linarith
end Nunatak.Engine.Labels

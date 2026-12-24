import LowerBounds.Copies.Proof.OracleLazy
import LowerBounds.Copies.Proof.Recovery
/-! # The network with its oracle is one signer

The signer keeps the table of the oracle's values that were read. At a new point the challenge is a fresh draw. -/
noncomputable section
namespace LowerBounds.Copies
open Classical Common LowerBounds.Leak Function
open scoped ENNReal NNReal
variable {Ω K ι St In Out : Type} {ℓ P : ℕ} (S : Hashed Ω K ι St In Out ℓ P) (s : Vec ℓ ℤ)
  (A : List (Entry Out ℓ P) → In)

namespace Hashed
/-- The steps that are left, the configuration, the table, and an attempt that waits for its challenge. -/
abbrev Whole (ι St Out : Type) (ℓ P : ℕ) :=
  ℕ × Config ι St (Entry Out ℓ P) × Table P × Option (St × Out × Vec ℓ ℤ × List (Fin P) × Fin P)

def after (x : Config ι St (Entry Out ℓ P)) (r : St × Entry Out ℓ P) : Config ι St (Entry Out ℓ P) :=
  (update x.1 (S.who x.2.length) r.1, x.2 ++ [r.2])

/-- The program that runs next. -/
def next (x : Config ι St (Entry Out ℓ P)) := S.act x.2.length (x.1 (S.who x.2.length)) (A x.2)

def seek : ℕ → Config ι St (Entry Out ℓ P) → Table P → PMF (Vec ℓ ℤ × Whole ι St Out ℓ P)
  | 0, x, T => PMF.pure (0, 0, x, T, none)
  | m + 1, x, T => (lazily S.chal (S.next A x) T).bind fun r => match r.1.1.2.2 with
    | none => seek m (S.after x (r.1.1.1, (r.1.1.2.1, none), r.1.2, none)) r.2
    | some (y, p) => PMF.pure (y, m, x, r.2, some (r.1.1.1, r.1.1.2.1, y, r.1.2, p))

def whole : Signer (Whole ι St Out ℓ P) (Vec ℓ ℤ) Leak.Poly where
  draw w := S.seek A w.1 w.2.1 w.2.2.1
  learn w c := match w.2.2.2 with
    | none => w
    | some (st, o, y, l, p) => (w.1, S.after w.2.1 (S.learn st c, (o, some (c, y + scale c s)), l, some p),
        update w.2.2.1 p (some c), none)

theorem seek_square {v : ℝ≥0} {η B : ℕ} (h : S.Short v η B) (k : Fin (ℓ * 256)) :
    ∀ m x T, Common.mean (S.seek A m x T) (fun p => .ofReal ((p.1 k : ℝ) ^ 2)) ≤ v
  | 0, x, T => by simp [seek]
  | m + 1, x, T => by
    let g : (St × Out × Option (Vec ℓ ℤ × Fin P)) × List (Fin P) → ℝ≥0∞ := fun r =>
      (r.1.2.2.elim 0 fun a => .ofReal ((a.1 k : ℝ) ^ 2)) + v * ind (r ∈ {r | r.1.2.2.isSome}ᶜ)
    calc _ ≤ Common.mean (lazily S.chal (S.next A x) T) fun r => fill S.chal r.2 fun _ => g r.1 := by
          rw [seek, mean_bind]
          refine mean_mono fun r _ => ?_
          rw [fill_const]
          rcases r with ⟨⟨⟨st, o, _ | ⟨y, p⟩⟩, l⟩, T'⟩
          · simpa [g, ind] using seek_square h k m _ _
          · simp [g, ind]
      _ ≤ fill S.chal T fun _ => v := by
          rw [← fill_logged S.chal (S.next A x) T fun _ => g]
          refine fill_mono _ _ fun H _ => ?_
          rw [mean_add, mean_mul, ← prob_eq]
          refine (add_le_add_left (h.square H _ _ _ k) _).trans ?_
          rw [next, ← mul_add, prob_compl, mul_one]
      _ = v := fill_const _ _ _

theorem responses_after (x : Config ι St (Entry Out ℓ P)) (st : St) (o : Out) (a : Option (Leak.Poly × Vec ℓ ℤ))
    (l : List (Fin P) × Option (Fin P)) :
    responses (S.after x (st, (o, a), l)).2 = responses x.2 ++ a.toList := by
  cases a <;> simp [responses, samples, after, List.filterMap_append]

theorem used_after (x : Config ι St (Entry Out ℓ P)) (r : St × Entry Out ℓ P) :
    used (S.after x r).2 = used x.2 ++ (r.2.2.1 ++ r.2.2.2.toList) := by simp [used, after]

/-- The result of a step under the oracle `H`. -/
def result (H : Fin P → Leak.Poly) (r : (St × Out × Option (Vec ℓ ℤ × Fin P)) × List (Fin P)) : St × Entry Out ℓ P :=
  match r.1.2.2 with
  | none => (r.1.1, (r.1.2.1, none), r.2, none)
  | some (y, p) => (S.learn r.1.1 (H p), (r.1.2.1, some (H p, y + scale (H p) s)), r.2, some p)

theorem run_succ (H : Fin P → Leak.Poly) (m : ℕ) (x : Config ι St (Entry Out ℓ P)) : (S.net s H).run A (m + 1) x =
    (logged H (S.next A x)).bind fun r => (S.net s H).run A m (S.after x (S.result s H r)) := by
  simp only [Net.run, Net.tick, net, PMF.bind_map, PMF.map_comp]
  rfl

/-- The event of the recovery bound, `Q` responses in all. -/
def Bad (E : Set (List (Leak.Poly × Vec ℓ ℤ))) (Q : ℕ) : Set (Config ι St (Entry Out ℓ P)) :=
  {x | Q ≤ (responses x.2).length ∧ Fresh Q x.2 ∧ (responses x.2).take Q ∈ E}

theorem couple {v : ℝ≥0} {η B : ℕ} (h : S.Short v η B) (E : Set (List (Leak.Poly × Vec ℓ ℤ))) :
    ∀ m x (T : Table P) Q, (∀ p, T p ≠ none → p ∈ used x.2) →
    fill S.chal T (fun H => ((S.net s H).run A m x).toOuterMeasure (Bad E ((responses x.2).length + Q))) ≤
      ((S.whole s A).run S.chal Q (m, x, T, none)).toOuterMeasure {L : List (Vec ℓ ℤ × Leak.Poly) |
        responses x.2 ++ Leak.shown (fun y : Vec ℓ ℤ => y) s L ∈ E ∧ ∀ p ∈ L, size p.1 ≤ B}
  | m, x, T, 0, _ => by
    rw [show (S.whole s A).run S.chal 0 (m, x, T, none) = PMF.pure [] from rfl, prob_eq, mean_pure,
      ← fill_const S.chal T (ind _)]
    refine fill_mono _ _ fun H _ => ?_
    rw [prob_eq, ← mean_const ((S.net s H).run A m x) (ind _)]
    refine mean_mono fun x' hx' => ind_mono fun hx => ?_
    obtain ⟨t, ht⟩ := (((S.net s H).prefix_of_run A m x x' hx').map Prod.fst).filterMap Prod.snd
    have : (responses x'.2).take (responses x.2).length = responses x.2 := by
      unfold responses samples; rw [← ht]; simp
    simpa [this, Leak.shown] using hx.2.2
  | 0, x, T, Q + 1, _ => by
    refine le_trans (fill_mono _ _ fun H _ => ?_) ((fill_const S.chal T 0).le.trans zero_le)
    rw [Net.run, prob_eq, mean_pure]
    simp [ind, Bad]
  | m + 1, x, T, Q + 1, hT => by
    let g : (Fin P → Leak.Poly) → (St × Out × Option (Vec ℓ ℤ × Fin P)) × List (Fin P) → ℝ≥0∞ := fun H r =>
      if ∀ a ∈ r.1.2.2, size a.1 ≤ B then ((S.net s H).run A m (S.after x (S.result s H r))).toOuterMeasure
        (Bad E ((responses x.2).length + (Q + 1))) else 0
    have h1 : fill S.chal T (fun H => ((S.net s H).run A (m + 1) x).toOuterMeasure
        (Bad E ((responses x.2).length + (Q + 1)))) ≤
        fill S.chal T fun H => Common.mean (logged H (S.next A x)) (g H) := fill_mono _ _ fun H _ => by
      rw [run_succ, prob_bind]
      exact mean_mono fun r hr => (if_pos (h.nonce H _ _ _ r hr)).ge
    refine h1.trans ?_
    rw [fill_logged, Capped.signer_succ]
    change _ ≤ ((S.seek A (m + 1) x T).bind _).toOuterMeasure _
    rw [seek, PMF.bind_bind, prob_bind]
    refine mean_mono fun r hr => ?_
    have hT' : ∀ p, r.2 p ≠ none → p ∈ used x.2 ∨ p ∈ r.1.2 := fun p hp =>
      (mem_lazily _ _ _ r hr p hp).imp_left (hT p)
    rcases r with ⟨⟨⟨st, o, _ | ⟨y, p⟩⟩, l⟩, T'⟩
    · have := couple h E m (S.after x (st, (o, none), l, none)) T' (Q + 1) fun p hp => by
        simpa [used_after] using hT' p hp
      rw [responses_after, Capped.signer_succ, Option.toList_none, List.append_nil] at this
      exact le_trans (fill_mono _ _ fun H _ => (if_pos (by simp)).le) this
    by_cases hy : size y ≤ B
    swap
    · exact le_trans (fill_mono _ _ fun H _ => (if_neg (by simpa using hy)).le) ((fill_const _ _ 0).le.trans zero_le)
    by_cases hp : T' p = none
    swap
    · refine le_trans (fill_mono _ _ fun H _ => (if_pos (by simpa using hy)).le.trans ?_)
        ((fill_const _ _ 0).le.trans zero_le)
      rw [prob_eq, ← mean_const ((S.net s H).run A m _) 0]
      refine mean_mono fun x' hx' => (if_neg fun hx => ?_).le
      have := hx.2.1 x.2 _ ((S.net s H).prefix_of_run A m _ x' hx') (by omega) p rfl
      exact (hT' p hp).elim this.2 this.1
    simp only [PMF.pure_bind]
    rw [fill_new _ hp, prob_bind]
    refine mean_mono fun c _ => ?_
    have := couple h E m (S.after x (S.learn st c, (o, some (c, y + scale c s)), l, some p)) (update T' p (some c)) Q
      fun p' hp' => by
        by_cases e : p' = p
        · simp [used_after, e]
        · have := hT' p' (by simpa [e] using hp')
          simp only [used_after, List.mem_append]; tauto
    rw [responses_after] at this
    rw [PMF.toOuterMeasure_map_apply]
    refine le_trans (fill_mono _ _ fun H hH => (if_pos (by simpa using hy)).le.trans (le_of_eq ?_))
      (this.trans (le_of_eq ?_))
    · simp only [result, hH p c (by simp), List.length_append, Option.toList_some, List.length_singleton]
      rw [add_assoc, add_comm 1 Q]
    · congr 1; ext L
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Option.toList_some, List.map_cons, List.append_assoc,
        List.singleton_append, List.forall_mem_cons, hy, Leak.shown, true_and]
end Hashed

theorem oracleRecovery : OracleRecovery := by
  intro Ω K ι St In Out ℓ P Q n η B v ε est S A h hC
  rw [Hashed.play, prob_bind, ← mean_const S.start ε]
  refine mean_mono fun ω _ => ?_
  have h1 := S.couple (S.key ω) (fun h => A (S.record ω) (h.map Prod.fst)) h {V | est V ≠ S.key ω} n (S.first ω, [])
    (fun _ => none) Q (by simp)
  have h2 := hC _ _ (S.whole (S.key ω) fun h => A (S.record ω) (h.map Prod.fst))
    (n, (S.first ω, []), fun _ => none, none) (fun y => y) (S.key ω) (h.key ω) fun w k => S.seek_square _ h k _ _ _
  refine le_trans (le_of_eq ?_) (h1.trans (le_trans (le_of_eq ?_) h2))
  · rw [prob_bind, fill]
    refine congrArg _ (funext fun H => ?_)
    rw [PMF.toOuterMeasure_map_apply]
    congr 1; ext x; simp [Hashed.Bad, responses, samples]
  · congr 1
end LowerBounds.Copies

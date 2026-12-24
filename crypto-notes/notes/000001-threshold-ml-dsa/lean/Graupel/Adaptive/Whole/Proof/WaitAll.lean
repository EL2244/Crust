import Graupel.Adaptive.Whole.Proof.WaitServe
import Graupel.Proof.UpMoreFive
/-! # The hop Waits -/
noncomputable section
namespace Graupel.Falls.Wide
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (n N : ℕ) (rel : Bool)

theorem table_countable : ∀ z : Table', Countable z.Ans
  | .top z => Up.Sums.top_countable z
  | .own (.inl _) | .coin _ | .fresh _ => inferInstanceAs (Countable Dig)
  | .own (.inr _) => inferInstanceAs (Countable (Dig × Rounded))
  | .seal _ => inferInstanceAs (Countable (Dig × Dig × Rounded))
  | .gate _ => inferInstanceAs (Countable Seed)
  | .pad _ => inferInstanceAs (Countable Pads)
  | .place ⟨_, _, u, _⟩ | .prf _ (.coins _ _ u _) => by cases u <;> exact Finite.to_countable
  | .prf _ (.pad _ _ k _) => by cases k <;> exact Finite.to_countable
  | .prf _ (.gate ..) => inferInstanceAs (Countable Key)
namespace Wait
variable (g g' : (z : Table') → z.Ans)
def boxL : Up.Fix Unit Sealed Bool := .on (gBox g) (pure ((), .start _, fun _ => none)) (Commit.lastHost _) fun b s => pure (b && !s.1.clash)
def boxR : Up.Fix Unit TossReply Bool := .on (V := fun _ : Toss => Digest) (fun z => g (.coin z)) (pure ((), .start coins))
  (Toss.host coins call none) fun b s => pure (b && @decide (s.bad → s.hit) (propDecidable _))
theorem pure_le {b b' : Bool} (h : b → b') : (PMF.pure b : PMF Bool) true ≤ PMF.pure b' true := by
  cases b; exacts [by simp, by rw [h rfl]]
theorem val_map' {Q τ α β : Type} {R : Q → Type} {H : (x : Q) → τ → PMF (R x × τ)} {p : Prog Q R α} {d} (h : Draws H p d) (f : α → β)
    (fin : β → τ → ℝ≥0∞) (t) : Hop.val H fin (f <$> p) t = avg d fun a => fin (f a) t := by
  unfold Hop.val; rw [h.seqMap, avg_bind]; simp only [avg_pure]; rfl
theorem worth (hn : 1 ≤ n) (B) : ((boxL g).under (committed F n N rel) (gLeft g g')).worth B ≤
    ((boxR g).under (tossing F n N rel) (gRight g g')).worth B := by
  have finL (o κ m a t) : ((boxL g).under (committed F n N rel) (gLeft g g')).fin o ((κ, m, a), t) =
      avg (fixed g (Up.forges κ.1.table tp o (if rel then m.freed else m.mus))) fun b =>
        PMF.pure ((b && decide (¬ m.bad ∧ ¬ m.book.bad ∧ True)) && !t.1.clash) true := by
    refine (val_map' (d_forges (givesL g g') _ _ _) _ (boxL g).fin t).trans (congrArg (avg _) (funext fun b => ?_))
    show PMF.pure _ true = _; congr!
  have finR (o κ m b r) : ((boxR g).under (tossing F n N rel) (gRight g g')).fin o ((κ, m, b), r) =
      avg (fixed g (Up.forges κ.1.table tp o (if rel then m.freed else m.mus))) fun c =>
        PMF.pure ((c && decide (¬ m.bad ∧ ¬ m.book.bad ∧ ¬ b.seals.clash ∧ ¬ b.pads.bad)) && decide (r.bad → r.hit)) true := by
    refine (val_map' (d_forges (givesR g g') _ _ _) _ (boxR g).fin r).trans (congrArg (avg _) (funext fun b => ?_))
    show PMF.pure _ true = _; congr!
  refine worth_le ((boxL g).under (committed F n N rel) (gLeft g g')) ((boxR g).under (tossing F n N rel) (gRight g g')) (fun s s' => s.1.1 = s'.1.1 ∧ s.1.2.1 = s'.1.2.1 ∧
    Rel g ⟨F, n, N, .above s.1.1.1.table⟩ s.1.1 s.1.2.1 s.1.2.2 s.2 s'.1.2.2 s'.2) (fun s => Dead s.1.2.1 s.2) ?_ ?_ ?_ ?_ ?_ B
  · rintro x ⟨⟨κ, m, a⟩, t⟩ d _ h
    obtain ⟨u, h', rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    have st := lawWith_leaves (leaves_bind (serve_step _ (sealing _ κ) x m a) (f := fun r => pure (r.1, κ, r.2))
      (P' := fun r => Step _ m r.2.2.1) fun _ => id) t u h'
    exact d.imp st.flags.1 (.imp st.flags.2 fun c => clash_stays g g' c u h')
  · rintro o ⟨⟨κ, m, a⟩, t⟩ d
    rw [finL]
    refine le_antisymm ((avg_le_avg fun b _ => pure_le (b' := false) ?_).trans ((avg_const ..).trans_le (by simp))) zero_le
    rcases d with d | d | d <;> simp_all
  · refine Sim.congr (q := _) (q' := _) ?_ ((PMF.pure_bind ..).trans (congrArg _ ((d_start (givesL g g')).seq _ _)))
      ((PMF.pure_bind ..).trans (congrArg _ ((d_start (givesR g g')).seq _ _)))
    refine .map (.draw _ fun κ _ => ?_)
    exact Sim.draw _ fun a _ => .pure (.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, good_start hn, sealing_start,
      ⟨nofun, nofun, nofun, nofun, zero_le⟩, nofun, fun _ _ => rfl⟩)
  · rintro x ⟨⟨κ, m, a⟩, t⟩ ⟨⟨_, _, b⟩, r⟩ ⟨rfl, rfl, k⟩ d
    refine Sim.congr (q := _) (q' := _) ?_ (congrArg (PMF.map _) (lawWith_map ..)) (congrArg (PMF.map _) (lawWith_map ..))
    exact .map (.map ((serve_sim k d x).mono fun _ _ h => h.imp id fun h => ⟨h.1, rfl, h.2⟩))
  · rintro o ⟨⟨κ, m, a⟩, t⟩ ⟨⟨_, _, b⟩, r⟩ ⟨rfl, rfl, k⟩ d
    rw [finL, finR]
    refine avg_le_avg fun c _ => pure_le fun h => ?_
    have := k.tossed.bad; have e := k.seals; have e' := k.pads
    dsimp only at e e'
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', e, e'] at h ⊢
    exact ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, by simp [h.2], h.1.2.2.1⟩, this⟩
abbrev law := laws Table'.law Table'.law
def leftPart : Up.Part ((committed F n N rel).comp (Commit.last _)) law where
  e | .inl (.top z) => .inr (.top z) | .inl (.own z) => .inr (.own z) | .inl (.seal z) => .inl (.seal z) | .inl (.coin z) => .inl (.coin z)
    | .inl (.gate z) => .inl (.gate z) | .inl (.pad z) => .inl (.pad z) | .inl (.place z) => .inl (.place z) | .inl (.prf k x) => .inl (.prf k x)
    | .inl (.fresh z) => .inl (.fresh z) | .inr (.inl z) => .inl (.top z) | .inr (.inr z) => .inl (.own z)
  m | .inl (.top _) | .inl (.own _) | .inl (.seal _) | .inl (.coin _) | .inl (.gate _) | .inl (.pad _) | .inl (.place _) | .inl (.prf ..)
    | .inl (.fresh _) | .inr (.inl _) | .inr (.inr _) => id
  inj := by rintro (a | a | a) (b | b | b) h <;> (try cases a) <;> (try cases b) <;> cases h <;> rfl
  law | .inl (.top _) | .inl (.own _) | .inl (.seal _) | .inl (.coin _) | .inl (.gate _) | .inl (.pad _) | .inl (.place _) | .inl (.prf ..)
      | .inl (.fresh _) | .inr (.inl _) | .inr (.inr _) => PMF.map_id _
def rightPart : Up.Part ((tossing F n N rel).comp (Toss.real coins)) law where
  e | .inl (.top z) => .inl (.top z) | .inl (.own z) => .inl (.own z) | .inl (.seal z) => .inl (.seal z) | .inl (.coin z) => .inr (.coin z)
    | .inl (.gate z) => .inl (.gate z) | .inl (.pad z) => .inl (.pad z) | .inl (.place z) => .inl (.place z) | .inl (.prf k x) => .inl (.prf k x)
    | .inl (.fresh z) => .inl (.fresh z) | .inr z => .inl (.coin z)
  m | .inl (.top _) | .inl (.own _) | .inl (.seal _) | .inl (.coin _) | .inl (.gate _) | .inl (.pad _) | .inl (.place _) | .inl (.prf ..)
    | .inl (.fresh _) | .inr _ => id
  inj := by rintro (a | a) (b | b) h <;> (try cases a) <;> (try cases b) <;> cases h <;> rfl
  law | .inl (.top _) | .inl (.own _) | .inl (.seal _) | .inl (.coin _) | .inl (.gate _) | .inl (.pad _) | .inl (.place _) | .inl (.prf ..)
      | .inl (.fresh _) | .inr _ => PMF.map_id _
end Wait
theorem waits : Waits := fun E F n N rel B hn _ _ => by
  have : ∀ z : Table' ⊕ Table', Countable (Two Table'.Ans Table'.Ans z) := fun | .inl z | .inr z => table_countable z
  beta_reduce
  rw [← chance_comp, ← chance_comp]
  refine Up.compare' (Wait.leftPart F n N rel) (Wait.rightPart F n N rel) B B fun G => ?_
  convert Wait.worth F n N rel (fun z => G (.inl z)) (fun z => G (.inr z)) hn B using 2
  · refine (Up.fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) ((Up.fix_on ..).trans ?_) (funext fun z => by cases z <;> rfl))
    exact congrArg (Up.Fix.on · _ _ _) (funext fun z => by cases z <;> rfl)
  · exact (Up.fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) (Up.fix_on ..) (funext fun z => by cases z <;> rfl))
end Graupel.Falls.Wide

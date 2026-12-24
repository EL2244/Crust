import ExactSeeds.SlotBatch.Proof.Joined.WholePlan
import ExactSeeds.SlotBatch.Proof.Joined.WholeTablesEngine
import ExactSeeds.SlotBatch.Proof.Joined.CountsPlay
/-! # The parties under one key as an environment of the engine, with its counts -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Whole.ToReal
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SlotRuns.Proof.Hop (quiet_foldlM calls_front)
open SeedEngine.Setting (Call Few real)
open SeedEngine.Keyed (fetch)
open SeedEngine.Keyed.Proof (IsFix)
open Keys (truePoints)
open scoped ENNReal

section Tools
variable {Q L σ α : Type} {R : Q → Type} {V : L → Type}
theorem law_fetch (h : (x : Q) → σ → PMF (R x × σ)) (ν : (l : L) → PMF (V l)) (l : L) (T) (s : σ) :
    lawWith h (fetch ν l T) s = (ro ν l T).map (·, s) := by
  unfold fetch
  cases e : T l with
  | some v => rw [ro_some ν e, PMF.pure_map]; rfl
  | none => rw [ro_none ν e, lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl
/-- The host of programs that make no call. -/
def shut : (x : Empty) → Unit → PMF ((fun _ => Unit) x × Unit) := Env.closed.answer
theorem closed_law (p : Prog Empty (fun _ => Unit) α) : LowerBounds.Exact.law p = (lawWith shut p ()).map Prod.fst :=
  PMF.pure_bind _ _
theorem closed_fetch (ν : (l : L) → PMF (V l)) (l : L) (T) : LowerBounds.Exact.law (fetch ν l T) = ro ν l T := by
  rw [closed_law, law_fetch, PMF.map_comp]; exact PMF.map_id _
theorem quiet_fetch {o : Q → Bool} (ν : (l : L) → PMF (V l)) (l T) : (fetch (Q := Q) (R := R) ν l T).Calls o 0 := by
  unfold fetch
  split
  exacts [trivial, (Prog.Calls.sample _ _).map]
/-- A host that starts at its first call may start at once. -/
theorem lazy_start (p₀ : PMF σ) (h : (x : Q) → σ → PMF (R x × σ)) {h' : (x : Q) → Option σ → PMF (R x × Option σ)}
    (e : ∀ x u, h' x u = (u.elim p₀ pure).bind fun w => (h x w).map fun r => (r.1, some r.2)) (p : Prog Q R α)
    (φ : α × Option σ → ℝ≥0∞) (h₀ : ∀ a, ∀ w ∈ p₀.support, φ (a, none) = φ (a, some w)) :
    mean (lawWith h' p none) φ = mean p₀ fun w => mean (lawWith h p w) fun r => φ (r.1, some r.2) := by
  have begun (p : Prog Q R α) (w : σ) : mean (lawWith h' p (some w)) φ = mean (lawWith h p w) fun r => φ (r.1, some r.2) := by
    rw [← lawWith_abs (h := h) some (fun x s => by rw [e]; exact (PMF.pure_bind s fun w => (h x w).map fun r => (r.1, some r.2)).symm) p w, mean_map]
  induction p with
  | ret a => exact (mean_pure _ _).trans ((mean_const _ _).symm.trans (mean_congr _ fun w hw => (h₀ a w hw).trans
      (mean_pure (a, w) fun r => φ (r.1, some r.2)).symm))
  | draw l k ih => simp only [lawWith, mean_bind, ih]; exact mean_comm _ _ _
  | ask x k ih => simp only [lawWith, e x none, Option.elim, mean_bind, mean_map, begun]
end Tools

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (Y : S.Keyring) (H : Bytes → Out) (C : Finset G.H)

abbrev Side (kid : S.Kid) := ((z : G.Hash) → Option z.Ans) × Raws Y kid
/-- The calls of honest code, with the engine outside. -/
def needs (kid : S.Kid) (known : Known kid) : (c : Needs kid) → Side Y kid → Prog kid.J.E.Call (Call.Ans _) (c.Ans × Side Y kid)
  | .inl (.inl (.fix _)), w => (·, w) <$> call (R := Call.Ans _) (.fix known.1)
  | .inl (.inl c), w => (·, w) <$> call c
  | .inl (.inr z), (T', g) => (fun y => (y.1, y.2, g)) <$> fetch G.uniform z T'
  | .inr (_, u), (T', g) =>
    if Secret C kid (.inr u) then (fun y => (Y.read₂ u y.1, T', y.2)) <$> fetch (rawLaw Y kid) (.inr u) g
    else pure (valuesOf known.2 u, T', g)
theorem needs_step (kid : S.Kid) (known) {c : kid.J.E.Call} (hc : ¬ IsFix c) (w) :
    needs Y C kid known (.inl (.inl c)) w = (·, w) <$> call c := by
  cases c <;> first | rfl | exact absurd ⟨_, rfl⟩ hc
abbrev Mind (kid : S.Kid) := kid.J.State × Side Y kid × Known kid × (G.H → G.Wires)
def knownAfter (kid : S.Kid) (st : kid.J.State) (k : Known kid) : kid.J.Calls → Known kid
  | .inr (.fix table streams _) => if st.known = none then (table, streams) else k
  | _ => k
variable (cap : ℕ) (strong : Bool) (rho : Rho) (s : Pair)
def drive (c : Handed (S.J (S.K.expandA rho))) (u : Mind Y (kidOf S rho s)) :
    Prog (kidOf S rho s).J.E.Call (Call.Ans _) (c.Ans × Mind Y (kidOf S rho s)) :=
  let kid := kidOf S rho s
  let y := pointed kid u.1 u.2.2.2 c.1 c.2
  let known := knownAfter kid u.1 u.2.2.1 c.2
  (fun r => (r.1.1, r.1.2, r.2, known, y)) <$>
    (asking H C kid (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s y) c.2 u.1).serve (needs Y C kid known) u.2.1
def Mind.start (kid : S.Kid) : Mind Y kid := (.start _, (fun _ => none, fun _ => none), Classical.arbitrary _, 0)
def ending (r : (Bytes × Sig) × Mind Y (kidOf S rho s)) : Prop :=
  Forged H C cap strong (kidOf S rho s) (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s r.2.2.2.2) r.2.1 r.1.1 r.1.2
def driven (D : Prog (Handed (S.J (S.K.expandA rho))) Handed.Ans (Bytes × Sig)) : Prog (kidOf S rho s).J.E.Call (Call.Ans _) Prop :=
  ending Y H C cap strong rho s <$> D.serve (drive Y H C rho s) (Mind.start Y _)

/-! ## Counts -/

variable {Y H C}
/-- A mark on calls of the engine, among the calls of honest code. -/
abbrev onNeeds {kid : S.Kid} (o : kid.J.E.Call → Bool) : Needs kid → Bool := Sum.elim (onEngine o) fun _ => false
theorem quiet_gathers {kid : S.Kid} (o : kid.J.E.Call → Bool) (st i u) : (gathers kid st i u).Calls (onNeeds o) 0 :=
  (quiet_foldlM (fun _ _ => (Prog.Calls.call_zero rfl _).map) _ _).map
theorem calls_lift {kid : S.Kid} {o : kid.J.E.Call → Bool} {α : Type} {p : kid.J.Code α} {n : ℕ} (h : p.Calls (onEngine o) n) :
    (p.via fun c => call (R := Needs.Ans kid) (.inl c)).Calls (onNeeds o) n :=
  (Prog.Calls.via (o' := onNeeds o) (k := 1) (g := fun c => call (R := Needs.Ans kid) (.inl c))
    (fun c => (Prog.Calls.call _).mono (Nat.one_mul _).ge) h).mono (Nat.one_mul _).le
theorem quiet_front {kid : S.Kid} (o : kid.J.E.Call → Bool) (key st i y m) :
    (Engine.front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) (fun z => call (R := Needs.Ans kid) (.inl (.inr z)))
      (fun z => pure (H z)) kid.pk (Setup.sideOn (fun c => call (R := Needs.Ans kid) (.inl c)) H C kid.pk key (gathers kid) st i)
      y m).Calls (onNeeds o) 0 := by
  refine (calls_front (o := onNeeds o) (a := 0) (b := 0)
    (side := Setup.sideOn (fun c => call (R := Needs.Ans kid) (.inl c)) H C kid.pk key (gathers kid) st i) (hash := fun z => pure (H z)) (fun y : Empty => y.elim) (fun _ => .call_zero rfl _)
    (fun _ => trivial)
    (fun _ _ => calls_lift (quiet_rules ..)) (fun _ _ _ _ => (quiet_gathers ..).map) (fun _ _ _ _ _ => (quiet_gathers ..).map)
    (fun _ _ _ _ _ => (quiet_gathers ..).map) (fun _ _ _ _ _ => (quiet_gathers ..).map) _ _).mono ?_
  unfold SlotRuns.Proof.Hop.cost
  split <;> rfl
theorem calls_asking {kid : S.Kid} {o : kid.J.E.Call → Bool} {u : kid.J.Calls → Bool} (U : Under o u) (key x st) :
    (asking H C kid key x st).Calls (onNeeds o) (1 * (u x).toNat) := by
  rcases x with x | x
  · exact calls_lift (calls_host U _ st)
  cases x
  case fix =>
    refine (calls_lift (calls_host (u := fun c => match c with | .inr (.fix ..) => false | c => u c) ?_ _ st)).mono (by simp)
    exact ⟨U.hash, U.fix, U.draw, U.start, U.join, U.round, U.verdict, U.result⟩
  case run i r =>
    simp only [asking, Setup.hostOn]
    cases Setup.own _ r
    · exact trivial
    · simp only [Option.elim]
      split_ifs
      exacts [((quiet_front ..).mono (Nat.zero_le _)).map, trivial]
  case approved => exact ((quiet_front ..).mono (Nat.zero_le _)).map
  case reply => exact ((quiet_front ..).mono (Nat.zero_le _)).map
  all_goals exact calls_lift (calls_host U _ st)
theorem calls_needs {kid : S.Kid} {o : kid.J.E.Call → Bool} (ho : ∀ t, o (.fix t) = false) (known c w) :
    (needs Y C kid known c w).Calls o (1 * (onNeeds o c).toNat) := by
  rcases c with (c | z) | ⟨i, u⟩
  · by_cases hc : IsFix c
    · obtain ⟨t, rfl⟩ := hc; exact (Prog.Calls.call_zero (ho _) _).map
    · rw [needs_step Y C kid known hc]; exact ((Prog.Calls.call _).mono (Nat.one_mul _).ge).map
  · exact (quiet_fetch ..).map
  · exact .ite (quiet_fetch ..).map trivial
variable {rho s} {D : Prog (Handed (S.J (S.K.expandA rho))) Handed.Ans (Bytes × Sig)}
theorem calls_driven {o : (kidOf S rho s).J.E.Call → Bool} {u : (kidOf S rho s).J.Calls → Bool} (U : Under o u) {n : ℕ}
    (h : D.Calls (fun c => u c.2) n) : (driven Y H C cap strong rho s D).Calls o n :=
  ((h.serve (k := 1) (h := drive Y H C rho s) (fun c _ => (((calls_asking U _ c.2 _).serve (calls_needs U.fix _) _).mono
    (Nat.one_mul _).le).map) _).mono (Nat.one_mul _).le).map

theorem few_driven {m : ℕ} (h : Few (fun c a => (S.J (S.K.expandA rho)).taken c.2 a) m D ∅) :
    Few Call.taken m (driven Y H C cap strong rho s D) ∅ := by
  refine few_map (few_serve (fun c u T k hk => ?_) h _)
  obtain ⟨y, x⟩ := c
  by_cases e : ∃ i z, x = .inr (.start i z)
  · obtain ⟨i, z, rfl⟩ := e
    have less (r) : Few Call.taken m (k r) T := (hk r).mono subset_union_left le_rfl
    simp only [drive, asking, Setup.hostOn, Setup.host]
    cases Setup.request _ z _ _
    · exact less _
    · simp only [Option.elim, via_bind, serve_seq, bind_map_left, bind_assoc]
      refine Few.bind (o := isStart) (fun c r h => takes_starts (.inl c) r h)
        (((calls_lift (o := isStart) (quiet_rules ..)).serve (calls_needs (fun _ => rfl) _) _).mono le_rfl) fun r => ?_
      split
      · rintro (_ | ⟨rid, macs⟩)
        · exact (less _).mono (by simp [takes, Call.taken]) le_rfl
        · exact hk _
      · exact less _
  · refine Few.bind (o := isStart) (fun c r h => takes_starts (.inl c) r h) ?_ fun r => (hk r).mono subset_union_left le_rfl
    refine (((calls_asking (u := fun c => decide (∃ i z, c = .inr (.start i z))) ?_ ..).serve
      (calls_needs (fun _ => rfl) _) _).mono ?_).map
    · constructor <;> simp [isStart]
    · simp [e]
theorem driven_counts {n : Counts} (K : Counted D n) : n.batch.Bound (driven Y H C cap strong rho s D) ∧
    (driven Y H C cap strong rho s D).Calls Call.reads (n.batch.steps + n.batch.tests) := by
  refine ⟨⟨calls_driven cap strong (u := fun | .inl (.inl _) => true | _ => false) ?_ (K.batchHashes.of_le ?_),
    calls_driven cap strong (u := fun | .inr (.start ..) | .inr (.join ..) | .inr (.round ..) => true | _ => false) ?_
      (K.batchSteps.of_le ?_),
    calls_driven cap strong (u := fun | .inr (.draw _) => true | _ => false) ?_ (K.salts.of_le ?_),
    calls_driven cap strong (u := fun | .inr (.join ..) | .inr (.verdict ..) => true | _ => false) ?_ (K.batchTests.of_le ?_),
    few_driven cap strong K.names⟩, calls_driven cap strong
      (u := fun | .inr (.start ..) | .inr (.join ..) | .inr (.round ..) | .inr (.verdict ..) => true | _ => false) ?_
      ((K.batchSteps.or K.batchTests).of_le ?_)⟩
  all_goals first
    | (constructor <;> simp [Call.reads]; done)
    | (rintro ⟨y, (x | x) | x⟩ h <;> first | exact h | cases x <;> first | exact h | simp_all)
end ExactSeeds.SlotBatch.Joined.Proof.Whole.ToReal

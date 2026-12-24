import KeyMoves.Proof.SignerMovedProbe
import MoulinCores.Proof.Counts

/-! # The signer beside the moves is the signer beside moves on a key of zeros -/
noncomputable section
namespace KeyMoves
open Finset Function Common Common.KeyOnly Classical
open MoulinCores (Costs costs_iff)
open scoped ENNReal
variable {T : Sorts} {D : Design T} {C : Picks T} {ρ : Rule T} {e₁ e₂ e₃ : ℝ} {α τ : Type} {g : ℕ} {v : T.V}

theorem crew_ok (hC : C.Ok D) (hρ : ρ.Ok D) (w : Working T) : (ρ.crew D C w).Ok ρ.rank := by
  unfold Rule.crew
  split_ifs with e
  swap
  · exact hρ.idle
  obtain ⟨adm, sub, fits, kind⟩ := e
  obtain ⟨ok, rank, -, deg, -⟩ := hρ.fits _ _ _ adm.1 sub fits kind
  have star : w.K.bad D ∩ w.L ⊆ C.star D w.K w.kind w.L ∧ #(C.star D w.K w.kind w.L) = (D.forest w.K w.kind w.L).degree := by
    obtain ⟨K, _ | _ | _, L, su, kid⟩ := w
    · exact ⟨inter_subset_left.trans (hC.plus K adm).1, (hC.plus K adm).2.2.trans (fits.2.1 rfl).2.1.symm⟩
    · exact ⟨(hC.own K L adm fits).2, ((fits.2.2.1 rfl).2.1 _ (hC.own K L adm fits).1).2⟩
    · exact (kind rfl).elim
  refine ⟨ok, rank, fun j hj => mem_filter.2 ⟨mem_univ _, star.1 (mem_filter.1 hj).2⟩, ?_⟩
  refine le_trans (card_le_card_of_injOn (fun j => j.val + 1) (fun j hj => (mem_filter.1 hj).2) fun a _ b _ e => Fin.ext (Nat.succ_injective e)) ?_
  exact (star.2.trans deg.symm).le

/-- The act with key number `g` set to `v`. -/
def Act.keyAt (g : ℕ) (v : T.V) : Act T → Act T | .bear g' b key => .bear g' b (if g' = g then v else key) | x => x
variable (D C ρ) in
abbrev Below {Z : Type} (V : Z → Type) := Two (Two (fun _ : Bytes => Out) (CrewCalls.Reply (ρ.crew D C))) V
/-- The state with the keys, and the record. -/
abbrev Noted (T : Sorts) := (State T × (ℕ → T.V)) × List (Act T × State T × (ℕ → T.V))
variable (D C ρ) in
/-- The host inside which the adversary runs. -/
def moves (key : T.V) (g : ℕ) : (x : (Bytes ⊕ CrewCalls (ρ.crew D C)) ⊕ Act T) → Noted T →
    Prog ((Bytes ⊕ CrewCalls (ρ.crew D C)) ⊕ Pos T) (Below D C ρ fun _ : Pos T => Val T) (Below D C ρ (fun _ : Act T => Reply T) x × Noted T)
  | .inl (.inl x), st => (·, st) <$> call (R := Below D C ρ fun _ : Pos T => Val T) (.inl (.inl x))
  | .inl (.inr ⟨w, x⟩), st => if w.Opens D st.1.1 g x then (·, st) <$> call (R := Below D C ρ fun _ : Pos T => Val T) (.inl (.inr ⟨w, x⟩)) else pure (x.refuse, st)
  | .inr x, st => if x.reads then pure (none, st) else (noting (keyed (real D C)) (x.keyAt g key) st).via fun z => call (R := Below D C ρ fun _ : Pos T => Val T) (.inr z)
variable (D C) in
/-- The last test: some shift or point was false at some time. -/
def broken (b : α × Noted T) : Tab T (α × Prop) := (fun r => (b.1, r ∨ ¬ TrueState D C b.2.1.2 (statesOf b))) <$> falseShifts D b.2.1.2 (statesOf b)
theorem inside_eq (A : Joint D C ρ α) : inside D C ρ v g A = aside (fun _ => unif (Val T))
    (A.serve (moves D C ρ v g) (({}, 0), []) >>= fun r => (broken D C r).via fun z => call (R := Below D C ρ fun _ : Pos T => Val T) (.inr z)) := by
  simp only [broken, via_map]
  refine congrArg (fun H => aside (fun _ => unif (Val T)) (A.serve (σ := Noted T) H (({}, 0), []) >>= _)) (funext fun x => funext fun st => ?_)
  rcases x with (x | ⟨w, x⟩) | x
  · rfl
  · rfl
  · cases x <;> rfl
theorem inside_calls {A : Joint D C ρ α} {o : Bytes ⊕ CrewCalls (ρ.crew D C) → Bool}
    {o' : (Bytes ⊕ CrewCalls (ρ.crew D C)) ⊕ Act T → Bool} (e : ∀ x, o' (.inl x) = o x) {n : ℕ} (h : Law.Calls o' A n) :
    Law.Calls o (Prod.fst <$> inside D C ρ v g A) n := by
  rw [inside_eq, aside]
  refine costs_iff.1 (Costs.map (Costs.map (Costs.serve (c := Sum.elim (fun x => (o x).toNat) fun _ => 0) ?_
    (Costs.bind (b := 0) (Costs.serve ?_ (costs_iff.2 h) _) (fun r => ?_) le_rfl) _)))
  · rintro (x | x) Tb
    · exact (Costs.call le_rfl).map
    · simp only [keeps]; split
      exacts [trivial, (Costs.sample _ _).map]
  · rintro ((x | ⟨w, x⟩) | x) st
    · exact (Costs.call (by simp [e])).map
    · exact Costs.ite (Costs.call (by simp [e])).map trivial
    · refine Costs.ite trivial (Costs.via (c := fun _ => 0) (fun z => Costs.call ?_) (Costs.zero _ _))
      exact le_rfl
  · refine Costs.via (c := fun _ => 0) (fun z => Costs.call ?_) (Costs.zero _ _)
    exact le_rfl

variable (h : (x : Bytes ⊕ CrewCalls (ρ.crew D C)) → τ → PMF (Two (fun _ => Out) (CrewCalls.Reply (ρ.crew D C)) x × τ))
/-- The calls of the adversary as an environment, which runs the host `h` and tests working keys by the act `point`. -/
def outer : (x : (Bytes ⊕ CrewCalls (ρ.crew D C)) ⊕ Act T) → τ → Environment T (Below D C ρ (fun _ : Act T => Reply T) x × τ)
  | .inl (.inl x), u => sample (h (.inl x) u)
  | .inl (.inr ⟨w, x⟩), u => call (.point (testOf x) (w.code D)) >>= fun r =>
      if r.isSome then sample (h (.inr ⟨w, x⟩) u) else pure (x.refuse, u)
  | .inr x, u => if x.reads then pure (none, u) else (·, u) <$> call x
/-- The table as a host. -/
def table (T : Sorts) (z : Pos T) (Tb : Pos T → Option (Val T)) : PMF (Val T × (Pos T → Option (Val T))) := (Env.random fun _ : Pos T => unif (Val T)).answer z Tb
theorem law_table {β : Type} (p : Tab T β) (Tb u) : lawWith (under h (keeps fun _ : Pos T => unif (Val T)))
    (p.via fun z => call (R := Below D C ρ fun _ : Pos T => Val T) (.inr z)) (Tb, u) = (lawWith (table T) p Tb).map fun r => (r.1, r.2, u) := by
  rw [lawWith_via]
  refine (lawWith_abs (·, u) (fun z Tb => ?_) p Tb).symm
  simp only [lawWith_call, under, keeps, table, Env.random]
  cases Tb z
  · simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · simp only [lawWith_pure, PMF.pure_map]
/-- One act on both sides. -/
theorem act_both {x : Act T} (hx : x.reads = false) {st : State T} {k k' : ℕ → T.V} (e : Agree st.births k (update k' g v)) :
    ∃ (p : Tab T (Reply T × State T)) (f f' : Reply T → ℕ → T.V), keyed (real D C) (x.keyAt g v) (st, k) = (fun r => (r.1, r.2, f r.1)) <$> p ∧
      probeAt D C g v x (st, k') = (fun r => (r.1, r.2, f' r.1)) <$> p ∧ Leaves (fun r => Agree r.2.births (f r.1) (update (f' r.1) g v)) p := by
  refine ⟨real D C (update (x.handed k') g v) x st, fun r => if r.isSome then (x.keyAt g v).handed k else k, fun r => if r.isSome then x.handed k' else k',
    ?_, by rw [probeAt, keyed_eq, probe_other hx], (leaves_iff ..).2 fun r hr => ?_⟩
  · rw [keyed_eq]
    congr 1
    cases hb : x.bears
    · have : x.keyAt g v = x := by cases x <;> first | rfl | cases hb
      simp only [this, (handed_of (D := D) hb).1, real, host, step_keys (.inr e)]
    · cases x <;> cases hb
      rfl
  · obtain ⟨_ | ⟨o, st'⟩, h1, rfl⟩ := (tabCan_bind ..).1 hr
    · exact e
    cases hb : x.bears
    · have : x.keyAt g v = x := by cases x <;> first | rfl | cases hb
      have b : st'.births = st.births := step_births hb _ h1
      simpa only [Option.elim, Option.isSome_some, if_true, this, (handed_of (D := D) hb).1, b] using e
    · cases x <;> cases hb
      rename_i g' b key
      have h1 : Can (bear D st g' b) (o, st') := h1
      simp only [bear, can_bind, can_guard, can_pure, exists_const, Prod.mk.injEq] at h1
      obtain ⟨-, -, rfl⟩ := h1
      intro j hj
      show update k g' (if g' = g then v else key) j = update (update k' g' key) g v j
      replace hj : (update st.births g' (some b) j).isSome := hj
      simp only [update_apply] at hj ⊢
      by_cases a : j = g'
      · subst a; simp only [if_true]
      · simpa only [a, if_false, update_apply] using e j (by simpa only [a, if_false] using hj)
theorem outer_sim (hH : Injective D.H) (φ : α × τ → ℝ≥0∞) (A : Joint D C ρ α) (st : State T) (k k' : ℕ → T.V) (e : Agree st.births k (update k' g v)) (l Tb u) :
    mean (lawWith (under h (keeps fun _ : Pos T => unif (Val T))) (A.serve (moves D C ρ v g) ((st, k), l)) (Tb, u)) (fun r => φ (r.1.1, r.2.2)) =
      mean (lawWith (table T) ((A.serve (outer h) u).serve (probeAt D C g v) (st, k')) Tb) fun r => φ r.1.1 := by
  induction A generalizing st k k' l Tb u with
  | ret a => simp only [Prog.serve, lawWith, mean_pure]
  | draw p f ih => simp only [Prog.serve, lawWith, mean_bind]; exact mean_congr _ fun b _ => ih b st k k' e l Tb u
  | ask x f ih =>
    rw [Prog.serve, Prog.serve, Law.serve_bind, lawWith_bind, mean_bind]
    refine Eq.trans ?_ ((congrArg (mean · _) (lawWith_bind ..)).trans (mean_bind ..)).symm
    have pass (y) (Tb) : under h (keeps fun _ : Pos T => unif (Val T)) (.inl y) (Tb, u) = (h y u).map fun r => (r.1, Tb, r.2) := by
      simp only [under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
    rcases x with (x | ⟨w, x⟩) | x
    · simp only [moves, outer, serve_sample, mean_lawWith_map, lawWith_call, pass, mean_map, mean_lawWith_sample]
      exact mean_congr _ fun r _ => ih _ st k k' e l Tb _
    · have test : Probed D g (testOf x) (w.code D) st ↔ w.Opens D st g x :=
        ⟨fun ⟨w', a, b⟩ => by cases Working.code_inj hH a; exact (opens_iff x).2 b, fun b => ⟨w, rfl, (opens_iff x).1 b⟩⟩
      have ask : probeAt D C g v (.point (testOf x) (w.code D)) (st, k') = pure (if w.Opens D st g x then some ([], st.logs) else none, st, k') := by
        simp only [probeAt, keyed_eq, probe, host, probeStep, test, Act.handed, ite_self]
        split <;> rfl
      simp only [moves, outer, serve_seq, serve_call, ask, pure_bind]
      split
      · simp only [Option.isSome_some, if_true, serve_sample, mean_lawWith_map, lawWith_call, pass, mean_map, mean_lawWith_sample]
        exact mean_congr _ fun r _ => ih _ st k k' e l Tb _
      · simp only [Option.isSome_none, Bool.false_eq_true, if_false, serve_pure, mean_lawWith_pure]
        exact ih _ st k k' e l Tb u
    · cases hx : x.reads
      · obtain ⟨p, f, f', a, b, c⟩ := act_both (C := C) hx e
        simp only [moves, noting, outer, hx, Bool.false_eq_true, if_false, law_table, serve_map, serve_call, mean_map, mean_lawWith_map]
        erw [a, b, mean_lawWith_map, mean_lawWith_map]
        exact mean_congr _ fun r hr => ih _ _ _ _ (lawWith_leaves c Tb r hr) _ _ _
      · simp only [moves, outer, hx, if_true, serve_pure, mean_lawWith_pure]
        exact ih _ st k k' e l Tb u
theorem mean_inside (A : Joint D C ρ α) (u : τ) (φ : (α × Prop) × τ → ℝ≥0∞) : mean (lawWith h (inside D C ρ v g A) u) φ =
    mean (lawWith (under h (keeps fun _ : Pos T => unif (Val T))) (A.serve (moves D C ρ v g) (({}, 0), [])) (fun _ => none, u)) fun r =>
      mean (lawWith (table T) (broken D C r.1) r.2.1) fun b => φ (b.1, r.2.2) := by
  rw [inside_eq, aside, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_seq]
  exact mean_congr _ fun r _ => by rw [law_table, mean_map]
theorem inside_law (hH : Injective D.H) (A : Joint D C ρ α) (u : τ) : lawWith h (Prod.fst <$> inside D C ρ v g A) u =
    (play (probeAt D C g v) ({}, 0) (A.serve (outer h) u)).map (·.1) := ext_mean fun φ => by
  rw [mean_lawWith_map, mean_inside, play, lazy_eq_lawWith, mean_map, mean_map]
  simp only [broken, mean_lawWith_map, mean_const]
  exact outer_sim h hH φ A {} 0 0 nofun _ _ u
/-- The result has one law under each key. -/
theorem inside_same (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (A : Joint D C ρ α) (u : τ) :
    lawWith h (Prod.fst <$> inside D C ρ v g A) u = lawWith h (Prod.fst <$> inside D C ρ 0 g A) u := by
  rw [inside_law h hD.names, inside_law h hD.names, probeAt_eq, probeAt_eq]
  exact probe_eq hD hC ..

end KeyMoves

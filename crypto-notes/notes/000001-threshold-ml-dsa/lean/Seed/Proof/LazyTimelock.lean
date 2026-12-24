import Seed.Proof.LazyReads
/-! # The reductions for one key are lazy -/
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace Seed.Lz
open Classical Common Function Seed.Keys Seed.Timelock
variable {D Lb C : Type} {cells : Cells D} (k : Timelock.Kem C)

/-- Each entry of the three tables of T d costs one read. -/
structure Tabled (cells : Cells D) (T : D → Tables Lb C) : Prop where
  tag : ∀ y, Knows cells 1 fun d => (T d).1 y
  mask : ∀ y, Knows cells 1 fun d => (T d).2.1 y
  reject : ∀ y, Knows cells 1 fun d => (T d).2.2 y
theorem tabled : Tabled (tablesCells Lb C) fun T => T :=
  ⟨fun y => ((knows_one Word).row y).fst, fun y => ((knows_one Word).row y).fst.snd,
    fun y => ((knows_one Word).row y).snd.snd⟩
theorem Tabled.snd {D' : Type} {cells' : Cells D'} {T : D → Tables Lb C} (h : Tabled cells T) :
    Tabled (cells'.prod cells) fun d => T d.2 :=
  ⟨fun y => (h.tag y).snd, fun y => (h.mask y).snd, fun y => (h.reject y).snd⟩
theorem Tabled.fst {D' : Type} {cells' : Cells D'} {T : D → Tables Lb C} (h : Tabled cells T) :
    Tabled (cells.prod cells') fun d => T d.1 :=
  ⟨fun y => (h.tag y).fst, fun y => (h.mask y).fst, fun y => (h.reject y).fst⟩

variable {T : D → Tables Lb C} (hT : Tabled cells T)
include hT
theorem knows_seal (x : Word × C) (l : Lb) (M : Word) : Knows cells 2 fun d => sealMsg (T d) x l M :=
  (hT.tag (x.1, l, x.2, M)).bind (f := fun τ d => (x.2, τ, M + (T d).2.1 (x.1, τ))) fun τ =>
    (hT.mask (x.1, τ)).map fun μ => (x.2, τ, M + μ)
theorem knows_open (κ : Word) (l : Lb) (b : Sent C) : Knows cells 2 fun d => openMsg (T d) κ l b :=
  (hT.mask (κ, b.2.1)).bind (f := fun μ d => if (T d).1 (κ, l, b.1, b.2.2 - μ) = b.2.1 then some (b.2.2 - μ) else none)
    fun μ => (hT.tag (κ, l, b.1, b.2.2 - μ)).map fun τ => if τ = b.2.1 then some (b.2.2 - μ) else none
/-- Whether a pair is the held challenge's own. -/
theorem knows_other (x : Word × C) (β : Bool) (h : Held Lb) (l : Lb) (b : Sent C) :
    Knows cells 2 fun d => ∀ c ∈ h, (l, b) ≠ (c.1, sealMsg (T d) x c.1 (if β then c.2.2 else c.2.1)) := by
  cases h with
  | none => exact (knows_const ()).of_fixes fun _ _ _ => by simp
  | some c => exact (knows_seal hT x c.1 (if β then c.2.2 else c.2.1)).of_fixes fun _ _ e => by simp [e]
theorem knows_answer (a ω t) (x : Word × C) (β : Bool) (h : Held Lb) (u : Call Lb C) :
    Knows cells 5 fun d => answer k a ω t x β (T d) h u := by
  cases u with
  | start => exact knows_const _
  | challenge l M₀ M₁ =>
    refine ((knows_seal hT x l (if β then M₁ else M₀)).of_fixes fun d d' e => ?_).mono (by omega)
    simp only [answer, e]
  | verdict l b =>
    unfold answer
    cases secret a with
    | none => exact knows_const _
    | some y =>
      refine ((knows_other hT x β h l b).pair ((hT.reject (pack (k.keyOf (rho ω) y).2)).bind
        (f := fun z d => openMsg (T d) (k.decaps (k.keyOf (rho ω) y) z b.1) l b) fun z => knows_open hT _ l b)).of_fixes
        fun d d' e => ?_
      simp only [Prod.mk.injEq] at e
      simp only [Option.map_some, Option.bind_some, verdict, e.1, e.2]
  | tag y => exact (hT.tag y).mono (by omega)
  | mask y => exact (hT.mask y).mono (by omega)
  | reject y => exact (hT.reject y).mono (by omega)
omit hT

variable [Fintype C] [Fintype Lb]
/-- The host of run. -/
def runHost (a : Fin 8224 → Zp) (ω : Fin 44 → Zp) (ek : Ek) (read : C → Prog C (fun _ => Word) Word) (x : Word × C)
    (β : Bool) (T : Tables Lb C) (u : Call Lb C) (st : Held Lb × List (Fin 205 → Zp)) :
    Prog C (fun _ => Word) (u.Reply × Held Lb × List (Fin 205 → Zp)) := match u with
  | .verdict l b => (fun κ => (((secret a).map fun _ =>
      if ∀ c ∈ st.1, (l, b) ≠ (c.1, sealMsg T x c.1 (if β then c.2.2 else c.2.1)) then openMsg T κ l b else none).join,
      st)) <$> (if b.1 = x.2 then pure x.1 else read b.1)
  | .reject v => pure (T.2.2 v, st.1, v :: st.2)
  | u => pure (answer k a ω ek.2 x β T st.1 u, u.step st.1, st.2)
theorem run_eq (a ω ek read x β) (T : Tables Lb C) (𝒜 : Adversary Lb C) : run k a ω ek read x β T 𝒜 =
    𝒜.serve (runHost k a ω ek read x β T) (none, []) >>= fun r => pure (r.1 == β, r.2.2) := by
  unfold run
  congr 2
  funext u st
  cases u <;> rfl

theorem knows_verdict (hT : Tabled cells T) (a : Fin 8224 → Zp) (x : Word × C) (β : Bool) (h : Held Lb) (κ l b) :
    Knows cells 4 fun d => ((secret a).map fun _ =>
      if ∀ c ∈ h, (l, b) ≠ (c.1, sealMsg (T d) x c.1 (if β then c.2.2 else c.2.1)) then openMsg (T d) κ l b
      else none).join :=
  ((knows_other hT x β h l b).pair (knows_open hT κ l b)).of_fixes fun d d' e => by
    simp only [Prod.mk.injEq] at e
    simp only [e.1, e.2]
theorem reads_runHost (hT : Tabled cells T) (a ω ek x β) {read : D → C → Prog C (fun _ => Word) Word}
    (hr : ∀ c, Reads cells 1 (read · c)) (u st) : Reads cells 5 fun d => runHost k a ω ek (read d) x β (T d) u st := by
  cases u with
  | verdict l b =>
    exact Reads.mapKnows (reads_ite _ (reads_pure _) (hr b.1)) fun κ => (knows_verdict hT a x β st.1 κ l b).map (·, st)
  | reject v => exact ((hT.reject v).map (·, st.1, v :: st.2)).mono (by omega) _ _
  | start => simp only [runHost]; exact (knows_answer k hT a ω ek.2 x β st.1 _).map (·, Call.step _ st.1, st.2) _ _
  | challenge l M₀ M₁ =>
    exact (knows_answer k hT a ω ek.2 x β st.1 (.challenge l M₀ M₁)).map
      (·, Call.step (.challenge l M₀ M₁ : Call Lb C) st.1, st.2) _ _
  | tag y => simp only [runHost]; exact (knows_answer k hT a ω ek.2 x β st.1 _).map (·, Call.step _ st.1, st.2) _ _
  | mask y => simp only [runHost]; exact (knows_answer k hT a ω ek.2 x β st.1 _).map (·, Call.step _ st.1, st.2) _ _

theorem reads_run {Pk : Type} (φ : Pk → Fin 44 → Zp) (hT : Tabled cells T) {a : D → Fin 8224 → Zp} {pk : D → Pk}
    {β : D → Bool} {x : D → Word × C} {m : ℕ} (ha : Knows cells 1 a) (hp : Knows cells 1 pk) (hβ : Knows cells 1 β)
    (hx : Knows cells m x) (ek : Ek) {read : D → C → Prog C (fun _ => Word) Word} (hr : ∀ c, Reads cells 1 (read · c))
    (u st) : Reads cells (8 + m) fun d => runHost k (a d) (φ (pk d)) ek (read d) (x d) (β d) (T d) u st :=
  Reads.mono (ha.use (f := fun a d => runHost k a (φ (pk d)) ek (read d) (x d) (β d) (T d) u st) fun a =>
    hp.use (f := fun p d => runHost k a (φ p) ek (read d) (x d) (β d) (T d) u st) fun p =>
    hβ.use (f := fun β d => runHost k a (φ p) ek (read d) (x d) β (T d) u st) fun β =>
    hx.use (f := fun x d => runHost k a (φ p) ek (read d) x β (T d) u st) fun x =>
      reads_runHost k hT a (φ p) ek x β hr u st) (by omega)

theorem fresh_tabled : Tabled (freshCells Lb C) fun y => y.2.2.2.2 := tabled.snd.snd.snd.snd
theorem fresh_values : Knows (freshCells Lb C) 1 fun y => y.1 := (knows_one (Fin 8224 → Zp)).fst
theorem fresh_pick : Knows (freshCells Lb C) 1 fun y => y.2.1 := (knows_one Pick).fst.snd
theorem fresh_word : Knows (freshCells Lb C) 1 fun y => y.2.2.1 := (knows_one Word).fst.snd.snd
theorem fresh_bit : Knows (freshCells Lb C) 1 fun y => y.2.2.2.1 := (knows_one Bool).fst.snd.snd.snd

theorem cca_host (ek : Ek) (x : Word × C) (u : Call Lb C) (st : Held Lb × List (Fin 205 → Zp)) :
    Reads (freshCells Lb C) 8 fun y => runHost k y.1 (fit ek.1 y.2.1) ek call x y.2.2.2.1 y.2.2.2.2 u st := by
  have := reads_run k (fit ek.1) fresh_tabled fresh_values fresh_pick fresh_bit (knows_const (a := 0) x) ek
    (read := fun _ => call) (fun c => reads_call c) u st
  simpa only using this

theorem toCca_lazy (ek : Ek) (x : Word × C) :
    Local (freshCells Lb C) (whole _) (fun _ => 8) 1 (Timelock.toCca (Lb := Lb) k · ek x) :=
  local_of ⟨_, fun _ => pure (none, []), fun y => runHost k y.1 (fit ek.1 y.2.1) ek call x y.2.2.2.1 y.2.2.2.2,
    fun y r => pure (r.1 == y.2.2.2.1), fun _ => True,
    fun 𝒜 => by simp only [Timelock.toCca, run_eq, map_bind, map_pure, pure_bind], ⟨(none, []), trivial⟩,
    fun _ => trivial,
    fun _ _ _ _ => leaves_true _, reads_pure _, fun u st _ => cca_host k ek x u st,
    fun r => fresh_bit.map (r.1 == ·) _ _⟩
theorem toFind_lazy (ek : Ek) (x : Word × C) :
    Local (freshCells Lb C) (whole _) (fun _ => 8) 1 (toFind (Lb := Lb) k · ek x) :=
  local_of ⟨_, fun _ => pure (none, []), fun y => runHost k y.1 (fit ek.1 y.2.1) ek call x y.2.2.2.1 y.2.2.2.2,
    fun _ r => pure (decide (∃ v ∈ r.2.2, k.decaps (ek, unpack v) 0 x.2 = x.1)), fun _ => True,
    fun 𝒜 => by simp only [toFind, run_eq, bind_assoc, pure_bind], ⟨(none, []), trivial⟩, fun _ => trivial,
    fun _ _ _ _ => leaves_true _, reads_pure _, fun u st _ => cca_host k ek x u st, fun r => reads_pure _⟩

theorem Reads.via {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} {c : ℕ} {g : D → Prog Q R β} (hg : Reads cells c g)
    (o : (x : Q) → R x) : Reads cells c fun d => (g d).via fun x => (pure (o x) : Prog Q' R' (R x)) := by
  obtain ⟨t, ht, e⟩ := hg
  simp only [e]
  clear e
  induction t generalizing c with
  | ret x => exact reads_pure x
  | draw l k ih => exact ht.1.elim
  | ask x f ih =>
    have hc : 1 ≤ c := ht.2.1
    rcases x with y | z
    · exact Reads.mono (ih (o y) ⟨ht.1 _, ht.2.2 _⟩) (Nat.sub_le _ _)
    · exact Reads.mono ((knows_cell z).use (f := fun r d => (onTable cells d (f r)).via fun x => pure (o x))
        fun r => ih r ⟨ht.1 r, ht.2.2 r⟩) (by simp; omega)

theorem onKey_lazy (r : Keys.Rho) (b : Fin 8192 → Bool) :
    Local (freshCells Lb C) (whole _) (fun _ => 9) 1 (onKey (Lb := Lb) k · r b) := by
  let key := k.keyOf r (cbd b)
  refine local_of ⟨_, fun _ => pure (none, []), fun y u st => (runHost k y.1 (fit r y.2.1) key.1
      (fun c => pure (k.decaps key (y.2.2.2.2.2.2 (pack key.2)) c)) (k.encaps key.1 y.2.2.1) y.2.2.2.1 y.2.2.2.2 u
      st).via fun c => pure (k.decaps key 0 c), fun y r => pure (r.1 == y.2.2.2.1), fun _ => True,
    fun 𝒜 => ?_, ⟨(none, []), trivial⟩, fun _ => trivial, fun _ _ _ _ => leaves_true _, reads_pure _,
    fun u st _ => Reads.via ?_ _, fun r => fresh_bit.map (r.1 == ·) _ _⟩
  · simp only [onKey, run_eq, map_bind, map_pure, via_bind, via_sample, via_pure, via_serve]
    rfl
  · have := reads_run k (fit r) fresh_tabled fresh_values fresh_pick fresh_bit (fresh_word.map (k.encaps key.1)) key.1
      (read := fun y c => pure (k.decaps key (y.2.2.2.2.2.2 (pack key.2)) c))
      (fun c => (fresh_tabled.reject (pack key.2)).map (k.decaps key · c) _ _) u st
    simpa only using this

theorem run_calls (a ω ek x β) (T : Tables Lb C) {𝒜 : Adversary Lb C} {n : ℕ} (hn : 𝒜.Calls (· matches .verdict ..) n) :
    (run k a ω ek call x β T 𝒜).Calls (fun _ => true) n := by
  rw [run_eq]
  refine (Prog.Calls.serve (k := 1) (fun u st => ?_) hn _).bind_le (fun _ => Prog.Calls.pure _ 0) (by omega)
  cases u with
  | verdict l b => exact (Prog.Calls.ite (Prog.Calls.pure _ _) (Prog.Calls.call_one _)).map
  | _ => exact Prog.Calls.pure _ _

theorem timelock : TimelockLazy Lb k :=
  ⟨fun ek x => ⟨toCca_lazy (Lb := Lb) k ek x, toFind_lazy (Lb := Lb) k ek x⟩, onKey_lazy (Lb := Lb) k, fun _ _ _ _ hn =>
    ⟨Prog.Calls.sample_bind fun _ => (run_calls k _ _ _ _ _ _ hn).map,
      Prog.Calls.sample_bind fun _ => (run_calls k _ _ _ _ _ _ hn).bind_le (fun _ => Prog.Calls.pure _ 0) le_rfl⟩⟩
end Seed.Lz

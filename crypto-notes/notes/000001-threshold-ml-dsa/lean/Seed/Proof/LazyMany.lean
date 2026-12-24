import Seed.Proof.LazyLock
/-! # The reduction for many messages is lazy -/
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace Seed.Lz
open Classical Common Function Seed.Keys Seed.Timelock Seed.Setup

variable {D S U V P K Y Lb C : Type} {p : Setup Zp S U V P} (k : Timelock.Kem C) (keyed : V → Prop) {cells : Cells D}
theorem brief_askLock (x : p.LockCall K Lb C) : Brief 1 (askLock (Y := Y) x) := brief_call _
theorem brief_askOn (g : S × V) (s : S) (v : V) (x : p.LockCall K Lb C) : Brief 2 (askOn (Y := Y) g s v x) :=
  brief_ite _ (brief_bind (brief_askLock _) fun _ => brief_askLock _) (Brief.mono (brief_askLock _) (by omega))
theorem brief_passOn (γ : p.State K) (y : p.Call K) : Brief 1 (passOn (Y := Y) (Lb := Lb) (C := C) γ y) := by
  cases y <;> first | exact brief_askLock _ | exact brief_ite _ (brief_askLock _) (brief_pure _)
theorem brief_sealOn (g : S × V) (s : S) (v : V) (m : Word) (l : Lb) (M : Word) :
    Brief 4 (sealOn (p := p) (K := K) (Y := Y) k g s v m l M) := by
  refine brief_bind (b := 2) (brief_askOn g s v _) fun r => ?_
  dsimp only
  split
  · exact brief_pure _
  · exact brief_bind (b := 1) (brief_askLock _) fun _ => brief_bind (b := 0) (brief_askLock _) fun _ => brief_pure _
theorem reads_judge {z : D → (Fin 205 → Zp) → Word} (hz : ∀ u, Knows cells 1 (z · u)) (s : S) (v : V) (l : Lb)
    (b : Sent C) : Reads cells 5 fun d => judge (p := p) (K := K) (Y := Y) k (z d) s v l b := by
  unfold judge
  refine Reads.bind (b := 4) (reads_const (brief_askLock _)) fun r =>
    Reads.bind (b := 3) (reads_const (brief_askLock _)) fun t => ?_
  dsimp only
  split
  · rename_i y t' _
    refine (hz (y.2.2 + tail205 p t')).use (b := 2) (f := fun w _ => do
      let κ := k.decaps ((rho y.1, y.2.1), unpack (y.2.2 + tail205 p t')) w b.1
      let μ : Word ← askLock (p := p) (K := K) (Y := Y) (Lb := Lb) (.seal (.mask (κ, b.2.1)))
      let τ : Timelock.Tag ← askLock (.seal (.tag (κ, l, b.1, b.2.2 - μ)))
      pure (if τ = b.2.1 then some (b.2.2 - μ) else none)) fun _ => reads_const ?_
    exact brief_bind (b := 1) (brief_askLock _) fun _ => brief_bind (b := 0) (brief_askLock _) fun _ => brief_pure _
  · exact reads_pure _

theorem reads_oneHost {Q : ℕ} {e : D → OwnDraws p Y Q} (h1 : ∀ j, Knows cells 1 fun d => (e d).1 j)
    (h2 : ∀ s u y, Knows cells 1 fun d => (e d).2.1 s u y) (h3 : ∀ s v u, Knows cells 1 fun d => (e d).2.2 s v u)
    (i : Fin Q) (g : S × V) (x : p.ManyCall K Lb C) (σ : p.ManyState K Lb C) :
    Reads cells 5 fun d => oneHost k keyed i g (e d) x σ := by
  cases x with
  | game y =>
    cases y <;> simp only [oneHost] <;> first
      | exact reads_pure _
      | exact ((h2 _ _ _).map (·, σ)).mono (by omega) _ _
      | exact reads_const (Brief.mono (brief_map (brief_passOn _ _) _) (by omega))
  | keys s v => exact reads_const (Brief.mono (brief_map (brief_askOn g s v _) _) (by omega))
  | name s v =>
    exact reads_const (brief_ite _ (Brief.mono (brief_map (brief_askLock _) _) (by omega)) (brief_pure _))
  | challenge s v l M₀ M₁ =>
    simp only [oneHost]
    split
    · rename_i h
      exact Reads.map (reads_ite _ (reads_const (Brief.mono (brief_askLock _) (by omega)))
        ((h1 ⟨_, h.1⟩).use (b := 4) (f := fun m _ => sealOn k g s v m l (if σ.sent.length < i then M₁ else M₀))
          fun m => reads_const (brief_sealOn k g s v m l _))) _
    · exact reads_pure _
  | verdict s v l b =>
    exact Reads.map (reads_ite _ (reads_ite _ (reads_const (Brief.mono (brief_askOn g s v _) (by omega)))
      (reads_judge k (h3 s v) s v l b)) (reads_pure _)) _
  | tag x => exact reads_const (Brief.mono (brief_map (brief_askLock _) _) (by omega))
  | mask x => exact reads_const (Brief.mono (brief_map (brief_askLock _) _) (by omega))
  | reject s v u =>
    exact Reads.map (reads_ite _ (reads_const (Brief.mono (brief_askLock _) (by omega)))
      ((h3 s v u).mono (by omega) _ _)) _

variable [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] [Fintype C]
  [Fintype Lb]
theorem toOne_lazy [Nonempty (KeyedRow S keyed)] (Q : ℕ) [NeZero Q] :
    Local ((Cells.one ((Fin Q × KeyedRow S keyed) × Bool)).prod <| (Cells.table (Fin Q) (.one Word)).prod <|
      (Cells.table S (.table U (.table p.Head (.one Y)))).prod
        (.table S (.table V (.table (Fin 205 → Zp) (.one Word)))))
      (both (whole _) (whole _)) (fun _ => 6) 1 (toOne (p := p) (K := K) (Y := Y) (Lb := Lb) k keyed Q) := by
  refine local_of ⟨p.ManyState K Lb C, fun _ => pure {}, fun d => oneHost k keyed d.1.1.1 d.1.1.2.1 d.2,
    fun d r => pure (if r.2.sent[d.1.1.1.val]?.map (·.1) = some d.1.1.2.1 then r.1 else d.1.2), fun _ => True,
    fun 𝒜 => rfl, ⟨{}, trivial⟩, fun _ => trivial, fun _ _ _ _ => leaves_true _, reads_pure _, fun x σ _ => ?_,
    fun r => (knows_one _).fst.map (fun c : (Fin Q × KeyedRow S keyed) × Bool =>
      if r.2.sent[c.1.1.val]?.map (·.1) = some c.1.2.1 then r.1 else c.2) _ _⟩
  exact (knows_one _).fst.use (b := 5) (f := fun (c : (Fin Q × KeyedRow S keyed) × Bool)
    (d : ((Fin Q × KeyedRow S keyed) × Bool) × OwnDraws p Y Q) => oneHost k keyed c.1.1 c.1.2.1 d.2 x σ) fun c =>
    reads_oneHost k keyed (e := fun d : ((Fin Q × KeyedRow S keyed) × Bool) × OwnDraws p Y Q => d.2)
      (fun j => ((knows_one Word).row j).fst.snd) (fun s u y => ((((knows_one Y).row y).row u).row s).fst.snd.snd)
      (fun s v u => ((((knows_one Word).row u).row v).row s).snd.snd.snd) c.1.1 c.1.2.1 x σ

theorem lock (N : ℕ) : LockLazy K Y Lb p k keyed N :=
  ⟨toGame_lazy k keyed, toTimelock_lazy k keyed, fromBatch_lazy k keyed, toLock_lazy keyed, toOne_lazy k keyed⟩
end Seed.Lz

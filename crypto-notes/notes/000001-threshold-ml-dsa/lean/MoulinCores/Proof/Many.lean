import MoulinCores.Proof.Counts
import Common.KeyOnly.Proof.Many

/-! # The calls of the forger, and many keys -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Function Classical
open scoped ENNReal
variable {p : Profile} {α : Type}

/-! ## The calls of the forger -/
/-- The calls of the hash that the simulator's host makes for one call. -/
def price : Bytes ⊕ Ask p → ℕ | .inl _ => 1 | .inr (.round ..) => 1 | .inr (.settle ..) => 2 | .inr _ => 0

theorem costs_read (T : Table) (x : Bytes) : Costs (fun _ => 1) (KeyOnly.read T x) 1 := Costs.of_calls (calls_read T x)
theorem costs_record (pk : PK) (l : Writes) (s : List Bytes × Table) : Costs (fun _ => 1) (record pk l s) (2 * l.length) := by
  induction l generalizing s with
  | nil => trivial
  | cons e l ih =>
    exact Costs.bind (Costs.of_calls (Prog.Calls.digest (calls_read s.2) pk e.1)) (fun _ => ih _) (by rw [List.length_cons]; omega)

/-- A program on commitment hashes with `a` calls whose results hold at most `b` writes costs the host `a + 2 b` calls. -/
theorem costs_host {β σ : Type} (pk : PK) {x : Prog Seed (fun _ => Out) ((β × Writes) × σ)} {a b : ℕ}
    (h : Costs (fun _ => 1) x a) (l : Leaves (·.1.2.length ≤ b) x) (s : List Bytes × Table) :
    Costs (fun _ => 1) (do
      let r ← x.via fun ct => (call (List.ofFn ct) : P Out)
      pure (r.1.1, r.2, ← record pk r.1.2 s)) (a + 2 * b) := by
  induction x generalizing a with
  | ret r =>
    show Costs _ (record pk r.1.2 s >>= fun t => pure (r.1.1, r.2, t)) _
    exact Costs.bind (costs_record pk r.1.2 s) (fun _ => Costs.pure _ 0) (by have : r.1.2.length ≤ b := l; omega)
  | draw q k ih => exact fun c hc => ih c (h c hc) (l c)
  | ask y k ih =>
    have : 1 ≤ a := h.1
    exact ⟨by show 1 ≤ _; omega, fun r => (ih r (h.2 r) (l r)).le (by show a - 1 + 2 * b ≤ a + 2 * b - 1; omega)⟩

theorem costs_simHost (N : Counts) (k : Public) (x : Bytes ⊕ Ask p) (s) :
    Costs (fun _ => 1) (simHost (bare p N) k x s) (price x) := by
  rcases x with x | x
  · exact (costs_read _ _).map
  · have quiet {y : Ask p} (h : Costs (fun _ => 1) (simulate N k y s.1) 0) (l : Leaves (·.1.2.length ≤ 0) (simulate N k y s.1)) :
        Costs (fun _ => 1) (simHost (bare p N) k (.inr y) s) 0 := costs_host (b := 0) k.pk h l s.2
    cases x with
    | round a J υ v =>
      refine costs_host (x := simulate N k (.round a J υ v) s.1) (a := 1) (b := 0) k.pk ?_ ?_ s.2
      · unfold simulate
        exact Costs.ite (Costs.map fun _ _ => ⟨le_rfl, fun _ _ _ _ _ => trivial⟩) trivial
      · unfold simulate
        dsimp only
        split
        · exact fun _ _ _ _ => le_rfl
        · exact le_rfl
    | settle a msg =>
      refine costs_host (x := simulate N k (.settle a msg) s.1) (a := 0) (b := 1) k.pk ?_ ?_ s.2
      · unfold simulate
        exact Costs.ite (Costs.map (Costs.sample _ _)) trivial
      · unfold simulate
        dsimp only
        split
        · exact fun _ => le_rfl
        · exact Nat.zero_le _
    | low a slots c =>
      refine quiet ?_ ?_
      · unfold simulate
        exact Costs.ite (Costs.map (Costs.ite trivial (Costs.sample _ _))) trivial
      · unfold simulate
        dsimp only
        split
        · split
          · exact le_rfl
          · exact fun _ => le_rfl
        · exact le_rfl
    | verdict a v =>
      refine quiet ?_ ?_
      · unfold simulate
        exact Costs.ite (Costs.ite (Costs.map (Costs.sample _ _)) trivial) trivial
      · unfold simulate
        dsimp only
        split
        · split
          · exact fun _ => le_rfl
          · exact le_rfl
        · exact le_rfl
    | key | nonce | kit | block | start | enter | spoilBlock | spoilDither | top | mask | check | truth =>
      refine quiet ?_ ?_
      · unfold simulate
        exact Costs.ite (Costs.map (Costs.sample _ _)) trivial
      · unfold simulate
        dsimp only
        split
        · exact fun _ => le_rfl
        · exact le_rfl

theorem forgerCalls : ForgerCalls := by
  intro p C N A h m hA k
  have one : Costs price (around C N A) (1 * h + 4 * m) :=
    costs_around C N (j := 1) (n := 4) (fun _ => le_rfl) le_rfl (fun x => by cases x <;> simp [price])
      (fun _ _ _ _ => Nat.zero_le _) hA
  exact costs_iff.1 ((Costs.serve (costs_simHost N k) one.map _).map.le (by omega))

/-! ## Many keys -/
variable (C : Finset p.Party) (N : Counts) {G : ℕ}
/-- One key, with the hash beside it. -/
def oneHost (key : Key) : (x : Bytes ⊕ Call p) → Book p × Vault p → P (Two (fun _ => Out) Call.Reply x × Book p × Vault p)
  | .inl x, s => (·, s) <$> call x
  | .inr x, s => whole C N key x s
/-- All keys. -/
def anyHost (key : Fin G → Key) : (x : Bytes ⊕ Fin G × Call p) → (Fin G → Book p × Vault p) →
    P (Two (fun _ => Out) (fun x => x.2.Reply) x × (Fin G → Book p × Vault p))
  | .inl x, st => (·, st) <$> call x
  | .inr x, st => (fun r => (r.1, update st x.1 r.2)) <$> whole C N (key x.1) x.2 (st x.1)
/-- All keys but the one at the place `g`. -/
def restHost (g : Fin G) (key : Fin G → Key) : (x : Bytes ⊕ Fin G × Call p) → (Fin G → Book p × Vault p) →
    Adversary p (Two (fun _ => Out) (fun x => x.2.Reply) x × (Fin G → Book p × Vault p))
  | .inl x, st => (·, st) <$> call (R := Two (fun _ => Out) Call.Reply) (.inl x)
  | .inr x, st => if x.1 = g then (·, st) <$> call (R := Two (fun _ => Out) Call.Reply) (.inr x.2) else
      (fun r => (r.1, update st x.1 r.2)) <$> (whole C N (key x.1) x.2 (st x.1)).via fun y =>
        call (R := Two (fun _ => Out) Call.Reply) (.inl y)
/-- The win. -/
def won (key : Key) (a : Bytes × Sig) (s : Book p × Vault p) : P Prop := do
  pure ((← accepts call 55 key.pub.pk a.1 a.2) ∧ s.1.key ≠ none ∧ a.1 ∉ s.1.signed)

theorem game_whole (A : Adversary p (Bytes × Sig)) : game C N A = (do
    let key ← sample (ideal Stock.key); let r ← A.serve (oneHost C N key) ({}, {}); won key r.1 r.2) := by
  unfold game around
  refine congrArg _ (funext fun key => ?_)
  rw [serve_serve_pair, bind_map_left]
  congr 2
  funext x u
  rcases x with x | x <;> rfl
theorem gameMany_eq (A : AnyAdversary p G) : gameMany C N A = (do
    let key ← sample (each G fun _ => ideal Stock.key); let r ← A.serve (anyHost C N key) fun _ => ({}, {})
    won (key r.1.1) r.1.2 (r.2 r.1.1)) := by
  unfold gameMany
  refine congrArg _ (funext fun key => ?_)
  congr 2
theorem anyKey_eq [NeZero G] (A : AnyAdversary p G) : anyKey C N A = (do
    let g ← sample (unif (Fin G)); let key ← sample (each G fun _ => ideal Stock.key)
    (·.1.2) <$> A.serve (restHost C N g key) fun _ => ({}, {})) := by
  unfold anyKey
  refine congrArg _ (funext fun g => congrArg _ (funext fun key => ?_))
  congr 2

theorem passes (k : Key) (x : P α) (s) :
    (x.via fun y => call (R := Two (fun _ => Out) (Call.Reply (p := p))) (.inl y)).serve (oneHost C N k) s = (·, s) <$> x := by
  induction x with
  | ret a => rfl
  | draw x f ih => exact congrArg _ (funext ih)
  | ask x f ih => exact congrArg _ (funext ih)

variable (H : Bytes → Out) (A : AnyAdversary p G)
/-- The run of the guessing adversary at the place `g` is the run with many keys. -/
theorem run_place (g : Fin G) (k : Fin G → Key) (k₀ : Key) :
    (fixed (V := fun _ => Out) H ((A.serve (restHost C N g k) fun _ => ({}, {})).serve (oneHost C N k₀) ({}, {}))).map
      (fun r => (r.1.1, update r.1.2 g r.2)) =
    fixed (V := fun _ => Out) H (A.serve (anyHost C N (update k g k₀)) fun _ => ({}, {})) := by
  rw [fixed_lawWith]
  refine (serve_onto (g := H) _ (restHost C N g k) (anyHost C N (update k g k₀)) (fun s t => update s g t)
    (fun _ _ => True) ?_ A _ ({}, {}) trivial).1.trans (by rw [update_eq_self])
  rintro (x | c) s t -
  · rw [← fixed_lawWith]
    exact ⟨PMF.pure_map .., fun _ _ => trivial⟩
  · refine ⟨?_, fun _ _ => trivial⟩
    rw [← fixed_lawWith, restHost, anyHost, fixed_map]
    by_cases e : c.1 = g
    · obtain ⟨j, c⟩ := c
      obtain rfl : j = g := e
      rw [if_pos rfl, update_self, update_self, serve_map, serve_call, fixed_map, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun r => by simp only [comp_apply, update_idem])
    · rw [if_neg e, update_of_ne e, update_of_ne e, ← via_map, passes, fixed_map, fixed_map, PMF.map_comp, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun r => by simp only [comp_apply, update_comm e])

variable [NeZero G]
theorem fixed_places : fixed (V := fun _ => Out) H (gameMany C N A) True ≤
    G * fixed (V := fun _ => Out) H (game C N (anyKey C N A)) True := by
  have one (k₀ : Key) : mean (fixed (V := fun _ => Out) H ((anyKey C N A).serve (oneHost C N k₀) ({}, {})))
      (fun r => fixed (V := fun _ => Out) H (won k₀ r.1 r.2) True) =
      mean (unif (Fin G)) fun g => mean (each G fun _ => ideal Stock.key) fun k =>
        mean (fixed (V := fun _ => Out) H (A.serve (anyHost C N (update k g k₀)) fun _ => ({}, {}))) fun r =>
          fixed (V := fun _ => Out) H (won k₀ r.1.2 (r.2 g)) True := by
    rw [anyKey_eq]
    show mean (PMF.bind _ fun g => PMF.bind _ fun k => fixed H (Prog.serve _ ((·.1.2) <$> A.serve (restHost C N g k) _) _)) _ = _
    simp only [mean_bind]
    refine mean_congr _ fun g _ => mean_congr _ fun k _ => ?_
    rw [← run_place, KeyOnly.mean_map', serve_map, fixed_map, KeyOnly.mean_map']
    simp only [update_self]
  rw [gameMany_eq, game_whole]
  simp only [fixed_bind, fixed_sample, bind_true, one]
  rw [mean_comm, mean_unif, Fintype.card_fin, ENNReal.mul_div_cancel (by exact_mod_cast NeZero.ne G) (ENNReal.natCast_ne_top G)]
  refine le_trans (mean_mono _ fun k _ => mean_mono _ fun r _ => Finset.single_le_sum
    (f := fun g => fixed (V := fun _ => Out) H (won (k g) r.1.2 (r.2 g)) True) (fun _ _ => zero_le) (Finset.mem_univ r.1.1)) ?_
  simp only [mean_sum]
  refine Finset.sum_le_sum fun g _ => le_of_eq ?_
  rw [mean_each_update _ g]; simp only [update_self]

theorem costs_whole (key : Key) (x : Call p) (s : Book p × Vault p) : Costs (fun _ => 1) (whole C N key x s) 4 := by
  refine (Costs.serve ?_ (step_hashes C N x s.1) _).map
  rintro (y | y) V
  · exact (Costs.call le_rfl).map
  · exact Costs.sample _ _

theorem manyKeys : ManyKeys := by
  intro p C N G _ A
  refine ⟨?_, fun h m hl hr => ?_⟩
  · have h := Whole.lift (fun _ : Bytes => unif Out) _ _ (pure False) (pure False) G 0 fun g => by
      simpa only [fixed_false, add_zero] using fixed_places C N g A
    rw [show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero, add_zero] at h
    simp only [← Ladder.law_eq_lazy] at h
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top G) (law_top _)) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
  · rw [anyKey_eq]
    refine ⟨costs_iff.1 fun g _ key _ => ?_, costs_iff.1 fun g _ key _ => ?_⟩
    · refine (Costs.serve ?_ (Costs.two hl hr 1 4) _).map.le (by omega)
      rintro (x | x) st
      · exact (Costs.call le_rfl).map
      · refine Costs.ite (Costs.map (Costs.call ?_)) (Costs.map (Costs.via (fun _ => Costs.call ?_) (costs_whole C N _ _ _)))
        · exact Nat.zero_le _
        · exact le_rfl
    · refine (Costs.serve ?_ (Costs.two hl hr 0 1) _).map.le (by omega)
      rintro (x | x) st
      · exact (Costs.call le_rfl).map
      · refine Costs.ite (Costs.map (Costs.call ?_)) (Costs.map (Costs.via (fun _ => Costs.call ?_) (Costs.zero _ _)))
        · exact le_rfl
        · exact le_rfl

end MoulinCores

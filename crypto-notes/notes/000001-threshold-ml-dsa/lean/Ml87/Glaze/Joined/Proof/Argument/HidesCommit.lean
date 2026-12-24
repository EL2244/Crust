import Ml87.Glaze.Centred.Game.Proof.Argument.SaltsCommit
import Ml87.Glaze.Joined.Proof.Argument.HidesBlock
-- A copy of `Glaze.Joined.Proof.Argument.HidesCommit` at the constants of ML-DSA-87.
/-! # Hidden values: the commitment to a pool -/
noncomputable section
namespace Glaze.Game.Joined.Argument.Hiding
open Common hiding Vec
open Function Classical Matrix
open scoped ENNReal
open Glaze.Game.Argument (fold each_draws each_unif each_late)
open Glaze.Game.Argument.Salted (fold_update rel_mono)
open JointTest.Store (Fills)
variable {Γ : Setting} (g : (z : Ora₃ Γ) → z.Ans) (id : Sid) (i : Party Γ.ρ) (K B : ℕ) (k : (Fin 128 → ℤ) × Four) (e : ℕ → Option Leaf)

theorem fills_fold {I X : Type} {n : ℕ} (ν : Fin n → I) (p : Fin n → PMF X) {s : I → Option (PMF X)} {μ} (h : Fills s μ) :
    Fills (fold n (fun j s => update s (ν j) (some (p j))) s) ((each n p).bind fun zs => μ.map (fold n fun j τ => update τ (ν j) (some (zs j)))) := by
  induction n generalizing s μ with
  | zero => rw [each_zero, Ladder.pmf_pure, PMF.pure_bind]; exact (show μ.map _root_.id = μ from PMF.map_id μ).symm ▸ h
  | succ n ih =>
    have := ih (fun j => ν j.succ) (fun j => p j.succ) (h.put (ν 0) (p 0))
    simp only [Ladder.each_succ, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, comp_def] at this ⊢
    rw [PMF.bind_comm] at this; exact this
attribute [local irreducible] each fold
def lab (b : Fin B) : Label Γ := (.block, id, i, b)
theorem lab_inj : Injective (lab id i B) := fun _ _ h => Fin.ext (congrArg (·.2.2.2) h)
abbrev Raw (B : ℕ) := (Fin B → Seed × Sketch) × Seed × Blank .key
def poolRaw : Pen Γ (Raw B) := do
  let pages ← each B fun b => sample (Common.unif Seed) >>= fun node => (node, ·) <$> blockRaw (id, i, b) K node
  (pages, ·) <$> keyRaw (id, i, 0)
def fakedOf (y : Raw B) : Faked := ⟨K, (List.ofFn fun b => (y.1 b).1, y.2.1), padWith none fun b => some (y.1 b).2, y.2.2⟩
theorem fake_eq (T) : run g (sample (Common.unif ((Fin B → Seed) × Seed)) >>= fun x => fakePool id i K (List.ofFn x.1, x.2)) T =
    (run g (poolRaw id i K B) T).map fun r => (fakedOf K B r.1, r.2) := by
  have cast (l : List Seed) (B) (h : l.length = B) (v : Fin B → Seed) (hv : ∀ b : Fin B, v b = l[b]) (d) : fakePool id i K (l, d) =
      (each B fun b => blockRaw (id, i, b) K (v b)) >>= fun pages => blank .key (id, i, 0) >>= fun y =>
        writing (.digest .key (id, i, 0) y.front.tree.top y.front.test) d >>= fun _ => pure ⟨K, (l, d), padWith none fun b => some (pages b), y⟩ := by
    subst h; obtain rfl : v = fun b => l[b] := funext hv; rfl
  rw [poolRaw, run_same g _ ((each_draws _ _).left _), each_unif]
  refine ext_mean fun φ => ?_
  simp only [fun (x : (Fin B → Seed) × Seed) => cast (List.ofFn x.1) B (List.length_ofFn ..) x.1 (fun b => by simp) x.2, each_map, keyRaw, run_seq, run_map, run_bind,
    run_writing, run_pure, mean_bind, mean_map, mean_pure, mean_unif_prod, mean_comm (Common.unif Seed), fakedOf]
/-- The hidden values of a new pool, and the vault with them. -/
def poolLaw (y : Raw B) : PMF ((Fin B → Hidden Γ) × Hidden Γ) :=
  (each B fun b => blockLaw g (sheetOf k e) K (id, i, b) (y.1 b).2 (y.1 b).1).bind fun zs => (keyLaw g k (id, i, 0) y.2.2).map (zs, ·)
def stored {X : Type} (z : (Fin B → X) × X) (τ : Label Γ → Option X) : Label Γ → Option X :=
  update (fold B (fun b τ => update τ (lab id i B b) (some (z.1 b))) τ) (.key, id, i, 0) (some z.2)
theorem stored_block {X : Type} (z : (Fin B → X) × X) (τ) (b : Fin B) : stored id i B z τ (.block, id, i, b) = some (z.1 b) :=
  (update_of_ne (by simp) ..).trans ((fold_update (lab_inj id i B) _ τ).1 b)
theorem stored_cases {X : Type} (z : (Fin B → X) × X) (τ) (c) :
    stored id i B z τ c = τ c ∨ c.pool = (id, i) ∧ (stored id i B z τ c = some z.2 ∨ ∃ b, stored id i B z τ c = some (z.1 b)) := by
  by_cases a : c = (.key, id, i, 0)
  · subst a; exact .inr ⟨rfl, .inl (update_self ..)⟩
  by_cases a' : ∃ b, c = lab id i B b
  · obtain ⟨b, rfl⟩ := a'; exact .inr ⟨rfl, .inr ⟨b, stored_block ..⟩⟩
  · exact .inl ((update_of_ne a ..).trans ((fold_update (lab_inj id i B) _ τ).2 c fun b h => a' ⟨b, h⟩))
theorem pool_near (seals : Seals) {τ : Vault Γ} {T₀ T₂} (t : Tabs τ T₀ T₂) (new : ∀ c : Label Γ, c.pool = (id, i) → τ c = none) :
    Near (fun r w => r.1 = ⟨K, k, sheetOf k e, padWith none fun b => (w.2.1 b).page, w.2.2.key, w.1.1.2.2.front, (fakedOf K B w.1.1).listed⟩ ∧
        Tabs (stored id i B w.2 τ) r.2 w.1.2 ∧ Kept (fun y => ∃ c, owner y = some c ∧ c.pool = (id, i)) T₂ w.1.2)
      (4 * (count T₂ {c | c.pool = (id, i)} * eps)) (run g (reading (commitPool id i K B k e)) T₀)
      ((run g (poolRaw id i K B) T₂).bind fun r => (poolLaw g id i K B k e r.1).map (r, ·)) := by
  have left : commitPool id i K B k e = (each B fun b => commitBlock (id, i, b) K (sheetOf k e)) >>= fun pages =>
      (fun x => ⟨K, k, sheetOf k e, padWith none fun b => some (pages b), x.1, x.2.1, List.ofFn fun b => (pages b).node, x.2.2⟩) <$> (do
        let z ← sample (sealing (Keyed k)); let f ← z.commit (id, i, 0); (z, f, ·) <$> ora₃ (.digest .key (id, i, 0) f.tree.top f.test)) := by
    simp only [commitPool, map_bind, Functor.map_map, bind_pure_comp]
  have right : ((run g (poolRaw id i K B) T₂).bind fun r => (poolLaw g id i K B k e r.1).map (r, ·)) =
      (run g (each B fun b => blockBoth g (id, i, b) K (sheetOf k e)) T₂).bind fun r =>
        ((run g (keyRaw (id, i, 0)) r.2).bind fun s => (keyLaw g k (id, i, 0) s.1.2).map (s, ·)).map fun w =>
          (((fun b => (r.1 b).1, w.1.1), w.1.2), fun b => (r.1 b).2, w.2) := by
    rw [poolRaw, run_seq, run_eq, run_eq, each_late _ (f := fun b : Fin B => blockBoth g (id, i, b) K (sheetOf k e))
      (K := fun b r => blockLaw g (sheetOf k e) K (id, i, b) r.2 r.1) (j := Prod.mk) fun b s => by
        rw [← run_eq, ← run_eq, blockBoth, run_seq]; simp only [run_map, run_bind, PMF.map_comp]; rfl]
    refine ext_mean fun φ => ?_
    simp only [poolLaw, run_map, mean_bind, mean_map]
    exact mean_congr _ fun r _ => mean_comm ..
  rw [left, right, reading_seq, run_seq, reading_each, run_eq, run_eq]
  refine ((Near.each (Inv := fun τ T T' => Tabs τ T T' ∧ Kept (fun y => ∃ b, owner y = some (lab id i B b)) T₂ T')
    (Rel := fun _ (p : Page) (r : (Seed × Sketch) × Hidden Γ) => some p = r.2.page ∧ p.node = r.1.1)
    (Pre := fun b τ T => τ (lab id i B b) = none ∧ count T {lab id i B b} ≤ count T₂ {lab id i B b}) (u := fun b r τ => update τ (lab id i B b) (some r.2))
    (e := fun b => 4 * (count T₂ {lab id i B b} * eps)) (fun b τ T T' pre t => ?_) (fun b => ⟨new _ rfl, le_rfl⟩) ⟨t, fun _ _ _ => rfl⟩).bind
    (e' := 4 * (count T₂ {(.key, id, i, 0)} * eps)) ?_).mono (fun _ _ => _root_.id) ?_
  · rw [← run_eq, ← run_eq]
    refine (block_near g seals (id, i, b) K (sheetOf k e) t.1 pre.1).mono (fun r w c => ⟨c.1, ⟨c.2.1, t.2.trans c.2.2 (fun _ => _root_.id) fun _ h => ⟨b, h⟩⟩, fun j ne pre => ?_⟩)
      (by gcongr; exact pre.2)
    have ne' := (lab_inj id i B).ne ne
    exact ⟨(update_of_ne ne' ..).trans pre.1, (count_le le_rfl fun y c' m o => c.2.2 y (by simp [o]) fun a => ne' (m.symm.trans (Option.some.inj (o.symm.trans a)))).trans pre.2⟩
  · rintro ⟨pages, T⟩ ⟨rs, T'⟩ ⟨same, t, kept⟩
    rw [reading_map, run_map]
    refine Coupled.map ((key_near g seals (id, i, 0) k t (((fold_update (lab_inj id i B) _ τ).2 _ fun _ => by simp [lab]).trans (new _ rfl))).mono (fun r w c =>
      ⟨?_, c.2.1, kept.trans c.2.2 (fun _ ⟨_, h⟩ => ⟨_, h, rfl⟩) fun _ h => ⟨_, h, rfl⟩⟩) ?_)
    · have h₁ (b) : some (pages b) = (rs b).2.page := (same b).1
      have h₂ (b) : (pages b).node = (rs b).1.1 := (same b).2
      simp only [c.1, fakedOf, h₁, h₂]
    · gcongr
      exact count_le le_rfl fun y c m o => kept y (by simp [o]) fun ⟨b, a⟩ => by rw [o, m] at a; simp [lab] at a
  · rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_add, ← add_mul]
    gcongr
    refine (add_le_add_left (count_sum T₂ (lab_inj id i B)) _).trans ((count_add T₂ (Set.disjoint_singleton_right.2 (by rintro ⟨_, h⟩; simp [lab] at h))).trans
      (count_le ?_ fun _ _ _ _ => rfl))
    rintro _ (⟨b, rfl⟩ | rfl) <;> rfl

variable {g id i K B k e}
theorem goal_commit (seals : Seals) {C cap μ f T c} {n : Noted Γ} (a : n.Allows C cap (.commit id i K B k e)) (h : Spreads g (n, f) μ) :
    Goal g μ ((n, f), T) (fun t => (run g (reading (arguing n (.commit id i K B k e) t.1.2)) t.2).map fun r => (r.1.1, (n.after (.commit id i K B k e), r.1.2), r.2))
      ((run g (faking n (.commit id i K B k e) f) T).map fun r => (r.1.1, (n.after (.commit id i K B k e), r.1.2), r.2)) (owed ((n, f), T) + c) := by
  have next : Follows n (n.after (.commit id i K B k e)) := ⟨subset_rfl, fun _ _ => size_after a⟩
  obtain ⟨-, new, pos, -⟩ := a
  have split : count T (unused (n.after (.commit id i K B k e))) + count T {c | c.pool = (id, i)} ≤ count T (unused n) :=
    (count_add T (Set.disjoint_left.2 (by intro _ a b; exact a (.inl b)))).trans (count_le (by rintro _ (a | a); exacts [fun b => a (.inr b), fun b => new (a ▸ b)]) fun _ _ _ _ => rfl)
  have := step (g := g) (l := .pure ()) (μ' := μ) (put := fun _ τ => τ) (s := ((n, f), T)) (ρ := run g (poolRaw id i K B) T) (K := fun r => poolLaw g id i K B k e r.1)
    (W := fun _ => (run g (poolRaw id i K B) T).bind fun r => (poolLaw g id i K B k e r.1).map (r, ·)) (upd := fun _ => stored id i B) (e := owed ((n, f), T) + c) (ε := fun _ => 4 * (count T {c | c.pool = (id, i)} * eps))
    (out := fun r => ((fakedOf K B r.1).listed, (n.after (.commit id i K B k e), update f (id, i) (some (fakedOf K B r.1, k, sheetOf k e))), r.2))
    (p := fun t => (run g (reading (commitPool id i K B k e)) t.2).map fun r => (r.1.listed, (n.after (.commit id i K B k e), update t.1.2 (id, i) (some r.1)), r.2))
    (PMF.pure_bind ..) (mean_const ..).le (le_add_right (by unfold owed; gcongr; exact le_add_self.trans split)) fun _ _ τ t ht => ?_
  · rw [PMF.pure_bind] at this
    erw [PMF.map_id] at this
    convert this using 1
    · simp only [arguing, reading_map, run_map, PMF.map_comp]; rfl
    · rw [faking, ← map_bind, run_map, fake_eq]; simp only [PMF.map_comp]; rfl
  have unseen (c : Label Γ) (hc : c.pool = (id, i)) : τ c = none := by_contra fun a => new (hc ▸ ht.mine c a)
  have off {X : Type} (z : (Fin B → X) × X) (τ) {id' i'} (ne : (id', i') ≠ (id, i)) (κ b) : stored id i B z τ (κ, id', i', b) = τ (κ, id', i', b) :=
    (stored_cases ..).resolve_right fun a => ne a.1
  refine .left ((pool_near g id i K B k e seals ht.tabs unseen).mono ?_)
  rintro ⟨_, T₀⟩ ⟨⟨y, T'⟩, z⟩ ⟨rfl, tabs, kept⟩
  refine ⟨rfl, ⟨rfl, tabs, fun c hc => ?_, fun id' i' => ?_⟩, ?_, le_add_right ?_⟩
  · obtain a | a := stored_cases id i B z τ c
    exacts [.inr (ht.mine c (a ▸ hc)), .inl a.1]
  · by_cases same : (id', i') = (id, i)
    · cases same
      simp only [update_self]
      refine .some ⟨rfl, rfl, rfl, rfl, fun b hb => dif_neg (by simpa [fakedOf] using hb), fun b hb => ?_, _, update_self .., rfl⟩
      replace hb : b < B := by simpa [fakedOf] using hb
      exact ⟨_, stored_block id i B z τ ⟨b, hb⟩, dif_pos hb⟩
    · simp only [update_of_ne same]
      exact rel_mono (ht.pools id' i') fun _ _ p => ⟨p.K, p.key, p.sheet, p.front, p.lacks, fun b hb => off z τ same _ _ ▸ p.page b hb, off z τ same _ _ ▸ p.sealed⟩
  · obtain ⟨st, fill, small, w⟩ := h
    let laws := (fun b : Fin B => blockLaw g (sheetOf k e) K (id, i, b) (y.1 b).2 (y.1 b).1, keyLaw g k (id, i, 0) y.2.2)
    refine ⟨stored id i B laws st, ?_, fun c p hp => ?_, fun id' i' x hx => ?_⟩
    · have := (fills_fold (lab id i B) laws.1 fill).put (.key, id, i, 0) laws.2
      simp only [poolLaw, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp] at this ⊢
      rw [PMF.bind_comm] at this
      exact this
    · obtain a | ⟨-, a | ⟨b, a⟩⟩ := stored_cases id i B laws st c
      · exact small c p (a ▸ hp)
      · cases a.symm.trans hp; exact key_small g seals _ _ _
      · cases a.symm.trans hp; exact block_small g seals _ _ _ _ _
    by_cases same : (id', i') = (id, i)
    · cases same
      obtain rfl : (fakedOf K B y, k, sheetOf k e) = x := by simpa using hx
      refine ⟨update_self .., pos, fun b hb => ?_, fun _ => update_self ..⟩
      replace hb : b < B := by simpa [fakedOf] using hb
      exact ⟨_, _, dif_pos hb, fun _ => stored_block id i B laws st ⟨b, hb⟩⟩
    · exact (w id' i' x ((update_of_ne same ..).symm.trans hx)).follows next fun _ _ _ => off laws st same _ _
  · unfold owed
    rw [← mul_add, ← add_mul]
    gcongr
    exact (add_le_add_left (count_le le_rfl fun y c m o => kept y (by simp [o]) fun ⟨_, a, b⟩ => by cases o.symm.trans a; exact m (.inl b)) _).trans split

end Glaze.Game.Joined.Argument.Hiding

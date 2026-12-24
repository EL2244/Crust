import Model.PM.ApartA
/-! H apart from the functionality on a pool. -/
namespace E2E.PM.Ap
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E.PF2
open Lighter (CallS AnsS Vq PS Nonce Phase Two ysLaw plant takeAll)
open Lighter.Layer (chooseP stepP)
attribute [local irreducible] unifNat draws prodF unif ysLaw chooseP Lighter.each copyM Lighter.Level.abar
variable {M : Mat} {sb : Lighter.Ball} {k : Lighter.Key}

def setP (σ : PS Nonce Phase) (tb : Tb) : PS Nonce Phase := { σ with low := { σ.low with tbl := tb } }
def ents : Phase → List Lighter.Ent | .fixed l => l | .tested l _ => l | .done => []
def Fits (M : Mat) (b : Nat) (ws : Nat → Nat → Vq) (e : (Nat × Nat) × Nonce) : Prop := e.1.1 < b ∧ ws e.1.1 e.1.2 = KL.abar M e.2.y
structure Rel (M : Mat) (σ : PS Nonce Phase) (s : WM × PS Nonce Phase) : Prop where
  tbl : s.1.tbl = σ.low.tbl
  st : ∃ ρ, s.2 = setP σ ρ ∧ Sub ρ σ.low.tbl
  blk : σ.low.blocks = []
  nb : s.1.nb = σ.blocks
  pool : ∀ e ∈ σ.pool, Fits M σ.blocks s.1.ws e
  phs : ∀ φ ∈ σ.phases, ∀ e ∈ ents φ, Fits M σ.blocks s.1.ws (e.1, e.2.1)
def phOf (js : List (Nat × Nat)) (ns : List Nonce) (o : Option (List Two)) : Phase := match o with | some cs => .fixed (js.zip (ns.zip cs)) | none => .done
theorem fits_up {b : Nat} {ws : Nat → Nat → Vq} {e} (h : Fits M b ws e) (w : Nat → Vq) : Fits M (b + 1) (E2E.upd ws b w) e :=
  ⟨Nat.lt_succ_of_lt h.1, by rw [E2E.upd, if_neg (Nat.ne_of_lt h.1)]; exact h.2⟩
def after (σ : PS Nonce Phase) (μ : Y) (js : List (Nat × Nat)) (ns : List Nonce) (pool : Lighter.Pool Nonce) (r : Ch) : PS Nonce Phase :=
  ⟨⟨r.2, μ :: σ.low.used, σ.low.stage, σ.low.blocks⟩, σ.blocks, pool, σ.phases ++ [phOf js ns (r.1.mapM (·.2))]⟩
theorem phase_eq {σ : PS Nonce Phase} {μ l ns pool} (e : takeAll (l.map fun p : Lighter.Pos => (p.1, p.2.1)) σ.pool = some (ns, pool))
    (c : 1 ≤ l.length ∧ l.length ≤ 20) (G) : (KL.stepP sb M k true σ (.phase μ l)).E G =
    (KL.chooseP sb M μ ((l.zip ns).map fun p i => KL.abar M p.2.y i + p.1.2.2 i) σ.low.tbl).E fun r =>
      G (.offsets (r.1.map (·.1)), after σ μ (l.map fun p => (p.1, p.2.1)) ns pool r) := by
  simp only [stepP, e, if_pos c, if_true, E_map]
  refine E_congr _ fun r => ?_
  unfold after
  cases r.1.mapM (·.2) <;> rfl
theorem step_ap (hA : KL.Apart M) (σ : PS Nonce Phase) (s : WM × PS Nonce Phase) (q : CallS) (h : Rel M σ s) (f : AnsS × PS Nonce Phase → Rat)
    (f' : AnsS × (WM × PS Nonce Phase) → Rat) (hf : ∀ a t t', Rel M t t' → f (a, t) ≤ f' (a, t')) (f0 : ∀ r, 0 ≤ f' r) :
    (KL.stepP sb M k true σ q).E f ≤ (wrap (wrapM sb M) (KL.stepP sb M k true) s q).E f' := by
  obtain ⟨o, σ'⟩ := s
  obtain ⟨h1, ⟨ρ, h2, h3⟩, h4, h5, h6, h7⟩ := h
  dsimp only at h1 h2 h5 h6 h7
  subst h2
  have sm : Rel M σ (o, setP σ ρ) := ⟨h1, ⟨ρ, rfl, h3⟩, h4, h5, h6, h7⟩
  have g : ∀ i a, Lighter.Layer.St.get σ.low i a = .done := fun i a => by unfold Lighter.Layer.St.get; rw [h4]; split <;> rfl
  have g' : ∀ i a, Lighter.Layer.St.get (setP σ ρ).low i a = .done := fun i a => by
    unfold Lighter.Layer.St.get; rw [show (setP σ ρ).low.blocks = [] from h4]; split <;> rfl
  have e1 : (setP σ ρ).low.stage = σ.low.stage := rfl
  have e2 : (setP σ ρ).phases = σ.phases := rfl
  have e3 : (setP σ ρ).blocks = σ.blocks := rfl
  have e4 : (setP σ ρ).pool = σ.pool := rfl
  have e5 : (setP σ ρ).low.tbl = ρ := rfl
  rw [wrap, E_map]
  dsimp only
  cases q with
  | base c =>
    cases c with
    | hash x =>
      simp only [wrapM, run, E_bind, E_pure, stepP, Lighter.Layer.step, E_map, h1]
      refine E_mono_supp fun r hr => hf _ _ _ ⟨rfl, ⟨ρ, rfl, fun z e => h3 z ?_⟩, h4, h5, h6, h7⟩
      cases u : look σ.low.tbl z with
      | none => rfl
      | some y => have := (Bk.lazy_facts hr).2 _ _ u; rw [show look r.2 z = none from e] at this; cases this
    | sample row n xa void =>
      simp only [wrapM, run, E_bind]
      cases e : KL.rows[row]? with
      | none => simp only [stepP, e, E_pure, run]; exact hf _ _ _ sm
      | some R =>
        by_cases c : 1 ≤ n ∧ n ≤ 63
        · by_cases c' : 2 ^ 61 ≤ σ.blocks
          · simp only [stepP, e, c, c', e3, and_self, if_true, E_zero_dist]; exact Rat.le_refl
          · simp only [stepP, e, c, c', e3, e4, and_self, and_false, if_true, if_false, E_bind, E_map, run, E_pure, h5]
            refine E_mono _ fun x => E_mono _ fun y => hf _ _ _ ⟨h1, ⟨ρ, rfl, h3⟩, h4, rfl, fun z m => ?_, fun φ a z b => fits_up (h7 φ a z b) _⟩
            rcases List.mem_append.1 m with m | m
            · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 m
              exact ⟨Nat.lt_succ_self _, by simp only [E2E.upd, if_true, List.mem_range.1 ha]⟩
            · exact fits_up (h6 z m) _
        · simp only [stepP, e, c, if_false, E_pure, run]; exact hf _ _ _ sm
    | key =>
      simp only [wrapM, run, E_bind, stepP, Lighter.Layer.step, E_map, E_pure, e1]
      by_cases c : σ.low.stage = 0 <;> simp only [c, if_true, if_false] <;> exact hf _ _ _ ⟨h1, ⟨ρ, rfl, h3⟩, h4, h5, h6, h7⟩
    | convert V =>
      simp only [wrapM, run, E_bind, stepP, Lighter.Layer.step, E_map, E_pure, e1]
      by_cases c : σ.low.stage = 1 <;> simp only [c, if_true, if_false] <;> exact hf _ _ _ ⟨h1, ⟨ρ, rfl, h3⟩, h4, h5, h6, h7⟩
    | opn i a μ wa => simp only [wrapM, run, E_bind, stepP, Lighter.Layer.step, g, g', E_map, E_pure]; exact hf _ _ _ sm
    | test i a c => simp only [wrapM, run, E_bind, stepP, Lighter.Layer.step, g, g', E_map, E_pure]; exact hf _ _ _ sm
    | release i a => simp only [wrapM, run, E_bind, stepP, Lighter.Layer.step, g, g', E_map, E_pure]; exact hf _ _ _ sm
  | test p =>
    simp only [wrapM, run, E_bind, E_pure]
    cases e : σ.phases[p]? with
    | none => simp only [stepP, e2, e, E_pure]; exact hf _ _ _ sm
    | some φ =>
      cases φ <;> simp only [stepP, e2, e, E_pure, E_map]
      · refine E_mono _ fun r => hf _ _ _ ⟨h1, ⟨ρ, rfl, h3⟩, h4, h5, h6, fun φ m => ?_⟩
        rcases List.mem_or_eq_of_mem_set m with m | rfl
        · exact h7 φ m
        · exact fun z u => h7 _ (List.mem_of_getElem? e) z u
      all_goals exact hf _ _ _ sm
  | release p =>
    simp only [wrapM, run, E_bind, E_pure]
    cases e : σ.phases[p]? with
    | none => simp only [stepP, e2, e, E_pure]; exact hf _ _ _ sm
    | some φ =>
      cases φ <;> simp only [stepP, e2, e, E_pure]
      · exact hf _ _ _ sm
      · refine hf _ _ _ ⟨h1, ⟨ρ, rfl, h3⟩, h4, h5, fun z m => ?_, fun φ m => ?_⟩
        · rcases List.mem_append.1 m with m | m
          · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 m
            exact h7 _ (List.mem_of_getElem? e) a (List.mem_of_mem_drop ha)
          · exact h6 z m
        · rcases List.mem_or_eq_of_mem_set m with m | rfl
          · exact h7 φ m
          · exact fun _ z => nomatch z
      · exact hf _ _ _ sm
  | phase μ l =>
    simp only [wrapM, run, E_bind]
    cases e : takeAll (l.map fun p => (p.1, p.2.1)) σ.pool with
    | none => simp only [stepP, e4, e, run, E_pure]; exact hf _ _ _ sm
    | some u =>
      obtain ⟨ns, pool⟩ := u
      obtain ⟨t1, t2, t3⟩ := take_ok (P := Fits M σ.blocks o.ws) (fun _ a => a.2) l _ e h6
      by_cases c : 1 ≤ l.length ∧ l.length ≤ 20
      · rw [phase_eq e c, phase_eq (σ := setP σ ρ) e c, e5]
        refine Rat.le_trans (copy_le (k := k) hA μ _ true _ ρ h3 (after σ μ (l.map fun p => (p.1, p.2.1)) ns pool) (fun _ => rfl) _
          (fun r u => f' (.offsets (r.1.map (·.1)), { o with tbl := u.1 }, u.2)) (fun _ _ => f0 _) fun r r' a b s => ?_)
          (le_of_eq' (E_congr _ fun r => by
            rw [show after (setP σ ρ) μ (l.map fun p => (p.1, p.2.1)) ns pool r = after σ μ (l.map fun p => (p.1, p.2.1)) ns pool r from rfl]
            simp only [E_run_map, t3, h1]))
        dsimp only [after]
        rw [← a, ← b rfl]
        refine hf _ _ _ ⟨rfl, ⟨r'.2, rfl, s⟩, h4, h5, t1, fun φ m => ?_⟩
        rcases List.mem_append.1 m with m | m
        · exact h7 φ m
        · rw [List.mem_singleton.1 m]
          unfold phOf
          split
          · exact t2 _
          · exact fun _ z => nomatch z
      · simp only [stepP, e4, e, if_neg c, run, E_pure]; exact hf _ _ _ sm
end E2E.PM.Ap
namespace E2E.PM
open Skel Skel.Dist Skel.Prog
theorem stApart : StApart := fun sb M k hA α T g g0 => by
  unfold apartM
  rw [E_run_map]
  refine Rat.le_trans ?_ (le_of_eq' (E_run_via (wrapM sb M) (KL.stepP sb M k true) T {} .init fun r => g r.1 r.2.2.low.used).symm)
  refine run_sim (Ap.Rel M) (Ap.step_ap hA) T _ _ ⟨rfl, ⟨[], rfl, fun _ h => h⟩, rfl, rfl, fun _ h => (by cases h), fun _ h => (by cases h)⟩ _ _ (fun x t t' h => ?_) fun _ => g0 ..
  obtain ⟨ρ, e, -⟩ := h.st
  dsimp only
  rw [e]; exact Rat.le_refl
end E2E.PM

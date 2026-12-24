import Model.QL.OutA
/-! The functionality over written points against the functionality with a table of its own: steps. -/
namespace E2E.QM.Out
open MM Fields Classical Skel Skel.Q Skel.Dist Skel.Prog E2E.PF2
open Lighter (CallS AnsS StS Vq)
open Lighter.Layer (stepS)
attribute [local irreducible] unifNat draws prodF unif
variable {A : Mat} {sb : Lighter.Ball} {k : Lighter.Key}

def setT (σ : StS) (tb : Tb) : StS := { σ with low := { σ.low with tbl := tb } }
structure Rel (A : Mat) (s : StS × (Tb × Tb)) (s' : WO × (Tb × StS)) : Prop where
  own : s'.2.1 = s.2.2
  st : s'.2.2 = setT s.1 s.2.1
  ov : ∀ x, look s'.1.ov x = look s.2.1 x
  blk : s.1.low.blocks = []
  nb : s'.1.nb = s.1.blocks
  non : ∀ j N, s.1.nonce j = some N → j.1 < s.1.blocks ∧ s'.1.ws j.1 j.2 = KL.abar A N.y
  keys : ∀ e ∈ s.2.1, ∃ μ ∈ s.1.low.used, ∃ z, e.1 = bytesOf μ ++ z
def Oth : CallS → Prop | .base (.hash _) => False | .base (.sample ..) => False | .phase .. => False | _ => True
def Keep (σ σ₁ : StS) : Prop := σ₁.low.blocks = [] ∧ σ₁.blocks = σ.blocks ∧ σ₁.low.used = σ.low.used ∧
  ∀ j N, σ₁.nonce j = some N → ∃ N₀, σ.nonce j = some N₀ ∧ N.y = N₀.y
theorem mark_some {ν : Nat × Nat → Option Lighter.Nonce} {l b j N} (h : Lighter.mark ν l b j = some N) : ∃ N₀, ν j = some N₀ ∧ N.y = N₀.y := by
  unfold Lighter.mark at h
  split at h
  · cases e : ν j with
    | none => rw [e] at h; cases h
    | some N₀ => rw [e] at h; cases h; exact ⟨N₀, rfl, rfl⟩
  · exact ⟨N, h, rfl⟩
theorem implF_oth (σ : StS) {q : CallS} (h : Oth q) : implF sb A k σ q = .coin (KL.stepS sb A k σ q) .ret := by
  cases q with
  | base c => cases c <;> first | rfl | exact h.elim
  | phase μ l => exact h.elim
  | _ => rfl
theorem wrapO_oth (s : WO) {q : CallS} (h : Oth q) : wrapO A s q = askF q fun a => .ret (a, s) := by
  cases q with
  | base c => cases c <;> first | rfl | exact h.elim
  | phase μ l => exact h.elim
  | _ => rfl
theorem other {σ : StS} (hb : σ.low.blocks = []) (tb : Tb) {q : CallS} (hq : Oth q) (G G' : AnsS × StS → Rat)
    (h : ∀ a σ₁, Keep σ σ₁ → G (a, σ₁) ≤ G' (a, setT σ₁ tb)) : (KL.stepS sb A k σ q).E G ≤ (KL.stepS sb A k (setT σ tb) q).E G' := by
  have s0 : ∀ j N, σ.nonce j = some N → ∃ N₀, σ.nonce j = some N₀ ∧ N.y = N₀.y := fun _ N e => ⟨N, e, rfl⟩
  have g : ∀ i a, Lighter.Layer.St.get σ.low i a = .done := fun i a => by unfold Lighter.Layer.St.get; rw [hb]; split <;> rfl
  have g' : ∀ i a, Lighter.Layer.St.get (setT σ tb).low i a = .done := fun i a => by
    unfold Lighter.Layer.St.get; rw [show (setT σ tb).low.blocks = [] from hb]; split <;> rfl
  have e1 : (setT σ tb).low.stage = σ.low.stage := rfl
  have e2 : (setT σ tb).phases = σ.phases := rfl
  cases q with
  | base c =>
    cases c with
    | hash x => exact hq.elim
    | sample row f xa void => exact hq.elim
    | key =>
      simp only [stepS, Lighter.Layer.step, E_map, E_pure, e1]
      by_cases c : σ.low.stage = 0 <;> simp only [c, if_true, if_false] <;> exact h _ _ ⟨hb, rfl, rfl, s0⟩
    | convert V =>
      simp only [stepS, Lighter.Layer.step, E_map, E_pure, e1]
      by_cases c : σ.low.stage = 1 <;> simp only [c, if_true, if_false] <;> exact h _ _ ⟨hb, rfl, rfl, s0⟩
    | opn i a μ wa => simp only [stepS, Lighter.Layer.step, g, g', E_map, E_pure]; exact h _ _ ⟨hb, rfl, rfl, s0⟩
    | test i a c => simp only [stepS, Lighter.Layer.step, g, g', E_map, E_pure]; exact h _ _ ⟨hb, rfl, rfl, s0⟩
    | release i a => simp only [stepS, Lighter.Layer.step, g, g', E_map, E_pure]; exact h _ _ ⟨hb, rfl, rfl, s0⟩
  | phase μ l => exact hq.elim
  | test p =>
    cases e : σ.phases[p]? with
    | none => simp only [stepS, e2, e, E_pure]; exact h _ _ ⟨hb, rfl, rfl, s0⟩
    | some φ =>
      cases φ <;> simp only [stepS, e2, e, E_pure, E_map]
      · exact E_mono _ fun r => h _ _ ⟨hb, rfl, rfl, s0⟩
      all_goals exact h _ _ ⟨hb, rfl, rfl, s0⟩
  | release p =>
    cases e : σ.phases[p]? with
    | none => simp only [stepS, e2, e, E_pure]; exact h _ _ ⟨hb, rfl, rfl, s0⟩
    | some φ =>
      cases φ <;> simp only [stepS, e2, e, E_pure]
      · exact h _ _ ⟨hb, rfl, rfl, s0⟩
      · exact h _ _ ⟨hb, rfl, rfl, fun _ _ => mark_some⟩
      · exact h _ _ ⟨hb, rfl, rfl, s0⟩
theorem pts_eq (μ : Y) {ν : Nat × Nat → Option Lighter.Nonce} {ws : Nat → Nat → Vq} (hw : ∀ j N, ν j = some N → ws j.1 j.2 = KL.abar A N.y)
    (l : List Lighter.Pos) (ns : List Lighter.Nonce) (ds : List Y) (h : (l.map fun p => (p.1, p.2.1)).mapM ν = some ns) :
    ((l.zip ds).flatMap fun p => KL.pointsAt A μ (fun i => ws p.1.1 p.1.2.1 i + p.1.2.2 i) p.2) =
      ptsOf A μ ((l.zip ns).map fun p i => KL.abar A p.2.y i + p.1.2.2 i) ds := by
  induction l generalizing ns ds with
  | nil => rfl
  | cons p l ih =>
    rw [List.map_cons, List.mapM_cons] at h
    cases h1 : ν (p.1, p.2.1) with
    | none => rw [h1] at h; cases h
    | some N =>
      cases h2 : (l.map fun p => (p.1, p.2.1)).mapM ν with
      | none => rw [h1, h2] at h; cases h
      | some ns' =>
        rw [h1, h2] at h; cases h
        cases ds with
        | nil => rfl
        | cons d ds =>
          have := ih ns' ds h2
          have e : ws p.1 p.2.1 = KL.abar A N.y := hw _ _ h1
          simp only [ptsOf, List.zip_cons_cons, List.map_cons, List.flatMap_cons, e] at this ⊢
          rw [this]
theorem pts_mem {μ : Y} {ws : List Vq} {ds : List Y} {x : Bytes} (h : x ∈ ptsOf A μ ws ds) : ∃ z, x = bytesOf μ ++ z := by
  obtain ⟨p, _, hp⟩ := List.mem_flatMap.1 h
  obtain ⟨ν, _, rfl⟩ := List.mem_map.1 hp
  exact ⟨_, rfl⟩

theorem step_le (s : StS × (Tb × Tb)) (s' : WO × (Tb × StS)) (q : CallS) (h : Rel A s s') (f : AnsS × (StS × (Tb × Tb)) → Rat)
    (f' : AnsS × (WO × (Tb × StS)) → Rat) (hf : ∀ a t t', Rel A t t' → f (a, t) ≤ f' (a, t')) (f0 : ∀ r, 0 ≤ f r) :
    (wrap (implF sb A k) (stL A) s q).E f ≤ (wrap (wrapO A) (stR sb A k) s' q).E f' := by
  obtain ⟨σ, ov, τ⟩ := s
  obtain ⟨o, τ', σ'⟩ := s'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6 h7
  subst h1 h2
  have same : Rel A (σ, ov, τ') (o, τ', setT σ ov) := ⟨rfl, rfl, h3, h4, h5, h6, h7⟩
  rw [wrap, wrap, E_map, E_map]
  dsimp only
  by_cases hq : Oth q
  · rw [implF_oth σ hq, wrapO_oth o hq]
    simp only [askF, run, E_bind, E_pure, stR_ask]
    refine other h4 ov hq _ _ fun a σ₁ c => hf _ _ _ ⟨rfl, rfl, h3, c.1, h5.trans c.2.1.symm, fun j N e => ?_, c.2.2.1 ▸ h7⟩
    obtain ⟨N₀, a, b⟩ := c.2.2.2 j N e
    rw [b, c.2.1]; exact h6 j N₀ a
  cases q with
  | base c =>
    cases c with
    | hash x =>
      cases e : look ov x with
      | some y =>
        simp only [implF, wrapO, h3, e, askH, upR, E_run_map, run, E_bind, E_pure, stL_some e]
        exact hf _ _ _ same
      | none =>
        simp only [implF, wrapO, h3, e, askH, askO, upR, E_run_map, run, E_bind, E_pure, stL_none e, stR_own]
        exact E_mono _ fun r => hf _ _ _ ⟨rfl, rfl, h3, h4, h5, h6, h7⟩
    | sample row g xa void =>
      have e1 : implF sb A k σ (.base (.sample row g xa void)) = .coin (KL.stepS sb A k σ (.base (.sample row g xa void))) .ret := rfl
      have e2 : (setT σ ov).blocks = σ.blocks := rfl
      have e3 : (setT σ ov).nonce = σ.nonce := rfl
      rw [e1]
      simp only [wrapO, askF, run, E_bind, E_pure, stR_ask]
      cases e : KL.rows[row]? with
      | none => simp only [stepS, e, E_pure, run]; exact hf _ _ _ same
      | some R =>
        by_cases c : 1 ≤ g ∧ g ≤ 63
        · simp only [stepS, e, c, and_self, if_true, E_bind, E_map, run, E_pure, e2, e3]
          refine E_mono _ fun x => E_mono _ fun y => hf _ _ _ ⟨rfl, rfl, h3, h4, congrArg (· + 1) h5, fun j N hj => ?_, h7⟩
          dsimp only at hj ⊢
          split at hj
          · rename_i b
            cases hj
            exact ⟨by omega, by simp only [upd, h5, b.1, b.2, if_true]⟩
          · obtain ⟨a, b⟩ := h6 j N hj
            exact ⟨by omega, by rw [upd, if_neg (by omega)]; exact b⟩
        · simp only [stepS, e, c, if_false, E_pure, run]; exact hf _ _ _ same
    | _ => exact (hq trivial).elim
  | phase μ l =>
    have e3 : (setT σ ov).nonce = σ.nonce := rfl
    have e4 : (setT σ ov).low.tbl = ov := rfl
    simp only [wrapO, askF, run, E_bind, stR_ask]
    cases e : (l.map fun p => (p.1, p.2.1)).mapM σ.nonce with
    | none => simp only [implF, stepS, e3, e, run, E_pure]; exact hf _ _ _ same
    | some ns =>
      by_cases c : 1 ≤ l.length ∧ l.length ≤ 20 ∧ (l.map fun p => (p.1, p.2.1)).Nodup ∧ ns.all (·.free) = true
      · simp only [implF, stepS, e3, e4, e, if_pos c, E_run_map, E_map]
        refine Rat.le_trans (choose_le μ _ ov τ' _ fun _ => f0 _) (choose_on μ _ ov _ _ fun r hr => ?_)
        rw [pts_eq μ (fun j N hj => (h6 j N hj).2) l ns _ e, readF_run _ _ _ hr.has]
        refine hf _ _ _ ⟨rfl, rfl, fun x => ?_, h4, h5, fun j N hj => ?_, fun x hx => ?_⟩
        · dsimp only
          rw [look_read]
          split
          · rename_i m; exact (gv_some (hr.has x m)).symm
          · rename_i m; exact (h3 x).trans (hr.oth x m).symm
        · obtain ⟨N₀, a, b⟩ := mark_some hj
          rw [b]; exact h6 j N₀ a
        · rcases hr.keys x hx with m | m
          · obtain ⟨μ', a, b⟩ := h7 x m
            exact ⟨μ', List.mem_cons_of_mem _ a, b⟩
          · exact ⟨μ, List.mem_cons_self, pts_mem m⟩
      · simp only [implF, stepS, e3, e, if_neg c, run, E_pure]; exact hf _ _ _ same
  | _ => exact (hq trivial).elim
end E2E.QM.Out

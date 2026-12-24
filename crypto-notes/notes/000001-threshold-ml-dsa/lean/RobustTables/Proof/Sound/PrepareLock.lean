import RobustTables.Proof.Sound.PreparePlan

/-! # Progress: the roots of a batch -/
noncomputable section
namespace RobustTables.Sound.Batch
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
namespace Lock

/-- A loop over all parties, where a fact on each value may read the state, and the other steps keep it. -/
theorem path_each_state {Q α σ : Type} {R : Q → Type} {step : (x : Q) → σ → R x → σ → Prop} {n : ℕ} {f : Fin n → Prog Q R α} {v : Fin n → α}
    {I : ℕ → σ → Prop} {P : Fin n → α → σ → Prop} {s t : σ}
    (h : ∀ (i : Fin n) s a t, I i s → Path step (f i) s a t → I (i + 1) t ∧ P i a t)
    (keep : ∀ (i k : Fin n) c s a t, k ≠ i → I i s → Path step (f i) s a t → P k c s → P k c t)
    (hx : Path step (each n f) s v t) (i : I 0 s) : I n t ∧ ∀ i, P i (v i) t := by
  induction n generalizing s I with
  | zero => obtain ⟨-, rfl⟩ := hx; exact ⟨i, fun i => i.elim0⟩
  | succ n ih =>
    simp only [each_succ, path_bind, path_pure] at hx
    obtain ⟨a, u, h1, w, u', h2, rfl, rfl⟩ := hx
    have e := h 0 s a u i h1
    have e' := ih (I := fun k => I (k + 1)) (P := fun i => P i.succ) (fun i s a t hi hp => h i.succ s a t hi hp)
      (fun i k c s a t ne hi hp => keep i.succ k.succ c s a t (fun e => ne (Fin.succ_injective _ e)) hi hp) h2 e.1
    have e₀ := path_each (I := fun k s => I (k + 1) s ∧ P 0 a s) (P := fun _ _ => True)
      (fun i s c t hi hp => ⟨⟨(h i.succ s c t hi.1 hp).1, keep i.succ 0 a s c t (Fin.succ_ne_zero i).symm hi.1 hp hi.2⟩, trivial⟩) h2 e
    exact ⟨e'.1, Fin.cases e₀.1.2 e'.2⟩

section Rows
variable {β γ : Type}
theorem foldl_other (rows : List ((ℕ × β) × γ)) (φ : ℕ → β) {a : ℕ} (h : a ∉ rows.map (·.1.1)) :
    rows.foldl (fun g x => update g x.1.1 x.1.2) φ a = φ a := by
  induction rows generalizing φ with
  | nil => rfl
  | cons x rows ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, ih _ h.2, update_of_ne h.1]
theorem foldl_row (rows : List ((ℕ × β) × γ)) (φ : ℕ → β) (h : (rows.map (·.1.1)).Nodup) :
    ∀ x ∈ rows, rows.foldl (fun g x => update g x.1.1 x.1.2) φ x.1.1 = x.1.2 := by
  induction rows generalizing φ with
  | nil => intro x hx; cases hx
  | cons y rows ih =>
    rw [List.map_cons, List.nodup_cons] at h
    intro x hx
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [foldl_other _ _ h.1, update_self]
    · exact ih _ h.2 x hx
end Rows

variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed}
/-- The lock of an honest preparer. -/
theorem lock_move {j : p.Party} {b : Name} {F : X.Front} {W : X.Held} {V : Vault p} (nd : (X.leaves b j).Nodup) (may : F.MayLock C j b) {a t}
    (h : Plays C C' Q key g (play (.lock j b)) (F, W, V) a t) :
    ∃ φ : Name → Salt × Sent, t = ({ F.move j b .locked with formed := update F.formed j φ }, W, V) ∧
      (∀ x ∈ X.leaves b j, (φ x).2 = g.honest C' key F V x j) ∧
      a = some (g.early (.root b j ((X.leaves b j).map fun x => g.early (.leaf x j (φ x).1 (φ x).2)))) := by
  rw [plays_play] at h
  simp only [Firm.move, if_pos may, mem_fixed_bind, mem_fixed_pure, mem_fixed_mapM, mem_truth, mem_remake, mem_leaf, mem_root, mem_fixed_sample,
    exists_eq_left] at h
  obtain ⟨rows, hr, e⟩ := h
  have names : rows.map (·.1.1) = X.leaves b j := by
    clear e nd
    generalize X.leaves b j = l at hr
    induction hr with
    | nil => rfl
    | cons h _ ih => obtain ⟨s, -, rfl⟩ := h; rw [List.map_cons, ih]
  have each : ∀ x ∈ rows, x.1.2.2 = g.honest C' key F V x.1.1 j ∧ x.2 = g.early (.leaf x.1.1 j x.1.2.1 x.1.2.2) := by
    clear e nd names
    generalize X.leaves b j = l at hr
    induction hr with
    | nil => intro x hx; cases hx
    | cons h _ ih =>
      obtain ⟨s, -, rfl⟩ := h
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [⟨rfl, rfl⟩, ih x hx]
  have row := foldl_row rows (F.formed j) (names ▸ nd)
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  refine ⟨_, e₂, fun x hx => ?_, e₁.trans (congrArg (fun l => some (g.early (.root b j l))) ?_)⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (names ▸ hx)
    rw [row y hy]; exact (each y hy).1
  · rw [← names, List.map_map]
    exact List.map_congr_left fun y hy => by rw [comp_apply, row y hy]; exact (each y hy).2
end Lock

theorem locks_of : Keeps → KeepsNet → Locks := by
  intro _ _ p X C C' Q ε key g Z fine b ⟨N, F, W, V⟩ a ⟨N', F', W', V'⟩ set un fresh h
  obtain ⟨c, s, M, hp, ans, quiet, net⟩ := runs_lock h
  have nd (j) : (X.leaves b j).Nodup := (nodup_attempts fine.ok b).filter _
  have main := Lock.path_each_state
    (I := fun k s => ∃ st fo, s = ({ F with stage := st, formed := fo }, W, V) ∧ (∀ j b', b' ≠ b → st j b' = F.stage j b') ∧
      ∀ j : p.Party, k ≤ j.val → st j b = .fresh)
    (P := fun j r s => j ∈ X.crew b \ C → s.1.stage j b = .locked ∧ (∀ x ∈ X.leaves b j, (s.1.formed j x).2 = g.honest C' key F V x j) ∧
      r = some (g.early (.root b j ((X.leaves b j).map fun x => g.early (.leaf x j (s.1.formed j x).1 (s.1.formed j x).2)))))
    (fun j s r t ⟨st, fo, e, h₁, h₂⟩ hp => by
      subst e
      rcases path_ite.1 hp with ⟨m, hp⟩ | ⟨m, rfl, rfl⟩
      · obtain ⟨φ, rfl, h₃, h₄⟩ := Lock.lock_move (F := { F with stage := st, formed := fo }) (nd j) ⟨m, h₂ j le_rfl, set.named, un.named⟩ hp
        refine ⟨⟨_, _, rfl, fun i b' ne => ?_, fun i hi => ?_⟩, fun _ => ?_⟩
        · by_cases e : i = j
          · subst e; simp only [Front.move, update_self, update_of_ne ne]; exact h₁ _ _ ne
          · simp only [Front.move, update_of_ne e]; exact h₁ _ _ ne
        · have e : i ≠ j := fun e => by subst e; omega
          simp only [Front.move, update_of_ne e]; exact h₂ i (by omega)
        · dsimp only [Front.move]; rw [update_self, update_self, update_self]; exact ⟨rfl, h₃, h₄⟩
      · exact ⟨⟨_, _, rfl, h₁, fun i hi => h₂ i (by omega)⟩, fun m' => (m m').elim⟩)
    (fun j k r s r' t ne ⟨st, fo, e, h₁, h₂⟩ hp hk => by
      subst e
      rcases path_ite.1 hp with ⟨m, hp⟩ | ⟨m, rfl, rfl⟩
      · obtain ⟨φ, rfl, -, -⟩ := Lock.lock_move (F := { F with stage := st, formed := fo }) (nd j) ⟨m, h₂ j le_rfl, set.named, un.named⟩ hp
        dsimp only [Front.move] at hk ⊢; rw [update_of_ne ne, update_of_ne ne]; exact hk
      · exact hk)
    hp ⟨F.stage, F.formed, rfl, fun _ _ _ => rfl, fun j _ => fresh j⟩
  obtain ⟨⟨st, fo, rfl, h₁, -⟩, done⟩ := main
  obtain ⟨e₁, e₂, ⟨T, e₃, -⟩, -, roots, -, -⟩ := quiet
  dsimp only at e₁ e₂ e₃ roots net ans
  subst e₁ e₂ e₃ net
  refine ⟨⟨.of_eq rfl h₁ (fun _ _ => id) (fun _ _ => rfl) fun _ _ _ _ _ => id, fun b' ne => ?_⟩,
    ⟨un.named, un.marks, un.committed, un.summed, un.chosen, un.spoiled⟩, update_self .., fun j hj => ?_⟩
  · exact (update_of_ne ne ..).trans (congrFun roots b')
  · obtain ⟨h₂, h₃, h₄⟩ := done j hj
    exact ⟨h₂, _, (ans j (mem_sdiff.1 hj).2).trans h₄, h₃, rfl⟩

end RobustTables.Sound.Batch

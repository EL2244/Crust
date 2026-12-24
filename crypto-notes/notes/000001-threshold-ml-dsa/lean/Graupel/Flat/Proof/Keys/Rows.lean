import Graupel.Flat.Proof.Keys.Serve
/-! # Seven values for each new block, drawn ahead -/
noncomputable section
namespace Graupel.Flat.Signer.Ahead
open Classical Function Common Common.Hop Graupel.Flat.Late
open Graupel.Proof.Sign (Caps)
open Graupel.Lock (each_bind each_pmf_map)
variable {Q' K H β β' σ σ' : Type} {R : Q' → Type}

theorem draws_ofFn : ∀ {m : ℕ} {ι : Fin m → K} (_ : Injective ι) (μ : Fin m → PMF H) (G : K → H),
    draws (List.ofFn fun i => (ι i, μ i)) G = (each m μ).map fun y => extend ι y G
  | 0, ι, _, μ, G => by
    rw [List.ofFn_zero, draws, show each 0 μ = PMF.pure Fin.elim0 from rfl, PMF.pure_map]
    exact congrArg _ (funext fun k => (extend_apply' _ _ _ fun ⟨i, _⟩ => i.elim0).symm)
  | m + 1, ι, inj, μ, G => by
    have inj' : Injective fun i : Fin m => ι i.succ := inj.comp (Fin.succ_injective m)
    simp only [List.ofFn_succ, draws, draws_ofFn inj', Lock.each_cons, PMF.map_bind, PMF.map_comp]
    refine congrArg _ (funext fun a => congrArg (PMF.map · _) (funext fun y => funext fun k => ?_))
    by_cases h : ∃ i, ι i = k
    · obtain ⟨i, rfl⟩ := h
      rw [comp_apply, inj.extend_apply]
      cases i using Fin.cases with
      | zero => rw [extend_apply' _ _ _ fun ⟨j, e⟩ => Fin.succ_ne_zero j (inj e), update_self]; rfl
      | succ j => exact inj'.extend_apply ..
    · rw [comp_apply, extend_apply' _ _ _ h, extend_apply' _ _ _ fun ⟨j, e⟩ => h ⟨_, e⟩, update_of_ne fun e => h ⟨0, e.symm⟩]
variable (μ : PMF H)
/-- The keys of the m blocks from number n on. -/
def rows : ℕ → ℕ → List ((ℕ × Fin 7) × PMF H)
  | _, 0 => []
  | n, m + 1 => (List.ofFn fun k => ((n, k), μ)) ++ rows (n + 1) m
theorem mem_rows {n m : ℕ} {e} : e ∈ rows μ n m ↔ (n ≤ e.1.1 ∧ e.1.1 < n + m) ∧ e.2 = μ := by
  induction m generalizing n with
  | zero => simp only [rows, List.not_mem_nil, false_iff]; omega
  | succ m ih =>
    obtain ⟨⟨a, k⟩, ν⟩ := e
    simp only [rows, List.mem_append, List.mem_ofFn, ih, Prod.mk.injEq]
    constructor
    · rintro (⟨j, ⟨rfl, -⟩, rfl⟩ | ⟨h, e⟩)
      exacts [⟨by omega, rfl⟩, ⟨by omega, e⟩]
    · rintro ⟨h, rfl⟩
      by_cases z : n = a
      exacts [.inl ⟨k, ⟨z, rfl⟩, rfl⟩, .inr ⟨by omega, rfl⟩]
/-- A block with the values at its number. -/
def tag (G : ℕ × Fin 7 → H) (no : ℕ) (b : β) : β × (Fin 7 → H) := (b, fun k => G (no, k))
theorem draws_rows : ∀ {m : ℕ} (pre : List β) (b : Fin m → β) (G : ℕ × Fin 7 → H),
    (draws (rows μ pre.length m) G).map (fun G' => (pre ++ List.ofFn b).mapIdx (tag G')) =
      (each m fun _ => each 7 fun _ => μ).map fun Y => pre.mapIdx (tag G) ++ List.ofFn fun i => (b i, Y i)
  | 0, pre, b, G => by
    rw [rows, draws, show each 0 (fun _ : Fin 0 => each 7 fun _ => μ) = PMF.pure Fin.elim0 from rfl, PMF.pure_map, PMF.pure_map]
    simp
  | m + 1, pre, b, G => by
    have inj : Injective fun k : Fin 7 => (pre.length, k) := fun _ _ e => congrArg Prod.snd e
    have ih := draws_rows (pre ++ [b 0]) fun i => b i.succ
    rw [List.length_append, List.length_singleton] at ih
    rw [rows, draws_append, draws_ofFn inj fun _ => μ, Lock.each_cons (n := m), List.ofFn_succ (f := b), List.append_cons pre (b 0)]
    simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, comp_def, ih]
    refine congrArg _ (funext fun y => congrArg (PMF.map · _) (funext fun Y => ?_))
    have old : pre.mapIdx (tag (extend (fun k : Fin 7 => (pre.length, k)) y G)) = pre.mapIdx (tag G) :=
      List.ext_getElem (by simp) fun i h _ => by
        simp only [List.getElem_mapIdx, tag]
        refine congrArg _ (funext fun k => extend_apply' _ _ _ fun ⟨j, e⟩ => ?_)
        rw [List.length_mapIdx] at h
        exact h.ne' (congrArg Prod.fst e)
    have new : tag (extend (fun k : Fin 7 => (pre.length, k)) y G) pre.length (b 0) = (b 0, y) :=
      congrArg _ (funext fun k => inj.extend_apply ..)
    simp only [List.ofFn_succ, List.mapIdx_append, old, List.mapIdx_cons, List.mapIdx_nil, zero_add, new, Fin.cons_zero,
      Fin.cons_succ, List.append_assoc, List.singleton_append]
variable (g : (q : Q') → R q) (C : Caps)
theorem fixed_fresh (make : Seed → PMF β) (nb : Fin 8) (n : ℕ) (s : σ) : fixed g (fresh C make nb n s) =
    if n + nb < C.blocks then (unif (Fin 8 → Seed)).bind fun ids =>
      (each (nb + 1) fun b => make (ids (b.castLE nb.2))).map fun b => some (ids, List.ofFn b, s) else .pure none := by
  unfold fresh
  split_ifs
  · simp only [fixed_bind, fixed_map, fixed_sample]
  · rfl
theorem fresh_map {make : Seed → PMF β} {make' : Seed → PMF β'} {f : β' → β} (h : ∀ id, make id = (make' id).map f)
    (p : σ' → σ) (nb : Fin 8) (n : ℕ) (s : σ') : fixed g (fresh C make nb n (p s)) = (fixed g (fresh C make' nb n s)).map
      (Option.map fun r => (r.1, r.2.1.mapIdx fun _ => f, p r.2.2)) := by
  simp only [fixed_fresh]
  split_ifs
  · simp only [h, each_pmf_map _ fun _ => f, PMF.map_bind, PMF.map_comp]
    refine congrArg _ (funext fun ids => congrArg (PMF.map · _) (funext fun b => ?_))
    exact congrArg (fun l => some (ids, l, p s)) (List.ext_getElem (by simp) fun i _ _ => by simp only [List.getElem_mapIdx, List.getElem_ofFn])
  · rw [PMF.pure_map]; rfl
end Graupel.Flat.Signer.Ahead

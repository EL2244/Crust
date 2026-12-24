import Ogive.Proof.Pairs.GoodSmall
import Ogive.Proof.Shared.EvalPairs
import Common.Tools.Ring
/-! # The moves, joined -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Finset Common Common.Hop Keeper
open Ogive.Front (Shadow AllListed)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {a : Rho × Mat} {s rest : Pair} {g : Table slots Γ} {v : Vals slots Γ} {ℓ ℓ' : Trace slots Γ}
  {σ : State slots Γ} {t : Shadow (.pairs slots) Γ} {σ₀ : Pairs.State slots Γ}
theorem vector_pieces : vector a.2 (piecesOf Γ s rest) = sumOf a s rest := by
  rw [vector, sumOf, ← image_add, Fin.sum_univ_two, piecesOf]
  generalize hidden Γ = c
  fin_cases c
  · simp
  · simp [add_comm]
theorem noDraw_reply₀ (x : Ora slots Γ ⊕ Move slots Γ) (n : ∀ i S J, x ≠ .inr (.toss i S J)) (y σ₀) : NoDraw (reply₀ a y x σ₀) := by
  rcases x with z | m
  · exact noDraw_map _ (noDraw_answer z)
  cases m with
  | deal _ => trivial
  | toss i S J => exact (n i S J rfl).elim
  | keep _ _ => exact noDraw_elim trivial fun _ => noDraw_map _ (noDraw_map _ (noDraw_H _))
  | commit => exact noDraw_map _ (Pairs.noDraw_commit _ _ _ _ _ _)
  | «open» => exact noDraw_ite (noDraw_map _ (noDraw_map _ (Pairs.noDraw_open _ _ _ _ _ _ _ _))) trivial
  | take => exact noDraw_map _ (noDraw_takeBlock _ _ _ _ _)
  | list => exact noDraw_orElse (noDraw_optionBind (noDraw_need _) fun _ => noDraw_optionBind (Pairs.noDraw_list _ _ _) fun ⟨_, _, _⟩ => trivial)
  | flags => exact noDraw_elim trivial fun _ => noDraw_map _ (Pairs.noDraw_flags _ _ _ _ _ _ _ _)
  | call => exact noDraw_elim trivial fun _ => noDraw_map _ (Pairs.noDraw_call _ _ _ _ _ _)
/-- The μ of a message that no opened list holds is that of no live place. -/
theorem Lists.fresh (h : Lists a s rest g v ℓ σ t) (c : Clean ℓ' g v) (i : ℓ ⊆ ℓ') {msg} (u : Unopened σ.log msg)
    (m : Op.pub (.inl (take 64 (g (.inl (keyOf a s rest).encode)) ++ msg)) ∈ ℓ') {pid j w x b} : ¬ Has ℓ (.placed pid j w (muOf a s rest g msg) x b) := fun p => by
  obtain ⟨d₁, r, l, -, -, -, k, all, -, -, e⟩ := h.placed _ _ _ _ _ _ p
  have same (q) (n : r.S q ≠ Γ.u) : (⟨r.S q, d₁, r⟩ : Entry (.pairs slots) Γ) ∈ σ.log := by
    obtain ⟨⟨j, d, r'⟩, y, rfl, rfl⟩ := all q n
    obtain ⟨-, -, -, -, ⟨l', k', -⟩, -⟩ := h.entry _ y
    obtain ⟨rfl, -⟩ := (k.mono i).unique c (k'.mono i)
    exact y
  exact u ⟨_, same _ (InB.ne_u (seated_inB_B k.pool.1 0)), (c.msg m (i k.msg) e).symm, same⟩
theorem safe_verdict (o : Forgery) (h : Good a s g v σ₀ (σ, t) ℓ) (c : Clean ℓ g v) :
    Safe a.2 s g v (verdict a s o σ t) ℓ fun r _ => r.1 = eval g (verdict₀ a o σ₀) := by
  obtain rfl := h.read
  simp only [verdict, verdict₀, State.read]
  cases k : σ.key with
  | none => exact rfl
  | some rest =>
    simp only [Option.map_some, Option.elim_some, vector_pieces]
    have f (y : Bytes) : Only Askable (fips y : Pairs.Code slots Γ _) := .call trivial
    refine safe_iff.2 (tri_codeBind.2 (safe_run (noDraw_wins _ _ _ _) c (((Only.accepts f _ _ _ _).map _).asked g) fun c₁ => tri_ite.2 ⟨fun w => ?_, fun w => ?_⟩))
    · refine tri_codeBind.2 (safe_run (noDraw_digest noDraw_fips _ _) c₁ ((Only.digest f _ _).asked g) fun c₂ => tri_codeBind.2 (tri_mark.2 ⟨⟨?_, trivial⟩, fun _ => w.symm⟩))
      intro pid j x y b m
      rw [eval_wins, decide_eq_true_eq] at w
      simp only [List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false, false_or] at m
      refine (h.inv rest k).lists.fresh c₂ (List.Subset.trans (List.subset_append_right _ _) (List.subset_append_right _ _)) w.2 (List.mem_append_left _ ?_) m
      refine List.mem_map_of_mem ?_
      simp only [digest, asked_bind, fips, asked_call, eval_call, asked_pure, List.nil_append, List.cons_append, keyOf]
      exact List.mem_cons_self
    · exact (Bool.eq_false_iff.2 w).symm
theorem moves_of (small : KeepsSmall) (commit : KeepsCommit) («open» : KeepsOpen) (take : KeepsTake) (list : KeepsList) (side : KeepsA) (flags : KeepsFlags)
    (call : KeepsCall) : Moves := by
  intro slots Γ a s g v solves
  refine ⟨Good a s g v, ⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl, fun _ => rfl, rfl, fun _ => rfl, nofun, rfl, rfl⟩, nofun, nofun⟩,
    fun σ₀ ⟨σ, t⟩ ℓ h => ⟨by rw [h.read]; exact Option.isSome_map, fun x k e u => ?_⟩, fun x σ₀ σ ℓ n h c => ⟨noDraw_reply₀ x n _ _, ?_⟩,
    fun o σ₀ ⟨σ, t⟩ ℓ h c => safe_verdict o h c⟩
  · have := h.runs (r := σ.runs ++ [some x]) (fun q => by rw [show σ.key = none from q] at k; cases k) fun y m =>
      (List.mem_append.1 m).imp_right fun m => by cases List.mem_singleton.1 m; exact ⟨e, u⟩
    rwa [show σ₀.runs = σ.runs by rw [h.read]; rfl]
  · rcases x with z | m
    · exact small slots Γ a s g v solves _ σ₀ σ ℓ trivial h c
    cases m with
    | deal _ => exact small slots Γ a s g v solves _ σ₀ σ ℓ trivial h c
    | toss i S J => exact (n i S J rfl).elim
    | keep _ _ => exact small slots Γ a s g v solves _ σ₀ σ ℓ trivial h c
    | commit => exact commit slots Γ a s g v solves _ σ₀ σ ℓ trivial h c
    | «open» => exact «open» slots Γ a s g v solves _ σ₀ σ ℓ trivial h c
    | take => exact take slots Γ a s g v solves _ σ₀ σ ℓ trivial h c
    | list => exact list slots Γ a s g v solves _ σ₀ σ ℓ trivial h c
    | flags i =>
      by_cases b : InB i
      exacts [flags slots Γ a s g v solves _ σ₀ σ ℓ b h c, side slots Γ a s g v solves _ σ₀ σ ℓ b h c]
    | call i =>
      by_cases b : InB i
      exacts [call slots Γ a s g v solves _ σ₀ σ ℓ b h c, side slots Γ a s g v solves _ σ₀ σ ℓ b h c]
end Ogive.Pairs.Sym

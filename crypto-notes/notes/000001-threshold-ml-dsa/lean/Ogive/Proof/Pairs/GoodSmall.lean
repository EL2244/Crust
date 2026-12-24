import Ogive.Proof.Pairs.GoodFrameLists
import Ogive.Proof.Pairs.BaseMap
import Ogive.Proof.Pairs.BaseOnly
/-! # Calls of oracles, Deal and Keep -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Finset Common Common.Hop Keeper
open Ogive.Front (Shadow AllListed)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {a : Rho × Mat} {s rest : Pair} {g : Table slots Γ} {v : Vals slots Γ} {ℓ ℓ' : Trace slots Γ}
  {σ σ' : State slots Γ} {t t' : Shadow (.pairs slots) Γ} {σ₀ : Pairs.State slots Γ}
theorem Tabled.grown {l : List (Ora slots Γ)} (h : Tabled g ℓ t) : Tabled g (l.map .pub ++ ℓ) (grown g t l) :=
  h.grow (grown_table t l) fun z => by simp
/-- A move that changes runs alone, or nothing. -/
theorem Frame.still (sub : ℓ ⊆ ℓ') (new : ∀ x ∈ ℓ', x ∈ ℓ ∨ Witness a s rest g v ℓ' σ' t' x) (keepers : σ'.keepers = σ.keepers)
    (runs : ∀ x, some x ∈ σ'.runs → some x ∈ σ.runs ∨ Seated _ x.S ∧ x.S x.p ≠ Γ.u) (attempts : σ'.attempts = σ.attempts) (log : σ'.log = σ.log)
    (live : σ'.live = σ.live) (sent : t'.sent = t.sent) (opens : t'.opens = t.opens) (ready : t'.ready = t.ready) (count : t'.tosses = t.tosses) :
    Frame a s rest g v ℓ ℓ' σ σ' t t' :=
  ⟨sub, new, fun _ => keepers ▸ .refl, runs, attempts ▸ Finset.Subset.refl _, fun _ _ _ _ _ _ => by rw [sent], opens ▸ List.Subset.refl _,
    fun _ _ m => .inl (opens ▸ m), ready ▸ List.Subset.refl _, .inl count, .inl log, fun _ _ => live ▸ id, fun _ _ e => .inl (live ▸ e)⟩
/-- Public calls keep Good. -/
theorem Good.pubs {l : List (Ora slots Γ)} (h : Good a s g v σ₀ (σ, t) ℓ) (c₀ : Sound ℓ) (c : Clean (l.map .pub ++ ℓ) g v) :
    Good a s g v σ₀ (σ, grown g t l) (l.map .pub ++ ℓ) := by
  refine ⟨h.read, h.table.grown, fun e => ?_, h.dealt, fun rest e => (h.inv rest e).frame c₀ c
    (.still (List.subset_append_right _ _) new_pub rfl (fun _ => .inl) rfl rfl rfl rfl rfl rfl rfl)⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h.idle e
  refine ⟨h₁, h₂, h₃, h₄, h₅, fun x m => ?_, h₇⟩
  rcases List.mem_append.1 m with m | m
  · obtain ⟨z, -, rfl⟩ := List.mem_map.1 m; exact ⟨z, rfl⟩
  · exact h₆ x m
/-- With no key each keeper is empty, and a refused step leaves it so. -/
theorem Good.empty (h : Good a s g v σ₀ (σ, t) ℓ) (k : σ.key = none) (i) : σ.keepers i = .empty := (h.idle k).2.2.1 i
theorem empty_setBlock (x) : (Keeper.empty : Keeper slots Γ).setBlock x none = .empty := by
  simp only [setBlock, Keeper.empty, update_eq_self]
theorem Good.update_empty (h : Good a s g v σ₀ (σ, t) ℓ) (k : σ.key = none) (i) : { σ with keepers := update σ.keepers i .empty } = σ := by
  rw [← h.empty k i, update_eq_self]
theorem Idle.inv (h : Idle ℓ σ t) : Inv a s rest g v ℓ σ t := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  have no {x : Op slots Γ} (m : x ∈ ℓ) (n : ∀ z, x ≠ .pub z := by nofun) : False := let ⟨z, e⟩ := h₆ x m; n z e
  have p {i pid P} (e : (σ.keepers i).pools pid = some P) : False := by rw [h₃] at e; cases e
  have l {i d l} (e : (σ.keepers i).lists d = some l) : False := by rw [h₃] at e; cases e
  have q {e} (m : e ∈ σ.log) : False := by rw [h₄] at m; cases m
  refine ⟨⟨fun _ m => (by rw [h₁] at m; cases m), fun i => h₃ i ▸ .empty, fun _ _ _ e => (p e).elim, fun _ _ m => (no m).elim, fun _ _ _ m => (no m).elim⟩,
    ⟨fun _ _ _ _ _ m => (no m).elim, fun _ _ _ _ _ m => (no m).elim, fun _ _ _ _ _ _ _ m => (no m).elim, fun _ _ _ _ _ _ _ e => (p e).elim,
      fun _ _ _ _ _ _ _ _ _ e => (p e).elim, fun _ _ _ _ _ _ m => (no m).elim, fun _ _ m => (by rw [h₇] at m; cases m), fun _ _ _ _ _ m => (no m).elim,
      fun _ _ _ m => (no m).elim, ⟨∅, h₈, empty_subset _, nofun⟩, fun i => h₃ i ▸ .empty _⟩,
    ⟨fun _ m => (q m).elim, fun _ _ m => (no m).elim, fun _ _ _ e => (l e).elim, fun _ _ _ m => (no m).elim, fun _ _ e => (by rw [h₅] at e; cases e),
      fun _ _ => ⟨fun m => no m, fun _ _ _ _ m => no m, fun _ m => no m, fun _ m => (q m).elim⟩, fun _ _ _ _ _ m => no m.1, fun _ _ _ _ _ _ m => (no m).elim,
      fun _ m => (q m).elim, fun _ m => (q m).elim, fun _ m => (q m).elim⟩,
    ⟨fun _ _ _ e => (l e).elim, fun _ _ _ _ _ e => (l e).elim, fun _ _ m => (no m).elim, fun _ _ _ m => (no m).elim, fun _ _ _ m => (no m).elim,
      fun _ _ _ m => (no m).elim, fun _ _ _ _ _ _ m => (no m).elim, fun _ _ _ _ _ _ _ m => (no m).elim, fun _ _ _ _ _ m => (no m).elim⟩⟩
/-- New runs keep Good. -/
theorem Good.runs (h : Good a s g v σ₀ (σ, t) ℓ) {r} (idle : σ.key = none → r = [])
    (new : ∀ x, some x ∈ r → some x ∈ σ.runs ∨ Seated _ x.S ∧ x.S x.p ≠ Γ.u) : Good a s g v { σ₀ with runs := r } ({ σ with runs := r }, t) ℓ := by
  refine ⟨by rw [h.read]; rfl, h.table, fun e => ⟨idle e, (h.idle e).2⟩, h.dealt, fun rest e => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.inv rest e
  exact ⟨⟨fun x m => (new x m).elim (h₁.runs x) id, h₁.2, h₁.3, h₁.4, h₁.5⟩, ⟨h₂.1, h₂.2, h₂.3, h₂.4, h₂.5, h₂.6, h₂.7, h₂.8, h₂.9, h₂.10, h₂.11⟩,
    ⟨h₃.1, h₃.2, h₃.3, h₃.4, h₃.5, h₃.6, h₃.7, h₃.8, h₃.9, h₃.10, h₃.11⟩, ⟨h₄.1, h₄.2, h₄.3, h₄.4, h₄.5, h₄.6, h₄.7, h₄.8, h₄.9⟩⟩
theorem askable_H (x : Point slots Γ) : ∀ y ∈ asked g (H x), Askable y := fun _ m => by obtain rfl := List.mem_singleton.1 m; trivial
theorem read_update (i) (k : Keeper slots Γ) : State.read s v { σ with keepers := update σ.keepers i k } =
    { σ.read s v with keepers := update (σ.read s v).keepers i (k.map (After.read v)) } := by
  simp only [State.read]; congr 1; funext j
  by_cases e : j = i
  · subst e; simp only [update_self]
  · simp only [update_of_ne e]
theorem keepsSmall : KeepsSmall := by
  intro slots Γ a s g v _ x σ₀ ⟨σ, t⟩ ℓ P h c
  rcases x with z | m
  · refine safe_iff.2 (tri_map.2 (safe_run (noDraw_answer z) c ((askable_answer z).asked g) fun c' => ?_))
    simp only [reply₀, eval_map]; exact ⟨trivial, h.pubs c.sound c'⟩
  cases m with
  | deal rest =>
    obtain rfl := h.read
    show _ ∧ _
    by_cases d : σ.dealt
    · simp only [reply₀, Pairs.answer, State.read, d, if_true, eval_pure, true_and]
      have := h; simp only [State.read, d] at this; exact this
    · have k : σ.key = none := by
        cases e : σ.key with
        | none => rfl
        | some _ => exact (d (h.dealt (by rw [e]; rfl))).elim
      simp only [reply₀, Pairs.answer, State.read, d, if_false, eval_pure, Bool.false_eq_true, Option.map_some, true_and]
      refine ⟨?_, h.table, fun _ => h.idle k, fun _ => rfl, fun _ _ => Idle.inv (h.idle k)⟩
      simp only [State.read, Option.filter_some, piecesOf]
      by_cases q : ∀ c, Γ.ρ.Checked (update (fun _ => rest) (hidden Γ) s c) <;> simp only [q, implies_true, decide_true, decide_false, if_true] <;> rfl
  | keep n r =>
    obtain rfl := h.read
    have sub x (m : some x ∈ σ.runs.set n none) : some x ∈ σ.runs := (List.mem_or_eq_of_mem_set m).resolve_right nofun
    have h' := h.runs (r := σ.runs.set n none) (fun e => by rw [(h.idle e).1]; rfl) fun x m => .inl (sub x m)
    simp only [reply, reply₀, answer, Pairs.answer, Pairs.keep]
    rw [show (σ.read s v).runs = σ.runs from rfl]
    cases e : (σ.runs[n]?.join).filter fun x => r x.p = x.r with
    | none => exact ⟨trivial, h'⟩
    | some x =>
      have m : some x ∈ σ.runs := List.mem_of_getElem? (Option.join_eq_some_iff.1 (Option.filter_eq_some_iff.1 e).1)
      obtain ⟨rest, k⟩ : ∃ rest, σ.key = some rest := by
        cases q : σ.key with
        | none => rw [(h.idle q).1] at m; cases m
        | some y => exact ⟨y, rfl⟩
      obtain ⟨seated, honest⟩ := (h.inv rest k).pools.runs x m
      refine safe_iff.2 (tri_map.2 (tri_codeMap.2 (tri_codeMap.2 (safe_run (noDraw_H _) c (askable_H _) fun c' => ⟨trivial, ?_⟩))))
      refine h'.frame k c.sound c' (.keeper (List.subset_append_right _ _) (.one (m := .keep _ _) rfl fun _ => ?_) new_pub rfl rfl rfl rfl)
        ?_ h.table.grown rfl rfl
      · exact ⟨⟨seated, _, r, List.mem_append_left _ (List.mem_map_of_mem List.mem_cons_self), rfl⟩, rfl, honest, rfl⟩
      · simp only [Option.elim_some, Pairs.State.at, eval_map, eval_H]
        refine .symm ((read_update (σ := { σ with runs := σ.runs.set n none }) _ _).trans ?_)
        rw [map_keep]; rfl
  | _ => exact P.elim
end Ogive.Pairs.Sym

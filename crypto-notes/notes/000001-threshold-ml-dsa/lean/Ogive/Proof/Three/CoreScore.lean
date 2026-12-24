import Ogive.Proof.Three.CoreRel
/-! # Score in the last game and in the vault -/
noncomputable section
namespace Ogive.Three.Proof.CoreTie
open Classical Common Common.Hop Three.Front
open Function hiding eval
open Finset hiding image
variable {Γ : Setting} {α : Type}
variable {g : Table Γ} {A : Mat} {x : Pair} {β β' : Books Γ} {e e' : Extra Γ} {w : Written Γ} {T : Lazy Γ} {σ : CoreState Γ}

theorem at_parts {i d l P} (h : β.at i d = some (l, P)) : β.lists (i, d) = some l ∧ β.seat i l.pid = some P := by
  unfold Books.at at h
  cases hl : β.lists (i, d) with
  | none => rw [hl] at h; cases h
  | some l' =>
    rw [hl] at h
    cases hs : β.seat i l'.pid with
    | none => simp [hs] at h
    | some P' => simp only [Option.bind_eq_bind, Option.bind_some, hs, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, hs⟩
theorem seat_seated {v : Way} (t : Tidy v β e) {i pid P} (h : β.seat i pid = some P) : Seated .three P.S := by
  obtain ⟨P', e', k⟩ := seat_pool h
  rw [k]; exact (t.blocks.pools pid P' e').1
theorem quiet_counts {P : Pool Γ} {pid r kit places} : Only Quiet (counts A P pid r kit places) :=
  only_counts (fun _ _ => trivial) fun _ n _ _ => ⟨⟨trivial, fun _ => not_not.1 n⟩, ⟨trivial, fun _ => not_not.1 n⟩⟩
theorem quiet_veils {P : Pool Γ} {pid d₂ kit places c} : Only Quiet (veils pid P d₂ places kit c) := only_veils fun _ _ => ⟨trivial, fun _ => trivial⟩
theorem quiet_close {P : Pool Γ} (s : Seated .three P.S) {pid d₁ n d₂ st first T'} : Only Quiet (close β P pid d₁ n d₂ st first T') :=
  only_close s (fun _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial) fun _ _ _ => ⟨trivial, fun _ => trivial⟩
theorem overt_picks {Y : Type} {t d} {l : Listed Y} {coin : Fin 3 → Key} {a n} : Only Overt (picks (Γ := Γ) A t d l coin a n) :=
  only_picks (fun _ => trivial) fun _ => trivial
theorem pick_of_picks {V : (z : Ora .three Γ) → z.Ans} {Y : Type} {t d} {l : Listed Y} {coin : Fin 3 → Key} {a n z}
    (h : z ∈ eval V (picks (Γ := Γ) A t d l coin a n)) : eval V (pick (Γ := Γ) A t d l coin z.1).run = some z.2 := by
  rw [eval_picks, List.mem_filterMap] at h
  obtain ⟨m, -, h⟩ := h
  obtain ⟨y, k, rfl⟩ := Option.map_eq_some_iff.1 h
  exact k
/-- A new stage whose places are picks. -/
theorem Tied.stage (h : Tied g A x β e w T σ) {i d l k} (hl : β.lists (i, d) = some l) (hk : β.key = some k) (y : Scored Γ)
    (hy : ∀ z ∈ y.st.places, eval (view g w) (pick A k.2 d l y.coin z.1).run = some z.2) (cl) (kits) :
    Tied g A x { β with stages := update β.stages (i, d) (β.stages (i, d) ++ [y]), closed := cl } { e with kits := kits } w T σ := by
  refine ⟨h.1, h.2, h.3, fun z n => by have := h.4 z n; cases z <;> exact this, h.5, h.6, h.7, h.8, fun i' d' l' k' hl' hk' y' hy' z hz => ?_, h.10⟩
  by_cases c : (i', d') = (i, d)
  · cases c
    have hy' : y' ∈ β.stages (i, d) ++ [y] := by simpa using hy'
    rcases List.mem_append.1 hy' with m | m
    · exact h.picked i d l' k' hl' hk' y' m z hz
    · cases List.mem_singleton.1 m; cases hl.symm.trans hl'; cases hk.symm.trans hk'; exact hy z hz
  · exact h.picked i' d' l' k' hl' hk' y' (by simpa [update_of_ne c] using hy') z hz
theorem tie_score (i d₁) (rq : Request Γ) : Tie (.score i d₁ rq) := by
  intro g a x β e w T σ td rel _
  simp only [step, Front.answer]
  rcases hk : β.key with _ | key
  · exact Le.pure (.inr ⟨rfl, rel⟩)
  rcases ha : β.at i d₁ with _ | ⟨l, P⟩
  · exact Le.pure (.inr ⟨rfl, rel⟩)
  obtain ⟨hl, hs⟩ := at_parts ha
  have s := seat_seated td hs
  rcases hq : rq.sizes with ⟨n, kit⟩
  simp only [score, Front.score, hq, scoreByName, lsem_bind, rsem_bind, lsem_run g _ _ _ (only_begin fun _ => trivial), rsem_run g _ _ _ _ (only_begin (U := Quiet) fun _ => trivial).noDraw,
    PMF.pure_bind]
  generalize eval (view g w) (begin d₁ (β.stages (i, d₁)).getLast? rq) = b
  obtain ⟨coin, d₂, done, pb⟩ := b
  simp only [lsem_bind, lsem_run g _ _ _ (only_H (x := .asked _ _) trivial), rsem_run g _ _ _ _ (noDraw_H _), lsem_overt g _ _ _ overt_picks,
    rsem_run g _ _ _ _ overt_picks.noDraw, PMF.pure_bind, show (direct 3).named = true from rfl, show (direct 3).bare = true from rfl, show (direct 3).direct = true from rfl,
    if_true, true_or, lsem_run g _ _ _ quiet_counts, rsem_run g _ _ _ _ quiet_counts.noDraw, lsem_pure, add_zero, update_eq_self, lsem_sample, rsem_sample, PMF.bind_map,
    PMF.bind_bind]
  refine Le.both _ fun T₀ _ => ?_
  simp only [Function.comp]
  have hp := fun z => pick_of_picks (V := view g w) (A := a.2) (t := key.2) (d := d₁) (l := l) (coin := coin) (a := done) (n := n) (z := z)
  generalize eval (view g w) (picks a.2 key.2 d₁ l coin done n) = places at hp ⊢
  generalize eval (view g w) (counts a.2 P l.pid key.1 kit places) = o
  generalize eval (view g w) (H (.asked pb rq)) = pb'
  split_ifs with c c'
  · simp only [lsem_bind, rsem_bind, lsem_pure, rsem_pure, PMF.pure_bind, lsem_run g _ _ _ (quiet_close s), rsem_run g _ _ _ _ (quiet_close s).noDraw, Option.elim,
      lsem_run g _ _ _ quiet_veils, rsem_run g _ _ _ _ quiet_veils.noDraw]
    exact Le.pure (.inr ⟨rfl, rel.stage hl hk _ hp _ _⟩)
  · simp only [lsem_bind, lsem_pure, PMF.pure_bind, lsem_run g _ _ _ (quiet_close s), Option.elim]
    exact le_odd
  · simp only [lsem_bind, rsem_bind, lsem_pure, rsem_pure, PMF.pure_bind, Option.elim, lsem_run g _ _ _ quiet_veils, rsem_run g _ _ _ _ quiet_veils.noDraw]
    exact Le.pure (.inr ⟨rfl, rel.stage hl hk _ hp _ _⟩)
end Ogive.Three.Proof.CoreTie

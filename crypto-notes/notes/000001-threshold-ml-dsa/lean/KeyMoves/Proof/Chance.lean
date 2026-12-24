import KeyMoves.Proof.Noting
import KeyMoves.Proof.Eager

/-! # From adaptive environments and a lazy table to fixed lists of acts and a finite table -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {α β β' σ σ' Sig : Type}

theorem chance_eager {h : Act T → σ → Tab T (Reply T × σ)} (hh : Hosts h) {A : Environment T α} (hA : NoDraw A) (s : σ) {I}
    (hI : Covers I (A.serve (noting h) (s, []))) (W : α × σ → Prop) :
    chance (play h s A) W = eager I (A.serve (noting h) (s, [])) fun b _ => W (b.1, b.2.1) := by
  rw [← lazy_eager (serve_noDraw hh hA s []) hI, play, serve_noting A s [], chance_eq_mean, chance_eq_mean, lazy_eq_lawWith, lazy_eq_lawWith, mean_map,
    mean_map]
  exact congrArg _ (mean_lawWith_map ..)

/-- A move of tables by an amount that reads a sign of the course and entries that stand still. -/
structure Mover (Sig : Type) (T : Sorts) where
  still : Sig → Set (Pos T)
  by_ : Sig → (Pos T → Val T) → Pos T → Val T
  zero : ∀ o t, ∀ z ∈ still o, by_ o t z = 0
  reads : ∀ o t t', (∀ z ∈ still o, t z = t' z) → by_ o t = by_ o t'
namespace Mover
variable (m : Mover Sig T) (I : Finset (Pos T)) (o : Sig)
/-- The move on tables that are zero outside `I`. -/
def within (u : I → Val T) : I → Val T := fun z => (ext I u + m.by_ o (ext I u)) z
theorem ext_within (u : I → Val T) : ∀ z ∈ I, ext I (m.within I o u) z = (ext I u + m.by_ o (ext I u)) z := ext_cut _
theorem ext_within_still (u : I → Val T) : ∀ z ∈ m.still o, ext I (m.within I o u) z = (ext I u + m.by_ o (ext I u)) z := fun z hz => by
  by_cases h : z ∈ I
  · exact m.ext_within I o u z h
  · simp [ext_not_mem _ h, m.zero o _ z hz]
theorem within_injective : Injective (m.within I o) := fun u u' e => by
  have same : m.by_ o (ext I u) = m.by_ o (ext I u') := m.reads o _ _ fun z hz => by
    have := (m.ext_within_still I o u z hz).symm.trans (e ▸ m.ext_within_still I o u' z hz)
    simpa [m.zero o _ z hz] using this
  funext z
  have := congrFun e z
  simpa [within, same, ext_mem _ z.2] using this
end Mover

theorem move_le {G : Tab T β} {G' : Tab T β'} {I} (_hI : Covers I G) (hI' : Covers I G') (m : Mover Sig T) (sig : β → Sig) (sig' : β' → Sig)
    (W : β → Prop) (W' : β' → Prop) (h : ∀ t b, tabVal t G = some b → W b → ∃ b', tabVal (t + m.by_ (sig b) t) G' = some b' ∧ W' b' ∧ sig' b' = sig b) :
    eager I G (fun b _ => W b) ≤ eager I G' fun b _ => W' b := by
  refine share_parts (fun u => (tabVal (ext I u) G).map sig) (fun u => (tabVal (ext I u) G').map sig') fun o => ?_
  rcases o with _ | o
  · exact (share_false (by rintro u ⟨⟨b, e, -⟩, e'⟩; simp [e] at e')).le.trans (zero_le_share _)
  refine share_inj (m.within I o) ?_ fun _ _ _ _ e => m.within_injective I o e
  rintro u ⟨⟨b, e, w⟩, e'⟩
  obtain rfl : sig b = o := by simpa [e] using e'
  obtain ⟨b', e', w', s'⟩ := h _ b e w
  rw [hI' _ _ (m.ext_within I _ u), e']
  exact ⟨⟨b', rfl, w'⟩, congrArg some s'⟩
/-- A renaming of positions that reads a sign of the result. -/
theorem swap_le {G : Tab T β} {G' : Tab T β'} (_hG : NoDraw G) {I} (hI : Covers I G) (hI' : Covers I G') (π : Sig → Equiv.Perm (Pos T)) (sig : β → Sig)
    (sig' : β' → Sig) (W : β → Prop) (W' : β' → Prop)
    (h : ∀ t b, tabVal t G = some b → W b → ∃ b', tabVal (t ∘ π (sig b)) G' = some b' ∧ W' b' ∧ sig' b' = sig b) :
    eager I G (fun b _ => W b) ≤ eager I G' fun b _ => W' b := by
  refine share_parts (fun u => (tabVal (ext I u) G).map sig) (fun u => (tabVal (ext I u) G').map sig') fun o => ?_
  rcases o with _ | o
  · exact (share_false (by rintro u ⟨⟨b, e, -⟩, e'⟩; simp [e] at e')).le.trans (zero_le_share _)
  calc _ = eager I G fun b _ => W b ∧ sig b = o := share_congr fun u => by
        rcases tabVal (ext I u) G with _ | b <;> simp
    _ = _ := eager_along hI injective_id (J := I ∪ I.image (π o)) (fun _ h => mem_union_left _ h) _
    _ ≤ _ := share_mono fun u ⟨b, e, w, s⟩ => by subst s; exact h _ b e w
    _ = eager I G' fun b _ => W' b ∧ sig' b = o :=
        (eager_along hI' (π o).injective (J := I ∪ I.image (π o)) (fun _ h => mem_union_right _ (mem_image_of_mem _ h)) _).symm
    _ = _ := share_congr fun u => by rcases tabVal (ext I u) G' with _ | b <;> simp
/-- A finite group of moves keeps `Pre`, and on each orbit `E` is rare. -/
theorem orbit_le {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {G : Tab T β} {I} (hI : Covers I G) (m : Γ → Mover Sig T) (still : Sig → Set (Pos T))
    (hstill : ∀ s, (m s).still = still) (_hadd : ∀ s s' o t, (m (s + s')).by_ o t = (m s).by_ o t + (m s').by_ o t) (sig : β → Sig)
    (Pre E : β → (Pos T → Val T) → Prop) (hPre : ∀ b t t', (∀ z ∈ still (sig b), t z = t' z) → Pre b t → Pre b t')
    (hE : ∀ b t t', (∀ z ∈ I, t z = t' z) → (∀ z ∈ still (sig b), t z = t' z) → E b t → E b t') (hEP : ∀ b t, E b t → Pre b t)
    (keep : ∀ t b s, tabVal t G = some b → Pre b t → ∃ b', tabVal (t + (m s).by_ (sig b) t) G = some b' ∧ Pre b' (t + (m s).by_ (sig b) t) ∧ sig b' = sig b)
    {e : ℝ} (he : 0 ≤ e) (rare : ∀ t b, tabVal t G = some b → Pre b t →
      share Γ (fun s => ∃ b', tabVal (t + (m s).by_ (sig b) t) G = some b' ∧ E b' (t + (m s).by_ (sig b) t)) ≤ e) : eager I G E ≤ e := by
  let P (u : I → Val T) := ∃ b, tabVal (ext I u) G = some b ∧ Pre b (ext I u)
  let φ (s : Γ) (u : I → Val T) := ((tabVal (ext I u) G).map fun b => (m s).within I (sig b) u).getD u
  have hφ {s u b} (e : tabVal (ext I u) G = some b) : φ s u = (m s).within I (sig b) u := by simp [φ, e]
  have step {s u b} (e : tabVal (ext I u) G = some b) (p : Pre b (ext I u)) :
      ∃ b', tabVal (ext I (φ s u)) G = some b' ∧ Pre b' (ext I (φ s u)) ∧ sig b' = sig b := by
    obtain ⟨b', e', p', s'⟩ := keep _ b s e p
    rw [hφ e]
    refine ⟨b', (hI _ _ ((m s).ext_within I _ u)).trans e', hPre _ _ _ (fun z hz => ((m s).ext_within_still I _ u z ?_).symm) p', s'⟩
    rwa [hstill, ← s']
  refine share_orbit P _ φ (fun u ⟨b, e, w⟩ => ⟨b, e, hEP _ _ w⟩) (fun s u ⟨b, e, p⟩ => (step e p).imp fun _ h => ⟨h.1, h.2.1⟩) ?_ he ?_
  · rintro s u u' ⟨b, e, p⟩ ⟨b', e', p'⟩ same
    obtain ⟨c, h1, -, h2⟩ := step (s := s) e p
    obtain ⟨c', h1', -, h2'⟩ := step (s := s) e' p'
    obtain rfl : c = c' := by rw [same, h1'] at h1; exact (Option.some.inj h1).symm
    rw [hφ e, hφ e', ← h2, ← h2'] at same
    exact (m s).within_injective I _ same
  · rintro u ⟨b, e, p⟩
    refine (share_mono ?_).trans (rare _ b e p)
    rintro s ⟨c, h1, w⟩
    obtain ⟨c', h1', -, h2⟩ := step (s := s) e p
    obtain rfl : c = c' := Option.some.inj (h1.symm.trans h1')
    rw [hφ e] at h1 w
    refine ⟨c, (hI _ _ ((m s).ext_within I _ u)).symm.trans h1, hE _ _ _ ((m s).ext_within I _ u) (fun z hz => (m s).ext_within_still I _ u z ?_) w⟩
    rwa [hstill, ← h2]

end KeyMoves

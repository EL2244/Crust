import RangeKeys.Proof.FullTop
import RangeKeys.Proof.Quantum
/-! # The forger of the first game as a quantum program, the samplers of the rows, and a control -/
noncomputable section
namespace RangeKeys.Full
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} {X : Dealing G} {α β : Type} (E : Fin G.f ↪ Party G)

/-! ## A quantum program -/
abbrev markD : RangeKeys.Move G ⊕ Own G X → Bool := Sum.elim RangeKeys.Move.isHash fun z => true && decide (IsDraw z)
theorem plays_still (x : Move G X) (n : Notes G X) (hx : ¬ x.isHash) : (plays E x n).Calls markD 0 := by
  have o {z : Own G X} (h : ¬ IsDraw z := by exact id) : (own z).Calls markD 0 := .call_zero (by simp [h]) 0
  cases x with
  | base y => exact .map (.call_zero (by simpa [Move.isHash] using hx) 0)
  | draw e σ => exact absurd rfl hx
  | points κ i => exact .ite (quiet (Count.quiet_each fun _ => o) fun _ => quiet o fun _ => trivial) trivial
  | seeds κ l =>
    refine quiet (.call_zero rfl 0) fun v => ?_
    split
    · refine .map (st_calls (fun i => st_calls fun b u => ?_) _)
      split
      · unfold seedShare
        refine quiet ?_ fun _ => quiet o fun _ => quiet o fun _ => trivial
        cases u _; exacts [fun _ => trivial, trivial]
      · trivial
    · trivial
  | scores κ i φ =>
    simp only [plays]; split
    · exact .ite (quiet (Count.quiet_each fun _ => o) fun _ => quiet o fun _ _ => trivial) trivial
    · trivial
theorem wrap_reads : (Solver.inward (wrap E X) IsDraw).Reads Move.isHash RangeKeys.Move.isHash (fun s => s.1.shown) routine
    (max · 1) := by
  refine Solver.inward_reads (L := wrap E X) (p := IsDraw) (data := fun n => n.shown) (fun n x hx => ?_) fun u x k hx => ?_
  · cases x with
    | base y => cases y <;> first | rfl | cases hx
    | draw e σ =>
      show (·, n) <$> ((n.shown e).filter (·.1 = σ)).elim _ _ = (·, n) <$> (((n.shown e).filter (·.1 = σ)).elim _ _ : Prog _ _ _).via _
      cases (n.shown e).filter (·.1 = σ) <;> rfl
    | _ => cases hx
  · cases x with
    | base y => exact weigh_below hx (le_max_left ..)
    | draw e σ =>
      simp only [routine]
      cases (u e).filter (·.1 = σ); exacts [weigh_side _ (le_max_right ..), trivial]
    | _ => cases hx
theorem small_full : Hop.Small Move.isHash (Move.Reply (G := G) (X := X)) :=
  small_of_kinds [Out, Dig × Cover G, X.Bits × Op] (by simp only [List.forall_mem_cons]; refine ⟨?_, ?_, ?_, nofun⟩ <;> infer_instance)
    fun x hx => by
      rcases x with y | _ | _ | _ | _
      · cases y <;> first | (cases hx; done) | simp
      all_goals first | (cases hx; done) | simp
theorem solves : Solves := fun G X E ne => by
  let L := Solver.inward (wrap E X) IsDraw
  refine ⟨fun a sk x s hx => ?_, L.σ, L.ν, L.first, L.host, L.last, fun s => s.1.shown, ?_⟩
  · cases x with
    | base y =>
      cases y with
      | hash z => exact ⟨read (.h z), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
      | commit e op => exact ⟨read (.g e op), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
      | _ => cases hx
    | draw e σ => exact ⟨read (.draw e σ), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    | _ => cases hx
  have e : toBase E = (Solver.inward (wrap E X) IsDraw).run := funext fun 𝒜 => (Solver.inward_run (wrap E X) IsDraw 𝒜).symm
  rw [e]
  refine reduces_layer _ _ _ _ _ _ _ _ _ (Solver.inward (wrap E X) IsDraw) _ _ _ _ _ _ _ (fun _ => True) 0 1 (wrap_reads E)
    (Solver.inward_steps (b := true) ⟨fun _ => trivial, fun x n hx => plays_still E x n hx, fun _ _ => trivial⟩)
    (fun _ _ => trivial) ⟨?_, ?_⟩ small_full Solver.small_moves (.inr (.inr ⟨forwards_of_reads (wrap_reads E) fun u x hx => ?_, le_rfl⟩))
  · rintro ⟨_ | _ | _ | _, h⟩
    exacts [⟨inferInstanceAs (Fintype (X.Bits × Op)), inferInstanceAs (Nonempty (X.Bits × Op)), rfl⟩, h.elim, h.elim, h.elim]
  · rintro ⟨_ | _ | _ | _, h⟩
    exacts [List.mem_singleton_self _, h.elim, h.elim, h.elim]
  · cases x with
    | base y => exact .inr ⟨.inl y, rfl, hx, rfl⟩
    | draw e σ =>
      simp only [routine]
      cases (u e).filter (·.1 = σ) with
      | none => exact .inr ⟨.inr ⟨.draw e σ, trivial⟩, rfl, rfl, rfl⟩
      | some z => exact .inl ⟨z.2, rfl⟩
    | _ => cases hx

/-! ## Samplers -/
/-- The distribution is the image of a uniform one on a finite type. -/
def Drawn (p : PMF α) : Prop := ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (f : B → α), (unif B).map f = p
theorem drawn_pure (a : α) : Drawn (pure a : PMF α) := ⟨Unit, inferInstance, inferInstance, fun _ => a, PMF.map_const ..⟩
theorem drawn_two {γ : Type} {p : PMF α} {p' : PMF β} (h : Drawn p) (h' : Drawn p') (g : α → β → γ) :
    Drawn (p >>= fun a => p' >>= fun b => pure (g a b)) := by
  obtain ⟨B, _, _, f, rfl⟩ := h; obtain ⟨B', _, _, f', rfl⟩ := h'
  exact ⟨B × B', inferInstance, inferInstance, fun b => g (f b.1) (f' b.2), ext_mean fun φ => by
    simp only [mean_map, mean_bind', mean_pure', mean_unif_prod]⟩
theorem drawn_each {n : ℕ} {p : Fin n → PMF α} (h : ∀ i, Drawn (p i)) : Drawn (each n p) := by
  induction n with
  | zero => exact drawn_pure _
  | succ n ih => exact drawn_two (h 0) (ih fun i => h i.succ) fun a v => (Fin.cons a v : Fin (n + 1) → α)
theorem drawn_value (ws : List ℕ) : Drawn (Draw.value ws) := by
  have step (ws : List ℕ) (p : PMF ℤ) (h : Drawn p) :
      Drawn (ws.foldl (fun p (w : ℕ) => do let v ← p; let a ← Draw.base; pure (v + w * a)) p) := by
    induction ws generalizing p with
    | nil => exact h
    | cons w ws ih => exact ih _ (drawn_two h ⟨_, inferInstance, inferInstance, _, rfl⟩ _)
  exact step ws _ (drawn_pure 0)
theorem drawn_pair (ws ws' : List ℕ) : Drawn (Draw.pair ws ws') :=
  drawn_two (drawn_each fun _ => drawn_value ws) (drawn_each fun _ => drawn_value ws') Prod.mk
theorem samplers : Samplers := fun G row h n => by
  obtain ⟨B, _, _, f, e⟩ := drawn_pair row.s1 row.s2
  obtain ⟨B', _, _, f', e'⟩ := drawn_pair row.y1 row.y2
  refine ⟨⟨n, B × B', fun a b => if a.val < G.ks then f b.1 else f' b.2⟩, rfl, fun a => ext_mean fun φ => ?_⟩
  simp only [lotLaw, h.2.1, h.2.2.1, Row.share, Row.nonce, ← e, ← e', mean_map, mean_unif_prod]
  split
  · simp only [mean_map, mean_const]
  · simp only [mean_map, mean_const]

theorem maskOnce : MaskOnce := fun _ _ h ψ =>
  ⟨LinearMap.pi fun _ => ψ, 0, ⟨0, h⟩, fun m v => by simp⟩
end RangeKeys.Full

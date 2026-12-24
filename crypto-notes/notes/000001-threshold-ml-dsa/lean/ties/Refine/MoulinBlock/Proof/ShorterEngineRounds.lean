import Refine.MoulinBlock.Proof.ShorterEngineShadow
/-! # Shadows of an exchange of messages and of the program's rounds -/
noncomputable section
namespace Refine.MoulinBlock.Shorter
open Classical Function Finset Common _root_.Moulin _root_.MoulinBlock.Engine
open Refine.MoulinBlock.Engine (upon)
variable {G : Setup} {D : Scene G} {L' : Moulin.Engine.Layout G} {End : Results → Moulin.Engine.Results → Prop} {j : Party G}

theorem field_cases (f : Field G) : (∃ f', fieldUp f' = f) ∨ (∃ k ∉ Set.range upCt, f = .ct k) ∨ ∃ p ∉ Set.range upPair, f = .x p := by
  cases f
  case ct k => by_cases h : k ∈ Set.range upCt; exacts [let ⟨k', e⟩ := h; .inl ⟨.ct k', congrArg _ e⟩, .inr (.inl ⟨k, h, rfl⟩)]
  case x p => by_cases h : p ∈ Set.range upPair; exacts [let ⟨p', e⟩ := h; .inl ⟨.x p', congrArg _ e⟩, .inr (.inr ⟨p, h, rfl⟩)]
  case line l => exact .inl ⟨.line l, rfl⟩
  case ka r => exact .inl ⟨.ka r, rfl⟩
  case kb r => exact .inl ⟨.kb r, rfl⟩
  case cm g => exact .inl ⟨.cm g, rfl⟩
  case tau l => exact .inl ⟨.tau l, rfl⟩
  case z p => exact .inl ⟨.z p, rfl⟩
theorem silent_of {m : Sent G} (hc : m.body.cells = 0) (h1 : ∀ k ∉ Set.range upCt, m.body.ring (.ct k) = 0)
    (h2 : ∀ p ∉ Set.range upPair, m.body.ring (.x p) = 0) : Silent m := ⟨fun f hf => by
  rcases field_cases f with h | ⟨k, h, rfl⟩ | ⟨p, h, rfl⟩
  exacts [absurd h hf, h1 k h, h2 p h], hc⟩
theorem field_up (j : Party G) (f : Moulin.Engine.Field G) :
    (fieldUp f).step = f.step ∧ (fieldUp f).stride = f.stride ∧ ((fieldUp f).Of j ↔ f.Of j) := by
  rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | (_ | _ | _ | _ | _ | _) | (_ | _ | _ | _ | _ | _) <;> exact ⟨rfl, rfl, Iff.rfl⟩
theorem upon_down (n) (y : Field G → O) : sceneDown (upon D n y) L' =
    { sceneDown D L' with V := fun f => if f.step = n then (y ∘ fieldUp) f else (sceneDown D L').V f } := by
  have e (f : Moulin.Engine.Field G) : (fieldUp f).step = f.step := by
    rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl
  simp only [sceneDown, comp_def, e]
theorem shadows_exchange (n) {m : Sent G} {m'} (e : sentDown m = m') (q : Silent m) :
    Shadows (fun a b => b = (gotDown a.1, sceneDown a.2 L') ∧ a.2 = upon D n a.1.body.ring) (D.exchange j n m)
      ((sceneDown D L').exchange j n m') := by
  refine .call e q fun r => ?_
  subst e
  refine .guard ⟨fun h f s => ?_, fun h f' s => ?_⟩ fun _ => .pure ⟨congrArg _ (upon_down ..).symm, rfl⟩
  swap
  · obtain ⟨a, b, c⟩ := field_up j f'
    rw [← b, ← c]; exact h _ (a ▸ s)
  rcases field_cases f with ⟨f', rfl⟩ | ⟨k, -, rfl⟩ | ⟨p, -, rfl⟩
  · obtain ⟨a, b, c⟩ := field_up j f'
    rw [b, c]; exact h f' (a ▸ s)
  all_goals exact ⟨Moulin.Engine.In_all _, False.elim⟩

/-! ## The program's rounds -/
theorem shadows_shows (σ given) (F : Rounds G (Option Results)) : ∀ (F' : Moulin.Engine.Rounds G (Option Moulin.Engine.Results)) h seen' n,
    Same End F F' → F'.Within (fun _ => True) n →
    Shadows (fun a b => Option.Rel End a.1 b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 = b.2.2.map (Prod.map formUp id) ∧ b.2.2.length ≤ seen'.length + n)
      (D.shows j σ given F h (seen'.map (Prod.map formUp id))) ((sceneDown D L').shows j (σ ∘ upVar) given F' h seen') := by
  induction F with
  | done x => rintro (x' | _) h seen' n same -; exacts [.pure ⟨same, rfl, rfl, Nat.le_add_right ..⟩, same.elim]
  | step toss say v k ih =>
    rintro (_ | ⟨toss', say', v', k'⟩) h seen' n same few
    · exact same.elim
    obtain ⟨rfl, rfl, rfl, next⟩ := same
    unfold Scene.shows Moulin.Engine.Scene.shows
    rw [show (sceneDown D L').t.new = D.t.new from new_down _]
    dsimp only
    refine .call ?_ ⟨fun _ _ => rfl, rfl⟩ fun r => ?_
    · rw [show v'.map ((sceneDown D L').share j (σ ∘ upVar)) = (v'.map formUp).map (D.share j σ) by
        rw [List.map_map]; exact List.map_congr_left fun f _ => by rw [comp_apply, share_down]]
      cases toss <;> rfl
    refine .guard (by rw [List.length_map]; rfl) fun c => ?_
    have := ih _ (k' ⟨if toss then r.g else h.g, if say then r.body.y else h.y, r.body.vals⟩) ⟨if toss then r.g else h.g,
      if say then r.body.y else h.y, r.body.vals⟩ (seen' ++ v'.zip r.body.vals) _ (next _) (few.2.2 _)
    rw [List.map_append, ← List.zip_map_left] at this
    refine this.mono fun a b ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4.trans ?_⟩
    have := few.1
    rw [List.length_append, List.length_zip]; omega

/-! ## The lanes -/
/-- A form with its value, cut down. -/
def laneDown : Form × Fp →+ Moulin.Engine.Form × Fp := ⟨⟨fun y => (narrowForm y.1, y.2), rfl⟩, fun _ _ => rfl⟩
theorem sum_past {M : Type} [AddCommMonoid M] {a b : ℕ} (h : a ≤ b) (F : Fin b → M) (z : ∀ i, a ≤ i.val → F i = 0) :
    ∑ i, F i = ∑ i : Fin a, F (i.castLE h) :=
  (Fintype.sum_of_injective _ (Fin.castLE_injective h) _ _ (fun i hi => z i (not_lt.1 fun lt => hi ⟨⟨i, lt⟩, rfl⟩)) fun _ => rfl).symm
theorem lanes_down (A : Alike D.L L') (w : Fin 728 × Cell ⊕ Fin 8388608 → Fp) (cells : Fin 728 → Cell → Fp)
    (seen : List (Moulin.Engine.Form × Fp)) (few : seen.length ≤ 2097152) :
    let w' (x : Fin 192 × Cell ⊕ Fin 2097152) := w (x.map (fun y => (upPair y.1, y.2)) (Fin.castLE (by decide)))
    laneDown (∑ x : Fin 728 × Cell with D.L.Shown D.t x.1 x.2, w (.inl x) • (one (.inr x), cells x.1 x.2) +
        ∑ i : Fin 8388608, w (.inr i) • (seen.map (Prod.map formUp id)).getD i 0) =
      ∑ x : Fin 192 × Cell with L'.Shown (sceneDown D L').t x.1 x.2, w' (.inl x) • (Moulin.Engine.one (.inr x), cellsDown cells x.1 x.2) +
        ∑ i : Fin 2097152, w' (.inr i) • seen.getD i 0 := by
  intro w'
  have smul (c : Fp) (y) : laneDown (c • y) = c • laneDown y := rfl
  have get (i : ℕ) : laneDown ((seen.map (Prod.map formUp id)).getD i 0) = seen.getD i 0 := by
    by_cases hi : i < seen.length
    · rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getD_eq_getElem _ _ hi, List.getElem_map]
      exact Prod.ext (narrow_up _) rfl
    · rw [List.getD_eq_default _ _ (by rw [List.length_map]; omega), List.getD_eq_default _ _ (by omega), map_zero]
  rw [map_add, map_sum, map_sum]
  refine congrArg₂ _ (sum_up cell_inj (fun y => ?_) fun x => ?_).symm ?_
  · simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun h => ?_, fun ⟨x, h, e⟩ => e ▸ (shown_up A _ _).2 h⟩
    obtain ⟨p, e, h'⟩ := (A.shown _ _).1 h
    exact ⟨(p, y.2), h', Prod.ext e rfl⟩
  · rw [smul]
    exact congrArg _ (Prod.ext (((congrArg narrowForm (one_up (.inr x))).symm.trans (narrow_up _)).symm) rfl)
  · simp only [smul, get]
    exact sum_past (by decide) (fun i => w (.inr i) • seen.getD i 0) fun i hi => by rw [List.getD_eq_default _ _ (by omega), smul_zero]
theorem shadows_middle (W : Within End D.L L') (σ given lo r) :
    Shadows (fun a b => KeptAs End a.1 b.1 ∧ b.2 = sceneDown a.2 L' ∧ a.2.L = D.L) (D.middle j σ given lo r)
      ((sceneDown D L').middle j (σ ∘ upVar) given lo (gotDown r)) := by
  refine (shadows_shows (D := D) (L' := L') (j := j) σ given _ _ ⟨r.g, 0, []⟩ [] _ (W.1.run r.body.cells r.g D.c1.2) (W.2 _ _)).bind ?_
  rintro ⟨o, h, s⟩ ⟨o', h', seen⟩ ⟨ho, eh, es, few⟩
  dsimp only at ho eh es few
  subst eh es
  cases ho with
  | none => exact .failure
  | some ho =>
    refine shadows_toss.bind fun c _ e => e ▸ (shadows_opening .two c).bind fun c _ e => e ▸ .pure ⟨⟨rfl, rfl, .some ho, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩
    exact congrArg _ (funext fun l => (lanes_down W.1.toAlike (c.2.1.2 l) r.body.cells seen (by simpa using few)).symm)
end Refine.MoulinBlock.Shorter

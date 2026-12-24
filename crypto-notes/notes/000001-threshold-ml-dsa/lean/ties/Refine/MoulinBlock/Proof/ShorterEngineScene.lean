import Refine.MoulinBlock.Statement.ShorterEngine
import Refine.MoulinBlock.Proof.ShorterPlaces
/-! # The functions of a scene, before and after it is cut down -/
noncomputable section
namespace Refine.MoulinBlock.Shorter
open Classical Finset Function Common _root_.Moulin _root_.MoulinBlock.Engine
variable {G : Setup} {D : Scene G} {L' : Moulin.Engine.Layout G}
set_option maxRecDepth 8000

def slotUp : Moulin.Engine.Slot G → Slot G
  | .ph k => .ph (upCt k) | .sk => .sk | .uk => .uk | .e0 r => .e0 r | .e1 r => .e1 r | .rk j i => .rk j i | .e2 j i => .e2 j i
  | .e3 g => .e3 g
theorem upCt_inj : Injective upCt := Fin.castLE_injective (by decide)
theorem upPair_inj : Injective upPair := Fin.castLE_injective (by decide)
theorem slotUp_inj : Injective (slotUp (G := G)) := fun a b e => by
  cases a <;> cases b <;> simp only [slotUp, reduceCtorEq, Slot.ph.injEq, Slot.e0.injEq, Slot.e1.injEq, Slot.rk.injEq, Slot.e2.injEq,
    Slot.e3.injEq, upCt_inj.eq_iff] at e <;> simp_all
theorem sum_up {ι κ M : Type} [AddCommMonoid M] {u : ι → κ} (inj : Injective u) {s : Finset ι} {s' : Finset κ}
    (h : ∀ y, y ∈ s' ↔ ∃ x ∈ s, u x = y) {F' : ι → M} {F : κ → M} (e : ∀ x, F' x = F (u x)) : ∑ x ∈ s, F' x = ∑ y ∈ s', F y :=
  sum_nbij u (fun x hx => (h _).2 ⟨x, hx, rfl⟩) inj.injOn (fun y hy => (h y).1 hy) fun x _ => e x

/-! ## Tasks and counts -/
theorem old_down (t : Task G) : (narrowTask t).old = t.old := by obtain ⟨_ | _ | _⟩ := t <;> rfl
theorem to_down (t : Task G) : (narrowTask t).to = t.to := by obtain ⟨_ | _ | _⟩ := t <;> rfl
theorem new_down (t : Task G) : (narrowTask t).new = t.new := by obtain ⟨_ | _ | _⟩ := t <;> rfl
theorem old_scene : (sceneDown D L').t.old = D.t.old := old_down _
theorem T_down : (sceneDown D L').T = D.T := congrArg card old_scene
theorem cts_up (A : Alike D.L L') (k) : upCt k ∈ D.cts ↔ k ∈ (sceneDown D L').cts := by
  simp only [Scene.cts, Moulin.Engine.Scene.cts, mem_filter, mem_univ, true_and, A.cts.1]; rfl
theorem cts_down (A : Alike D.L L') (y) : y ∈ D.cts ↔ ∃ x ∈ (sceneDown D L').cts, upCt x = y :=
  ⟨fun h => have lt : y.val < 176 := ((mem_filter.1 h).2.trans_eq A.cts.1).trans_le A.cts.2
    ⟨⟨y, lt⟩, (cts_up A _).1 h, rfl⟩, fun ⟨_, h, e⟩ => e ▸ (cts_up A _).2 h⟩
theorem length_down (A : Alike D.L L') : D.L.pairs.length = L'.pairs.length := by rw [A.pairs.1, List.length_map]
theorem pairs_up (A : Alike D.L L') (p) : upPair p ∈ D.pairs ↔ p ∈ (sceneDown D L').pairs := by
  simp only [Scene.pairs, Moulin.Engine.Scene.pairs, mem_filter, mem_univ, true_and, length_down A]; rfl
theorem pairs_down (A : Alike D.L L') (y) : y ∈ D.pairs ↔ ∃ x ∈ (sceneDown D L').pairs, upPair x = y :=
  ⟨fun h => have lt : y.val < 192 := ((mem_filter.1 h).2.trans_eq (length_down A)).trans_le A.pairs.2
    ⟨⟨y, lt⟩, (pairs_up A _).1 h, rfl⟩, fun ⟨_, h, e⟩ => e ▸ (pairs_up A _).2 h⟩
theorem shown_up (A : Alike D.L L') (p c) : D.L.Shown D.t (upPair p) c ↔ L'.Shown (sceneDown D L').t p c :=
  (A.shown _ c).trans ⟨fun ⟨_, e, h⟩ => upPair_inj e ▸ h, fun h => ⟨p, rfl, h⟩⟩

/-! ## Products -/
theorem pair_up (A : Alike D.L L') (p) :
    D.pair (upPair p) = (upCt ((sceneDown D L').pair p).1, upCt ((sceneDown D L').pair p).2) := by
  rw [Scene.pair, A.pairs.1]; exact List.getD_map _ (0 : Fin 176 × Fin 176) (Prod.map upCt upCt)
theorem dot_down (A : Alike D.L L') (p) (x y : Fin 656 → O) : (sceneDown D L').dot p (x ∘ upCt) (y ∘ upCt) = D.dot (upPair p) x y := by
  rw [Scene.dot, pair_up A]; rfl
theorem quad_down (A : Alike D.L L') (p w) : (sceneDown D L').quad p w = D.quad (upPair p) w := by
  rw [Scene.quad, pair_up A]; rfl
theorem J_down (A : Alike D.L L') (sk lk p) : (sceneDown D L').J sk lk p = D.J sk lk (upPair p) := by
  rw [Scene.J, ← dot_down A, ← dot_down A, ← quad_down A]; rfl
theorem J0_down (A : Alike D.L L') (p) : (sceneDown D L').J0 p = D.J0 (upPair p) := by
  rw [Scene.J0, ← dot_down A, ← quad_down A]; rfl

/-! ## Projections and claims -/
theorem has_down (A : Alike D.L L') (i : ℕ) (y : Slot G) :
    y ∈ ({s | D.Has i s} : Finset _) ↔ ∃ x ∈ ({s | (sceneDown D L').Has i s} : Finset _), slotUp x = y := by
  have up (x : Moulin.Engine.Slot G) : D.Has i (slotUp x) ↔ (sceneDown D L').Has i x := by
    cases x <;> simp only [slotUp, Scene.Has, Moulin.Engine.Scene.Has, cts_up A, old_scene]
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨fun h => ?_, fun ⟨x, h, e⟩ => e ▸ (up x).2 h⟩
  cases y
  case ph k => obtain ⟨x, -, rfl⟩ := (cts_down A k).1 h.2; exact ⟨.ph x, (up _).1 h, rfl⟩
  case sk => exact ⟨.sk, h, rfl⟩
  case uk => exact ⟨.uk, h, rfl⟩
  case e0 r => exact ⟨.e0 r, h, rfl⟩
  case e1 r => exact ⟨.e1 r, h, rfl⟩
  case rk j e => exact ⟨.rk j e, (up (.rk j e)).1 h, rfl⟩
  case e2 j e => exact ⟨.e2 j e, (up (.e2 j e)).1 h, rfl⟩
  case e3 g => exact ⟨.e3 g, h, rfl⟩
theorem entry_down (r s n) : (sceneDown D L').entry r s n = D.entry r (slotUp s) n := by
  rw [Scene.entry, Moulin.Engine.Scene.entry, old_scene]; cases s <;> rfl
theorem proj_down (A : Alike D.L L') {v' v} (e : ∀ s, v' s = v (slotUp s)) : (sceneDown D L').proj v' = D.proj v :=
  funext₂ fun i r => sum_up slotUp_inj (has_down A i) fun s => by simp only [entry_down, e]
theorem lane_down (l v) : (nth (sceneDown D L').lane l).1.1 v = (nth D.lane l).1.1 (upVar v) := by
  unfold Moulin.Engine.nth; split <;> rfl
theorem weigh_down (A : Alike D.L L') (l d) {J' J ph' ph} (hJ : ∀ p, J' p = J (upPair p)) (hp : ∀ k, ph' k = ph (upCt k)) :
    (sceneDown D L').weigh l d J' ph' = D.weigh l d J ph := by
  unfold Scene.weigh Moulin.Engine.Scene.weigh
  simp only [lane_down]
  refine congrArg fold (congrArg₂ _ (sum_up upPair_inj (pairs_down A) fun p => by rw [hJ]; rfl) ?_)
  split
  · exact sum_up upCt_inj (cts_down A) fun k => by rw [hp]; rfl
  · rfl
theorem Ξ_down (A : Alike D.L L') (c ym) {v' v} (e : ∀ s, v' s = v (slotUp s)) (sk lk) :
    (sceneDown D L').Ξ c ym v' sk lk = D.Ξ c ym v sk lk := by
  unfold Scene.Ξ Moulin.Engine.Scene.Ξ
  split
  · exact congrArg₂ _ rfl (sum_up slotUp_inj (has_down A _) fun s => by simp only [entry_down, e]; rfl)
  · exact weigh_down A _ _ (J_down A sk lk) fun _ => rfl
theorem plain_down : (sceneDown D L').plain = D.plain := funext₂ fun w l => by
  cases l <;> simp only [Scene.plain, Moulin.Engine.Scene.plain, old_scene] <;> rfl
theorem secret_down (w s) : (sceneDown D L').secret w s = D.secret w (slotUp s) := by
  cases s <;> simp only [slotUp, Scene.secret, Moulin.Engine.Scene.secret, plain_down] <;> rfl
theorem map_down (A : Alike D.L L') : (sceneDown D L').map = D.map := funext₂ fun w l => by
  cases l <;> simp only [Scene.map, Moulin.Engine.Scene.map, plain_down, Ξ_down A _ _ (secret_down w)]; rfl
theorem b_down (A : Alike D.L L') (B : Field G → O) : (sceneDown D L').b (B ∘ fieldUp) = D.b B := funext fun l => by
  have side (s) : Moulin.Engine.shownSide (B ∘ fieldUp) s = shownSide B (slotUp s) := by cases s <;> rfl
  cases l <;> simp only [Scene.b, Moulin.Engine.Scene.b, Ξ_down A _ _ side] <;> rfl
theorem err_down (A : Alike D.L L') (γ) (B : Field G → O) : (sceneDown D L').err γ (B ∘ fieldUp) = D.err γ B :=
  funext₂ fun z l => by rw [Scene.err, Moulin.Engine.Scene.err, b_down A, map_down A]; rfl
theorem answer_down (A : Alike D.L L') (γ) : (sceneDown D L').answer γ = D.answer γ := by
  unfold Scene.answer Moulin.Engine.Scene.answer
  rw [show (sceneDown D L').err γ (sceneDown D L').V = D.err γ D.V from err_down A γ D.V]
  rfl

/-! ## Tests -/
theorem E1_down : (sceneDown D L').E1 ↔ D.E1 := by rw [Scene.E1, Moulin.Engine.Scene.E1, T_down]; rfl
theorem E2_down (T) (pr : Fin 3 → Fin 256 → ℤ) : Moulin.Engine.E2 T pr ↔ E2 false T pr := Iff.rfl
theorem binds_down (A : Alike D.L L') (P T γ) (B : Field G → O) (z) : (sceneDown D L').Binds P T γ (B ∘ fieldUp) z ↔ D.Binds P T γ B z := by
  rw [Scene.Binds, Moulin.Engine.Scene.Binds, err_down A]
theorem E5_down (A : Alike D.L L') (γ) : (sceneDown D L').E5 γ ↔ D.E5 γ := by
  unfold Scene.E5 Moulin.Engine.Scene.E5
  rw [show (sceneDown D L').V = D.V ∘ fieldUp from rfl, answer_down A, err_down A, T_down, old_scene]
  simp only [binds_down A]
theorem E6_down (pr) : (sceneDown D L').E6 pr ↔ D.E6 pr := Iff.rfl
theorem E7_down (A : Alike D.L L') : (sceneDown D L').E7 ↔ D.E7 := by
  unfold Scene.E7 Moulin.Engine.Scene.E7
  simp only [weigh_down A _ _ (J0_down A) (ph := D.ct) (ph' := (sceneDown D L').ct) fun _ => rfl, T_down]
  rfl

/-! ## Shares, dealing and messages -/
theorem share_down (j σ f) : (sceneDown D L').share j (σ ∘ upVar) f = D.share j σ (formUp f) := by
  rw [Scene.share, Moulin.Engine.Scene.share, on_up, old_scene]; rfl
theorem one_up (v) : formUp (Moulin.Engine.one v) = one (upVar v) := Prod.ext (funext fun y => by
  by_cases h : ∃ x, upVar x = y
  · obtain ⟨x, rfl⟩ := h
    rw [show (formUp (Moulin.Engine.one v)).1 (upVar x) = (Pi.single v 1 : _ → Fp) x from upVar_inj.extend_apply ..]
    simp only [one, Pi.single_apply, upVar_inj.eq_iff]
  · rw [show (formUp (Moulin.Engine.one v)).1 y = 0 from extend_apply' _ _ _ h]
    simp only [one, Pi.single_apply, if_neg fun e : y = upVar v => h ⟨v, e.symm⟩]) rfl
theorem dealing_down (A : Alike D.L L') (j σ lo) : (sceneDown D L').dealing j (σ ∘ upVar) lo = D.dealing j σ lo := funext fun i => by
  unfold Scene.dealing Moulin.Engine.Scene.dealing
  rw [show (sceneDown D L').t.to = D.t.to from to_down _]
  simp only [share_down, Moulin.Engine.base, base, one_up, A.base]
  rfl
theorem first_down (A : Alike D.L L') (x) : (sceneDown D L').first (drawsDown x) = D.first x ∘ fieldUp := by
  have line (l : Relation G) (N) : pos N ((sceneDown D L').plain x.w l + x.e l + 0) = pos N (D.plain x.w l + x.e l + 0) := by
    rw [plain_down]
  funext f
  rw [comp_apply]
  rcases f with (_ | _ | _ | _ | _ | _) | k | _ | _ | _ | _ | _ | _ <;> rw [fieldUp] <;> unfold Moulin.Engine.Scene.first Scene.first
  exacts [line .., line .., line .., line .., rfl, rfl, if_congr (cts_up A k).symm rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl]
theorem third_down (A : Alike D.L L') (j) {y' y} (e : ∀ p, y' p = y (upPair p)) (p) :
    (sceneDown D L').third j y' p = D.third j y (upPair p) := by
  simp only [Scene.third, Moulin.Engine.Scene.third, T_down, pairs_up A, old_scene, J0_down A, e]
theorem back_down (A : Alike D.L L') (j r) (x : Fin 192 × Cell) : (sceneDown D L').back j (gotDown r) x = D.back j r (upPair x.1, x.2) := by
  simp only [Scene.back, Moulin.Engine.Scene.back, T_down, old_scene, shown_up A]; rfl
theorem pad_down (h : Fin 728 → Cell → Fp) : Moulin.Engine.padOf (cellsDown h) = padOf h := rfl
end Refine.MoulinBlock.Shorter
